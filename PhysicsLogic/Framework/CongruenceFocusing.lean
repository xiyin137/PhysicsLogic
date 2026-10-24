import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite-Parameter Congruence Focusing

Raychaudhuri 1955 and Penrose 1965 independently use the same narrow
kinematical inference. A selected geodesic congruence has a transverse-size
profile at an initial section. The profile is positive and initially
contracting in a selected parameter direction. A paper-local evolution
calculation establishes nonpositive second variation, and a separate
paper-local calculus step concludes that the profile vanishes at a parameter
value a finite distance away. An explicit interpretation bridge identifies
that transverse collapse with focusing of the selected congruence.

The shared inference deliberately does not identify Raychaudhuri's timelike
matter world lines and local three-volume with Penrose's null generators and
two-area. Separate source-valued audit readouts retain the signed timelike
volume equation, density, anisotropy, rotation, cosmological constant, null
optical equation, shear, Ricci focusing, trapped families, Cauchy topology,
and directional incompleteness without inserting them into the common route.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uCongruence uSection uProfile uDirection uParameter uRegime
  uTheory uWorld uDerivation

/-!
The actual scalar calculation common to Raychaudhuri's G (G^3 is local
volume, 1955 pp. 1124-1125) and Penrose's square-root null area (1965 p. 59).
The oriented real parameter increases toward the proposed focus. A continuous
extension to the stated bound is an explicit mathematical input; neither
geodesic completeness nor a caustic interpretation is inferred from it.
-/
namespace TransverseScale

/-- Evolution is required only while the scale is positive. This permits a
first caustic without assuming differentiability through or beyond it. -/
def PositiveRegionEvolutionOn (scale : Real → Real) (initial terminal : Real) : Prop :=
  ContinuousOn scale (Set.Icc initial terminal) ∧
    ∀ parameter ∈ Set.Ioo initial terminal, 0 < scale parameter →
      DifferentiableAt Real scale parameter ∧
        DifferentiableAt Real (deriv scale) parameter ∧
          deriv (deriv scale) parameter ≤ 0

theorem contracting_concave_profile_has_finite_zero
    (scale : Real → Real) (initial terminal slope : Real)
    (interval : initial < terminal) (positive : 0 < scale initial)
    (continuous : ContinuousOn scale (Set.Icc initial terminal))
    (concave : ConcaveOn Real (Set.Icc initial terminal) scale)
    (derivative : HasDerivAt scale slope initial)
    (longEnough : scale initial + slope * (terminal - initial) ≤ 0) :
    ∃ parameter ∈ Set.Ioc initial terminal, scale parameter = 0 := by
  have secant := concave.neg.le_slope_of_hasDerivAt
    (Set.left_mem_Icc.mpr interval.le) (Set.right_mem_Icc.mpr interval.le)
    interval derivative.neg
  have tangent : scale terminal ≤ scale initial + slope * (terminal - initial) := by
    simp only [slope_def_field, Pi.neg_apply] at secant
    have multiplied := (le_div_iff₀ (sub_pos.mpr interval)).mp secant
    linarith
  obtain ⟨parameter, member, zero⟩ :=
    intermediate_value_Icc' interval.le continuous
      ⟨le_trans tangent longEnough, positive.le⟩
  refine ⟨parameter, ⟨?_, member.2⟩, zero⟩
  by_contra notLater
  have equal : parameter = initial := le_antisymm (not_lt.mp notLater) member.1
  rw [equal] at zero
  linarith

theorem positive_region_evolution_has_finite_zero
    (scale : Real → Real) (initial terminal slope : Real)
    (interval : initial < terminal) (positive : 0 < scale initial)
    (derivative : HasDerivAt scale slope initial)
    (longEnough : scale initial + slope * (terminal - initial) ≤ 0)
    (evolution : PositiveRegionEvolutionOn scale initial terminal) :
    ∃ parameter ∈ Set.Ioc initial terminal, scale parameter = 0 := by
  by_contra noZero
  have positiveOn (parameter : Real) (member : parameter ∈ Set.Icc initial terminal) :
      0 < scale parameter := by
    by_contra notPositive
    have restricted : ContinuousOn scale (Set.Icc initial parameter) :=
      evolution.1.mono (fun _ within => ⟨within.1, within.2.trans member.2⟩)
    obtain ⟨root, rootMember, zero⟩ :=
      intermediate_value_Icc' member.1 restricted ⟨not_lt.mp notPositive, positive.le⟩
    have later : initial < root := by
      by_contra notLater
      have equal : root = initial := le_antisymm (not_lt.mp notLater) rootMember.1
      rw [equal] at zero
      linarith
    exact noZero ⟨root, ⟨later, rootMember.2.trans member.2⟩, zero⟩
  have concave : ConcaveOn Real (Set.Icc initial terminal) scale := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc initial terminal) evolution.1
    · intro parameter member
      have inside : parameter ∈ Set.Ioo initial terminal := by simpa using member
      exact (evolution.2 parameter inside
        (positiveOn parameter ⟨inside.1.le, inside.2.le⟩)).1.differentiableWithinAt
    · intro parameter member
      have inside : parameter ∈ Set.Ioo initial terminal := by simpa using member
      exact (evolution.2 parameter inside
        (positiveOn parameter ⟨inside.1.le, inside.2.le⟩)).2.1.differentiableWithinAt
    · intro parameter member
      have inside : parameter ∈ Set.Ioo initial terminal := by simpa using member
      exact (evolution.2 parameter inside
        (positiveOn parameter ⟨inside.1.le, inside.2.le⟩)).2.2
  exact noZero (contracting_concave_profile_has_finite_zero scale initial terminal slope
    interval positive evolution.1 concave derivative longEnough)

theorem negative_initial_derivative_gives_finite_zero
    (scale : Real → Real) (initial slope : Real)
    (positive : 0 < scale initial) (contracting : slope < 0)
    (derivative : HasDerivAt scale slope initial)
    (evolution : PositiveRegionEvolutionOn scale initial
      (initial + scale initial / (-slope))) :
    ∃ parameter ∈ Set.Ioc initial (initial + scale initial / (-slope)),
      scale parameter = 0 := by
  apply positive_region_evolution_has_finite_zero scale initial _ slope
    (lt_add_of_pos_right initial (div_pos positive (neg_pos.mpr contracting)))
    positive derivative
  · have nonzero : slope ≠ 0 := ne_of_lt contracting
    have cancellation : scale initial + slope *
        (initial + scale initial / (-slope) - initial) = 0 := by
      field_simp
      ring
    exact cancellation.le
  · exact evolution

theorem positive_convergence_gives_finite_zero
    (scale : Real → Real) (initial convergence : Real)
    (positive : 0 < scale initial) (converging : 0 < convergence)
    (transport : HasDerivAt scale (-(scale initial * convergence)) initial)
    (evolution : PositiveRegionEvolutionOn scale initial (initial + 1 / convergence)) :
    ∃ parameter ∈ Set.Ioc initial (initial + 1 / convergence), scale parameter = 0 := by
  apply positive_region_evolution_has_finite_zero scale initial _
    (-(scale initial * convergence))
    (lt_add_of_pos_right initial (one_div_pos.mpr converging)) positive transport
  · have nonzero : convergence ≠ 0 := ne_of_gt converging
    have cancellation : scale initial + (-(scale initial * convergence)) *
        (initial + 1 / convergence - initial) = 0 := by
      field_simp
      ring
    exact cancellation.le
  · exact evolution

end TransverseScale

/--
Proof-free data selected from one congruence-focusing calculation. Besides the
eight selected physical indices, the model retains all ten proposition-valued
relation families used by the shared route.
-/
structure CongruenceFocusingModel
    (Description : Type uDescription)
    (Congruence : Type uCongruence)
    (Section : Type uSection)
    (Profile : Type uProfile)
    (Direction : Type uDirection)
    (Parameter : Type uParameter)
    (Regime : Type uRegime) where
  description : Description
  congruence : Congruence
  initialSection : Section
  transverseProfile : Profile
  direction : Direction
  initialParameter : Parameter
  focusParameter : Parameter
  regime : Regime
  validAt : Description → Regime → Prop
  congruenceInDescriptionAt :
    Congruence → Description → Regime → Prop
  sectionOfCongruenceAt :
    Section → Congruence → Parameter → Regime → Prop
  profileRepresentsTransverseSizeAt :
    Profile → Section → Congruence → Parameter → Regime → Prop
  profilePositiveAt :
    Profile → Parameter → Regime → Prop
  initiallyContractingTowardAt :
    Profile → Congruence → Direction → Parameter → Regime → Prop
  nonpositiveSecondVariationTowardAt :
    Profile → Congruence → Direction → Regime → Prop
  finiteParameterSeparationToward :
    Parameter → Parameter → Direction → Prop
  profileVanishesAt :
    Profile → Congruence → Parameter → Regime → Prop
  congruenceFocusesAt :
    Congruence → Direction → Parameter → Regime → Prop

/--
Proof-free ordinary structure for one finite-parameter focusing argument. It
retains the exact selected model, but no paper-local derivation, collapse, or
focusing conclusion.
-/
structure CongruenceFocusingConstraint
    (Description : Type uDescription)
    (Congruence : Type uCongruence)
    (Section : Type uSection)
    (Profile : Type uProfile)
    (Direction : Type uDirection)
    (Parameter : Type uParameter)
    (Regime : Type uRegime) where
  model :
    CongruenceFocusingModel
      Description Congruence Section Profile Direction Parameter Regime

/--
Source-sensitive refinement of the ordinary focusing constraint. It adds one
typed paper-local derivation without making provenance part of ordinary
physical explanation.
-/
structure CongruenceFocusingSourceConstraint
    (Description : Type uDescription)
    (Congruence : Type uCongruence)
    (Section : Type uSection)
    (Profile : Type uProfile)
    (Direction : Type uDirection)
    (Parameter : Type uParameter)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  focusingConstraint :
    CongruenceFocusingConstraint
      Description Congruence Section Profile Direction Parameter Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
Finite-parameter transverse collapse and focusing, separated from the
paper-local evolution and interpretation that explain it.
-/
structure FiniteParameterCongruenceFocusingPhenomenon
    (Description : Type uDescription)
    (Congruence : Type uCongruence)
    (Section : Type uSection)
    (Profile : Type uProfile)
    (Direction : Type uDirection)
    (Parameter : Type uParameter)
    (Regime : Type uRegime) where
  model :
    CongruenceFocusingModel
      Description Congruence Section Profile Direction Parameter Regime

structure CongruenceFocusingTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Congruence : Type uCongruence)
    (Section : Type uSection)
    (Profile : Type uProfile)
    (Direction : Type uDirection)
    (Parameter : Type uParameter)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    CongruenceFocusingModel
      Description Congruence Section Profile Direction Parameter Regime

structure CongruenceFocusingWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Congruence : Type uCongruence)
    (Section : Type uSection)
    (Profile : Type uProfile)
    (Direction : Type uDirection)
    (Parameter : Type uParameter)
    (Regime : Type uRegime) where
  world : World
  model :
    CongruenceFocusingModel
      Description Congruence Section Profile Direction Parameter Regime

inductive CongruenceFocusingClaim where
  | selectedCongruenceFocusingSemantics
  | selectedCongruenceSetup
  | initialContraction
  | nonpositiveSecondVariation
  | focusingEvolution
  | finiteParameterCollapseCalculation
  | finiteParameterSeparation
  | transverseProfileVanishes
  | collapseInterpretation
  | routeApplicable
  | finiteParameterFocusing
  | nonvacuousFiniteParameterCongruenceFocusing
  | establishedCongruenceFocusing
deriving DecidableEq, Repr

structure CongruenceFocusingInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Congruence : Type uCongruence)
    (Section : Type uSection)
    (Profile : Type uProfile)
    (Direction : Type uDirection)
    (Parameter : Type uParameter)
    (Regime : Type uRegime) where
  theoryUsesFocusingModel :
    Theory →
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime →
      Prop
  focusingModelRepresentsWorld :
    CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime →
      World → Prop
  theoryClaim :
    Theory →
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime →
      CongruenceFocusingClaim → Prop
  physicalClaim :
    World →
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime →
      CongruenceFocusingClaim → Prop

/--
Shared relational semantics for a finite-parameter focusing calculation.
Every physical interpretation of the types and predicates is supplied by a
paper-local adapter.
-/
structure CongruenceFocusingContext
    (Description : Type uDescription)
    (Congruence : Type uCongruence)
    (Section : Type uSection)
    (Profile : Type uProfile)
    (Direction : Type uDirection)
    (Parameter : Type uParameter)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedCongruence : Congruence
  selectedInitialSection : Section
  selectedTransverseProfile : Profile
  selectedDirection : Direction
  selectedInitialParameter : Parameter
  selectedFocusParameter : Parameter
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  congruenceInDescriptionAt :
    Congruence → Description → Regime → Prop
  sectionOfCongruenceAt :
    Section → Congruence → Parameter → Regime → Prop
  profileRepresentsTransverseSizeAt :
    Profile → Section → Congruence → Parameter → Regime → Prop
  profilePositiveAt :
    Profile → Parameter → Regime → Prop
  initiallyContractingTowardAt :
    Profile → Congruence → Direction → Parameter → Regime → Prop
  nonpositiveSecondVariationTowardAt :
    Profile → Congruence → Direction → Regime → Prop
  finiteParameterSeparationToward :
    Parameter → Parameter → Direction → Prop
  profileVanishesAt :
    Profile → Congruence → Parameter → Regime → Prop
  congruenceFocusesAt :
    Congruence → Direction → Parameter → Regime → Prop

namespace CongruenceFocusingModel

variable
  {Description : Type uDescription}
  {Congruence : Type uCongruence}
  {Section : Type uSection}
  {Profile : Type uProfile}
  {Direction : Type uDirection}
  {Parameter : Type uParameter}
  {Regime : Type uRegime}

def CongruenceSetup
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  model.validAt model.description model.regime ∧
    model.congruenceInDescriptionAt
        model.congruence model.description model.regime ∧
      model.sectionOfCongruenceAt
          model.initialSection model.congruence model.initialParameter
            model.regime ∧
        model.profileRepresentsTransverseSizeAt
            model.transverseProfile model.initialSection model.congruence
              model.initialParameter model.regime ∧
          model.profilePositiveAt
            model.transverseProfile model.initialParameter model.regime

def FocusingEvolution
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  model.initiallyContractingTowardAt
      model.transverseProfile model.congruence model.direction
        model.initialParameter model.regime ∧
    model.nonpositiveSecondVariationTowardAt
      model.transverseProfile model.congruence model.direction model.regime

/--
The exact calculus output remains a paper-local hypothesis. It must consume
both the selected physical setup and the calculated focusing evolution.
-/
def FiniteParameterCollapseCalculation
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  model.CongruenceSetup →
    model.FocusingEvolution →
      model.finiteParameterSeparationToward
          model.initialParameter model.focusParameter model.direction ∧
        model.profileVanishesAt
          model.transverseProfile model.congruence model.focusParameter
            model.regime

/--
Vanishing of the selected transverse profile becomes physical focusing only
through this explicit paper-local interpretation bridge.
-/
def CollapseInterpretation
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  model.profileVanishesAt
      model.transverseProfile model.congruence model.focusParameter
        model.regime →
    model.congruenceFocusesAt
      model.congruence model.direction model.focusParameter model.regime

/--
The model-native stopping point of the shared route. Unlike the
implication-valued collapse calculation and interpretation bridge, this
requires the selected physical setup, contraction, nonpositive evolution,
finite separation, transverse collapse, and focusing conclusion to hold
together at one model.
-/
def NonvacuousFiniteParameterCongruenceFocusingAt
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  model.CongruenceSetup ∧
    model.FocusingEvolution ∧
      model.finiteParameterSeparationToward
          model.initialParameter model.focusParameter model.direction ∧
        model.profileVanishesAt
            model.transverseProfile model.congruence model.focusParameter
              model.regime ∧
          model.congruenceFocusesAt
            model.congruence model.direction model.focusParameter model.regime

def TechnicalRouteApplicable
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  model.CongruenceSetup ∧
    model.FocusingEvolution ∧
      model.FiniteParameterCollapseCalculation ∧
        model.CollapseInterpretation

end CongruenceFocusingModel

namespace CongruenceFocusingContext

variable
  {Description : Type uDescription}
  {Congruence : Type uCongruence}
  {Section : Type uSection}
  {Profile : Type uProfile}
  {Direction : Type uDirection}
  {Parameter : Type uParameter}
  {Regime : Type uRegime}
  (context :
    CongruenceFocusingContext
      Description Congruence Section Profile Direction Parameter Regime)

def modelAt
    (description : Description)
    (congruence : Congruence)
    (initialSection : Section)
    (profile : Profile)
    (direction : Direction)
    (initialParameter focusParameter : Parameter)
    (regime : Regime) :
    CongruenceFocusingModel
      Description Congruence Section Profile Direction Parameter Regime :=
  {
    description := description
    congruence := congruence
    initialSection := initialSection
    transverseProfile := profile
    direction := direction
    initialParameter := initialParameter
    focusParameter := focusParameter
    regime := regime
    validAt := context.validity.validAt
    congruenceInDescriptionAt := context.congruenceInDescriptionAt
    sectionOfCongruenceAt := context.sectionOfCongruenceAt
    profileRepresentsTransverseSizeAt :=
      context.profileRepresentsTransverseSizeAt
    profilePositiveAt := context.profilePositiveAt
    initiallyContractingTowardAt := context.initiallyContractingTowardAt
    nonpositiveSecondVariationTowardAt :=
      context.nonpositiveSecondVariationTowardAt
    finiteParameterSeparationToward :=
      context.finiteParameterSeparationToward
    profileVanishesAt := context.profileVanishesAt
    congruenceFocusesAt := context.congruenceFocusesAt
  }

/--
The unique focusing model fixed by the context's eight selected physical
values and ten route-defining relation families.
-/
def selectedModel :
    CongruenceFocusingModel
      Description Congruence Section Profile Direction Parameter Regime :=
  context.modelAt
    context.selectedDescription context.selectedCongruence
      context.selectedInitialSection context.selectedTransverseProfile
        context.selectedDirection context.selectedInitialParameter
          context.selectedFocusParameter context.selectedRegime

/-- The exact ordinary constraint selected for one focusing model. -/
def selectedCongruenceFocusingConstraint
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    CongruenceFocusingConstraint
      Description Congruence Section Profile Direction Parameter Regime where
  model := model

/-- The exact source-sensitive constraint selected for one focusing model. -/
def selectedCongruenceFocusingSourceConstraint
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    CongruenceFocusingSourceConstraint
      Description Congruence Section Profile Direction Parameter Regime
        Derivation where
  focusingConstraint := selectedCongruenceFocusingConstraint model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact output-side focusing phenomenon selected for one model. -/
def selectedFiniteParameterCongruenceFocusingPhenomenon
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    FiniteParameterCongruenceFocusingPhenomenon
      Description Congruence Section Profile Direction Parameter Regime where
  model := model

/--
Exact focusing semantics requires the supplied model to be the unique model
selected by the context, not a model reconstructed from its own indices.
-/
def SelectedCongruenceFocusingSemanticsAt
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  model = context.selectedModel

def CongruenceSetupAt
    (_context :
      CongruenceFocusingContext
        Description Congruence Section Profile Direction Parameter Regime)
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  model.CongruenceSetup

/--
The pre-evolution content of a selected focusing model: it retains the exact
paper-local semantics and identifies a valid congruence, initial section,
positive transverse profile, and regime. Initial contraction, evolution,
collapse, and focusing are not included.
-/
def SelectedCongruenceFocusingModelSetupAt
    (context :
      CongruenceFocusingContext
        Description Congruence Section Profile Direction Parameter Regime)
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  context.SelectedCongruenceFocusingSemanticsAt model ∧
    context.CongruenceSetupAt model

def FocusingEvolutionAt
    (_context :
      CongruenceFocusingContext
        Description Congruence Section Profile Direction Parameter Regime)
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  model.FocusingEvolution

def FiniteParameterCollapseCalculationAt
    (_context :
      CongruenceFocusingContext
        Description Congruence Section Profile Direction Parameter Regime)
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  model.FiniteParameterCollapseCalculation

def CollapseInterpretationAt
    (_context :
      CongruenceFocusingContext
        Description Congruence Section Profile Direction Parameter Regime)
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  model.CollapseInterpretation

def CongruenceFocusingRouteApplicableAt
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  context.SelectedCongruenceFocusingSemanticsAt model ∧
    model.TechnicalRouteApplicable

def EstablishedCongruenceFocusingAt
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  context.SelectedCongruenceFocusingSemanticsAt model ∧
    model.NonvacuousFiniteParameterCongruenceFocusingAt

/--
Direct occurrence of finite-parameter focusing. Exact model selection,
finite separation, transverse-profile collapse, and focusing belong to the
phenomenon; setup, evolution, calculation, and interpretation do not.
-/
def SelectedFiniteParameterCongruenceFocusingPhenomenonAt
    (context :
      CongruenceFocusingContext
        Description Congruence Section Profile Direction Parameter Regime)
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  context.SelectedCongruenceFocusingSemanticsAt model ∧
    model.finiteParameterSeparationToward
        model.initialParameter model.focusParameter model.direction ∧
      model.profileVanishesAt
          model.transverseProfile model.congruence model.focusParameter
            model.regime ∧
        model.congruenceFocusesAt
          model.congruence model.direction model.focusParameter model.regime

/--
The complete focusing route is the ordinary explanatory constraint. The
finite-parameter focusing output is not an explanatory premise, and paper
provenance is retained only by the source-sensitive refinement below.
-/
def toStructuralExplanationContext
    (context :
      CongruenceFocusingContext
        Description Congruence Section Profile Direction Parameter Regime)
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    StructuralExplanationContext
      (CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime)
      (CongruenceFocusingConstraint
        Description Congruence Section Profile Direction Parameter Regime)
      (FiniteParameterCongruenceFocusingPhenomenon
        Description Congruence Section Profile Direction Parameter Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = selectedCongruenceFocusingConstraint model ∧
        regime = model.regime ∧
          context.CongruenceFocusingRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          selectedFiniteParameterCongruenceFocusingPhenomenon model ∧
        regime = model.regime ∧
          context.SelectedFiniteParameterCongruenceFocusingPhenomenonAt
            candidate

/-- Ordinary explanation of finite-parameter congruence focusing. -/
def DirectStructuralFiniteParameterCongruenceFocusingExplanationAt
    (context :
      CongruenceFocusingContext
        Description Congruence Section Profile Direction Parameter Regime)
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      (selectedFiniteParameterCongruenceFocusingPhenomenon model)
        model.regime

def toSourceSensitiveStructuralExplanationContext
    (context :
      CongruenceFocusingContext
        Description Congruence Section Profile Direction Parameter Regime)
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime)
      (CongruenceFocusingSourceConstraint
        Description Congruence Section Profile Direction Parameter Regime
          Derivation)
      (FiniteParameterCongruenceFocusingPhenomenon
        Description Congruence Section Profile Direction Parameter Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          selectedCongruenceFocusingSourceConstraint
            model sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate (selectedCongruenceFocusingConstraint model) regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive explanation of finite-parameter congruence focusing. -/
def DirectSourceStructuralFiniteParameterCongruenceFocusingExplanationAt
    (context :
      CongruenceFocusingContext
        Description Congruence Section Profile Direction Parameter Regime)
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      (selectedFiniteParameterCongruenceFocusingPhenomenon model)
        model.regime

def ClaimHoldsAt
    (model :
    CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    CongruenceFocusingClaim → Prop
  | .selectedCongruenceFocusingSemantics =>
      context.SelectedCongruenceFocusingSemanticsAt model
  | .selectedCongruenceSetup =>
      context.CongruenceSetupAt model
  | .initialContraction =>
      model.initiallyContractingTowardAt
        model.transverseProfile model.congruence model.direction
          model.initialParameter model.regime
  | .nonpositiveSecondVariation =>
      model.nonpositiveSecondVariationTowardAt
        model.transverseProfile model.congruence model.direction model.regime
  | .focusingEvolution =>
      context.FocusingEvolutionAt model
  | .finiteParameterCollapseCalculation =>
      context.FiniteParameterCollapseCalculationAt model
  | .finiteParameterSeparation =>
      model.finiteParameterSeparationToward
        model.initialParameter model.focusParameter model.direction
  | .transverseProfileVanishes =>
      model.profileVanishesAt
        model.transverseProfile model.congruence model.focusParameter
          model.regime
  | .collapseInterpretation =>
      context.CollapseInterpretationAt model
  | .routeApplicable =>
      context.CongruenceFocusingRouteApplicableAt model
  | .finiteParameterFocusing =>
      model.congruenceFocusesAt
        model.congruence model.direction model.focusParameter model.regime
  | .nonvacuousFiniteParameterCongruenceFocusing =>
      model.NonvacuousFiniteParameterCongruenceFocusingAt
  | .establishedCongruenceFocusing =>
      context.EstablishedCongruenceFocusingAt model

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    CongruenceFocusingTheory
      Theory Description Congruence Section Profile Direction Parameter
        Regime :=
  ⟨theory, model⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    CongruenceFocusingWorld
      World Description Congruence Section Profile Direction Parameter
        Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CongruenceFocusingInterpretation
        Theory World Description Congruence Section Profile Direction
          Parameter Regime) :
    TheoryModelContext
      (CongruenceFocusingWorld
        World Description Congruence Section Profile Direction Parameter
          Regime)
      (CongruenceFocusingTheory
        Theory Description Congruence Section Profile Direction Parameter
          Regime)
      (CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime)
      CongruenceFocusingClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedCongruenceFocusingModelSetupAt model ∧
        interpretation.theoryUsesFocusingModel theoryUse.theory model
  represents model representedWorld _scope :=
    representedWorld.model = model ∧
      context.SelectedCongruenceFocusingModelSetupAt model ∧
        interpretation.focusingModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _scope :=
    context.SelectedCongruenceFocusingSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesFocusingModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.focusingModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CongruenceFocusingInterpretation
        Theory World Description Congruence Section Profile Direction
          Parameter Regime)
    (theory : Theory)
    (world : World)
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (theoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (worldAt world model) ())

def TheoryModelGroundedCongruenceFocusingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CongruenceFocusingInterpretation
        Theory World Description Congruence Section Profile Direction
          Parameter Regime)
    (theory : Theory)
    (world : World)
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime) :
    Prop :=
  context.EstablishedCongruenceFocusingAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

theorem setup_evolution_calculation_and_interpretation_make_route_applicable
    {model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime}
    (selected :
      context.SelectedCongruenceFocusingSemanticsAt model)
    (setup : context.CongruenceSetupAt model)
    (evolution : context.FocusingEvolutionAt model)
    (calculation : context.FiniteParameterCollapseCalculationAt model)
    (interpretation : context.CollapseInterpretationAt model) :
    context.CongruenceFocusingRouteApplicableAt model :=
  ⟨selected, setup, evolution, calculation, interpretation⟩

/--
The complete source route directly exhibits finite-parameter focusing without
passing through the established output-led endpoint.
-/
theorem applicable_route_exhibits_finite_parameter_congruence_focusing_phenomenon
    {model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime}
    (applicable : context.CongruenceFocusingRouteApplicableAt model) :
    context.SelectedFiniteParameterCongruenceFocusingPhenomenonAt model := by
  rcases applicable with
    ⟨selected, setup, evolution, calculation, interpretation⟩
  have collapse := calculation setup evolution
  exact ⟨selected, collapse.1, collapse.2, interpretation collapse.2⟩

/--
The complete focusing route yields ordinary structural explanation without
consuming the established shared endpoint.
-/
theorem applicable_route_realizes_structural_congruence_focusing
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime)
    (route : context.CongruenceFocusingRouteApplicableAt model) :
    context.DirectStructuralFiniteParameterCongruenceFocusingExplanationAt
      model := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model (selectedCongruenceFocusingConstraint model)
      (selectedFiniteParameterCongruenceFocusingPhenomenon model)
        model.regime
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_finite_parameter_congruence_focusing_phenomenon
            candidateRoute⟩

/--
A realized paper-local derivation and complete focusing route yield
source-sensitive explanation without consuming the endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_congruence_focusing
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.CongruenceFocusingRouteApplicableAt model) :
    context.DirectSourceStructuralFiniteParameterCongruenceFocusingExplanationAt
      model sourceDerivation derivationObtains := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toSourceSensitiveStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model
      (selectedCongruenceFocusingSourceConstraint
        model sourceDerivation derivationObtains)
      (selectedFiniteParameterCongruenceFocusingPhenomenon model)
        model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, route⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        _sourceRealized, _sameCandidate, _ordinaryConstraint,
          _ordinaryRegime, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_finite_parameter_congruence_focusing_phenomenon
            candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_congruence_focusing_explanation_exposes_derivation
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralFiniteParameterCongruenceFocusingExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem
    source_structural_congruence_focusing_explanation_entails_ordinary_explanation
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralFiniteParameterCongruenceFocusingExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralFiniteParameterCongruenceFocusingExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model (selectedCongruenceFocusingConstraint model)
      (selectedFiniteParameterCongruenceFocusingPhenomenon model)
        model.regime
  · exact ordinarySatisfies
  · intro candidate candidateSatisfies
    rcases candidateSatisfies with
      ⟨selectedCandidate, _constraint, _regime, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_finite_parameter_congruence_focusing_phenomenon
            candidateRoute⟩

/-- A structural explanation entails the selected focusing phenomenon. -/
theorem
    structural_explanation_entails_finite_parameter_congruence_focusing_phenomenon
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime)
    (explanation :
      context.DirectStructuralFiniteParameterCongruenceFocusingExplanationAt
        model) :
    context.SelectedFiniteParameterCongruenceFocusingPhenomenonAt model := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model (selectedFiniteParameterCongruenceFocusingPhenomenon model)
        model.regime explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_finite_parameter_focusing
    {model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime}
    (applicable : context.CongruenceFocusingRouteApplicableAt model) :
    context.EstablishedCongruenceFocusingAt model := by
  rcases applicable with
    ⟨selected, setup, evolution, calculation, interpretation⟩
  have collapse := calculation setup evolution
  have focuses := interpretation collapse.2
  exact
    ⟨selected, setup, evolution, collapse.1, collapse.2, focuses⟩

theorem established_focusing_iff_selected_nonvacuous
    {model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime} :
    context.EstablishedCongruenceFocusingAt model ↔
      context.SelectedCongruenceFocusingSemanticsAt model ∧
        model.NonvacuousFiniteParameterCongruenceFocusingAt :=
  Iff.rfl

theorem established_focusing_exhibits_nonvacuous_finite_parameter_congruence_focusing
    {model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime}
    (established : context.EstablishedCongruenceFocusingAt model) :
    model.NonvacuousFiniteParameterCongruenceFocusingAt :=
  established.2

theorem established_focusing_exposes_selected_semantics
    {model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime}
    (established : context.EstablishedCongruenceFocusingAt model) :
    context.SelectedCongruenceFocusingSemanticsAt model :=
  established.1

theorem established_focusing_exposes_complete_route
    {model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime}
    (established : context.EstablishedCongruenceFocusingAt model) :
    context.CongruenceFocusingRouteApplicableAt model := by
  rcases established with
    ⟨selected, setup, evolution, finite, vanishes, focuses⟩
  exact
    ⟨selected, setup, evolution,
      (fun _ _ => ⟨finite, vanishes⟩),
      (fun _ => focuses)⟩

theorem established_focusing_exposes_collapse_and_focus
    {model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime}
    (established : context.EstablishedCongruenceFocusingAt model) :
    model.finiteParameterSeparationToward
        model.initialParameter model.focusParameter model.direction ∧
      model.profileVanishesAt
          model.transverseProfile model.congruence model.focusParameter
            model.regime ∧
        model.congruenceFocusesAt
          model.congruence model.direction model.focusParameter model.regime :=
  ⟨established.2.2.2.1, established.2.2.2.2.1,
    established.2.2.2.2.2⟩

theorem established_focusing_realizes_every_shared_claim
    {model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime}
    (established : context.EstablishedCongruenceFocusingAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  intro claim
  have route := context.established_focusing_exposes_complete_route established
  cases claim with
  | selectedCongruenceFocusingSemantics => exact established.1
  | selectedCongruenceSetup => exact established.2.1
  | initialContraction => exact established.2.2.1.1
  | nonpositiveSecondVariation => exact established.2.2.1.2
  | focusingEvolution => exact established.2.2.1
  | finiteParameterCollapseCalculation => exact route.2.2.2.1
  | finiteParameterSeparation => exact established.2.2.2.1
  | transverseProfileVanishes => exact established.2.2.2.2.1
  | collapseInterpretation => exact route.2.2.2.2
  | routeApplicable => exact route
  | finiteParameterFocusing => exact established.2.2.2.2.2
  | nonvacuousFiniteParameterCongruenceFocusing =>
      exact established.2
  | establishedCongruenceFocusing => exact established

/--
Ground an exact selected congruence model from its pre-evolution physical
setup, paper-local theory use and world representation, and explicit
claim-transfer bridges. Contraction, second variation, finite collapse, and
the focusing interpretation remain in the technical route.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CongruenceFocusingInterpretation
        Theory World Description Congruence Section Profile Direction
          Parameter Regime)
    (theory : Theory)
    (world : World)
    (model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime)
    (setup : context.SelectedCongruenceFocusingModelSetupAt model)
    (theoryUses :
      interpretation.theoryUsesFocusingModel theory model)
    (represents :
      interpretation.focusingModelRepresentsWorld model world)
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
        model (theoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (worldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUses⟩
    · intro claim modelClaim
      exact ⟨theoryUses, theoryTransfer claim modelClaim.2⟩
  · constructor
    · exact ⟨rfl, setup, represents⟩
    · intro claim modelClaim
      exact ⟨represents, physicalTransfer claim modelClaim.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CongruenceFocusingInterpretation
        Theory World Description Congruence Section Profile Direction
          Parameter Regime}
    {theory : Theory}
    {world : World}
    {model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.SelectedCongruenceFocusingModelSetupAt model :=
  grounding.1.1.2.1

theorem established_focusing_and_grounding_establish_grounded_focusing
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CongruenceFocusingInterpretation
        Theory World Description Congruence Section Profile Direction
          Parameter Regime)
    {theory : Theory}
    {world : World}
    {model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime}
    (established : context.EstablishedCongruenceFocusingAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedCongruenceFocusingAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_focusing_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CongruenceFocusingInterpretation
        Theory World Description Congruence Section Profile Direction
          Parameter Regime)
    {theory : Theory}
    {world : World}
    {model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime}
    (grounded :
      context.TheoryModelGroundedCongruenceFocusingAt
        interpretation theory world model) :
    context.CongruenceFocusingRouteApplicableAt model :=
  context.established_focusing_exposes_complete_route grounded.1

theorem grounded_focusing_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CongruenceFocusingInterpretation
        Theory World Description Congruence Section Profile Direction
          Parameter Regime)
    {theory : Theory}
    {world : World}
    {model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime}
    (grounded :
      context.TheoryModelGroundedCongruenceFocusingAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_focusing_transfers_every_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CongruenceFocusingInterpretation
        Theory World Description Congruence Section Profile Direction
          Parameter Regime)
    {theory : Theory}
    {world : World}
    {model :
      CongruenceFocusingModel
        Description Congruence Section Profile Direction Parameter Regime}
    (grounded :
      context.TheoryModelGroundedCongruenceFocusingAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (theoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (worldAt world model) claim () := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨context.established_focusing_exposes_selected_semantics grounded.1,
      context.established_focusing_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (theoryAt theory model) claim () modelClaim grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (worldAt world model) claim () modelClaim grounded.2.2⟩

end CongruenceFocusingContext

namespace CongruenceFocusing

namespace Countermodels

inductive TestDescription where
  | selected
deriving DecidableEq

inductive TestCongruence where
  | selected
deriving DecidableEq

inductive TestSection where
  | selected
deriving DecidableEq

inductive TestProfile where
  | selected
deriving DecidableEq

inductive TestDirection where
  | selected
deriving DecidableEq

inductive TestParameter where
  | initial
  | focus
deriving DecidableEq

inductive TestRegime where
  | selected
deriving DecidableEq

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def noContractionContext :
    CongruenceFocusingContext
      TestDescription TestCongruence TestSection TestProfile TestDirection
        TestParameter TestRegime where
  selectedDescription := .selected
  selectedCongruence := .selected
  selectedInitialSection := .selected
  selectedTransverseProfile := .selected
  selectedDirection := .selected
  selectedInitialParameter := .initial
  selectedFocusParameter := .focus
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  congruenceInDescriptionAt := fun _ _ _ => True
  sectionOfCongruenceAt := fun _ _ _ _ => True
  profileRepresentsTransverseSizeAt := fun _ _ _ _ _ => True
  profilePositiveAt := fun _ _ _ => True
  initiallyContractingTowardAt := fun _ _ _ _ _ => False
  nonpositiveSecondVariationTowardAt := fun _ _ _ _ => True
  finiteParameterSeparationToward := fun _ _ _ => True
  profileVanishesAt := fun _ _ _ _ => False
  congruenceFocusesAt := fun _ _ _ _ => False

def noContractionModel :
    CongruenceFocusingModel
      TestDescription TestCongruence TestSection TestProfile TestDirection
        TestParameter TestRegime :=
  noContractionContext.selectedModel

theorem selected_congruence_setup_does_not_supply_initial_contraction :
    noContractionContext.CongruenceSetupAt
        noContractionModel ∧
      ¬noContractionContext.FocusingEvolutionAt
        noContractionModel := by
  constructor
  · exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  · intro evolution
    exact evolution.1

def evolutionWithoutCollapseContext :
    CongruenceFocusingContext
      TestDescription TestCongruence TestSection TestProfile TestDirection
        TestParameter TestRegime where
  selectedDescription := .selected
  selectedCongruence := .selected
  selectedInitialSection := .selected
  selectedTransverseProfile := .selected
  selectedDirection := .selected
  selectedInitialParameter := .initial
  selectedFocusParameter := .focus
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  congruenceInDescriptionAt := fun _ _ _ => True
  sectionOfCongruenceAt := fun _ _ _ _ => True
  profileRepresentsTransverseSizeAt := fun _ _ _ _ _ => True
  profilePositiveAt := fun _ _ _ => True
  initiallyContractingTowardAt := fun _ _ _ _ _ => True
  nonpositiveSecondVariationTowardAt := fun _ _ _ _ => True
  finiteParameterSeparationToward := fun _ _ _ => False
  profileVanishesAt := fun _ _ _ _ => False
  congruenceFocusesAt := fun _ _ _ _ => False

def evolutionWithoutCollapseModel :
    CongruenceFocusingModel
      TestDescription TestCongruence TestSection TestProfile TestDirection
        TestParameter TestRegime :=
  evolutionWithoutCollapseContext.selectedModel

theorem contraction_and_nonpositive_evolution_do_not_supply_finite_collapse :
    evolutionWithoutCollapseContext.CongruenceSetupAt
        evolutionWithoutCollapseModel ∧
      evolutionWithoutCollapseContext.FocusingEvolutionAt
        evolutionWithoutCollapseModel ∧
      ¬evolutionWithoutCollapseContext.FiniteParameterCollapseCalculationAt
        evolutionWithoutCollapseModel := by
  have setup :
      evolutionWithoutCollapseContext.CongruenceSetupAt
        evolutionWithoutCollapseModel :=
    ⟨trivial, trivial, trivial, trivial, trivial⟩
  have evolution :
      evolutionWithoutCollapseContext.FocusingEvolutionAt
        evolutionWithoutCollapseModel :=
    ⟨trivial, trivial⟩
  exact
    ⟨setup, evolution, fun calculation =>
      (calculation setup evolution).1⟩

def collapseWithoutInterpretationContext :
    CongruenceFocusingContext
      TestDescription TestCongruence TestSection TestProfile TestDirection
        TestParameter TestRegime where
  selectedDescription := .selected
  selectedCongruence := .selected
  selectedInitialSection := .selected
  selectedTransverseProfile := .selected
  selectedDirection := .selected
  selectedInitialParameter := .initial
  selectedFocusParameter := .focus
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  congruenceInDescriptionAt := fun _ _ _ => True
  sectionOfCongruenceAt := fun _ _ _ _ => True
  profileRepresentsTransverseSizeAt := fun _ _ _ _ _ => True
  profilePositiveAt := fun _ _ _ => True
  initiallyContractingTowardAt := fun _ _ _ _ _ => True
  nonpositiveSecondVariationTowardAt := fun _ _ _ _ => True
  finiteParameterSeparationToward := fun _ _ _ => True
  profileVanishesAt := fun _ _ _ _ => True
  congruenceFocusesAt := fun _ _ _ _ => False

def collapseWithoutInterpretationModel :
    CongruenceFocusingModel
      TestDescription TestCongruence TestSection TestProfile TestDirection
        TestParameter TestRegime :=
  collapseWithoutInterpretationContext.selectedModel

theorem profile_collapse_does_not_supply_focusing_interpretation :
    collapseWithoutInterpretationContext.FiniteParameterCollapseCalculationAt
        collapseWithoutInterpretationModel ∧
      ¬collapseWithoutInterpretationContext.CollapseInterpretationAt
        collapseWithoutInterpretationModel ∧
      ¬collapseWithoutInterpretationContext.CongruenceFocusingRouteApplicableAt
        collapseWithoutInterpretationModel := by
  constructor
  · intro _setup _evolution
    exact ⟨trivial, trivial⟩
  constructor
  · intro interpretation
    exact interpretation trivial
  · intro route
    exact route.2.2.2.2 trivial

def vacuousCalculationContext :
    CongruenceFocusingContext
      TestDescription TestCongruence TestSection TestProfile TestDirection
        TestParameter TestRegime where
  selectedDescription := .selected
  selectedCongruence := .selected
  selectedInitialSection := .selected
  selectedTransverseProfile := .selected
  selectedDirection := .selected
  selectedInitialParameter := .initial
  selectedFocusParameter := .focus
  selectedRegime := .selected
  validity := { validAt := fun _ _ => False }
  congruenceInDescriptionAt := fun _ _ _ => True
  sectionOfCongruenceAt := fun _ _ _ _ => True
  profileRepresentsTransverseSizeAt := fun _ _ _ _ _ => True
  profilePositiveAt := fun _ _ _ => True
  initiallyContractingTowardAt := fun _ _ _ _ _ => False
  nonpositiveSecondVariationTowardAt := fun _ _ _ _ => False
  finiteParameterSeparationToward := fun _ _ _ => False
  profileVanishesAt := fun _ _ _ _ => False
  congruenceFocusesAt := fun _ _ _ _ => False

def vacuousCalculationModel :
    CongruenceFocusingModel
      TestDescription TestCongruence TestSection TestProfile TestDirection
        TestParameter TestRegime :=
  vacuousCalculationContext.selectedModel

theorem implication_valued_calculation_without_setup_is_not_applicable :
    vacuousCalculationContext.FiniteParameterCollapseCalculationAt
        vacuousCalculationModel ∧
      vacuousCalculationContext.CollapseInterpretationAt
        vacuousCalculationModel ∧
      ¬vacuousCalculationContext.CongruenceFocusingRouteApplicableAt
        vacuousCalculationModel := by
  constructor
  · intro setup
    exact False.elim setup.1
  constructor
  · intro vanished
    exact False.elim vanished
  · intro route
    exact route.2.1.1

theorem implication_valued_calculation_without_setup_is_not_directly_nonvacuous :
    vacuousCalculationContext.FiniteParameterCollapseCalculationAt
        vacuousCalculationModel ∧
      ¬(vacuousCalculationModel
        |>.NonvacuousFiniteParameterCongruenceFocusingAt) := by
  constructor
  · exact implication_valued_calculation_without_setup_is_not_applicable.1
  · intro direct
    exact direct.1.1

def completedContext :
    CongruenceFocusingContext
      TestDescription TestCongruence TestSection TestProfile TestDirection
        TestParameter TestRegime where
  selectedDescription := .selected
  selectedCongruence := .selected
  selectedInitialSection := .selected
  selectedTransverseProfile := .selected
  selectedDirection := .selected
  selectedInitialParameter := .initial
  selectedFocusParameter := .focus
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  congruenceInDescriptionAt := fun _ _ _ => True
  sectionOfCongruenceAt := fun _ _ _ _ => True
  profileRepresentsTransverseSizeAt := fun _ _ _ _ _ => True
  profilePositiveAt := fun _ _ _ => True
  initiallyContractingTowardAt := fun _ _ _ _ _ => True
  nonpositiveSecondVariationTowardAt := fun _ _ _ _ => True
  finiteParameterSeparationToward := fun _ _ _ => True
  profileVanishesAt := fun _ _ _ _ => True
  congruenceFocusesAt := fun _ _ _ _ => True

def completedModel :
    CongruenceFocusingModel
      TestDescription TestCongruence TestSection TestProfile TestDirection
        TestParameter TestRegime :=
  completedContext.selectedModel

def absentGroundingInterpretation :
    CongruenceFocusingInterpretation
      TestTheory TestWorld TestDescription TestCongruence TestSection
        TestProfile TestDirection TestParameter TestRegime where
  theoryUsesFocusingModel := fun _ _ => False
  focusingModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_focusing_does_not_supply_theory_model_grounding :
    completedContext.EstablishedCongruenceFocusingAt
        completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        absentGroundingInterpretation .selected .selected
          completedModel := by
  have setup : completedContext.CongruenceSetupAt completedModel :=
    ⟨trivial, trivial, trivial, trivial, trivial⟩
  have applicable :
      completedContext.CongruenceFocusingRouteApplicableAt completedModel :=
    ⟨rfl, setup, ⟨trivial, trivial⟩,
      (fun _ _ => ⟨trivial, trivial⟩), (fun _ => trivial)⟩
  constructor
  · exact
      completedContext
        |>.applicable_route_establishes_finite_parameter_focusing applicable
  · intro grounding
    exact grounding.1.1.2.2

/--
The complete output-led result and ordinary explanation do not reconstruct a
missing paper-local source derivation.
-/
theorem
    complete_focusing_outputs_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedContext.EstablishedCongruenceFocusingAt completedModel ∧
      (completedContext
        |>.DirectStructuralFiniteParameterCongruenceFocusingExplanationAt
          completedModel) ∧
        ¬(completedContext
          |>.DirectSourceStructuralFiniteParameterCongruenceFocusingExplanationAt
            completedModel () (fun _ : Unit => False)) := by
  have established :
      completedContext.EstablishedCongruenceFocusingAt completedModel :=
    completed_focusing_does_not_supply_theory_model_grounding.1
  have route :
      completedContext.CongruenceFocusingRouteApplicableAt completedModel :=
    completedContext.established_focusing_exposes_complete_route established
  have ordinary :=
    completedContext
      |>.applicable_route_realizes_structural_congruence_focusing
        completedModel route
  have noSourceExplanation :
      ¬(completedContext
        |>.DirectSourceStructuralFiniteParameterCongruenceFocusingExplanationAt
          completedModel () (fun _ : Unit => False)) := by
    intro explanation
    exact
      completedContext
        |>.source_structural_congruence_focusing_explanation_exposes_derivation
          completedModel explanation
  exact ⟨established, ordinary, noSourceExplanation⟩

def assertedClaimsInterpretation :
    CongruenceFocusingInterpretation
      TestTheory TestWorld TestDescription TestCongruence TestSection
        TestProfile TestDirection TestParameter TestRegime where
  theoryUsesFocusingModel := fun _ _ => True
  focusingModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem a_false_congruence_setup_cannot_be_theory_model_grounded :
    ¬vacuousCalculationContext.TheoryModelGroundingAt
      assertedClaimsInterpretation .selected .selected
        vacuousCalculationModel := by
  intro grounding
  have selectedSetup :=
    vacuousCalculationContext
      |>.theory_model_grounding_exposes_selected_setup grounding
  exact selectedSetup.2.1

def declaredGroundingWithoutFocusingRoute :
    noContractionContext.TheoryModelGroundingAt
      assertedClaimsInterpretation .selected .selected
        noContractionModel := by
  apply
    noContractionContext.theory_model_inputs_establish_grounding
      assertedClaimsInterpretation .selected .selected noContractionModel
  · exact ⟨rfl, ⟨trivial, trivial, trivial, trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_focusing_route :
    noContractionContext.TheoryModelGroundingAt
        assertedClaimsInterpretation .selected .selected
          noContractionModel ∧
      ¬noContractionContext.CongruenceFocusingRouteApplicableAt
        noContractionModel := by
  refine ⟨declaredGroundingWithoutFocusingRoute, ?_⟩
  intro route
  exact route.2.2.1.1

theorem theory_and_world_claims_do_not_reconstruct_focusing_route :
    (∀ claim,
      assertedClaimsInterpretation.theoryClaim
          .selected
          noContractionModel
          claim ∧
        assertedClaimsInterpretation.physicalClaim
          .selected
          noContractionModel
          claim) ∧
      ¬noContractionContext.CongruenceFocusingRouteApplicableAt
        noContractionModel := by
  constructor
  · intro claim
    exact ⟨trivial, trivial⟩
  · intro route
    exact route.2.2.1.1

def selectedFocusingContext :
    CongruenceFocusingContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedCongruence := false
  selectedInitialSection := false
  selectedTransverseProfile := false
  selectedDirection := false
  selectedInitialParameter := false
  selectedFocusParameter := false
  selectedRegime := false
  validity := { validAt := fun _ _ => False }
  congruenceInDescriptionAt := fun _ _ _ => False
  sectionOfCongruenceAt := fun _ _ _ _ => False
  profileRepresentsTransverseSizeAt := fun _ _ _ _ _ => False
  profilePositiveAt := fun _ _ _ => False
  initiallyContractingTowardAt := fun _ _ _ _ _ => False
  nonpositiveSecondVariationTowardAt := fun _ _ _ _ => False
  finiteParameterSeparationToward := fun _ _ _ => False
  profileVanishesAt := fun _ _ _ _ => False
  congruenceFocusesAt := fun _ _ _ _ => False

def selectedFocusingModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  selectedFocusingContext.selectedModel

def changedDescriptionModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  { selectedFocusingModel with description := true }

def changedCongruenceModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  { selectedFocusingModel with congruence := true }

def changedInitialSectionModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  { selectedFocusingModel with initialSection := true }

def changedTransverseProfileModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  { selectedFocusingModel with transverseProfile := true }

def changedDirectionModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  { selectedFocusingModel with direction := true }

def changedInitialParameterModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  { selectedFocusingModel with initialParameter := true }

def changedFocusParameterModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  { selectedFocusingModel with focusParameter := true }

def changedRegimeModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  { selectedFocusingModel with regime := true }

def changedValidityModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  { selectedFocusingModel with validAt := fun _ _ => True }

def changedCongruenceSelectionModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedFocusingModel with
    congruenceInDescriptionAt := fun _ _ _ => True
  }

def changedSectionSelectionModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedFocusingModel with
    sectionOfCongruenceAt := fun _ _ _ _ => True
  }

def changedProfileRepresentationModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedFocusingModel with
    profileRepresentsTransverseSizeAt := fun _ _ _ _ _ => True
  }

def changedProfilePositivityModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedFocusingModel with
    profilePositiveAt := fun _ _ _ => True
  }

def changedInitialContractionModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedFocusingModel with
    initiallyContractingTowardAt := fun _ _ _ _ _ => True
  }

def changedSecondVariationModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedFocusingModel with
    nonpositiveSecondVariationTowardAt := fun _ _ _ _ => True
  }

def changedFiniteSeparationModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedFocusingModel with
    finiteParameterSeparationToward := fun _ _ _ => True
  }

def changedProfileVanishingModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedFocusingModel with
    profileVanishesAt := fun _ _ _ _ => True
  }

def changedFocusingInterpretationModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedFocusingModel with
    congruenceFocusesAt := fun _ _ _ _ => True
  }

theorem all_eight_selected_focusing_indices_are_observable :
    selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        selectedFocusingModel ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedCongruenceModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedInitialSectionModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedTransverseProfileModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedDirectionModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedInitialParameterModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedFocusParameterModel) ∧
      ¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.description) selected
    simp [changedDescriptionModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.congruence) selected
    simp [changedCongruenceModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.initialSection) selected
    simp [changedInitialSectionModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.transverseProfile) selected
    simp [changedTransverseProfileModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.direction) selected
    simp [changedDirectionModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.initialParameter) selected
    simp [changedInitialParameterModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.focusParameter) selected
    simp [changedFocusParameterModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at changed

theorem selected_focusing_relations_are_not_semantically_inert :
    (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedValidityModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedCongruenceSelectionModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedSectionSelectionModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedProfileRepresentationModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedProfilePositivityModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedInitialContractionModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedSecondVariationModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedFiniteSeparationModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedProfileVanishingModel) ∧
      ¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedFocusingInterpretationModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse := congrArg (fun model => model.validAt false false) selected
    simp [changedValidityModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.congruenceInDescriptionAt false false false)
        selected
    simp [changedCongruenceSelectionModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg (fun model => model.sectionOfCongruenceAt false false false false)
        selected
    simp [changedSectionSelectionModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.profileRepresentsTransverseSizeAt
            false false false false false)
        selected
    simp [changedProfileRepresentationModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg (fun model => model.profilePositiveAt false false false) selected
    simp [changedProfilePositivityModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.initiallyContractingTowardAt false false false false false)
        selected
    simp [changedInitialContractionModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.nonpositiveSecondVariationTowardAt false false false false)
        selected
    simp [changedSecondVariationModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.finiteParameterSeparationToward false false false)
        selected
    simp [changedFiniteSeparationModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.profileVanishesAt false false false false)
        selected
    simp [changedProfileVanishingModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.congruenceFocusesAt false false false false)
        selected
    simp [changedFocusingInterpretationModel, selectedFocusingModel,
      CongruenceFocusingContext.selectedModel, selectedFocusingContext,
      CongruenceFocusingContext.modelAt] at atFalse

theorem selected_focusing_indices_and_relations_are_not_semantically_inert :
    (selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        selectedFocusingModel ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedCongruenceModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedInitialSectionModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedTransverseProfileModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedDirectionModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedInitialParameterModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedFocusParameterModel) ∧
      ¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedRegimeModel) ∧
    ((¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedValidityModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedCongruenceSelectionModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedSectionSelectionModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedProfileRepresentationModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedProfilePositivityModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedInitialContractionModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedSecondVariationModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedFiniteSeparationModel) ∧
      (¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedProfileVanishingModel) ∧
      ¬selectedFocusingContext.SelectedCongruenceFocusingSemanticsAt
        changedFocusingInterpretationModel) :=
  ⟨all_eight_selected_focusing_indices_are_observable,
    selected_focusing_relations_are_not_semantically_inert⟩

def directFocusingContext :
    CongruenceFocusingContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedCongruence := false
  selectedInitialSection := false
  selectedTransverseProfile := false
  selectedDirection := false
  selectedInitialParameter := false
  selectedFocusParameter := true
  selectedRegime := false
  validity := {
    validAt := fun description regime =>
      description = false ∧ regime = false
  }
  congruenceInDescriptionAt := fun congruence description regime =>
    congruence = false ∧ description = false ∧ regime = false
  sectionOfCongruenceAt := fun initialSection congruence parameter regime =>
    initialSection = false ∧ congruence = false ∧
      parameter = false ∧ regime = false
  profileRepresentsTransverseSizeAt :=
    fun profile initialSection congruence parameter regime =>
      profile = false ∧ initialSection = false ∧ congruence = false ∧
        parameter = false ∧ regime = false
  profilePositiveAt := fun profile parameter regime =>
    profile = false ∧ parameter = false ∧ regime = false
  initiallyContractingTowardAt :=
    fun profile congruence direction parameter regime =>
      profile = false ∧ congruence = false ∧ direction = false ∧
        parameter = false ∧ regime = false
  nonpositiveSecondVariationTowardAt :=
    fun profile congruence direction regime =>
      profile = false ∧ congruence = false ∧ direction = false ∧
        regime = false
  finiteParameterSeparationToward :=
    fun initialParameter focusParameter direction =>
      initialParameter = false ∧ focusParameter = true ∧ direction = false
  profileVanishesAt := fun profile congruence parameter regime =>
    profile = false ∧ congruence = false ∧
      parameter = true ∧ regime = false
  congruenceFocusesAt := fun congruence direction parameter regime =>
    congruence = false ∧ direction = false ∧
      parameter = true ∧ regime = false

def directFocusingModel :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  directFocusingContext.selectedModel

inductive DirectCongruenceFocusingIndex where
  | description
  | congruence
  | initialSection
  | transverseProfile
  | direction
  | initialParameter
  | focusParameter
  | regime
deriving DecidableEq, Repr

inductive DirectCongruenceFocusingRelation where
  | validity
  | congruenceSelection
  | sectionSelection
  | profileRepresentation
  | profilePositivity
  | initialContraction
  | secondVariation
  | finiteSeparation
  | profileVanishing
  | focusingInterpretation
deriving DecidableEq, Repr

def modelWithChangedDirectCongruenceFocusingIndex
    (index : DirectCongruenceFocusingIndex) :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  match index with
  | .description => { directFocusingModel with description := true }
  | .congruence => { directFocusingModel with congruence := true }
  | .initialSection => { directFocusingModel with initialSection := true }
  | .transverseProfile =>
      { directFocusingModel with transverseProfile := true }
  | .direction => { directFocusingModel with direction := true }
  | .initialParameter =>
      { directFocusingModel with initialParameter := true }
  | .focusParameter => { directFocusingModel with focusParameter := false }
  | .regime => { directFocusingModel with regime := true }

def modelWithChangedDirectCongruenceFocusingRelation
    (relation : DirectCongruenceFocusingRelation) :
    CongruenceFocusingModel Bool Bool Bool Bool Bool Bool Bool :=
  match relation with
  | .validity =>
      { directFocusingModel with validAt := fun _ _ => False }
  | .congruenceSelection =>
      {
        directFocusingModel with
        congruenceInDescriptionAt := fun _ _ _ => False
      }
  | .sectionSelection =>
      {
        directFocusingModel with
        sectionOfCongruenceAt := fun _ _ _ _ => False
      }
  | .profileRepresentation =>
      {
        directFocusingModel with
        profileRepresentsTransverseSizeAt := fun _ _ _ _ _ => False
      }
  | .profilePositivity =>
      {
        directFocusingModel with
        profilePositiveAt := fun _ _ _ => False
      }
  | .initialContraction =>
      {
        directFocusingModel with
        initiallyContractingTowardAt := fun _ _ _ _ _ => False
      }
  | .secondVariation =>
      {
        directFocusingModel with
        nonpositiveSecondVariationTowardAt := fun _ _ _ _ => False
      }
  | .finiteSeparation =>
      {
        directFocusingModel with
        finiteParameterSeparationToward := fun _ _ _ => False
      }
  | .profileVanishing =>
      {
        directFocusingModel with
        profileVanishesAt := fun _ _ _ _ => False
      }
  | .focusingInterpretation =>
      {
        directFocusingModel with
        congruenceFocusesAt := fun _ _ _ _ => False
      }

theorem direct_model_exhibits_nonvacuous_finite_parameter_congruence_focusing :
    directFocusingModel
      |>.NonvacuousFiniteParameterCongruenceFocusingAt := by
  simp [CongruenceFocusingModel.NonvacuousFiniteParameterCongruenceFocusingAt,
    CongruenceFocusingModel.CongruenceSetup,
    CongruenceFocusingModel.FocusingEvolution, directFocusingModel,
    directFocusingContext, CongruenceFocusingContext.selectedModel,
    CongruenceFocusingContext.modelAt]

theorem every_selected_congruence_focusing_index_directly_changes_nonvacuous_focusing :
    ∀ index : DirectCongruenceFocusingIndex,
      (directFocusingModel
        |>.NonvacuousFiniteParameterCongruenceFocusingAt) ∧
        ¬(modelWithChangedDirectCongruenceFocusingIndex index
          |>.NonvacuousFiniteParameterCongruenceFocusingAt) := by
  intro index
  constructor
  · exact
      direct_model_exhibits_nonvacuous_finite_parameter_congruence_focusing
  · cases index <;>
      simp [CongruenceFocusingModel.NonvacuousFiniteParameterCongruenceFocusingAt,
        CongruenceFocusingModel.CongruenceSetup,
        CongruenceFocusingModel.FocusingEvolution,
        modelWithChangedDirectCongruenceFocusingIndex,
        directFocusingModel, directFocusingContext,
        CongruenceFocusingContext.selectedModel,
        CongruenceFocusingContext.modelAt]

theorem every_congruence_focusing_relation_directly_changes_nonvacuous_focusing :
    ∀ relation : DirectCongruenceFocusingRelation,
      (directFocusingModel
        |>.NonvacuousFiniteParameterCongruenceFocusingAt) ∧
        ¬(modelWithChangedDirectCongruenceFocusingRelation relation
          |>.NonvacuousFiniteParameterCongruenceFocusingAt) := by
  intro relation
  constructor
  · exact
      direct_model_exhibits_nonvacuous_finite_parameter_congruence_focusing
  · cases relation <;>
      simp [CongruenceFocusingModel.NonvacuousFiniteParameterCongruenceFocusingAt,
        CongruenceFocusingModel.CongruenceSetup,
        CongruenceFocusingModel.FocusingEvolution,
        modelWithChangedDirectCongruenceFocusingRelation,
        directFocusingModel, directFocusingContext,
        CongruenceFocusingContext.selectedModel,
        CongruenceFocusingContext.modelAt]

theorem all_eighteen_congruence_focusing_model_components_directly_change_nonvacuous_focusing :
    (directFocusingModel
      |>.NonvacuousFiniteParameterCongruenceFocusingAt) ∧
      (∀ index : DirectCongruenceFocusingIndex,
        ¬(modelWithChangedDirectCongruenceFocusingIndex index
          |>.NonvacuousFiniteParameterCongruenceFocusingAt)) ∧
        ∀ relation : DirectCongruenceFocusingRelation,
          ¬(modelWithChangedDirectCongruenceFocusingRelation relation
            |>.NonvacuousFiniteParameterCongruenceFocusingAt) := by
  constructor
  · exact
      direct_model_exhibits_nonvacuous_finite_parameter_congruence_focusing
  constructor
  · intro index
    exact
      (every_selected_congruence_focusing_index_directly_changes_nonvacuous_focusing
        index).2
  · intro relation
    exact
      (every_congruence_focusing_relation_directly_changes_nonvacuous_focusing
        relation).2

inductive PhysicalFocusingDescription where
  | timelikeMatter
  | nullTrappedSurface
deriving DecidableEq, Repr

inductive PhysicalFocusingCongruence where
  | timelikeGeodesics
  | nullGenerators
deriving DecidableEq, Repr

inductive PhysicalFocusingSection where
  | matterVolumeSlice
  | trappedSurfaceSection
deriving DecidableEq, Repr

inductive PhysicalFocusingProfile where
  | timelikeVolumeScale
  | nullAreaScale
deriving DecidableEq, Repr

inductive PhysicalFocusingDirection where
  | past
  | future
deriving DecidableEq, Repr

inductive PhysicalFocusingParameter where
  | initial
  | timelikeFocus
  | nullFocus
deriving DecidableEq, Repr

inductive PhysicalFocusingRegime where
  | timelikeMatterConvergence
  | nullConvergence
deriving DecidableEq, Repr

def physicalTimelikeFocusingContext :
    CongruenceFocusingContext
      PhysicalFocusingDescription PhysicalFocusingCongruence
        PhysicalFocusingSection PhysicalFocusingProfile
          PhysicalFocusingDirection PhysicalFocusingParameter
            PhysicalFocusingRegime where
  selectedDescription := .timelikeMatter
  selectedCongruence := .timelikeGeodesics
  selectedInitialSection := .matterVolumeSlice
  selectedTransverseProfile := .timelikeVolumeScale
  selectedDirection := .past
  selectedInitialParameter := .initial
  selectedFocusParameter := .timelikeFocus
  selectedRegime := .timelikeMatterConvergence
  validity.validAt
    | .timelikeMatter, .timelikeMatterConvergence => True
    | .nullTrappedSurface, .nullConvergence => True
    | _, _ => False
  congruenceInDescriptionAt
    | .timelikeGeodesics, .timelikeMatter,
        .timelikeMatterConvergence => True
    | .nullGenerators, .nullTrappedSurface, .nullConvergence => True
    | _, _, _ => False
  sectionOfCongruenceAt
    | .matterVolumeSlice, .timelikeGeodesics, .initial,
        .timelikeMatterConvergence => True
    | .trappedSurfaceSection, .nullGenerators, .initial,
        .nullConvergence => True
    | _, _, _, _ => False
  profileRepresentsTransverseSizeAt
    | .timelikeVolumeScale, .matterVolumeSlice, .timelikeGeodesics,
        .initial, .timelikeMatterConvergence => True
    | .nullAreaScale, .trappedSurfaceSection, .nullGenerators,
        .initial, .nullConvergence => True
    | _, _, _, _, _ => False
  profilePositiveAt
    | .timelikeVolumeScale, .initial, .timelikeMatterConvergence => True
    | .nullAreaScale, .initial, .nullConvergence => True
    | _, _, _ => False
  initiallyContractingTowardAt
    | .timelikeVolumeScale, .timelikeGeodesics, .past,
        .initial, .timelikeMatterConvergence => True
    | .nullAreaScale, .nullGenerators, .future,
        .initial, .nullConvergence => True
    | _, _, _, _, _ => False
  nonpositiveSecondVariationTowardAt
    | .timelikeVolumeScale, .timelikeGeodesics, .past,
        .timelikeMatterConvergence => True
    | .nullAreaScale, .nullGenerators, .future,
        .nullConvergence => True
    | _, _, _, _ => False
  finiteParameterSeparationToward
    | .initial, .timelikeFocus, .past => True
    | .initial, .nullFocus, .future => True
    | _, _, _ => False
  profileVanishesAt
    | .timelikeVolumeScale, .timelikeGeodesics, .timelikeFocus,
        .timelikeMatterConvergence => True
    | .nullAreaScale, .nullGenerators, .nullFocus,
        .nullConvergence => True
    | _, _, _, _ => False
  congruenceFocusesAt
    | .timelikeGeodesics, .past, .timelikeFocus,
        .timelikeMatterConvergence => True
    | .nullGenerators, .future, .nullFocus, .nullConvergence => True
    | _, _, _, _ => False

def physicalTimelikeFocusingModel :=
  physicalTimelikeFocusingContext.selectedModel

def physicalContractionWithoutCurvatureContext :
    CongruenceFocusingContext
      PhysicalFocusingDescription PhysicalFocusingCongruence
        PhysicalFocusingSection PhysicalFocusingProfile
          PhysicalFocusingDirection PhysicalFocusingParameter
            PhysicalFocusingRegime :=
  { physicalTimelikeFocusingContext with
      nonpositiveSecondVariationTowardAt
        | .nullAreaScale, .nullGenerators, .future,
            .nullConvergence => True
        | _, _, _, _ => False }

def physicalContractionWithoutCurvatureModel :=
  physicalContractionWithoutCurvatureContext.selectedModel

def physicalCollapseWithoutInterpretationContext :
    CongruenceFocusingContext
      PhysicalFocusingDescription PhysicalFocusingCongruence
        PhysicalFocusingSection PhysicalFocusingProfile
          PhysicalFocusingDirection PhysicalFocusingParameter
            PhysicalFocusingRegime :=
  { physicalTimelikeFocusingContext with
      congruenceFocusesAt
        | .nullGenerators, .future, .nullFocus, .nullConvergence => True
        | _, _, _, _ => False }

def physicalCollapseWithoutInterpretationModel :=
  physicalCollapseWithoutInterpretationContext.selectedModel

def nullFocusingControlContext :
    CongruenceFocusingContext
      PhysicalFocusingDescription PhysicalFocusingCongruence
        PhysicalFocusingSection PhysicalFocusingProfile
          PhysicalFocusingDirection PhysicalFocusingParameter
            PhysicalFocusingRegime :=
  { physicalTimelikeFocusingContext with
      selectedDescription := .nullTrappedSurface
      selectedCongruence := .nullGenerators
      selectedInitialSection := .trappedSurfaceSection
      selectedTransverseProfile := .nullAreaScale
      selectedDirection := .future
      selectedFocusParameter := .nullFocus
      selectedRegime := .nullConvergence }

def nullFocusingControlModel := nullFocusingControlContext.selectedModel

theorem
    geodesic_focusing_distinguishes_timelike_null_profiles_directions_and_controls :
    physicalTimelikeFocusingModel.congruence ≠
        nullFocusingControlModel.congruence ∧
      physicalTimelikeFocusingModel.transverseProfile ≠
          nullFocusingControlModel.transverseProfile ∧
        physicalTimelikeFocusingModel.direction ≠
            nullFocusingControlModel.direction ∧
          physicalTimelikeFocusingModel.focusParameter ≠
              nullFocusingControlModel.focusParameter ∧
            physicalContractionWithoutCurvatureModel.CongruenceSetup ∧
              physicalContractionWithoutCurvatureModel.initiallyContractingTowardAt
                  .timelikeVolumeScale .timelikeGeodesics .past .initial
                    .timelikeMatterConvergence ∧
                ¬physicalContractionWithoutCurvatureModel.FocusingEvolution ∧
                  physicalCollapseWithoutInterpretationModel.profileVanishesAt
                      .timelikeVolumeScale .timelikeGeodesics .timelikeFocus
                        .timelikeMatterConvergence ∧
                    ¬physicalCollapseWithoutInterpretationModel.congruenceFocusesAt
                        .timelikeGeodesics .past .timelikeFocus
                          .timelikeMatterConvergence ∧
                      physicalTimelikeFocusingContext.EstablishedCongruenceFocusingAt
                          physicalTimelikeFocusingModel ∧
                        nullFocusingControlContext.EstablishedCongruenceFocusingAt
                            nullFocusingControlModel := by
  simp [physicalTimelikeFocusingModel, physicalTimelikeFocusingContext,
    physicalContractionWithoutCurvatureContext,
    physicalContractionWithoutCurvatureModel,
    physicalCollapseWithoutInterpretationContext,
    physicalCollapseWithoutInterpretationModel, nullFocusingControlContext,
    nullFocusingControlModel,
    CongruenceFocusingContext.EstablishedCongruenceFocusingAt,
    CongruenceFocusingContext.SelectedCongruenceFocusingSemanticsAt,
    CongruenceFocusingModel.NonvacuousFiniteParameterCongruenceFocusingAt,
    CongruenceFocusingModel.CongruenceSetup,
    CongruenceFocusingModel.FocusingEvolution,
    CongruenceFocusingContext.selectedModel,
    CongruenceFocusingContext.modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalFocusingSource where
  | raychaudhuri1955
  | penrose1965
deriving DecidableEq, Repr

inductive PhysicalFocusingSourceDerivation where
  | timelikeMatterVolumeExpansion
  | orthogonalNullOpticalScalars
deriving DecidableEq, Repr

inductive PhysicalFocusingSourceBranch where
  | raychaudhuriGeneralVolumeEvolution
  | raychaudhuriNonspinningFinitePast
  | raychaudhuriRotationalRepulsion
  | raychaudhuriAnisotropicTimeComparison
  | raychaudhuriLambdaFreedom
  | raychaudhuriLocalStaticBalance
  | penroseFutureTrappedNullFamilies
  | penroseOpticalScalarAreaCollapse
  | penroseNoncompactCauchyReductio
  | penroseDirectionalIncompletenessScope
deriving DecidableEq, Repr

inductive PhysicalFocusingScopeClaim where
  | raychaudhuriLocalTimelikeExpansionEquation
  | raychaudhuriQualifiedFinitePastVolumeCollapse
  | raychaudhuriRotationCounteractsAttraction
  | raychaudhuriAnisotropyDoesNotLengthenFixedLambdaTime
  | raychaudhuriLocalStaticDensityLambdaBalance
  | penroseFutureNullOpticalFocusing
  | penroseFutureTrappedSurfaceGlobalReductio
  | finiteVolumeCollapseProvesCurvatureDivergence
  | localDensityBalanceProvesGlobalStaticity
  | anisotropyItselfProducesLongerTimeScale
  | zeroLambdaAndMatterSignsSupplyInitialContraction
  | timelikeVolumeFocusingEqualsNullAreaFocusing
  | trappedSurfaceAloneSuppliesNoncompactCauchyData
  | localNullFocusingAloneProvesIncompleteness
  | nullIncompletenessProvesCurvatureBlowup
  | nullIncompletenessConstructsEventHorizon
  | futureNullIncompletenessProvesTimelikeIncompleteness
deriving DecidableEq, Repr

/-- Actual value-level differences between timelike-volume and null-area routes. -/
structure PhysicalSourceFocusingReadout where
  source : PhysicalFocusingSource
  derivation : PhysicalFocusingSourceDerivation
  branch : PhysicalFocusingSourceBranch
  model :
    CongruenceFocusingModel
      PhysicalFocusingDescription PhysicalFocusingCongruence
        PhysicalFocusingSection PhysicalFocusingProfile
          PhysicalFocusingDirection PhysicalFocusingParameter
            PhysicalFocusingRegime
  matterDensityValue : Real
  cosmologicalConstantValue : Real
  anisotropySquaredValue : Real
  rotationSquaredValue : Real
  volumeScaleValue : Real
  localVolumeFactorValue : Real
  normalizedVolumeAccelerationValue : Real
  initialExpansionValue : Real
  initialProperTimeValue : Real
  focusedProperTimeValue : Real
  focusedVolumeScaleValue : Real
  isotropicTimeScaleValue : Real
  anisotropicTimeScaleValue : Real
  fixedLambdaIsotropicTimeValue : Real
  fixedLambdaAnisotropicTimeValue : Real
  isotropicAllowedLambdaValue : Real
  anisotropicAllowedLambdaValue : Real
  largerLambdaTimeScaleValue : Real
  nullAreaValue : Real
  nullAreaSquareRootValue : Real
  nullAreaRootFirstDerivativeValue : Real
  nullAreaRootSecondDerivativeValue : Real
  areaRootConvergenceDerivativeValue : Real
  nullShearSquaredValue : Real
  nullRicciContractionValue : Real
  nullRicciFocusingValue : Real
  initialNullConvergenceValue : Real
  outgoingFutureExpansionValue : Real
  ingoingFutureExpansionValue : Real
  initialAffineParameterValue : Real
  focusedAffineParameterValue : Real
  focusedNullAreaValue : Real
  boundaryMapDegreeValue : Int
  cauchyMapDegreeValue : Int
  timelikeMatterGeodesicRetained : Bool
  homogeneityAssumed : Bool
  isotropyAssumed : Bool
  noIntermediateVolumeZeroAssumed : Bool
  localStaticBalanceEstablished : Bool
  globalStaticClassificationEstablished : Bool
  orthogonalNullFamiliesRetained : Bool
  compactTrappedSurfaceRetained : Bool
  sphericalSymmetryRequired : Bool
  opticalScalarRegularityRetained : Bool
  nullEnergyConditionRetained : Bool
  temporaryFutureNullCompletenessAssumed : Bool
  nullCausticInterpretationRetained : Bool
  compactFutureBoundaryDerived : Bool
  noncompactCauchyHypersurfaceAssumed : Bool
  cauchyIntersectionConditionRetained : Bool
  continuousDegreeMapRetained : Bool
  globalDegreeContradictionDerived : Bool
  futureNullIncompletenessEstablished : Bool
  timelikeIncompletenessEstablished : Bool
  curvatureDivergenceEstablished : Bool
  eventHorizonEstablished : Bool

def PhysicalRaychaudhuriTimelikeVolumeEquationAt
    (readout : PhysicalSourceFocusingReadout) : Prop :=
  readout.source = .raychaudhuri1955 ∧
    readout.derivation = .timelikeMatterVolumeExpansion ∧
      readout.branch = .raychaudhuriGeneralVolumeEvolution ∧
        readout.model = physicalTimelikeFocusingModel ∧
          0 < readout.volumeScaleValue ∧
            readout.localVolumeFactorValue = readout.volumeScaleValue ^ 3 ∧
              0 < readout.matterDensityValue ∧
                0 ≤ readout.anisotropySquaredValue ∧
                  0 ≤ readout.rotationSquaredValue ∧
                    readout.normalizedVolumeAccelerationValue =
                        (readout.cosmologicalConstantValue -
                            4 * Real.pi * readout.matterDensityValue -
                              readout.anisotropySquaredValue +
                                2 * readout.rotationSquaredValue) / 3 ∧
                      readout.timelikeMatterGeodesicRetained = true ∧
                        readout.homogeneityAssumed = false ∧
                          readout.isotropyAssumed = false

def PhysicalRaychaudhuriNonspinningPastCollapseAt
    (readout : PhysicalSourceFocusingReadout) : Prop :=
  readout.source = .raychaudhuri1955 ∧
    readout.derivation = .timelikeMatterVolumeExpansion ∧
      readout.branch = .raychaudhuriNonspinningFinitePast ∧
        readout.model = physicalTimelikeFocusingModel ∧
          readout.cosmologicalConstantValue = 0 ∧
            readout.rotationSquaredValue = 0 ∧
              0 < readout.matterDensityValue ∧
                0 ≤ readout.anisotropySquaredValue ∧
                  readout.normalizedVolumeAccelerationValue =
                      (readout.cosmologicalConstantValue -
                          4 * Real.pi * readout.matterDensityValue -
                            readout.anisotropySquaredValue +
                              2 * readout.rotationSquaredValue) / 3 ∧
                    readout.normalizedVolumeAccelerationValue < 0 ∧
                      0 < readout.initialExpansionValue ∧
                        readout.focusedProperTimeValue <
                            readout.initialProperTimeValue ∧
                          readout.focusedVolumeScaleValue = 0 ∧
                            readout.curvatureDivergenceEstablished = false

def PhysicalRaychaudhuriRotationRepulsionAt
    (readout : PhysicalSourceFocusingReadout) : Prop :=
  readout.source = .raychaudhuri1955 ∧
    readout.derivation = .timelikeMatterVolumeExpansion ∧
      readout.branch = .raychaudhuriRotationalRepulsion ∧
        readout.model = physicalTimelikeFocusingModel ∧
          readout.cosmologicalConstantValue = 0 ∧
            0 < readout.matterDensityValue ∧
              0 < readout.rotationSquaredValue ∧
                4 * Real.pi * readout.matterDensityValue <
                    2 * readout.rotationSquaredValue ∧
                  readout.normalizedVolumeAccelerationValue =
                      (readout.cosmologicalConstantValue -
                          4 * Real.pi * readout.matterDensityValue -
                            readout.anisotropySquaredValue +
                              2 * readout.rotationSquaredValue) / 3 ∧
                    0 < readout.normalizedVolumeAccelerationValue

def PhysicalRaychaudhuriAnisotropicTimeComparisonAt
    (readout : PhysicalSourceFocusingReadout) : Prop :=
  readout.source = .raychaudhuri1955 ∧
    readout.derivation = .timelikeMatterVolumeExpansion ∧
      readout.branch = .raychaudhuriAnisotropicTimeComparison ∧
        readout.model = physicalTimelikeFocusingModel ∧
          readout.cosmologicalConstantValue = 0 ∧
            readout.rotationSquaredValue = 0 ∧
              0 < readout.anisotropySquaredValue ∧
                0 < readout.anisotropicTimeScaleValue ∧
                  readout.anisotropicTimeScaleValue <
                      readout.isotropicTimeScaleValue ∧
                    readout.noIntermediateVolumeZeroAssumed = true

def PhysicalRaychaudhuriLambdaFreedomAt
    (readout : PhysicalSourceFocusingReadout) : Prop :=
  readout.source = .raychaudhuri1955 ∧
    readout.derivation = .timelikeMatterVolumeExpansion ∧
      readout.branch = .raychaudhuriLambdaFreedom ∧
        readout.model = physicalTimelikeFocusingModel ∧
          readout.isotropicAllowedLambdaValue <
              readout.anisotropicAllowedLambdaValue ∧
            readout.isotropicTimeScaleValue <
                readout.largerLambdaTimeScaleValue ∧
              readout.fixedLambdaAnisotropicTimeValue =
                readout.fixedLambdaIsotropicTimeValue

def PhysicalRaychaudhuriLocalStaticBalanceAt
    (readout : PhysicalSourceFocusingReadout) : Prop :=
  readout.source = .raychaudhuri1955 ∧
    readout.derivation = .timelikeMatterVolumeExpansion ∧
      readout.branch = .raychaudhuriLocalStaticBalance ∧
        readout.model = physicalTimelikeFocusingModel ∧
          0 < readout.matterDensityValue ∧
            readout.cosmologicalConstantValue =
                4 * Real.pi * readout.matterDensityValue ∧
              readout.rotationSquaredValue = 0 ∧
                readout.anisotropySquaredValue = 0 ∧
                  readout.normalizedVolumeAccelerationValue = 0 ∧
                    readout.localStaticBalanceEstablished = true ∧
                      readout.globalStaticClassificationEstablished = false

def PhysicalPenroseFutureTrappedNullFamiliesAt
    (readout : PhysicalSourceFocusingReadout) : Prop :=
  readout.source = .penrose1965 ∧
    readout.derivation = .orthogonalNullOpticalScalars ∧
      readout.branch = .penroseFutureTrappedNullFamilies ∧
        readout.model = nullFocusingControlModel ∧
          readout.outgoingFutureExpansionValue < 0 ∧
            readout.ingoingFutureExpansionValue < 0 ∧
              readout.outgoingFutureExpansionValue ≠
                  readout.ingoingFutureExpansionValue ∧
                readout.orthogonalNullFamiliesRetained = true ∧
                  readout.compactTrappedSurfaceRetained = true ∧
                    readout.sphericalSymmetryRequired = false

def PhysicalPenroseNullOpticalScalarChainAt
    (readout : PhysicalSourceFocusingReadout) : Prop :=
  readout.source = .penrose1965 ∧
    readout.derivation = .orthogonalNullOpticalScalars ∧
      readout.branch = .penroseOpticalScalarAreaCollapse ∧
        readout.model = nullFocusingControlModel ∧
          0 < readout.nullAreaValue ∧
            0 < readout.nullAreaSquareRootValue ∧
              readout.nullAreaSquareRootValue ^ 2 = readout.nullAreaValue ∧
                0 < readout.initialNullConvergenceValue ∧
                  readout.nullAreaRootFirstDerivativeValue =
                      -(readout.nullAreaSquareRootValue *
                        readout.initialNullConvergenceValue) ∧
                    readout.nullRicciFocusingValue =
                        -(1 / 2 : Real) * readout.nullRicciContractionValue ∧
                      0 ≤ readout.nullShearSquaredValue ∧
                        0 ≤ readout.nullRicciFocusingValue ∧
                          readout.nullAreaRootSecondDerivativeValue =
                              -readout.areaRootConvergenceDerivativeValue ∧
                            -readout.areaRootConvergenceDerivativeValue =
                                -(readout.nullAreaSquareRootValue *
                                  (readout.nullShearSquaredValue +
                                    readout.nullRicciFocusingValue)) ∧
                              readout.nullAreaRootSecondDerivativeValue ≤ 0 ∧
                                readout.initialAffineParameterValue <
                                    readout.focusedAffineParameterValue ∧
                                  readout.focusedNullAreaValue = 0 ∧
                                    readout.opticalScalarRegularityRetained = true ∧
                                      readout.nullEnergyConditionRetained = true ∧
                                        readout.temporaryFutureNullCompletenessAssumed =
                                          true ∧
                                          readout.nullCausticInterpretationRetained =
                                            true

def PhysicalPenroseNoncompactCauchyReductioAt
    (readout : PhysicalSourceFocusingReadout) : Prop :=
  readout.source = .penrose1965 ∧
    readout.derivation = .orthogonalNullOpticalScalars ∧
      readout.branch = .penroseNoncompactCauchyReductio ∧
        readout.model = nullFocusingControlModel ∧
          readout.compactTrappedSurfaceRetained = true ∧
            readout.temporaryFutureNullCompletenessAssumed = true ∧
              readout.nullCausticInterpretationRetained = true ∧
                readout.compactFutureBoundaryDerived = true ∧
                  readout.noncompactCauchyHypersurfaceAssumed = true ∧
                    readout.cauchyIntersectionConditionRetained = true ∧
                      readout.continuousDegreeMapRetained = true ∧
                        readout.boundaryMapDegreeValue = 1 ∧
                          readout.cauchyMapDegreeValue = 1 ∧
                            readout.globalDegreeContradictionDerived = true ∧
                              readout.futureNullIncompletenessEstablished = true

def PhysicalPenroseDirectionalIncompletenessScopeAt
    (readout : PhysicalSourceFocusingReadout) : Prop :=
  readout.source = .penrose1965 ∧
    readout.derivation = .orthogonalNullOpticalScalars ∧
      readout.branch = .penroseDirectionalIncompletenessScope ∧
        readout.model = nullFocusingControlModel ∧
          readout.futureNullIncompletenessEstablished = true ∧
            readout.timelikeIncompletenessEstablished = false ∧
              readout.curvatureDivergenceEstablished = false ∧
                readout.eventHorizonEstablished = false

def physicalRaychaudhuriGeneralVolumeReadout :
    PhysicalSourceFocusingReadout where
  source := .raychaudhuri1955
  derivation := .timelikeMatterVolumeExpansion
  branch := .raychaudhuriGeneralVolumeEvolution
  model := physicalTimelikeFocusingModel
  matterDensityValue := 1
  cosmologicalConstantValue := 0
  anisotropySquaredValue := 3
  rotationSquaredValue := 0
  volumeScaleValue := 2
  localVolumeFactorValue := 8
  normalizedVolumeAccelerationValue := -(4 * Real.pi + 3) / 3
  initialExpansionValue := 1
  initialProperTimeValue := 0
  focusedProperTimeValue := -1
  focusedVolumeScaleValue := 0
  isotropicTimeScaleValue := 2
  anisotropicTimeScaleValue := 1
  fixedLambdaIsotropicTimeValue := 1
  fixedLambdaAnisotropicTimeValue := 1
  isotropicAllowedLambdaValue := 0
  anisotropicAllowedLambdaValue := 1
  largerLambdaTimeScaleValue := 3
  nullAreaValue := 4
  nullAreaSquareRootValue := 2
  nullAreaRootFirstDerivativeValue := -2
  nullAreaRootSecondDerivativeValue := -4
  areaRootConvergenceDerivativeValue := 4
  nullShearSquaredValue := 1
  nullRicciContractionValue := -2
  nullRicciFocusingValue := 1
  initialNullConvergenceValue := 1
  outgoingFutureExpansionValue := -1
  ingoingFutureExpansionValue := -2
  initialAffineParameterValue := 0
  focusedAffineParameterValue := 1
  focusedNullAreaValue := 0
  boundaryMapDegreeValue := 1
  cauchyMapDegreeValue := 1
  timelikeMatterGeodesicRetained := true
  homogeneityAssumed := false
  isotropyAssumed := false
  noIntermediateVolumeZeroAssumed := true
  localStaticBalanceEstablished := true
  globalStaticClassificationEstablished := false
  orthogonalNullFamiliesRetained := true
  compactTrappedSurfaceRetained := true
  sphericalSymmetryRequired := false
  opticalScalarRegularityRetained := true
  nullEnergyConditionRetained := true
  temporaryFutureNullCompletenessAssumed := true
  nullCausticInterpretationRetained := true
  compactFutureBoundaryDerived := true
  noncompactCauchyHypersurfaceAssumed := true
  cauchyIntersectionConditionRetained := true
  continuousDegreeMapRetained := true
  globalDegreeContradictionDerived := true
  futureNullIncompletenessEstablished := true
  timelikeIncompletenessEstablished := false
  curvatureDivergenceEstablished := false
  eventHorizonEstablished := false

def physicalRaychaudhuriFinitePastReadout :=
  { physicalRaychaudhuriGeneralVolumeReadout with
    branch := .raychaudhuriNonspinningFinitePast }

def physicalRaychaudhuriRotationReadout :=
  { physicalRaychaudhuriGeneralVolumeReadout with
    branch := .raychaudhuriRotationalRepulsion
    anisotropySquaredValue := 0
    rotationSquaredValue := 4 * Real.pi
    normalizedVolumeAccelerationValue := 4 * Real.pi / 3 }

def physicalRaychaudhuriAnisotropyReadout :=
  { physicalRaychaudhuriGeneralVolumeReadout with
    branch := .raychaudhuriAnisotropicTimeComparison }

def physicalRaychaudhuriLambdaFreedomReadout :=
  { physicalRaychaudhuriGeneralVolumeReadout with
    branch := .raychaudhuriLambdaFreedom }

def physicalRaychaudhuriLocalStaticReadout :=
  { physicalRaychaudhuriGeneralVolumeReadout with
    branch := .raychaudhuriLocalStaticBalance
    cosmologicalConstantValue := 4 * Real.pi
    anisotropySquaredValue := 0
    normalizedVolumeAccelerationValue := 0 }

def physicalPenroseTrappedFamiliesReadout :=
  { physicalRaychaudhuriGeneralVolumeReadout with
    source := .penrose1965
    derivation := .orthogonalNullOpticalScalars
    branch := .penroseFutureTrappedNullFamilies
    model := nullFocusingControlModel }

def physicalPenroseOpticalReadout :=
  { physicalPenroseTrappedFamiliesReadout with
    branch := .penroseOpticalScalarAreaCollapse }

def physicalPenroseGlobalReductioReadout :=
  { physicalPenroseTrappedFamiliesReadout with
    branch := .penroseNoncompactCauchyReductio }

def physicalPenroseScopeReadout :=
  { physicalPenroseTrappedFamiliesReadout with
    branch := .penroseDirectionalIncompletenessScope }

def physicalRaychaudhuriVolumePowerErasedControl :=
  { physicalRaychaudhuriGeneralVolumeReadout with
    localVolumeFactorValue := 4 }

def physicalRaychaudhuriDensitySignReversedControl :=
  { physicalRaychaudhuriGeneralVolumeReadout with
    normalizedVolumeAccelerationValue := (4 * Real.pi - 3) / 3 }

def physicalRaychaudhuriHomogeneityInsertedControl :=
  { physicalRaychaudhuriGeneralVolumeReadout with
    homogeneityAssumed := true }

def physicalRaychaudhuriInitialContractionErasedControl :=
  { physicalRaychaudhuriFinitePastReadout with
    initialExpansionValue := 0 }

def physicalRaychaudhuriPastDirectionReversedControl :=
  { physicalRaychaudhuriFinitePastReadout with
    focusedProperTimeValue := 1 }

def physicalRaychaudhuriCurvatureBlowupClaimedControl :=
  { physicalRaychaudhuriFinitePastReadout with
    curvatureDivergenceEstablished := true }

def physicalRaychaudhuriRotationRepulsionErasedControl :=
  { physicalRaychaudhuriRotationReadout with
    rotationSquaredValue := 0 }

def physicalRaychaudhuriNoZeroAssumptionErasedControl :=
  { physicalRaychaudhuriAnisotropyReadout with
    noIntermediateVolumeZeroAssumed := false }

def physicalRaychaudhuriAnisotropyLengthensFixedLambdaControl :=
  { physicalRaychaudhuriLambdaFreedomReadout with
    fixedLambdaAnisotropicTimeValue := 2 }

def physicalRaychaudhuriLocalBalancePromotedGlobalControl :=
  { physicalRaychaudhuriLocalStaticReadout with
    globalStaticClassificationEstablished := true }

def physicalPenroseOneNullFamilyErasedControl :=
  { physicalPenroseTrappedFamiliesReadout with
    ingoingFutureExpansionValue := 1 }

def physicalPenroseSphericalSymmetryInsertedControl :=
  { physicalPenroseTrappedFamiliesReadout with
    sphericalSymmetryRequired := true }

def physicalPenroseAreaRootSquaredErasedControl :=
  { physicalPenroseOpticalReadout with nullAreaValue := 2 }

def physicalPenroseFirstOpticalEqualityErasedControl :=
  { physicalPenroseOpticalReadout with
    areaRootConvergenceDerivativeValue := 3 }

def physicalPenroseRicciHalfCoefficientErasedControl :=
  { physicalPenroseOpticalReadout with nullRicciFocusingValue := 2 }

def physicalPenroseShearTermErasedControl :=
  { physicalPenroseOpticalReadout with nullShearSquaredValue := 0 }

def physicalPenroseCompletenessBranchErasedControl :=
  { physicalPenroseOpticalReadout with
    temporaryFutureNullCompletenessAssumed := false }

def physicalPenroseFutureDirectionReversedControl :=
  { physicalPenroseOpticalReadout with focusedAffineParameterValue := -1 }

def physicalPenroseCompactBoundaryErasedControl :=
  { physicalPenroseGlobalReductioReadout with
    compactFutureBoundaryDerived := false }

def physicalPenroseNoncompactCauchyErasedControl :=
  { physicalPenroseGlobalReductioReadout with
    noncompactCauchyHypersurfaceAssumed := false }

def physicalPenroseDegreeMapErasedControl :=
  { physicalPenroseGlobalReductioReadout with
    continuousDegreeMapRetained := false }

def physicalPenroseGlobalContradictionErasedControl :=
  { physicalPenroseGlobalReductioReadout with
    globalDegreeContradictionDerived := false }

def physicalPenroseTimelikeIncompletenessClaimedControl :=
  { physicalPenroseScopeReadout with
    timelikeIncompletenessEstablished := true }

def physicalPenroseCurvatureBlowupClaimedControl :=
  { physicalPenroseScopeReadout with
    curvatureDivergenceEstablished := true }

def physicalPenroseEventHorizonClaimedControl :=
  { physicalPenroseScopeReadout with eventHorizonEstablished := true }

def physicalFocusingPossibility :
    PossibilityStatusContext
      PhysicalFocusingScopeClaim PhysicalFocusingSource where
  consideredPossibleAt
    | .nullIncompletenessProvesCurvatureBlowup, .penrose1965 => True
    | .nullIncompletenessConstructsEventHorizon, .penrose1965 => True
    | _, _ => False

def physicalFocusingEstablishment :
    EstablishmentStatusContext
      PhysicalFocusingScopeClaim PhysicalFocusingSource where
  establishedAt
    | .raychaudhuriLocalTimelikeExpansionEquation,
        .raychaudhuri1955 => True
    | .raychaudhuriQualifiedFinitePastVolumeCollapse,
        .raychaudhuri1955 => True
    | .raychaudhuriRotationCounteractsAttraction,
        .raychaudhuri1955 => True
    | .raychaudhuriAnisotropyDoesNotLengthenFixedLambdaTime,
        .raychaudhuri1955 => True
    | .raychaudhuriLocalStaticDensityLambdaBalance,
        .raychaudhuri1955 => True
    | .penroseFutureNullOpticalFocusing, .penrose1965 => True
    | .penroseFutureTrappedSurfaceGlobalReductio, .penrose1965 => True
    | _, _ => False

theorem physical_raychaudhuri_local_volume_equation_retains_density_anisotropy_and_spin_signs :
    PhysicalRaychaudhuriTimelikeVolumeEquationAt
        physicalRaychaudhuriGeneralVolumeReadout ∧
      physicalRaychaudhuriGeneralVolumeReadout.localVolumeFactorValue = 8 := by
  norm_num [PhysicalRaychaudhuriTimelikeVolumeEquationAt,
    physicalRaychaudhuriGeneralVolumeReadout]
  ring

theorem physical_raychaudhuri_nonspinning_finite_past_collapse_needs_initial_contraction :
    PhysicalRaychaudhuriNonspinningPastCollapseAt
        physicalRaychaudhuriFinitePastReadout ∧
      physicalRaychaudhuriFinitePastReadout.focusedProperTimeValue < 0 := by
  norm_num [PhysicalRaychaudhuriNonspinningPastCollapseAt,
    physicalRaychaudhuriFinitePastReadout,
    physicalRaychaudhuriGeneralVolumeReadout]
  constructor
  · ring
  · nlinarith [Real.pi_pos]

theorem physical_raychaudhuri_positive_rotation_can_reverse_timelike_focusing :
    PhysicalRaychaudhuriRotationRepulsionAt physicalRaychaudhuriRotationReadout ∧
      0 < physicalRaychaudhuriRotationReadout.normalizedVolumeAccelerationValue := by
  norm_num [PhysicalRaychaudhuriRotationRepulsionAt,
    physicalRaychaudhuriRotationReadout,
    physicalRaychaudhuriGeneralVolumeReadout]
  constructor
  · refine ⟨Real.pi_pos, ?_, ?_, ?_⟩
    · nlinarith [Real.pi_pos]
    · ring
    · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

theorem physical_raychaudhuri_anisotropy_shortens_fixed_lambda_comparison :
    PhysicalRaychaudhuriAnisotropicTimeComparisonAt
        physicalRaychaudhuriAnisotropyReadout ∧
      PhysicalRaychaudhuriLambdaFreedomAt
          physicalRaychaudhuriLambdaFreedomReadout ∧
        physicalRaychaudhuriLambdaFreedomReadout.fixedLambdaAnisotropicTimeValue =
          physicalRaychaudhuriLambdaFreedomReadout.fixedLambdaIsotropicTimeValue := by
  norm_num [PhysicalRaychaudhuriAnisotropicTimeComparisonAt,
    PhysicalRaychaudhuriLambdaFreedomAt,
    physicalRaychaudhuriAnisotropyReadout,
    physicalRaychaudhuriLambdaFreedomReadout,
    physicalRaychaudhuriGeneralVolumeReadout]

theorem physical_raychaudhuri_static_density_lambda_balance_is_only_local :
    PhysicalRaychaudhuriLocalStaticBalanceAt
        physicalRaychaudhuriLocalStaticReadout ∧
      physicalRaychaudhuriLocalStaticReadout.globalStaticClassificationEstablished =
        false := by
  norm_num [PhysicalRaychaudhuriLocalStaticBalanceAt,
    physicalRaychaudhuriLocalStaticReadout,
    physicalRaychaudhuriGeneralVolumeReadout]

theorem physical_penrose_trapped_surface_requires_two_future_null_families :
    PhysicalPenroseFutureTrappedNullFamiliesAt
        physicalPenroseTrappedFamiliesReadout ∧
      physicalPenroseTrappedFamiliesReadout.sphericalSymmetryRequired = false := by
  norm_num [PhysicalPenroseFutureTrappedNullFamiliesAt,
    physicalPenroseTrappedFamiliesReadout,
    physicalRaychaudhuriGeneralVolumeReadout]

theorem physical_penrose_optical_scalar_chain_retains_area_root_shear_and_ricci :
    PhysicalPenroseNullOpticalScalarChainAt physicalPenroseOpticalReadout ∧
      physicalPenroseOpticalReadout.nullAreaRootSecondDerivativeValue = -4 ∧
        physicalPenroseOpticalReadout.nullRicciFocusingValue = 1 := by
  norm_num [PhysicalPenroseNullOpticalScalarChainAt,
    physicalPenroseOpticalReadout, physicalPenroseTrappedFamiliesReadout,
    physicalRaychaudhuriGeneralVolumeReadout]
  rfl

theorem physical_penrose_incompleteness_requires_noncompact_cauchy_and_global_degree :
    PhysicalPenroseNoncompactCauchyReductioAt
        physicalPenroseGlobalReductioReadout ∧
      physicalPenroseGlobalReductioReadout.boundaryMapDegreeValue =
        physicalPenroseGlobalReductioReadout.cauchyMapDegreeValue := by
  norm_num [PhysicalPenroseNoncompactCauchyReductioAt,
    physicalPenroseGlobalReductioReadout,
    physicalPenroseTrappedFamiliesReadout,
    physicalRaychaudhuriGeneralVolumeReadout]

theorem physical_penrose_future_null_incompleteness_does_not_establish_curvature_or_horizon :
    PhysicalPenroseDirectionalIncompletenessScopeAt physicalPenroseScopeReadout ∧
      physicalPenroseScopeReadout.curvatureDivergenceEstablished = false ∧
        physicalPenroseScopeReadout.eventHorizonEstablished = false := by
  norm_num [PhysicalPenroseDirectionalIncompletenessScopeAt,
    physicalPenroseScopeReadout, physicalPenroseTrappedFamiliesReadout,
    physicalRaychaudhuriGeneralVolumeReadout]

theorem raychaudhuri_volume_power_density_sign_and_no_homogeneity_are_independent :
    PhysicalRaychaudhuriTimelikeVolumeEquationAt
        physicalRaychaudhuriGeneralVolumeReadout ∧
      ¬PhysicalRaychaudhuriTimelikeVolumeEquationAt
          physicalRaychaudhuriVolumePowerErasedControl ∧
        ¬PhysicalRaychaudhuriTimelikeVolumeEquationAt
            physicalRaychaudhuriDensitySignReversedControl ∧
          ¬PhysicalRaychaudhuriTimelikeVolumeEquationAt
            physicalRaychaudhuriHomogeneityInsertedControl := by
  refine
    ⟨physical_raychaudhuri_local_volume_equation_retains_density_anisotropy_and_spin_signs.1,
      ?_, ?_, ?_⟩
  · norm_num [PhysicalRaychaudhuriTimelikeVolumeEquationAt,
      physicalRaychaudhuriVolumePowerErasedControl,
      physicalRaychaudhuriGeneralVolumeReadout]
  · intro retained
    have equality := retained.2.2.2.2.2.2.2.2.2.1
    dsimp [physicalRaychaudhuriDensitySignReversedControl,
      physicalRaychaudhuriGeneralVolumeReadout] at equality
    nlinarith [Real.pi_pos]
  · norm_num [PhysicalRaychaudhuriTimelikeVolumeEquationAt,
      physicalRaychaudhuriHomogeneityInsertedControl,
      physicalRaychaudhuriGeneralVolumeReadout]

theorem raychaudhuri_initial_contraction_past_direction_and_curvature_scope_are_independent :
    PhysicalRaychaudhuriNonspinningPastCollapseAt
        physicalRaychaudhuriFinitePastReadout ∧
      ¬PhysicalRaychaudhuriNonspinningPastCollapseAt
          physicalRaychaudhuriInitialContractionErasedControl ∧
        ¬PhysicalRaychaudhuriNonspinningPastCollapseAt
            physicalRaychaudhuriPastDirectionReversedControl ∧
          ¬PhysicalRaychaudhuriNonspinningPastCollapseAt
            physicalRaychaudhuriCurvatureBlowupClaimedControl := by
  refine
    ⟨physical_raychaudhuri_nonspinning_finite_past_collapse_needs_initial_contraction.1,
      ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalRaychaudhuriNonspinningPastCollapseAt,
      physicalRaychaudhuriInitialContractionErasedControl,
      physicalRaychaudhuriPastDirectionReversedControl,
      physicalRaychaudhuriCurvatureBlowupClaimedControl,
      physicalRaychaudhuriFinitePastReadout,
      physicalRaychaudhuriGeneralVolumeReadout]

theorem raychaudhuri_rotation_time_comparison_lambda_and_local_static_scope_are_independent :
    PhysicalRaychaudhuriRotationRepulsionAt physicalRaychaudhuriRotationReadout ∧
      ¬PhysicalRaychaudhuriRotationRepulsionAt
          physicalRaychaudhuriRotationRepulsionErasedControl ∧
        ¬PhysicalRaychaudhuriAnisotropicTimeComparisonAt
            physicalRaychaudhuriNoZeroAssumptionErasedControl ∧
          ¬PhysicalRaychaudhuriLambdaFreedomAt
              physicalRaychaudhuriAnisotropyLengthensFixedLambdaControl ∧
            ¬PhysicalRaychaudhuriLocalStaticBalanceAt
              physicalRaychaudhuriLocalBalancePromotedGlobalControl := by
  refine
    ⟨physical_raychaudhuri_positive_rotation_can_reverse_timelike_focusing.1,
      ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalRaychaudhuriRotationRepulsionAt,
      PhysicalRaychaudhuriAnisotropicTimeComparisonAt,
      PhysicalRaychaudhuriLambdaFreedomAt,
      PhysicalRaychaudhuriLocalStaticBalanceAt,
      physicalRaychaudhuriRotationRepulsionErasedControl,
      physicalRaychaudhuriNoZeroAssumptionErasedControl,
      physicalRaychaudhuriAnisotropyLengthensFixedLambdaControl,
      physicalRaychaudhuriLocalBalancePromotedGlobalControl,
      physicalRaychaudhuriRotationReadout,
      physicalRaychaudhuriAnisotropyReadout,
      physicalRaychaudhuriLambdaFreedomReadout,
      physicalRaychaudhuriLocalStaticReadout,
      physicalRaychaudhuriGeneralVolumeReadout]

theorem penrose_two_future_families_do_not_require_spherical_symmetry :
    PhysicalPenroseFutureTrappedNullFamiliesAt
        physicalPenroseTrappedFamiliesReadout ∧
      ¬PhysicalPenroseFutureTrappedNullFamiliesAt
          physicalPenroseOneNullFamilyErasedControl ∧
        ¬PhysicalPenroseFutureTrappedNullFamiliesAt
          physicalPenroseSphericalSymmetryInsertedControl := by
  norm_num [PhysicalPenroseFutureTrappedNullFamiliesAt,
    physicalPenroseOneNullFamilyErasedControl,
    physicalPenroseSphericalSymmetryInsertedControl,
    physicalPenroseTrappedFamiliesReadout,
    physicalRaychaudhuriGeneralVolumeReadout]

theorem penrose_optical_area_root_equalities_ricci_shear_and_future_direction_are_independent :
    PhysicalPenroseNullOpticalScalarChainAt physicalPenroseOpticalReadout ∧
      ¬PhysicalPenroseNullOpticalScalarChainAt
          physicalPenroseAreaRootSquaredErasedControl ∧
        ¬PhysicalPenroseNullOpticalScalarChainAt
            physicalPenroseFirstOpticalEqualityErasedControl ∧
          ¬PhysicalPenroseNullOpticalScalarChainAt
              physicalPenroseRicciHalfCoefficientErasedControl ∧
            ¬PhysicalPenroseNullOpticalScalarChainAt
                physicalPenroseShearTermErasedControl ∧
              ¬PhysicalPenroseNullOpticalScalarChainAt
                  physicalPenroseCompletenessBranchErasedControl ∧
                ¬PhysicalPenroseNullOpticalScalarChainAt
                  physicalPenroseFutureDirectionReversedControl := by
  norm_num [PhysicalPenroseNullOpticalScalarChainAt,
    physicalPenroseAreaRootSquaredErasedControl,
    physicalPenroseFirstOpticalEqualityErasedControl,
    physicalPenroseRicciHalfCoefficientErasedControl,
    physicalPenroseShearTermErasedControl,
    physicalPenroseCompletenessBranchErasedControl,
    physicalPenroseFutureDirectionReversedControl,
    physicalPenroseOpticalReadout,
    physicalPenroseTrappedFamiliesReadout,
    physicalRaychaudhuriGeneralVolumeReadout]
  rfl

theorem penrose_compact_boundary_noncompact_cauchy_and_degree_contradiction_are_independent :
    PhysicalPenroseNoncompactCauchyReductioAt
        physicalPenroseGlobalReductioReadout ∧
      ¬PhysicalPenroseNoncompactCauchyReductioAt
          physicalPenroseCompactBoundaryErasedControl ∧
        ¬PhysicalPenroseNoncompactCauchyReductioAt
            physicalPenroseNoncompactCauchyErasedControl ∧
          ¬PhysicalPenroseNoncompactCauchyReductioAt
              physicalPenroseDegreeMapErasedControl ∧
            ¬PhysicalPenroseNoncompactCauchyReductioAt
              physicalPenroseGlobalContradictionErasedControl := by
  norm_num [PhysicalPenroseNoncompactCauchyReductioAt,
    physicalPenroseCompactBoundaryErasedControl,
    physicalPenroseNoncompactCauchyErasedControl,
    physicalPenroseDegreeMapErasedControl,
    physicalPenroseGlobalContradictionErasedControl,
    physicalPenroseGlobalReductioReadout,
    physicalPenroseTrappedFamiliesReadout,
    physicalRaychaudhuriGeneralVolumeReadout]

theorem penrose_null_incompleteness_does_not_promote_timelike_curvature_or_horizon_claims :
    PhysicalPenroseDirectionalIncompletenessScopeAt physicalPenroseScopeReadout ∧
      ¬PhysicalPenroseDirectionalIncompletenessScopeAt
          physicalPenroseTimelikeIncompletenessClaimedControl ∧
        ¬PhysicalPenroseDirectionalIncompletenessScopeAt
            physicalPenroseCurvatureBlowupClaimedControl ∧
          ¬PhysicalPenroseDirectionalIncompletenessScopeAt
            physicalPenroseEventHorizonClaimedControl := by
  norm_num [PhysicalPenroseDirectionalIncompletenessScopeAt,
    physicalPenroseTimelikeIncompletenessClaimedControl,
    physicalPenroseCurvatureBlowupClaimedControl,
    physicalPenroseEventHorizonClaimedControl,
    physicalPenroseScopeReadout,
    physicalPenroseTrappedFamiliesReadout,
    physicalRaychaudhuriGeneralVolumeReadout]

theorem focusing_source_overclaims_remain_epistemically_unestablished :
    ¬physicalFocusingEstablishment.establishedAt
        .finiteVolumeCollapseProvesCurvatureDivergence .raychaudhuri1955 ∧
      ¬physicalFocusingEstablishment.establishedAt
          .localDensityBalanceProvesGlobalStaticity .raychaudhuri1955 ∧
        ¬physicalFocusingEstablishment.establishedAt
            .anisotropyItselfProducesLongerTimeScale .raychaudhuri1955 ∧
          ¬physicalFocusingEstablishment.establishedAt
              .zeroLambdaAndMatterSignsSupplyInitialContraction
                .raychaudhuri1955 ∧
            ¬physicalFocusingEstablishment.establishedAt
                .timelikeVolumeFocusingEqualsNullAreaFocusing
                  .raychaudhuri1955 ∧
              ¬physicalFocusingEstablishment.establishedAt
                  .trappedSurfaceAloneSuppliesNoncompactCauchyData
                    .penrose1965 ∧
                ¬physicalFocusingEstablishment.establishedAt
                    .localNullFocusingAloneProvesIncompleteness
                      .penrose1965 ∧
                  ¬physicalFocusingEstablishment.establishedAt
                      .nullIncompletenessProvesCurvatureBlowup
                        .penrose1965 ∧
                    ¬physicalFocusingEstablishment.establishedAt
                        .nullIncompletenessConstructsEventHorizon
                          .penrose1965 ∧
                      ¬physicalFocusingEstablishment.establishedAt
                          .futureNullIncompletenessProvesTimelikeIncompleteness
                            .penrose1965 ∧
                        physicalFocusingPossibility.TentativeAt
                          physicalFocusingEstablishment
                            .nullIncompletenessProvesCurvatureBlowup
                              .penrose1965 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalFocusingPossibility, physicalFocusingEstablishment]

theorem
    focusing_sources_distinguish_timelike_volume_null_optics_global_reductio_and_scope :
    PhysicalRaychaudhuriTimelikeVolumeEquationAt
        physicalRaychaudhuriGeneralVolumeReadout ∧
      PhysicalRaychaudhuriNonspinningPastCollapseAt
          physicalRaychaudhuriFinitePastReadout ∧
        PhysicalRaychaudhuriRotationRepulsionAt
            physicalRaychaudhuriRotationReadout ∧
          PhysicalRaychaudhuriAnisotropicTimeComparisonAt
              physicalRaychaudhuriAnisotropyReadout ∧
            PhysicalRaychaudhuriLambdaFreedomAt
                physicalRaychaudhuriLambdaFreedomReadout ∧
              PhysicalRaychaudhuriLocalStaticBalanceAt
                  physicalRaychaudhuriLocalStaticReadout ∧
                PhysicalPenroseFutureTrappedNullFamiliesAt
                    physicalPenroseTrappedFamiliesReadout ∧
                  PhysicalPenroseNullOpticalScalarChainAt
                      physicalPenroseOpticalReadout ∧
                    PhysicalPenroseNoncompactCauchyReductioAt
                        physicalPenroseGlobalReductioReadout ∧
                      PhysicalPenroseDirectionalIncompletenessScopeAt
                          physicalPenroseScopeReadout ∧
                        ¬physicalFocusingEstablishment.establishedAt
                          .nullIncompletenessProvesCurvatureBlowup .penrose1965 := by
  exact
    ⟨physical_raychaudhuri_local_volume_equation_retains_density_anisotropy_and_spin_signs.1,
      physical_raychaudhuri_nonspinning_finite_past_collapse_needs_initial_contraction.1,
      physical_raychaudhuri_positive_rotation_can_reverse_timelike_focusing.1,
      physical_raychaudhuri_anisotropy_shortens_fixed_lambda_comparison.1,
      physical_raychaudhuri_anisotropy_shortens_fixed_lambda_comparison.2.1,
      physical_raychaudhuri_static_density_lambda_balance_is_only_local.1,
      physical_penrose_trapped_surface_requires_two_future_null_families.1,
      physical_penrose_optical_scalar_chain_retains_area_root_shear_and_ricci.1,
      physical_penrose_incompleteness_requires_noncompact_cauchy_and_global_degree.1,
      physical_penrose_future_null_incompleteness_does_not_establish_curvature_or_horizon.1,
      focusing_source_overclaims_remain_epistemically_unestablished.2.2.2.2.2.2.2.1⟩

end

end Countermodels

end CongruenceFocusing

end PhysicsLogic.Framework
