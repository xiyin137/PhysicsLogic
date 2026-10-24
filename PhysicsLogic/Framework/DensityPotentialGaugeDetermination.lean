import PhysicsLogic.Philosophy.Determination
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Density Determination of an External Potential up to Gauge

Hohenberg and Kohn's original 1964 ground-state argument and Runge and
Gross's original 1984 time-dependent argument both determine an external
potential from an admissible density only up to an actual physical gauge.

The repeated inference is not the ground-density energy minimum: the static
argument uses nondegenerate ground states and a constant potential shift,
while the dynamic argument fixes its initial state and interaction, assumes
time-analytic potentials, and permits an additive function of time. Their
source calculations and unproved representability claims remain separate.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.Determination
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uPotential uDensity uCondition uSystem uRegime uDerivation

/-- A static additive constant is not an arbitrary time-dependent gauge. -/
inductive DensityPotentialGaugeBranch where
  | staticGroundStateAdditiveConstant
  | fixedInitialStateTimeDependentGauge
deriving DecidableEq, Repr

/-- Selected physical roles before any domain or classification is established. -/
structure DensityPotentialGaugeConstraint
    (Description : Type uDescription)
    (Potential : Type uPotential)
    (Density : Type uDensity)
    (Condition : Type uCondition)
    (System : Type uSystem)
    (Regime : Type uRegime) where
  description : Description
  potential : Potential
  density : Density
  condition : Condition
  system : System
  regime : Regime
  branch : DensityPotentialGaugeBranch

/-- A selected density-potential route paired with independent source provenance. -/
structure DensityPotentialGaugeSourceConstraint
    (Description : Type uDescription)
    (Potential : Type uPotential)
    (Density : Type uDensity)
    (Condition : Type uCondition)
    (System : Type uSystem)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  densityPotentialConstraint :
    DensityPotentialGaugeConstraint
      Description Potential Density Condition System Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- The actual density/potential classification at its exact physical indices. -/
structure DensityPotentialGaugePhenomenon
    (Description : Type uDescription)
    (Potential : Type uPotential)
    (Density : Type uDensity)
    (Condition : Type uCondition)
    (System : Type uSystem)
    (Regime : Type uRegime) where
  description : Description
  potential : Potential
  density : Density
  condition : Condition
  system : System
  regime : Regime
  branch : DensityPotentialGaugeBranch

/--
Proof-free selected objects and source-sensitive physical relation families.
The full description can be a state/potential pair for the static theorem or
a time-dependent potential for the fixed-initial-state theorem.
-/
structure DensityPotentialGaugeContext
    (Description : Type uDescription)
    (Potential : Type uPotential)
    (Density : Type uDensity)
    (Condition : Type uCondition)
    (System : Type uSystem)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedPotential : Potential
  selectedDensity : Density
  selectedCondition : Condition
  selectedSystem : System
  selectedRegime : Regime
  selectedBranch : DensityPotentialGaugeBranch
  potentialOf : Description -> Potential
  densityOf : Description -> Density
  validity : ValidityContext System Regime
  conditionFixedAt : Condition -> System -> Regime -> Prop
  gaugeBranchAppliesAt :
    DensityPotentialGaugeBranch -> Condition -> System -> Regime -> Prop
  descriptionAdmissibleAt :
    Description -> Condition -> System -> Regime -> Prop
  gaugeEquivalentAt :
    Potential -> Potential -> Condition -> System -> Regime -> Prop
  sourceSeparationCalculationCompletedAt :
    DensityPotentialGaugeBranch -> Description -> Potential -> Density ->
      Condition -> System -> Regime -> Prop

namespace DensityPotentialGaugeContext

variable
  {Description : Type uDescription}
  {Potential : Type uPotential}
  {Density : Type uDensity}
  {Condition : Type uCondition}
  {System : Type uSystem}
  {Regime : Type uRegime}

def selectedDensityPotentialGaugeConstraint
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime) :
    DensityPotentialGaugeConstraint
      Description Potential Density Condition System Regime where
  description := context.selectedDescription
  potential := context.selectedPotential
  density := context.selectedDensity
  condition := context.selectedCondition
  system := context.selectedSystem
  regime := context.selectedRegime
  branch := context.selectedBranch

def selectedDensityPotentialGaugeSourceConstraint
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    DensityPotentialGaugeSourceConstraint
      Description Potential Density Condition System Regime Derivation where
  densityPotentialConstraint := context.selectedDensityPotentialGaugeConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedDensityPotentialGaugePhenomenon
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime) :
    DensityPotentialGaugePhenomenon
      Description Potential Density Condition System Regime where
  description := context.selectedDescription
  potential := context.selectedPotential
  density := context.selectedDensity
  condition := context.selectedCondition
  system := context.selectedSystem
  regime := context.selectedRegime
  branch := context.selectedBranch

/-- Exact validity, fixed conditions, physical branch, and selected density. -/
def SelectedDensityPotentialGaugeSetupAt
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime) : Prop :=
  context.validity.validAt context.selectedSystem context.selectedRegime /\
    context.conditionFixedAt
        context.selectedCondition context.selectedSystem context.selectedRegime /\
      context.gaugeBranchAppliesAt
          context.selectedBranch context.selectedCondition
            context.selectedSystem context.selectedRegime /\
        context.descriptionAdmissibleAt
            context.selectedDescription context.selectedCondition
              context.selectedSystem context.selectedRegime /\
          context.selectedPotential =
              context.potentialOf context.selectedDescription /\
            context.selectedDensity =
              context.densityOf context.selectedDescription

/-- Actual reduced-description semantics on the selected physical domain. -/
def toGaugeDeterminationContext
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime) :
    EquivalenceQualifiedDeterminationContext Description Density Condition where
  reduce := context.densityOf
  admissible := fun description condition =>
    context.descriptionAdmissibleAt
      description condition context.selectedSystem context.selectedRegime
  equivalent := fun left right condition =>
    context.gaugeEquivalentAt
      (context.potentialOf left) (context.potentialOf right)
        condition context.selectedSystem context.selectedRegime

/-- The source calculation and full iff-classification are independent facts. -/
def SelectedDensityPotentialGaugeClassificationAt
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime) : Prop :=
  context.sourceSeparationCalculationCompletedAt
      context.selectedBranch context.selectedDescription
        context.selectedPotential context.selectedDensity
          context.selectedCondition context.selectedSystem
            context.selectedRegime /\
    context.toGaugeDeterminationContext.ReducedClassifiesFullUpToAt
      context.selectedCondition

/-- An inhabited physical setup plus the actual source-qualified classification. -/
def NonvacuousDensityPotentialGaugeDeterminationAt
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime) : Prop :=
  context.SelectedDensityPotentialGaugeSetupAt /\
    context.SelectedDensityPotentialGaugeClassificationAt

theorem
    setup_and_classification_realize_nonvacuous_density_potential_gauge_determination
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime)
    (setup : context.SelectedDensityPotentialGaugeSetupAt)
    (classification : context.SelectedDensityPotentialGaugeClassificationAt) :
    context.NonvacuousDensityPotentialGaugeDeterminationAt :=
  ⟨setup, classification⟩

theorem nonvacuous_density_potential_gauge_determination_retains_every_component
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime)
    (nonvacuous : context.NonvacuousDensityPotentialGaugeDeterminationAt) :
    context.SelectedDensityPotentialGaugeSetupAt /\
      context.sourceSeparationCalculationCompletedAt
          context.selectedBranch context.selectedDescription
            context.selectedPotential context.selectedDensity
              context.selectedCondition context.selectedSystem
                context.selectedRegime /\
        context.toGaugeDeterminationContext.ReducedClassifiesFullUpToAt
          context.selectedCondition :=
  ⟨nonvacuous.1, nonvacuous.2.1, nonvacuous.2.2⟩

/-- An actual iff-classification itself supplies the physical equivalence laws. -/
theorem density_potential_classification_law_recovers_gauge_equivalence_laws
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime)
    (classification :
      context.toGaugeDeterminationContext.ReducedClassificationLawUpToAt
        context.selectedCondition) :
    context.toGaugeDeterminationContext.EquivalenceLawsAt
      context.selectedCondition :=
  EquivalenceQualifiedDeterminationContext.classification_law_implies_equivalence_laws
    context.toGaugeDeterminationContext context.selectedCondition classification

theorem nonvacuous_density_potential_classification_is_gauge_qualified
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime)
    (nonvacuous : context.NonvacuousDensityPotentialGaugeDeterminationAt) :
    ∀ left right,
      context.descriptionAdmissibleAt
          left context.selectedCondition
            context.selectedSystem context.selectedRegime ->
        context.descriptionAdmissibleAt
            right context.selectedCondition
              context.selectedSystem context.selectedRegime ->
          (context.densityOf left = context.densityOf right ↔
            context.gaugeEquivalentAt
              (context.potentialOf left) (context.potentialOf right)
                context.selectedCondition context.selectedSystem
                  context.selectedRegime) :=
  nonvacuous.2.2.2

def toStructuralExplanationContext
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime) :
    StructuralExplanationContext
      (DensityPotentialGaugeContext
        Description Potential Density Condition System Regime)
      (DensityPotentialGaugeConstraint
        Description Potential Density Condition System Regime)
      (DensityPotentialGaugePhenomenon
        Description Potential Density Condition System Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint = candidate.selectedDensityPotentialGaugeConstraint /\
        regime = candidate.selectedRegime /\
          candidate.NonvacuousDensityPotentialGaugeDeterminationAt
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = context /\
      phenomenon = candidate.selectedDensityPotentialGaugePhenomenon /\
        regime = candidate.selectedRegime /\
          candidate.SelectedDensityPotentialGaugeClassificationAt

def toSourceStructuralExplanationContext
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (DensityPotentialGaugeContext
        Description Potential Density Condition System Regime)
      (DensityPotentialGaugeSourceConstraint
        Description Potential Density Condition System Regime Derivation)
      (DensityPotentialGaugePhenomenon
        Description Potential Density Condition System Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint =
          context.selectedDensityPotentialGaugeSourceConstraint
            sourceDerivation derivationObtains /\
        regime = context.selectedRegime /\
          derivationObtains sourceDerivation /\
            context.toStructuralExplanationContext.satisfies
              candidate context.selectedDensityPotentialGaugeConstraint regime
  phenomenonObtains := context.toStructuralExplanationContext.phenomenonObtains

def DirectStructuralDensityPotentialGaugeExplanationAt
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime) : Prop :=
  context.toStructuralExplanationContext.StructurallyExplains
    context context.selectedDensityPotentialGaugePhenomenon context.selectedRegime

def SourceStructuralDensityPotentialGaugeExplanationAt
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    |>.StructurallyExplains
      context context.selectedDensityPotentialGaugePhenomenon
        context.selectedRegime

theorem nonvacuous_density_potential_gauge_realizes_structural_explanation
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime)
    (nonvacuous : context.NonvacuousDensityPotentialGaugeDeterminationAt) :
    context.DirectStructuralDensityPotentialGaugeExplanationAt := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    context.toStructuralExplanationContext context
      context.selectedDensityPotentialGaugeConstraint
        context.selectedDensityPotentialGaugePhenomenon context.selectedRegime
  · exact ⟨rfl, rfl, rfl, nonvacuous⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, realized⟩
    exact ⟨rfl, rfl, rfl, realized.2⟩

theorem
    source_derivation_and_nonvacuous_density_potential_gauge_realize_source_explanation
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (nonvacuous : context.NonvacuousDensityPotentialGaugeDeterminationAt) :
    context.SourceStructuralDensityPotentialGaugeExplanationAt
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    context
    (context.selectedDensityPotentialGaugeSourceConstraint
      sourceDerivation derivationObtains)
    context.selectedDensityPotentialGaugePhenomenon context.selectedRegime
  · exact ⟨rfl, rfl, rfl, sourceRealized, rfl, rfl, rfl, nonvacuous⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime, realized⟩
    exact ⟨rfl, rfl, rfl, realized.2⟩

theorem source_structural_density_potential_gauge_explanation_exposes_derivation
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralDensityPotentialGaugeExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

theorem
    source_structural_density_potential_gauge_explanation_entails_ordinary_explanation
    (context :
      DensityPotentialGaugeContext
        Description Potential Density Condition System Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralDensityPotentialGaugeExplanationAt
        sourceDerivation derivationObtains) :
    context.DirectStructuralDensityPotentialGaugeExplanationAt := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context.nonvacuous_density_potential_gauge_realizes_structural_explanation
      satisfies.2.2.2.2.2.2.2

namespace Countermodels

inductive PhysicalDensityPotentialDescription where
  | staticGroundState
  | constantShiftedGroundState
  | timeDependentPotential
  | timeGaugeShiftedPotential
  | differentInitialStatePotential
  | nonrepresentableCandidate
deriving DecidableEq, Repr

inductive PhysicalDensityPotential where
  | staticPotential
  | constantShiftedPotential
  | initialHistory
  | timeGaugeShiftedHistory
  | differentInitialHistory
  | excludedPotential
deriving DecidableEq, Repr

inductive PhysicalDensityHistory where
  | nondegenerateGroundDensity
  | fixedInitialStateDensityHistory
  | differentInitialDensityHistory
  | nonrepresentableDensity
deriving DecidableEq, Repr

inductive PhysicalDensityPotentialCondition where
  | fixedParticleNumberOne
  | selectedInitialStateAndInteraction
  | differentInitialStateAndInteraction
deriving DecidableEq, Repr

inductive PhysicalDensityPotentialSystem where
  | nondegenerateInteractingElectronGas
  | timeDependentFixedInteractionElectronGas
  | excludedSystem
deriving DecidableEq, Repr

inductive PhysicalDensityPotentialRegime where
  | staticNondegenerateGroundSector
  | timeAnalyticFixedInitialStateSector
  | outsideSourceDomain
deriving DecidableEq, Repr

abbrev PhysicalDensityPotentialGaugeContext :=
  DensityPotentialGaugeContext
    PhysicalDensityPotentialDescription PhysicalDensityPotential
      PhysicalDensityHistory PhysicalDensityPotentialCondition
        PhysicalDensityPotentialSystem PhysicalDensityPotentialRegime

def physicalHohenbergKohnDensityPotentialContext :
    PhysicalDensityPotentialGaugeContext where
  selectedDescription := .staticGroundState
  selectedPotential := .staticPotential
  selectedDensity := .nondegenerateGroundDensity
  selectedCondition := .fixedParticleNumberOne
  selectedSystem := .nondegenerateInteractingElectronGas
  selectedRegime := .staticNondegenerateGroundSector
  selectedBranch := .staticGroundStateAdditiveConstant
  potentialOf := fun description =>
    match description with
    | .staticGroundState => .staticPotential
    | .constantShiftedGroundState => .constantShiftedPotential
    | .timeDependentPotential => .initialHistory
    | .timeGaugeShiftedPotential => .timeGaugeShiftedHistory
    | .differentInitialStatePotential => .differentInitialHistory
    | .nonrepresentableCandidate => .excludedPotential
  densityOf := fun description =>
    match description with
    | .staticGroundState | .constantShiftedGroundState =>
        .nondegenerateGroundDensity
    | .timeDependentPotential | .timeGaugeShiftedPotential =>
        .fixedInitialStateDensityHistory
    | .differentInitialStatePotential => .differentInitialDensityHistory
    | .nonrepresentableCandidate => .nonrepresentableDensity
  validity.validAt := fun system regime =>
    match system, regime with
    | .nondegenerateInteractingElectronGas,
        .staticNondegenerateGroundSector => True
    | .timeDependentFixedInteractionElectronGas,
        .timeAnalyticFixedInitialStateSector => True
    | _, _ => False
  conditionFixedAt := fun condition system regime =>
    match condition, system, regime with
    | .fixedParticleNumberOne, .nondegenerateInteractingElectronGas,
        .staticNondegenerateGroundSector => True
    | .selectedInitialStateAndInteraction,
        .timeDependentFixedInteractionElectronGas,
          .timeAnalyticFixedInitialStateSector => True
    | _, _, _ => False
  gaugeBranchAppliesAt := fun branch condition system regime =>
    match branch, condition, system, regime with
    | .staticGroundStateAdditiveConstant, .fixedParticleNumberOne,
        .nondegenerateInteractingElectronGas,
          .staticNondegenerateGroundSector => True
    | .fixedInitialStateTimeDependentGauge,
        .selectedInitialStateAndInteraction,
          .timeDependentFixedInteractionElectronGas,
            .timeAnalyticFixedInitialStateSector => True
    | _, _, _, _ => False
  descriptionAdmissibleAt := fun description condition system regime =>
    match description, condition, system, regime with
    | .staticGroundState, .fixedParticleNumberOne,
        .nondegenerateInteractingElectronGas,
          .staticNondegenerateGroundSector => True
    | .constantShiftedGroundState, .fixedParticleNumberOne,
        .nondegenerateInteractingElectronGas,
          .staticNondegenerateGroundSector => True
    | .timeDependentPotential, .selectedInitialStateAndInteraction,
        .timeDependentFixedInteractionElectronGas,
          .timeAnalyticFixedInitialStateSector => True
    | .timeGaugeShiftedPotential, .selectedInitialStateAndInteraction,
        .timeDependentFixedInteractionElectronGas,
          .timeAnalyticFixedInitialStateSector => True
    | _, _, _, _ => False
  gaugeEquivalentAt := fun left right condition system regime =>
    match left, right, condition, system, regime with
    | .staticPotential, .staticPotential, .fixedParticleNumberOne,
        .nondegenerateInteractingElectronGas,
          .staticNondegenerateGroundSector => True
    | .staticPotential, .constantShiftedPotential, .fixedParticleNumberOne,
        .nondegenerateInteractingElectronGas,
          .staticNondegenerateGroundSector => True
    | .constantShiftedPotential, .staticPotential, .fixedParticleNumberOne,
        .nondegenerateInteractingElectronGas,
          .staticNondegenerateGroundSector => True
    | .constantShiftedPotential, .constantShiftedPotential,
        .fixedParticleNumberOne, .nondegenerateInteractingElectronGas,
          .staticNondegenerateGroundSector => True
    | .initialHistory, .initialHistory,
        .selectedInitialStateAndInteraction,
          .timeDependentFixedInteractionElectronGas,
            .timeAnalyticFixedInitialStateSector => True
    | .initialHistory, .timeGaugeShiftedHistory,
        .selectedInitialStateAndInteraction,
          .timeDependentFixedInteractionElectronGas,
            .timeAnalyticFixedInitialStateSector => True
    | .timeGaugeShiftedHistory, .initialHistory,
        .selectedInitialStateAndInteraction,
          .timeDependentFixedInteractionElectronGas,
            .timeAnalyticFixedInitialStateSector => True
    | .timeGaugeShiftedHistory, .timeGaugeShiftedHistory,
        .selectedInitialStateAndInteraction,
          .timeDependentFixedInteractionElectronGas,
            .timeAnalyticFixedInitialStateSector => True
    | _, _, _, _, _ => False
  sourceSeparationCalculationCompletedAt :=
    fun branch description potential density condition system regime =>
      match branch, description, potential, density, condition, system, regime with
      | .staticGroundStateAdditiveConstant, .staticGroundState,
          .staticPotential, .nondegenerateGroundDensity,
            .fixedParticleNumberOne, .nondegenerateInteractingElectronGas,
              .staticNondegenerateGroundSector => True
      | .fixedInitialStateTimeDependentGauge, .timeDependentPotential,
          .initialHistory, .fixedInitialStateDensityHistory,
            .selectedInitialStateAndInteraction,
              .timeDependentFixedInteractionElectronGas,
                .timeAnalyticFixedInitialStateSector => True
      | _, _, _, _, _, _, _ => False

def physicalRungeGrossDensityPotentialContext :
    PhysicalDensityPotentialGaugeContext :=
  { physicalHohenbergKohnDensityPotentialContext with
    selectedDescription := .timeDependentPotential
    selectedPotential := .initialHistory
    selectedDensity := .fixedInitialStateDensityHistory
    selectedCondition := .selectedInitialStateAndInteraction
    selectedSystem := .timeDependentFixedInteractionElectronGas
    selectedRegime := .timeAnalyticFixedInitialStateSector
    selectedBranch := .fixedInitialStateTimeDependentGauge }

theorem physical_hohenberg_kohn_density_potential_gauge_route_is_nonvacuous :
    physicalHohenbergKohnDensityPotentialContext
      |>.NonvacuousDensityPotentialGaugeDeterminationAt := by
  have law :
      physicalHohenbergKohnDensityPotentialContext.toGaugeDeterminationContext
        |>.ReducedClassificationLawUpToAt
          .fixedParticleNumberOne := by
    intro left right leftAdmissible rightAdmissible
    cases left <;> cases right <;>
      simp [toGaugeDeterminationContext,
        physicalHohenbergKohnDensityPotentialContext] at *
  refine ⟨?_, ?_, ?_⟩
  · simp [SelectedDensityPotentialGaugeSetupAt,
      physicalHohenbergKohnDensityPotentialContext]
  · simp [physicalHohenbergKohnDensityPotentialContext]
  · exact
      ⟨⟨.staticGroundState, by
            simp [toGaugeDeterminationContext,
              physicalHohenbergKohnDensityPotentialContext]⟩,
        law⟩

theorem physical_runge_gross_density_potential_gauge_route_is_nonvacuous :
    physicalRungeGrossDensityPotentialContext
      |>.NonvacuousDensityPotentialGaugeDeterminationAt := by
  have law :
      physicalRungeGrossDensityPotentialContext.toGaugeDeterminationContext
        |>.ReducedClassificationLawUpToAt
          .selectedInitialStateAndInteraction := by
    intro left right leftAdmissible rightAdmissible
    cases left <;> cases right <;>
      simp [toGaugeDeterminationContext,
        physicalRungeGrossDensityPotentialContext,
        physicalHohenbergKohnDensityPotentialContext] at *
  refine ⟨?_, ?_, ?_⟩
  · simp [SelectedDensityPotentialGaugeSetupAt,
      physicalRungeGrossDensityPotentialContext,
      physicalHohenbergKohnDensityPotentialContext]
  · simp [physicalRungeGrossDensityPotentialContext,
      physicalHohenbergKohnDensityPotentialContext]
  · exact
      ⟨⟨.timeDependentPotential, by
            simp [toGaugeDeterminationContext,
              physicalRungeGrossDensityPotentialContext,
              physicalHohenbergKohnDensityPotentialContext]⟩,
        law⟩

def hohenbergKohnWithoutNondegenerateDomain :
    PhysicalDensityPotentialGaugeContext :=
  { physicalHohenbergKohnDensityPotentialContext with
    descriptionAdmissibleAt := fun _ _ _ _ => False }

def rungeGrossWithoutFixedInitialCondition :
    PhysicalDensityPotentialGaugeContext :=
  { physicalRungeGrossDensityPotentialContext with
    conditionFixedAt := fun _ _ _ => False }

def rungeGrossWithoutTimeAnalyticBranch :
    PhysicalDensityPotentialGaugeContext :=
  { physicalRungeGrossDensityPotentialContext with
    gaugeBranchAppliesAt := fun _ _ _ _ => False }

def rungeGrossWithoutEquationSixCalculation :
    PhysicalDensityPotentialGaugeContext :=
  { physicalRungeGrossDensityPotentialContext with
    sourceSeparationCalculationCompletedAt := fun _ _ _ _ _ _ _ => False }

def rungeGrossWithStaticConstantBranch :
    PhysicalDensityPotentialGaugeContext :=
  { physicalRungeGrossDensityPotentialContext with
    selectedBranch := .staticGroundStateAdditiveConstant }

theorem degenerate_ground_domain_does_not_realize_static_density_determination :
    ¬(hohenbergKohnWithoutNondegenerateDomain
      |>.NonvacuousDensityPotentialGaugeDeterminationAt) := by
  intro realized
  exact realized.1.2.2.2.1

theorem dynamic_density_determination_does_not_supply_unfixed_initial_state :
    ¬(rungeGrossWithoutFixedInitialCondition
      |>.NonvacuousDensityPotentialGaugeDeterminationAt) := by
  intro realized
  exact realized.1.2.1

theorem dynamic_density_determination_requires_time_analytic_branch :
    ¬(rungeGrossWithoutTimeAnalyticBranch
      |>.NonvacuousDensityPotentialGaugeDeterminationAt) := by
  intro realized
  exact realized.1.2.2.1

theorem density_classification_does_not_supply_missing_equation_six_calculation :
    ¬(rungeGrossWithoutEquationSixCalculation
      |>.NonvacuousDensityPotentialGaugeDeterminationAt) := by
  intro realized
  exact realized.2.1

theorem time_dependent_gauge_is_not_the_static_additive_constant_branch :
    ¬(rungeGrossWithStaticConstantBranch
      |>.NonvacuousDensityPotentialGaugeDeterminationAt) := by
  intro realized
  have branch := realized.1.2.2.1
  simp [rungeGrossWithStaticConstantBranch,
    physicalRungeGrossDensityPotentialContext,
    physicalHohenbergKohnDensityPotentialContext] at branch

theorem static_density_classification_does_not_identify_shifted_potentials :
    (physicalHohenbergKohnDensityPotentialContext
        |>.NonvacuousDensityPotentialGaugeDeterminationAt) /\
      physicalHohenbergKohnDensityPotentialContext.densityOf
          .staticGroundState =
        physicalHohenbergKohnDensityPotentialContext.densityOf
          .constantShiftedGroundState /\
        physicalHohenbergKohnDensityPotentialContext.gaugeEquivalentAt
            .staticPotential .constantShiftedPotential
              .fixedParticleNumberOne .nondegenerateInteractingElectronGas
                .staticNondegenerateGroundSector /\
          (.staticPotential : PhysicalDensityPotential) ≠
            .constantShiftedPotential := by
  exact
    ⟨physical_hohenberg_kohn_density_potential_gauge_route_is_nonvacuous,
      by simp [physicalHohenbergKohnDensityPotentialContext],
      by simp [physicalHohenbergKohnDensityPotentialContext],
      by decide⟩

theorem dynamic_density_classification_does_not_identify_gauge_shifted_potentials :
    (physicalRungeGrossDensityPotentialContext
        |>.NonvacuousDensityPotentialGaugeDeterminationAt) /\
      physicalRungeGrossDensityPotentialContext.densityOf
          .timeDependentPotential =
        physicalRungeGrossDensityPotentialContext.densityOf
          .timeGaugeShiftedPotential /\
        physicalRungeGrossDensityPotentialContext.gaugeEquivalentAt
            .initialHistory .timeGaugeShiftedHistory
              .selectedInitialStateAndInteraction
                .timeDependentFixedInteractionElectronGas
                  .timeAnalyticFixedInitialStateSector /\
          (.initialHistory : PhysicalDensityPotential) ≠
            .timeGaugeShiftedHistory := by
  exact
    ⟨physical_runge_gross_density_potential_gauge_route_is_nonvacuous,
      by simp [physicalRungeGrossDensityPotentialContext,
        physicalHohenbergKohnDensityPotentialContext],
      by simp [physicalRungeGrossDensityPotentialContext,
        physicalHohenbergKohnDensityPotentialContext],
      by decide⟩

inductive PhysicalDensityPotentialSource where
  | hohenbergKohn1964
  | rungeGross1984
deriving DecidableEq, Repr

inductive PhysicalDensityPotentialDerivation where
  | strictNondegenerateDoubleVariationalConstantShift
  | timeAnalyticCurrentContinuityEquationSixBoundaryReductio
deriving DecidableEq, Repr

inductive PhysicalDensityPotentialScopeClaim where
  | staticPotentialDeterminedUpToConstant
  | dynamicPotentialDeterminedUpToTimeGauge
  | literalPotentialEquality
  | allNormalizedDensitiesRepresentable
  | allInitialStatesCovered
  | timeDependentActionMinimumEstablished
  | practicalExactFunctionalProvided
deriving DecidableEq, Repr

/-- Numerical original-source distinctions, formula values, and open claims. -/
structure PhysicalDensityPotentialSourceReadout where
  source : PhysicalDensityPotentialSource
  derivation : PhysicalDensityPotentialDerivation
  context : PhysicalDensityPotentialGaugeContext
  firstPotentialFirstPositionValue : Real
  firstPotentialSecondPositionValue : Real
  secondPotentialFirstPositionValue : Real
  secondPotentialSecondPositionValue : Real
  firstPotentialInitialTimeValue : Real
  secondPotentialInitialTimeValue : Real
  firstPotentialLaterTimeValue : Real
  secondPotentialLaterTimeValue : Real
  firstDensityValue : Real
  secondDensityValue : Real
  selectedParticleNumber : Nat
  firstGroundStateNondegenerate : Bool
  secondGroundStateNondegenerate : Bool
  fixedInitialState : Bool
  fixedInteraction : Bool
  timeAnalyticPotentials : Bool
  requiredSpatialDerivativesExist : Bool
  initialDensityFallsOff : Bool
  taylorDifferenceOrder : Nat
  initialDensityScalarValue : Real
  potentialJetGradientValue : Real
  weightedGradientValue : Real
  divergenceValue : Real
  densityDifferenceDerivativeValue : Real
  strictVariationalReductioSupplied : Bool
  constantShiftTransportSupplied : Bool
  currentSeparationSupplied : Bool
  continuityEquationSupplied : Bool
  boundaryReductioSupplied : Bool
  allDensitiesRepresentableEstablished : Bool
  arbitraryInitialStatesCovered : Bool
  actionMinimumEstablished : Bool
  practicalExactFunctionalProvided : Bool
  literalPotentialEqualityEstablished : Bool

def PhysicalHohenbergKohnStaticConstantGaugeAt
    (readout : PhysicalDensityPotentialSourceReadout) : Prop :=
  readout.source = .hohenbergKohn1964 /\
    readout.derivation = .strictNondegenerateDoubleVariationalConstantShift /\
      readout.context = physicalHohenbergKohnDensityPotentialContext /\
        readout.firstPotentialFirstPositionValue = 0 /\
          readout.firstPotentialSecondPositionValue = 1 /\
            readout.secondPotentialFirstPositionValue = 2 /\
              readout.secondPotentialSecondPositionValue = 3 /\
                readout.secondPotentialFirstPositionValue -
                    readout.firstPotentialFirstPositionValue =
                  readout.secondPotentialSecondPositionValue -
                    readout.firstPotentialSecondPositionValue /\
                  readout.firstDensityValue = 1 /\
                    readout.secondDensityValue = 1 /\
                      readout.selectedParticleNumber = 1 /\
                        readout.firstGroundStateNondegenerate = true /\
                          readout.secondGroundStateNondegenerate = true /\
                            readout.strictVariationalReductioSupplied = true /\
                              readout.constantShiftTransportSupplied = true /\
                                readout.allDensitiesRepresentableEstablished =
                                    false /\
                                  readout.literalPotentialEqualityEstablished =
                                    false

def PhysicalRungeGrossDynamicTimeGaugeAt
    (readout : PhysicalDensityPotentialSourceReadout) : Prop :=
  readout.source = .rungeGross1984 /\
    readout.derivation =
        .timeAnalyticCurrentContinuityEquationSixBoundaryReductio /\
      readout.context = physicalRungeGrossDensityPotentialContext /\
        readout.firstPotentialFirstPositionValue = 0 /\
          readout.firstPotentialSecondPositionValue = 1 /\
            readout.secondPotentialFirstPositionValue = 2 /\
              readout.secondPotentialSecondPositionValue = 3 /\
                readout.secondPotentialFirstPositionValue -
                    readout.firstPotentialFirstPositionValue =
                  readout.secondPotentialSecondPositionValue -
                    readout.firstPotentialSecondPositionValue /\
                  readout.firstPotentialInitialTimeValue = 0 /\
                    readout.secondPotentialInitialTimeValue = 2 /\
                      readout.firstPotentialLaterTimeValue = 1 /\
                        readout.secondPotentialLaterTimeValue = 4 /\
                          readout.secondPotentialInitialTimeValue -
                              readout.firstPotentialInitialTimeValue ≠
                            readout.secondPotentialLaterTimeValue -
                              readout.firstPotentialLaterTimeValue /\
                            readout.firstDensityValue = 1 /\
                              readout.secondDensityValue = 1 /\
                                readout.fixedInitialState = true /\
                                  readout.fixedInteraction = true /\
                                    readout.timeAnalyticPotentials = true /\
                                      readout.requiredSpatialDerivativesExist =
                                          true /\
                                        readout.initialDensityFallsOff = true /\
                                          readout.taylorDifferenceOrder = 0 /\
                                            readout.initialDensityScalarValue =
                                                1 /\
                                              readout.potentialJetGradientValue =
                                                  1 /\
                                                readout.weightedGradientValue =
                                                    readout.initialDensityScalarValue *
                                                      readout.potentialJetGradientValue /\
                                                  readout.divergenceValue =
                                                      readout.weightedGradientValue /\
                                                    readout.densityDifferenceDerivativeValue =
                                                        -readout.divergenceValue /\
                                                      readout.currentSeparationSupplied =
                                                          true /\
                                                        readout.continuityEquationSupplied =
                                                            true /\
                                                          readout.boundaryReductioSupplied =
                                                              true /\
                                                            readout.allDensitiesRepresentableEstablished =
                                                                false /\
                                                              readout.arbitraryInitialStatesCovered =
                                                                  false /\
                                                                readout.actionMinimumEstablished =
                                                                    false /\
                                                                  readout.practicalExactFunctionalProvided =
                                                                      false /\
                                                                    readout.literalPotentialEqualityEstablished =
                                                                      false

noncomputable def physicalHohenbergKohn1964DensityPotentialReadout :
    PhysicalDensityPotentialSourceReadout where
  source := .hohenbergKohn1964
  derivation := .strictNondegenerateDoubleVariationalConstantShift
  context := physicalHohenbergKohnDensityPotentialContext
  firstPotentialFirstPositionValue := 0
  firstPotentialSecondPositionValue := 1
  secondPotentialFirstPositionValue := 2
  secondPotentialSecondPositionValue := 3
  firstPotentialInitialTimeValue := 0
  secondPotentialInitialTimeValue := 0
  firstPotentialLaterTimeValue := 0
  secondPotentialLaterTimeValue := 0
  firstDensityValue := 1
  secondDensityValue := 1
  selectedParticleNumber := 1
  firstGroundStateNondegenerate := true
  secondGroundStateNondegenerate := true
  fixedInitialState := false
  fixedInteraction := false
  timeAnalyticPotentials := false
  requiredSpatialDerivativesExist := false
  initialDensityFallsOff := false
  taylorDifferenceOrder := 0
  initialDensityScalarValue := 0
  potentialJetGradientValue := 0
  weightedGradientValue := 0
  divergenceValue := 0
  densityDifferenceDerivativeValue := 0
  strictVariationalReductioSupplied := true
  constantShiftTransportSupplied := true
  currentSeparationSupplied := false
  continuityEquationSupplied := false
  boundaryReductioSupplied := false
  allDensitiesRepresentableEstablished := false
  arbitraryInitialStatesCovered := false
  actionMinimumEstablished := false
  practicalExactFunctionalProvided := false
  literalPotentialEqualityEstablished := false

noncomputable def physicalRungeGross1984DensityPotentialReadout :
    PhysicalDensityPotentialSourceReadout where
  source := .rungeGross1984
  derivation := .timeAnalyticCurrentContinuityEquationSixBoundaryReductio
  context := physicalRungeGrossDensityPotentialContext
  firstPotentialFirstPositionValue := 0
  firstPotentialSecondPositionValue := 1
  secondPotentialFirstPositionValue := 2
  secondPotentialSecondPositionValue := 3
  firstPotentialInitialTimeValue := 0
  secondPotentialInitialTimeValue := 2
  firstPotentialLaterTimeValue := 1
  secondPotentialLaterTimeValue := 4
  firstDensityValue := 1
  secondDensityValue := 1
  selectedParticleNumber := 1
  firstGroundStateNondegenerate := false
  secondGroundStateNondegenerate := false
  fixedInitialState := true
  fixedInteraction := true
  timeAnalyticPotentials := true
  requiredSpatialDerivativesExist := true
  initialDensityFallsOff := true
  taylorDifferenceOrder := 0
  initialDensityScalarValue := 1
  potentialJetGradientValue := 1
  weightedGradientValue := 1
  divergenceValue := 1
  densityDifferenceDerivativeValue := -1
  strictVariationalReductioSupplied := false
  constantShiftTransportSupplied := false
  currentSeparationSupplied := true
  continuityEquationSupplied := true
  boundaryReductioSupplied := true
  allDensitiesRepresentableEstablished := false
  arbitraryInitialStatesCovered := false
  actionMinimumEstablished := false
  practicalExactFunctionalProvided := false
  literalPotentialEqualityEstablished := false

theorem physical_hohenberg_kohn_values_preserve_constant_shift_and_scope :
    PhysicalHohenbergKohnStaticConstantGaugeAt
        physicalHohenbergKohn1964DensityPotentialReadout /\
      physicalHohenbergKohn1964DensityPotentialReadout.firstPotentialFirstPositionValue ≠
        physicalHohenbergKohn1964DensityPotentialReadout.secondPotentialFirstPositionValue := by
  norm_num [PhysicalHohenbergKohnStaticConstantGaugeAt,
    physicalHohenbergKohn1964DensityPotentialReadout]
  rfl

theorem physical_runge_gross_values_preserve_time_gauge_and_equation_six :
    PhysicalRungeGrossDynamicTimeGaugeAt
        physicalRungeGross1984DensityPotentialReadout /\
      physicalRungeGross1984DensityPotentialReadout.densityDifferenceDerivativeValue =
        -1 := by
  norm_num [PhysicalRungeGrossDynamicTimeGaugeAt,
    physicalRungeGross1984DensityPotentialReadout]
  constructor
  · rfl
  · exact (by norm_num : (2 : Real) ≠ 3)

noncomputable def hohenbergKohnDegenerateGroundReadout :
    PhysicalDensityPotentialSourceReadout :=
  { physicalHohenbergKohn1964DensityPotentialReadout with
    secondGroundStateNondegenerate := false }

noncomputable def hohenbergKohnNonconstantShiftReadout :
    PhysicalDensityPotentialSourceReadout :=
  { physicalHohenbergKohn1964DensityPotentialReadout with
    secondPotentialSecondPositionValue := 4 }

noncomputable def hohenbergKohnAllDensitiesRepresentableReadout :
    PhysicalDensityPotentialSourceReadout :=
  { physicalHohenbergKohn1964DensityPotentialReadout with
    allDensitiesRepresentableEstablished := true }

noncomputable def rungeGrossUnfixedInitialStateReadout :
    PhysicalDensityPotentialSourceReadout :=
  { physicalRungeGross1984DensityPotentialReadout with
    fixedInitialState := false }

noncomputable def rungeGrossNonanalyticPotentialReadout :
    PhysicalDensityPotentialSourceReadout :=
  { physicalRungeGross1984DensityPotentialReadout with
    timeAnalyticPotentials := false }

noncomputable def rungeGrossWrongEquationSixSignReadout :
    PhysicalDensityPotentialSourceReadout :=
  { physicalRungeGross1984DensityPotentialReadout with
    densityDifferenceDerivativeValue := 1 }

noncomputable def rungeGrossMissingBoundaryReductioReadout :
    PhysicalDensityPotentialSourceReadout :=
  { physicalRungeGross1984DensityPotentialReadout with
    boundaryReductioSupplied := false }

noncomputable def rungeGrossFalseActionMinimumReadout :
    PhysicalDensityPotentialSourceReadout :=
  { physicalRungeGross1984DensityPotentialReadout with
    actionMinimumEstablished := true }

noncomputable def rungeGrossFalseGlobalInitialScopeReadout :
    PhysicalDensityPotentialSourceReadout :=
  { physicalRungeGross1984DensityPotentialReadout with
    arbitraryInitialStatesCovered := true }

theorem
    density_potential_source_domain_gauge_formula_and_scope_mutations_are_rejected :
    ¬PhysicalHohenbergKohnStaticConstantGaugeAt
        hohenbergKohnDegenerateGroundReadout /\
      ¬PhysicalHohenbergKohnStaticConstantGaugeAt
          hohenbergKohnNonconstantShiftReadout /\
        ¬PhysicalHohenbergKohnStaticConstantGaugeAt
            hohenbergKohnAllDensitiesRepresentableReadout /\
          ¬PhysicalRungeGrossDynamicTimeGaugeAt
              rungeGrossUnfixedInitialStateReadout /\
            ¬PhysicalRungeGrossDynamicTimeGaugeAt
                rungeGrossNonanalyticPotentialReadout /\
              ¬PhysicalRungeGrossDynamicTimeGaugeAt
                  rungeGrossWrongEquationSixSignReadout /\
                ¬PhysicalRungeGrossDynamicTimeGaugeAt
                    rungeGrossMissingBoundaryReductioReadout /\
                  ¬PhysicalRungeGrossDynamicTimeGaugeAt
                      rungeGrossFalseActionMinimumReadout /\
                    ¬PhysicalRungeGrossDynamicTimeGaugeAt
                      rungeGrossFalseGlobalInitialScopeReadout := by
  norm_num [PhysicalHohenbergKohnStaticConstantGaugeAt,
    PhysicalRungeGrossDynamicTimeGaugeAt,
    hohenbergKohnDegenerateGroundReadout,
    hohenbergKohnNonconstantShiftReadout,
    hohenbergKohnAllDensitiesRepresentableReadout,
    rungeGrossUnfixedInitialStateReadout,
    rungeGrossNonanalyticPotentialReadout,
    rungeGrossWrongEquationSixSignReadout,
    rungeGrossMissingBoundaryReductioReadout,
    rungeGrossFalseActionMinimumReadout,
    rungeGrossFalseGlobalInitialScopeReadout,
    physicalHohenbergKohn1964DensityPotentialReadout,
    physicalRungeGross1984DensityPotentialReadout]

def physicalDensityPotentialEstablishment :
    EstablishmentStatusContext
      PhysicalDensityPotentialScopeClaim PhysicalDensityPotentialSource where
  establishedAt := fun claim source =>
    match claim, source with
    | .staticPotentialDeterminedUpToConstant, .hohenbergKohn1964 => True
    | .dynamicPotentialDeterminedUpToTimeGauge, .rungeGross1984 => True
    | _, _ => False

theorem density_potential_source_overclaims_remain_epistemically_unestablished :
    ¬physicalDensityPotentialEstablishment.establishedAt
        .literalPotentialEquality .hohenbergKohn1964 /\
      ¬physicalDensityPotentialEstablishment.establishedAt
          .allNormalizedDensitiesRepresentable .hohenbergKohn1964 /\
        ¬physicalDensityPotentialEstablishment.establishedAt
            .literalPotentialEquality .rungeGross1984 /\
          ¬physicalDensityPotentialEstablishment.establishedAt
              .allInitialStatesCovered .rungeGross1984 /\
            ¬physicalDensityPotentialEstablishment.establishedAt
                .timeDependentActionMinimumEstablished .rungeGross1984 /\
              ¬physicalDensityPotentialEstablishment.establishedAt
                .practicalExactFunctionalProvided .rungeGross1984 := by
  simp [physicalDensityPotentialEstablishment]

inductive MissingDensityPotentialSourceDerivation where
  | absent

def missingDensityPotentialSourceDerivationObtains :
    MissingDensityPotentialSourceDerivation -> Prop :=
  fun _ => False

theorem
    completed_density_potential_gauge_route_without_derivation_has_no_source_explanation :
    (physicalRungeGrossDensityPotentialContext
        |>.NonvacuousDensityPotentialGaugeDeterminationAt) /\
      (physicalRungeGrossDensityPotentialContext
          |>.DirectStructuralDensityPotentialGaugeExplanationAt) /\
        ¬(physicalRungeGrossDensityPotentialContext
            |>.SourceStructuralDensityPotentialGaugeExplanationAt
              .absent missingDensityPotentialSourceDerivationObtains) := by
  have realized :=
    physical_runge_gross_density_potential_gauge_route_is_nonvacuous
  refine ⟨realized,
    physicalRungeGrossDensityPotentialContext
      |>.nonvacuous_density_potential_gauge_realizes_structural_explanation
        realized,
    ?_⟩
  intro explanation
  exact
    physicalRungeGrossDensityPotentialContext
      |>.source_structural_density_potential_gauge_explanation_exposes_derivation
        explanation

theorem
    density_potential_sources_distinguish_static_constants_time_gauges_equation_six_and_open_scope :
    PhysicalHohenbergKohnStaticConstantGaugeAt
        physicalHohenbergKohn1964DensityPotentialReadout /\
      PhysicalRungeGrossDynamicTimeGaugeAt
          physicalRungeGross1984DensityPotentialReadout /\
        (physicalHohenbergKohnDensityPotentialContext
            |>.NonvacuousDensityPotentialGaugeDeterminationAt) /\
          (physicalRungeGrossDensityPotentialContext
              |>.NonvacuousDensityPotentialGaugeDeterminationAt) /\
            ¬PhysicalHohenbergKohnStaticConstantGaugeAt
                hohenbergKohnDegenerateGroundReadout /\
              ¬PhysicalHohenbergKohnStaticConstantGaugeAt
                  hohenbergKohnNonconstantShiftReadout /\
                ¬PhysicalRungeGrossDynamicTimeGaugeAt
                    rungeGrossUnfixedInitialStateReadout /\
                  ¬PhysicalRungeGrossDynamicTimeGaugeAt
                      rungeGrossWrongEquationSixSignReadout /\
                    ¬physicalDensityPotentialEstablishment.establishedAt
                        .literalPotentialEquality .rungeGross1984 /\
                      ¬physicalDensityPotentialEstablishment.establishedAt
                        .timeDependentActionMinimumEstablished
                          .rungeGross1984 := by
  obtain ⟨degenerate, nonconstant, _allDensities,
      unfixed, _nonanalytic, wrongEquation, _noBoundary,
      _falseMinimum, _globalInitial⟩ :=
    density_potential_source_domain_gauge_formula_and_scope_mutations_are_rejected
  obtain ⟨_staticEquality, _representability, dynamicEquality,
      _initialScope, noMinimum, _noApproximation⟩ :=
    density_potential_source_overclaims_remain_epistemically_unestablished
  exact
    ⟨physical_hohenberg_kohn_values_preserve_constant_shift_and_scope.1,
      physical_runge_gross_values_preserve_time_gauge_and_equation_six.1,
      physical_hohenberg_kohn_density_potential_gauge_route_is_nonvacuous,
      physical_runge_gross_density_potential_gauge_route_is_nonvacuous,
      degenerate, nonconstant, unfixed, wrongEquation,
      dynamicEquality, noMinimum⟩

end Countermodels

end DensityPotentialGaugeContext

end PhysicsLogic.Framework
