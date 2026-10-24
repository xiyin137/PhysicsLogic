import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Source-Qualified Large-Component Spherical Correspondence

Stanley 1968 derives convergence of the constrained vector-spin free energy
to the spherical-model free energy away from critical temperature. Its
appendix expressly says this does not establish convergence of critical
indices or interchange of the component and critical limits.

Wegner and Houghton 1973 independently solve the already infinite-component
interacting RG fixed point and calculate the spherical-model critical
indices. This does not prove convergence of finite-component critical
indices either.

The common contract selects the vector family, spherical reference,
observable, regime, exact infinite-component limit, nonempty finite-component
family, representation-sensitive source branch, actual limiting observable
equality, and separately supplied source calculation. The noncritical
free-energy and already-infinite-component critical-exponent branches never
share their domains or derivations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe uVector uSpherical uObservable uRegime uDerivation

inductive LargeComponentSphericalBranch where
  | noncriticalThermodynamicFreeEnergy
  | infiniteComponentInteractingCriticalFixedPoint
deriving DecidableEq, Repr

inductive LargeComponentSphericalObservableKind where
  | noncriticalFreeEnergy
  | limitingCriticalSusceptibilityExponent
deriving DecidableEq, Repr

structure LargeComponentSphericalConstraint
    (Vector : Type uVector)
    (Spherical : Type uSpherical)
    (Observable : Type uObservable)
    (Regime : Type uRegime) where
  vector : Vector
  spherical : Spherical
  observable : Observable
  regime : Regime
  branch : LargeComponentSphericalBranch
  observableKind : LargeComponentSphericalObservableKind

structure LargeComponentSphericalSourceConstraint
    (Vector : Type uVector)
    (Spherical : Type uSpherical)
    (Observable : Type uObservable)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  sphericalConstraint :
    LargeComponentSphericalConstraint Vector Spherical Observable Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

structure LargeComponentSphericalPhenomenon
    (Vector : Type uVector)
    (Spherical : Type uSpherical)
    (Observable : Type uObservable)
    (Regime : Type uRegime) where
  vector : Vector
  spherical : Spherical
  observable : Observable
  regime : Regime
  branch : LargeComponentSphericalBranch
  observableKind : LargeComponentSphericalObservableKind

/-- Selected physical descriptions and readouts only; no field stores a
proof of a source calculation, limiting equality, or limit interchange. -/
structure LargeComponentSphericalCorrespondenceContext
    (Vector : Type uVector)
    (Spherical : Type uSpherical)
    (Observable : Type uObservable)
    (Regime : Type uRegime) where
  selectedVector : Vector
  selectedSpherical : Spherical
  selectedObservable : Observable
  selectedRegime : Regime
  selectedBranch : LargeComponentSphericalBranch
  selectedObservableKind : LargeComponentSphericalObservableKind
  selectedInverseComponentCountValue : Real
  validity : ValidityContext (Vector × Spherical) Regime
  vectorLimitingObservableValueAt : Vector -> Observable -> Regime -> Real
  sphericalObservableValueAt : Spherical -> Observable -> Regime -> Real
  finiteComponentAdmissibleAt : Nat -> Vector -> Regime -> Prop
  vectorFamilySelectedAt : Vector -> Regime -> Prop
  sphericalReferenceSelectedAt : Spherical -> Regime -> Prop
  observableInScopeAt : Observable -> Vector -> Spherical -> Regime -> Prop
  branchSupportsObservableAt :
    LargeComponentSphericalBranch -> LargeComponentSphericalObservableKind ->
      Observable -> Vector -> Spherical -> Regime -> Prop
  sourceSphericalComparisonCalculatedAt :
    LargeComponentSphericalBranch -> LargeComponentSphericalObservableKind ->
      Observable -> Vector -> Spherical -> Regime -> Prop

namespace LargeComponentSphericalCorrespondenceContext

variable
  {Vector : Type uVector}
  {Spherical : Type uSpherical}
  {Observable : Type uObservable}
  {Regime : Type uRegime}

def selectedLargeComponentSphericalConstraint
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime) :
    LargeComponentSphericalConstraint Vector Spherical Observable Regime where
  vector := context.selectedVector
  spherical := context.selectedSpherical
  observable := context.selectedObservable
  regime := context.selectedRegime
  branch := context.selectedBranch
  observableKind := context.selectedObservableKind

def selectedLargeComponentSphericalSourceConstraint
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    LargeComponentSphericalSourceConstraint
      Vector Spherical Observable Regime Derivation where
  sphericalConstraint := context.selectedLargeComponentSphericalConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedLargeComponentSphericalPhenomenon
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime) :
    LargeComponentSphericalPhenomenon Vector Spherical Observable Regime where
  vector := context.selectedVector
  spherical := context.selectedSpherical
  observable := context.selectedObservable
  regime := context.selectedRegime
  branch := context.selectedBranch
  observableKind := context.selectedObservableKind

/-- The selected limiting sector has an actual nonempty positive-component
vector family and does not reinterpret a finite `n` system as `n = infinity`. -/
def SelectedLargeComponentSphericalSetupAt
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime) : Prop :=
  context.validity.validAt
      (context.selectedVector, context.selectedSpherical)
        context.selectedRegime /\
    context.vectorFamilySelectedAt
        context.selectedVector context.selectedRegime /\
      context.sphericalReferenceSelectedAt
          context.selectedSpherical context.selectedRegime /\
        context.observableInScopeAt
            context.selectedObservable context.selectedVector
              context.selectedSpherical context.selectedRegime /\
          context.branchSupportsObservableAt
              context.selectedBranch context.selectedObservableKind
                context.selectedObservable context.selectedVector
                  context.selectedSpherical context.selectedRegime /\
            context.selectedInverseComponentCountValue = 0 /\
              exists componentCount,
                0 < componentCount /\
                  context.finiteComponentAdmissibleAt
                    componentCount context.selectedVector
                      context.selectedRegime

/-- This equality concerns only the selected limiting observable. It does not
say that any finite-component model equals the spherical model. -/
def SelectedLargeComponentSphericalObservableAgreementAt
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime) : Prop :=
  context.vectorLimitingObservableValueAt
      context.selectedVector context.selectedObservable
        context.selectedRegime =
    context.sphericalObservableValueAt
      context.selectedSpherical context.selectedObservable
        context.selectedRegime

def SelectedLargeComponentSphericalSourceCalculationAt
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime) : Prop :=
  context.sourceSphericalComparisonCalculatedAt
    context.selectedBranch context.selectedObservableKind
      context.selectedObservable context.selectedVector
        context.selectedSpherical context.selectedRegime

def NonvacuousLargeComponentSphericalCorrespondenceAt
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime) : Prop :=
  context.SelectedLargeComponentSphericalSetupAt /\
    context.SelectedLargeComponentSphericalObservableAgreementAt /\
      context.SelectedLargeComponentSphericalSourceCalculationAt

theorem
    selected_setup_agreement_and_calculation_realize_nonvacuous_spherical_correspondence
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime)
    (setup : context.SelectedLargeComponentSphericalSetupAt)
    (agreement : context.SelectedLargeComponentSphericalObservableAgreementAt)
    (calculation : context.SelectedLargeComponentSphericalSourceCalculationAt) :
    context.NonvacuousLargeComponentSphericalCorrespondenceAt :=
  ⟨setup, agreement, calculation⟩

theorem nonvacuous_large_component_spherical_correspondence_retains_every_component
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime)
    (realized : context.NonvacuousLargeComponentSphericalCorrespondenceAt) :
    context.SelectedLargeComponentSphericalSetupAt /\
      context.SelectedLargeComponentSphericalObservableAgreementAt /\
        context.SelectedLargeComponentSphericalSourceCalculationAt :=
  realized

theorem nonvacuous_large_component_spherical_correspondence_has_finite_family
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime)
    (realized : context.NonvacuousLargeComponentSphericalCorrespondenceAt) :
    exists componentCount,
      0 < componentCount /\
        context.finiteComponentAdmissibleAt
          componentCount context.selectedVector context.selectedRegime :=
  realized.1.2.2.2.2.2.2

def toStructuralExplanationContext
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime) :
    StructuralExplanationContext
      (LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime)
      (LargeComponentSphericalConstraint Vector Spherical Observable Regime)
      (LargeComponentSphericalPhenomenon Vector Spherical Observable Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint = candidate.selectedLargeComponentSphericalConstraint /\
        regime = candidate.selectedRegime /\
          candidate.NonvacuousLargeComponentSphericalCorrespondenceAt
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = context /\
      phenomenon = candidate.selectedLargeComponentSphericalPhenomenon /\
        regime = candidate.selectedRegime /\
          candidate.SelectedLargeComponentSphericalObservableAgreementAt

def toSourceStructuralExplanationContext
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime)
      (LargeComponentSphericalSourceConstraint
        Vector Spherical Observable Regime Derivation)
      (LargeComponentSphericalPhenomenon Vector Spherical Observable Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint =
          context.selectedLargeComponentSphericalSourceConstraint
            sourceDerivation derivationObtains /\
        regime = context.selectedRegime /\
          derivationObtains sourceDerivation /\
            context.toStructuralExplanationContext.satisfies
              candidate context.selectedLargeComponentSphericalConstraint
                regime
  phenomenonObtains := context.toStructuralExplanationContext.phenomenonObtains

def DirectStructuralLargeComponentSphericalExplanationAt
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime) : Prop :=
  context.toStructuralExplanationContext.StructurallyExplains
    context context.selectedLargeComponentSphericalPhenomenon
      context.selectedRegime

def SourceStructuralLargeComponentSphericalExplanationAt
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    |>.StructurallyExplains
      context context.selectedLargeComponentSphericalPhenomenon
        context.selectedRegime

theorem nonvacuous_large_component_spherical_correspondence_realizes_structural_explanation
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime)
    (realized : context.NonvacuousLargeComponentSphericalCorrespondenceAt) :
    context.DirectStructuralLargeComponentSphericalExplanationAt := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    context.toStructuralExplanationContext context
      context.selectedLargeComponentSphericalConstraint
        context.selectedLargeComponentSphericalPhenomenon
          context.selectedRegime
  · exact ⟨rfl, rfl, rfl, realized⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, established⟩
    exact ⟨rfl, rfl, rfl, established.2.1⟩

theorem
    source_derivation_and_nonvacuous_large_component_spherical_correspondence_realize_source_explanation
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (realized : context.NonvacuousLargeComponentSphericalCorrespondenceAt) :
    context.SourceStructuralLargeComponentSphericalExplanationAt
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    context
    (context.selectedLargeComponentSphericalSourceConstraint
      sourceDerivation derivationObtains)
    context.selectedLargeComponentSphericalPhenomenon
      context.selectedRegime
  · exact ⟨rfl, rfl, rfl, sourceRealized, rfl, rfl, rfl, realized⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime, established⟩
    exact ⟨rfl, rfl, rfl, established.2.1⟩

theorem source_structural_large_component_spherical_explanation_exposes_derivation
    (context :
      LargeComponentSphericalCorrespondenceContext
        Vector Spherical Observable Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralLargeComponentSphericalExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

namespace Countermodels

inductive PhysicalLargeComponentVectorFamily where
  | stanleyLocallyConstrainedVectorSpins
  | wegnerInfiniteComponentInteractingFlow
  | excludedFiniteOnlyModel
deriving DecidableEq, Repr

inductive PhysicalSphericalReference where
  | berlinKacGlobalConstraint
  | sphericalCriticalFixedPoint
  | excludedReference
deriving DecidableEq, Repr

inductive PhysicalSphericalObservable where
  | selectedNoncriticalFreeEnergy
  | selectedCriticalSusceptibilityExponent
  | excludedObservable
deriving DecidableEq, Repr

inductive PhysicalSphericalRegime where
  | noncriticalThermodynamicTemperature
  | exactInfiniteComponentCriticalPoint
  | excludedFiniteCriticalRegime
deriving DecidableEq, Repr

abbrev PhysicalLargeComponentSphericalContext :=
  LargeComponentSphericalCorrespondenceContext
    PhysicalLargeComponentVectorFamily PhysicalSphericalReference
      PhysicalSphericalObservable PhysicalSphericalRegime

def physicalStanleyLargeComponentSphericalContext :
    PhysicalLargeComponentSphericalContext where
  selectedVector := .stanleyLocallyConstrainedVectorSpins
  selectedSpherical := .berlinKacGlobalConstraint
  selectedObservable := .selectedNoncriticalFreeEnergy
  selectedRegime := .noncriticalThermodynamicTemperature
  selectedBranch := .noncriticalThermodynamicFreeEnergy
  selectedObservableKind := .noncriticalFreeEnergy
  selectedInverseComponentCountValue := 0
  validity.validAt := fun descriptions regime =>
    match descriptions.1, descriptions.2, regime with
    | .stanleyLocallyConstrainedVectorSpins,
        .berlinKacGlobalConstraint,
        .noncriticalThermodynamicTemperature => True
    | .wegnerInfiniteComponentInteractingFlow,
        .sphericalCriticalFixedPoint,
        .exactInfiniteComponentCriticalPoint => True
    | _, _, _ => False
  vectorLimitingObservableValueAt := fun vector observable regime =>
    match vector, observable, regime with
    | .stanleyLocallyConstrainedVectorSpins,
        .selectedNoncriticalFreeEnergy,
        .noncriticalThermodynamicTemperature => 1
    | .wegnerInfiniteComponentInteractingFlow,
        .selectedCriticalSusceptibilityExponent,
        .exactInfiniteComponentCriticalPoint => 2
    | _, _, _ => 0
  sphericalObservableValueAt := fun spherical observable regime =>
    match spherical, observable, regime with
    | .berlinKacGlobalConstraint,
        .selectedNoncriticalFreeEnergy,
        .noncriticalThermodynamicTemperature => 1
    | .sphericalCriticalFixedPoint,
        .selectedCriticalSusceptibilityExponent,
        .exactInfiniteComponentCriticalPoint => 2
    | _, _, _ => 0
  finiteComponentAdmissibleAt := fun count vector regime =>
    match vector, regime with
    | .stanleyLocallyConstrainedVectorSpins,
        .noncriticalThermodynamicTemperature => count = 3
    | .wegnerInfiniteComponentInteractingFlow,
        .exactInfiniteComponentCriticalPoint => count = 1
    | _, _ => False
  vectorFamilySelectedAt := fun vector regime =>
    match vector, regime with
    | .stanleyLocallyConstrainedVectorSpins,
        .noncriticalThermodynamicTemperature => True
    | .wegnerInfiniteComponentInteractingFlow,
        .exactInfiniteComponentCriticalPoint => True
    | _, _ => False
  sphericalReferenceSelectedAt := fun spherical regime =>
    match spherical, regime with
    | .berlinKacGlobalConstraint,
        .noncriticalThermodynamicTemperature => True
    | .sphericalCriticalFixedPoint,
        .exactInfiniteComponentCriticalPoint => True
    | _, _ => False
  observableInScopeAt := fun observable vector spherical regime =>
    match observable, vector, spherical, regime with
    | .selectedNoncriticalFreeEnergy,
        .stanleyLocallyConstrainedVectorSpins,
        .berlinKacGlobalConstraint,
        .noncriticalThermodynamicTemperature => True
    | .selectedCriticalSusceptibilityExponent,
        .wegnerInfiniteComponentInteractingFlow,
        .sphericalCriticalFixedPoint,
        .exactInfiniteComponentCriticalPoint => True
    | _, _, _, _ => False
  branchSupportsObservableAt :=
    fun branch kind observable vector spherical regime =>
      match branch, kind, observable, vector, spherical, regime with
      | .noncriticalThermodynamicFreeEnergy,
          .noncriticalFreeEnergy,
          .selectedNoncriticalFreeEnergy,
          .stanleyLocallyConstrainedVectorSpins,
          .berlinKacGlobalConstraint,
          .noncriticalThermodynamicTemperature => True
      | .infiniteComponentInteractingCriticalFixedPoint,
          .limitingCriticalSusceptibilityExponent,
          .selectedCriticalSusceptibilityExponent,
          .wegnerInfiniteComponentInteractingFlow,
          .sphericalCriticalFixedPoint,
          .exactInfiniteComponentCriticalPoint => True
      | _, _, _, _, _, _ => False
  sourceSphericalComparisonCalculatedAt :=
    fun branch kind observable vector spherical regime =>
      match branch, kind, observable, vector, spherical, regime with
      | .noncriticalThermodynamicFreeEnergy,
          .noncriticalFreeEnergy,
          .selectedNoncriticalFreeEnergy,
          .stanleyLocallyConstrainedVectorSpins,
          .berlinKacGlobalConstraint,
          .noncriticalThermodynamicTemperature => True
      | .infiniteComponentInteractingCriticalFixedPoint,
          .limitingCriticalSusceptibilityExponent,
          .selectedCriticalSusceptibilityExponent,
          .wegnerInfiniteComponentInteractingFlow,
          .sphericalCriticalFixedPoint,
          .exactInfiniteComponentCriticalPoint => True
      | _, _, _, _, _, _ => False

def physicalWegnerLargeComponentSphericalContext :
    PhysicalLargeComponentSphericalContext :=
  { physicalStanleyLargeComponentSphericalContext with
    selectedVector := .wegnerInfiniteComponentInteractingFlow
    selectedSpherical := .sphericalCriticalFixedPoint
    selectedObservable := .selectedCriticalSusceptibilityExponent
    selectedRegime := .exactInfiniteComponentCriticalPoint
    selectedBranch := .infiniteComponentInteractingCriticalFixedPoint
    selectedObservableKind := .limitingCriticalSusceptibilityExponent }

theorem physical_stanley_noncritical_spherical_correspondence_is_nonvacuous :
    physicalStanleyLargeComponentSphericalContext
      |>.NonvacuousLargeComponentSphericalCorrespondenceAt := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨3, ?_, ?_⟩⟩ <;>
      norm_num [physicalStanleyLargeComponentSphericalContext]
  · rfl
  · trivial

theorem physical_wegner_critical_spherical_correspondence_is_nonvacuous :
    physicalWegnerLargeComponentSphericalContext
      |>.NonvacuousLargeComponentSphericalCorrespondenceAt := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨1, ?_, ?_⟩⟩ <;>
      norm_num [physicalWegnerLargeComponentSphericalContext,
        physicalStanleyLargeComponentSphericalContext]
  · rfl
  · trivial

def stanleyWithCriticalFixedPointBranch :
    PhysicalLargeComponentSphericalContext :=
  { physicalStanleyLargeComponentSphericalContext with
    selectedBranch := .infiniteComponentInteractingCriticalFixedPoint }

def stanleyWithCriticalExponentKind :
    PhysicalLargeComponentSphericalContext :=
  { physicalStanleyLargeComponentSphericalContext with
    selectedObservableKind := .limitingCriticalSusceptibilityExponent }

def wegnerWithNoncriticalFreeEnergyBranch :
    PhysicalLargeComponentSphericalContext :=
  { physicalWegnerLargeComponentSphericalContext with
    selectedBranch := .noncriticalThermodynamicFreeEnergy }

def wegnerWithFiniteComponentCount :
    PhysicalLargeComponentSphericalContext :=
  { physicalWegnerLargeComponentSphericalContext with
    selectedInverseComponentCountValue := 1 }

def stanleyWithoutFiniteVectorFamily :
    PhysicalLargeComponentSphericalContext :=
  { physicalStanleyLargeComponentSphericalContext with
    finiteComponentAdmissibleAt := fun _ _ _ => False }

def wegnerWithoutSphericalSourceCalculation :
    PhysicalLargeComponentSphericalContext :=
  { physicalWegnerLargeComponentSphericalContext with
    sourceSphericalComparisonCalculatedAt := fun _ _ _ _ _ _ => False }

theorem noncritical_free_energy_is_not_infinite_component_critical_exponent :
    Not (stanleyWithCriticalFixedPointBranch
      |>.NonvacuousLargeComponentSphericalCorrespondenceAt) := by
  intro realized
  exact realized.1.2.2.2.2.1

theorem noncritical_stanley_observable_cannot_be_reclassified_as_critical_index :
    Not (stanleyWithCriticalExponentKind
      |>.NonvacuousLargeComponentSphericalCorrespondenceAt) := by
  intro realized
  exact realized.1.2.2.2.2.1

theorem infinite_component_critical_fixed_point_is_not_noncritical_free_energy :
    Not (wegnerWithNoncriticalFreeEnergyBranch
      |>.NonvacuousLargeComponentSphericalCorrespondenceAt) := by
  intro realized
  exact realized.1.2.2.2.2.1

theorem finite_component_count_does_not_realize_infinite_component_comparison :
    Not (wegnerWithFiniteComponentCount
      |>.NonvacuousLargeComponentSphericalCorrespondenceAt) := by
  intro realized
  have infinite := realized.1.2.2.2.2.2.1
  norm_num [wegnerWithFiniteComponentCount] at infinite

theorem missing_finite_vector_family_does_not_realize_spherical_correspondence :
    Not (stanleyWithoutFiniteVectorFamily
      |>.NonvacuousLargeComponentSphericalCorrespondenceAt) := by
  intro realized
  obtain ⟨_count, _positive, impossible⟩ := realized.1.2.2.2.2.2.2
  exact impossible

theorem spherical_agreement_does_not_supply_missing_original_calculation :
    Not (wegnerWithoutSphericalSourceCalculation
      |>.NonvacuousLargeComponentSphericalCorrespondenceAt) := by
  intro realized
  exact realized.2.2

inductive PhysicalLargeComponentSphericalSource where
  | stanley1968
  | wegnerHoughton1973
deriving DecidableEq, Repr

inductive PhysicalLargeComponentSphericalScopeClaim where
  | noncriticalFreeEnergyLimit
  | exactInfiniteComponentCriticalIndices
  | finiteComponentModelsExactlySpherical
  | finiteComponentCriticalIndicesConverge
  | componentAndCriticalLimitsCommute
  | allLatticeDimensionsControlled
  | perturbativeFiniteComponentValuesAreExact
deriving DecidableEq, Repr

structure PhysicalLargeComponentSphericalSourceReadout where
  source : PhysicalLargeComponentSphericalSource
  branch : LargeComponentSphericalBranch
  observableKind : LargeComponentSphericalObservableKind
  finiteComponentCountValue : Nat
  finiteSiteCountValue : Nat
  inverseComponentCountValue : Real
  temperatureValue : Real
  criticalTemperatureValue : Real
  globalSphericalSquareSumValue : Real
  firstSiteVectorSquareSumValue : Real
  secondSiteVectorSquareSumValue : Real
  finiteVectorObservableValue : Real
  limitingVectorObservableValue : Real
  sphericalObservableValue : Real
  finiteComponentCorrectionValue : Real
  normalizedLogRemainderValue : Real
  spatialDimensionValue : Real
  anomalousExponentValue : Real
  thermalEigenvalueValue : Real
  correlationLengthExponentValue : Real
  specificHeatExponentValue : Real
  susceptibilityExponentValue : Real
  orderParameterExponentValue : Real
  noncriticalSectorSelected : Bool
  criticalSectorSelected : Bool
  allFiniteComponentsExactlySpherical : Bool
  finiteComponentCriticalExponentConvergenceEstablished : Bool
  componentAndCriticalLimitInterchangeEstablished : Bool
  allLatticeDimensionsControlled : Bool
  finiteComponentPerturbationIsExact : Bool

def PhysicalStanleyNoncriticalSphericalFreeEnergyAt
    (readout : PhysicalLargeComponentSphericalSourceReadout) : Prop :=
  readout.source = .stanley1968 /\
    readout.branch = .noncriticalThermodynamicFreeEnergy /\
      readout.observableKind = .noncriticalFreeEnergy /\
        0 < readout.finiteComponentCountValue /\
          0 < readout.finiteSiteCountValue /\
            readout.inverseComponentCountValue = 0 /\
              0 < readout.temperatureValue /\
                0 < readout.criticalTemperatureValue /\
                  readout.temperatureValue ≠
                      readout.criticalTemperatureValue /\
                    readout.globalSphericalSquareSumValue =
                        (readout.finiteSiteCountValue : Real) /\
                      readout.firstSiteVectorSquareSumValue =
                          (readout.finiteComponentCountValue : Real) /\
                        readout.secondSiteVectorSquareSumValue =
                            (readout.finiteComponentCountValue : Real) /\
                          readout.finiteVectorObservableValue =
                              readout.limitingVectorObservableValue +
                                readout.finiteComponentCorrectionValue /\
                            readout.finiteComponentCorrectionValue ≠ 0 /\
                              readout.limitingVectorObservableValue =
                                  readout.sphericalObservableValue /\
                                readout.normalizedLogRemainderValue = 0 /\
                                  readout.noncriticalSectorSelected = true /\
                                    readout.criticalSectorSelected = false /\
                                      readout.allFiniteComponentsExactlySpherical =
                                          false /\
                                        readout.finiteComponentCriticalExponentConvergenceEstablished =
                                            false /\
                                          readout.componentAndCriticalLimitInterchangeEstablished =
                                            false

def PhysicalWegnerInfiniteComponentSphericalCriticalExponentsAt
    (readout : PhysicalLargeComponentSphericalSourceReadout) : Prop :=
  readout.source = .wegnerHoughton1973 /\
    readout.branch = .infiniteComponentInteractingCriticalFixedPoint /\
      readout.observableKind = .limitingCriticalSusceptibilityExponent /\
        0 < readout.finiteComponentCountValue /\
          readout.inverseComponentCountValue = 0 /\
            2 < readout.spatialDimensionValue /\
              readout.spatialDimensionValue < 4 /\
                readout.anomalousExponentValue = 0 /\
                  readout.thermalEigenvalueValue =
                      readout.spatialDimensionValue - 2 /\
                    readout.correlationLengthExponentValue =
                        1 / (readout.spatialDimensionValue - 2) /\
                      readout.specificHeatExponentValue =
                          (readout.spatialDimensionValue - 4) /
                            (readout.spatialDimensionValue - 2) /\
                        readout.susceptibilityExponentValue =
                            2 / (readout.spatialDimensionValue - 2) /\
                          readout.orderParameterExponentValue =
                              (1 / 2 : Real) /\
                            readout.limitingVectorObservableValue =
                                readout.susceptibilityExponentValue /\
                              readout.sphericalObservableValue =
                                  readout.susceptibilityExponentValue /\
                                readout.noncriticalSectorSelected = false /\
                                  readout.criticalSectorSelected = true /\
                                    readout.allFiniteComponentsExactlySpherical =
                                        false /\
                                      readout.finiteComponentCriticalExponentConvergenceEstablished =
                                          false /\
                                        readout.componentAndCriticalLimitInterchangeEstablished =
                                            false /\
                                          readout.finiteComponentPerturbationIsExact =
                                            false

noncomputable def physicalStanley1968SphericalReadout :
    PhysicalLargeComponentSphericalSourceReadout where
  source := .stanley1968
  branch := .noncriticalThermodynamicFreeEnergy
  observableKind := .noncriticalFreeEnergy
  finiteComponentCountValue := 3
  finiteSiteCountValue := 2
  inverseComponentCountValue := 0
  temperatureValue := 2
  criticalTemperatureValue := 1
  globalSphericalSquareSumValue := 2
  firstSiteVectorSquareSumValue := 3
  secondSiteVectorSquareSumValue := 3
  finiteVectorObservableValue := 3 / 2
  limitingVectorObservableValue := 1
  sphericalObservableValue := 1
  finiteComponentCorrectionValue := 1 / 2
  normalizedLogRemainderValue := 0
  spatialDimensionValue := 3
  anomalousExponentValue := 0
  thermalEigenvalueValue := 0
  correlationLengthExponentValue := 0
  specificHeatExponentValue := 0
  susceptibilityExponentValue := 0
  orderParameterExponentValue := 0
  noncriticalSectorSelected := true
  criticalSectorSelected := false
  allFiniteComponentsExactlySpherical := false
  finiteComponentCriticalExponentConvergenceEstablished := false
  componentAndCriticalLimitInterchangeEstablished := false
  allLatticeDimensionsControlled := false
  finiteComponentPerturbationIsExact := false

noncomputable def physicalWegner1973SphericalReadout :
    PhysicalLargeComponentSphericalSourceReadout where
  source := .wegnerHoughton1973
  branch := .infiniteComponentInteractingCriticalFixedPoint
  observableKind := .limitingCriticalSusceptibilityExponent
  finiteComponentCountValue := 1
  finiteSiteCountValue := 0
  inverseComponentCountValue := 0
  temperatureValue := 0
  criticalTemperatureValue := 0
  globalSphericalSquareSumValue := 0
  firstSiteVectorSquareSumValue := 0
  secondSiteVectorSquareSumValue := 0
  finiteVectorObservableValue := 3 / 2
  limitingVectorObservableValue := 2
  sphericalObservableValue := 2
  finiteComponentCorrectionValue := -(1 / 2 : Real)
  normalizedLogRemainderValue := 0
  spatialDimensionValue := 3
  anomalousExponentValue := 0
  thermalEigenvalueValue := 1
  correlationLengthExponentValue := 1
  specificHeatExponentValue := -1
  susceptibilityExponentValue := 2
  orderParameterExponentValue := 1 / 2
  noncriticalSectorSelected := false
  criticalSectorSelected := true
  allFiniteComponentsExactlySpherical := false
  finiteComponentCriticalExponentConvergenceEstablished := false
  componentAndCriticalLimitInterchangeEstablished := false
  allLatticeDimensionsControlled := false
  finiteComponentPerturbationIsExact := false

theorem physical_stanley_values_retain_local_constraints_and_noncritical_scope :
    PhysicalStanleyNoncriticalSphericalFreeEnergyAt
      physicalStanley1968SphericalReadout := by
  norm_num [PhysicalStanleyNoncriticalSphericalFreeEnergyAt,
    physicalStanley1968SphericalReadout]

theorem physical_wegner_values_retain_exact_spherical_critical_indices :
    PhysicalWegnerInfiniteComponentSphericalCriticalExponentsAt
      physicalWegner1973SphericalReadout := by
  norm_num [PhysicalWegnerInfiniteComponentSphericalCriticalExponentsAt,
    physicalWegner1973SphericalReadout]
  exact ⟨rfl, inv_one.symm, (div_one _).symm, (div_one _).symm⟩

noncomputable def stanleyWrongLocalConstraintReadout :=
  { physicalStanley1968SphericalReadout with
    secondSiteVectorSquareSumValue := 0 }

noncomputable def stanleyCriticalTemperatureReadout :=
  { physicalStanley1968SphericalReadout with
    temperatureValue := 1 }

noncomputable def stanleyNonzeroRemainderReadout :=
  { physicalStanley1968SphericalReadout with
    normalizedLogRemainderValue := 1 }

noncomputable def stanleyFalseCriticalExponentConvergenceReadout :=
  { physicalStanley1968SphericalReadout with
    finiteComponentCriticalExponentConvergenceEstablished := true }

noncomputable def stanleyFalseLimitInterchangeReadout :=
  { physicalStanley1968SphericalReadout with
    componentAndCriticalLimitInterchangeEstablished := true }

noncomputable def wegnerWrongSusceptibilityExponentReadout :=
  { physicalWegner1973SphericalReadout with
    susceptibilityExponentValue := 1 }

noncomputable def wegnerWrongThermalEigenvalueReadout :=
  { physicalWegner1973SphericalReadout with
    thermalEigenvalueValue := 2 }

noncomputable def wegnerLowerCriticalDimensionReadout :=
  { physicalWegner1973SphericalReadout with
    spatialDimensionValue := 2 }

noncomputable def wegnerUpperCriticalDimensionReadout :=
  { physicalWegner1973SphericalReadout with
    spatialDimensionValue := 4 }

noncomputable def wegnerFiniteComponentReadout :=
  { physicalWegner1973SphericalReadout with
    inverseComponentCountValue := 1 }

noncomputable def wegnerFalseFiniteCriticalConvergenceReadout :=
  { physicalWegner1973SphericalReadout with
    finiteComponentCriticalExponentConvergenceEstablished := true }

noncomputable def wegnerFalseExactFinitePerturbationReadout :=
  { physicalWegner1973SphericalReadout with
    finiteComponentPerturbationIsExact := true }

theorem
    spherical_source_constraint_exponent_dimension_and_limit_mutations_are_rejected :
    Not (PhysicalStanleyNoncriticalSphericalFreeEnergyAt
        stanleyWrongLocalConstraintReadout) /\
      Not (PhysicalStanleyNoncriticalSphericalFreeEnergyAt
          stanleyCriticalTemperatureReadout) /\
        Not (PhysicalStanleyNoncriticalSphericalFreeEnergyAt
            stanleyNonzeroRemainderReadout) /\
          Not (PhysicalStanleyNoncriticalSphericalFreeEnergyAt
              stanleyFalseCriticalExponentConvergenceReadout) /\
            Not (PhysicalStanleyNoncriticalSphericalFreeEnergyAt
                stanleyFalseLimitInterchangeReadout) /\
              Not (PhysicalWegnerInfiniteComponentSphericalCriticalExponentsAt
                  wegnerWrongSusceptibilityExponentReadout) /\
                Not (PhysicalWegnerInfiniteComponentSphericalCriticalExponentsAt
                    wegnerWrongThermalEigenvalueReadout) /\
                  Not (PhysicalWegnerInfiniteComponentSphericalCriticalExponentsAt
                      wegnerLowerCriticalDimensionReadout) /\
                    Not (PhysicalWegnerInfiniteComponentSphericalCriticalExponentsAt
                        wegnerUpperCriticalDimensionReadout) /\
                      Not (PhysicalWegnerInfiniteComponentSphericalCriticalExponentsAt
                          wegnerFiniteComponentReadout) /\
                        Not (PhysicalWegnerInfiniteComponentSphericalCriticalExponentsAt
                            wegnerFalseFiniteCriticalConvergenceReadout) /\
                          Not (PhysicalWegnerInfiniteComponentSphericalCriticalExponentsAt
                            wegnerFalseExactFinitePerturbationReadout) := by
  norm_num [PhysicalStanleyNoncriticalSphericalFreeEnergyAt,
    PhysicalWegnerInfiniteComponentSphericalCriticalExponentsAt,
    stanleyWrongLocalConstraintReadout,
    stanleyCriticalTemperatureReadout,
    stanleyNonzeroRemainderReadout,
    stanleyFalseCriticalExponentConvergenceReadout,
    stanleyFalseLimitInterchangeReadout,
    wegnerWrongSusceptibilityExponentReadout,
    wegnerWrongThermalEigenvalueReadout,
    wegnerLowerCriticalDimensionReadout,
    wegnerUpperCriticalDimensionReadout,
    wegnerFiniteComponentReadout,
    wegnerFalseFiniteCriticalConvergenceReadout,
    wegnerFalseExactFinitePerturbationReadout,
    physicalStanley1968SphericalReadout,
    physicalWegner1973SphericalReadout]
  intro impossible _ _ _
  have unequal : (2 : Real) ≠ 1 := by norm_num
  exact unequal impossible

def physicalLargeComponentSphericalEstablishment :
    EstablishmentStatusContext
      PhysicalLargeComponentSphericalScopeClaim
        PhysicalLargeComponentSphericalSource where
  establishedAt := fun claim source =>
    match claim, source with
    | .noncriticalFreeEnergyLimit, .stanley1968 => True
    | .exactInfiniteComponentCriticalIndices, .wegnerHoughton1973 => True
    | _, _ => False

theorem large_component_spherical_source_overclaims_remain_unestablished :
    Not (physicalLargeComponentSphericalEstablishment.establishedAt
        .finiteComponentModelsExactlySpherical .stanley1968) /\
      Not (physicalLargeComponentSphericalEstablishment.establishedAt
          .finiteComponentCriticalIndicesConverge .stanley1968) /\
        Not (physicalLargeComponentSphericalEstablishment.establishedAt
            .componentAndCriticalLimitsCommute .stanley1968) /\
          Not (physicalLargeComponentSphericalEstablishment.establishedAt
              .finiteComponentCriticalIndicesConverge .wegnerHoughton1973) /\
            Not (physicalLargeComponentSphericalEstablishment.establishedAt
              .perturbativeFiniteComponentValuesAreExact
                .wegnerHoughton1973) := by
  simp [physicalLargeComponentSphericalEstablishment]

inductive MissingLargeComponentSphericalSourceDerivation where
  | absent

def missingLargeComponentSphericalSourceDerivationObtains :
    MissingLargeComponentSphericalSourceDerivation -> Prop :=
  fun _ => False

theorem
    completed_spherical_correspondence_without_derivation_has_no_source_explanation :
    (physicalWegnerLargeComponentSphericalContext
        |>.NonvacuousLargeComponentSphericalCorrespondenceAt) /\
      (physicalWegnerLargeComponentSphericalContext
          |>.DirectStructuralLargeComponentSphericalExplanationAt) /\
        Not (physicalWegnerLargeComponentSphericalContext
            |>.SourceStructuralLargeComponentSphericalExplanationAt
              .absent missingLargeComponentSphericalSourceDerivationObtains) := by
  have realized := physical_wegner_critical_spherical_correspondence_is_nonvacuous
  refine ⟨realized,
    physicalWegnerLargeComponentSphericalContext
      |>.nonvacuous_large_component_spherical_correspondence_realizes_structural_explanation
        realized,
    ?_⟩
  intro explanation
  exact
    physicalWegnerLargeComponentSphericalContext
      |>.source_structural_large_component_spherical_explanation_exposes_derivation
        explanation

theorem
    spherical_sources_distinguish_stanley_noncritical_constraints_wegner_critical_indices_and_open_limit_orders :
    PhysicalStanleyNoncriticalSphericalFreeEnergyAt
        physicalStanley1968SphericalReadout /\
      PhysicalWegnerInfiniteComponentSphericalCriticalExponentsAt
          physicalWegner1973SphericalReadout /\
        (physicalStanleyLargeComponentSphericalContext
            |>.NonvacuousLargeComponentSphericalCorrespondenceAt) /\
          (physicalWegnerLargeComponentSphericalContext
              |>.NonvacuousLargeComponentSphericalCorrespondenceAt) /\
            Not (PhysicalStanleyNoncriticalSphericalFreeEnergyAt
                stanleyWrongLocalConstraintReadout) /\
              Not (PhysicalStanleyNoncriticalSphericalFreeEnergyAt
                  stanleyFalseCriticalExponentConvergenceReadout) /\
                Not (PhysicalWegnerInfiniteComponentSphericalCriticalExponentsAt
                    wegnerWrongSusceptibilityExponentReadout) /\
                  Not (PhysicalWegnerInfiniteComponentSphericalCriticalExponentsAt
                      wegnerFiniteComponentReadout) /\
                    Not (physicalLargeComponentSphericalEstablishment.establishedAt
                        .componentAndCriticalLimitsCommute .stanley1968) /\
                      Not (physicalLargeComponentSphericalEstablishment.establishedAt
                        .finiteComponentCriticalIndicesConverge
                          .wegnerHoughton1973) := by
  obtain ⟨wrongConstraint, _criticalTemperature, _remainder,
      falseCriticalConvergence, _falseInterchange,
      wrongSusceptibility, _wrongThermal, _lowerDimension,
      _upperDimension, finiteComponent,
      _falseWegnerCriticalConvergence, _falseExactPerturbation⟩ :=
    spherical_source_constraint_exponent_dimension_and_limit_mutations_are_rejected
  obtain ⟨_finiteStanley, _stanleyCritical, noInterchange,
      noWegnerCriticalConvergence, _noExactPerturbation⟩ :=
    large_component_spherical_source_overclaims_remain_unestablished
  exact
    ⟨physical_stanley_values_retain_local_constraints_and_noncritical_scope,
      physical_wegner_values_retain_exact_spherical_critical_indices,
      physical_stanley_noncritical_spherical_correspondence_is_nonvacuous,
      physical_wegner_critical_spherical_correspondence_is_nonvacuous,
      wrongConstraint, falseCriticalConvergence, wrongSusceptibility,
      finiteComponent, noInterchange, noWegnerCriticalConvergence⟩

end Countermodels

end LargeComponentSphericalCorrespondenceContext

end PhysicsLogic.Framework
