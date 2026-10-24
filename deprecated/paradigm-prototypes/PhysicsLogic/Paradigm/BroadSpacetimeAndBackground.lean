/-!
# Deprecated Broad Spacetime and Background Context

This executable archive preserves the former context combining law-form
covariance, physical background structure, and source response. The active
module now separates those exact contracts.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.SpacetimeAndBackground

universe uSpacetime uRegion

structure LocalGeometryContext
    (Spacetime : Type uSpacetime) (Region : Type uRegion) where
  regionIn : Region → Spacetime → Prop
  locallyInertial : Region → Spacetime → Prop
  curvatureDetected : Region → Spacetime → Prop

variable
  {Spacetime : Type uSpacetime} {Region : Type uRegion}

def LocalGeometryContext.LocallyInertialEverywhere
    (context : LocalGeometryContext Spacetime Region)
    (spacetime : Spacetime) : Prop :=
  ∀ region,
    context.regionIn region spacetime →
      context.locallyInertial region spacetime

def LocalGeometryContext.GloballyFlat
    (context : LocalGeometryContext Spacetime Region)
    (spacetime : Spacetime) : Prop :=
  ∀ region,
    context.regionIn region spacetime →
      ¬context.curvatureDetected region spacetime

def LocalGeometryContext.HasGlobalCurvature
    (context : LocalGeometryContext Spacetime Region)
    (spacetime : Spacetime) : Prop :=
  ∃ region,
    context.regionIn region spacetime ∧
      context.curvatureDetected region spacetime

theorem global_flatness_excludes_detected_curvature
    (context : LocalGeometryContext Spacetime Region)
    (spacetime : Spacetime)
    (flat : context.GloballyFlat spacetime) :
    ¬context.HasGlobalCurvature spacetime := by
  intro curved
  obtain ⟨region, inSpacetime, curvature⟩ := curved
  exact flat region inSpacetime curvature

universe uStructure uSource uModel uDescription uReexpression

structure BackgroundContext
    (Structure : Type uStructure) (Source : Type uSource)
    (Model : Type uModel) (Description : Type uDescription)
    (Reexpression : Type uReexpression) where
  admissibleReexpression : Reexpression → Prop
  reexpresses :
    Reexpression → Description → Description → Prop
  lawSatisfied : Description → Prop
  physicalStructure : Structure → Prop
  dynamicallyRelevant : Structure → Prop
  fixedIndependentlyOfSource : Structure → Prop
  governedByFieldEquation : Structure → Model → Prop
  sourcePresent : Source → Model → Prop
  sourceChangesStructure :
    Source → Structure → Model → Model → Prop

variable
  {Structure : Type uStructure} {Source : Type uSource}
  {Model : Type uModel} {Description : Type uDescription}
  {Reexpression : Type uReexpression}

def BackgroundContext.LawFormCovariant
    (context :
      BackgroundContext
        Structure Source Model Description Reexpression) : Prop :=
  ∀ reexpression first second,
    context.admissibleReexpression reexpression →
      context.reexpresses reexpression first second →
        (context.lawSatisfied first ↔
          context.lawSatisfied second)

def BackgroundContext.FixedPhysicalBackground
    (context :
      BackgroundContext
        Structure Source Model Description Reexpression)
    (candidate : Structure) : Prop :=
  context.physicalStructure candidate ∧
    context.dynamicallyRelevant candidate ∧
      context.fixedIndependentlyOfSource candidate

def BackgroundContext.DynamicalStructureIn
    (context :
      BackgroundContext
        Structure Source Model Description Reexpression)
    (candidate : Structure) (model : Model) : Prop :=
  context.physicalStructure candidate ∧
    context.dynamicallyRelevant candidate ∧
      context.governedByFieldEquation candidate model ∧
        ¬context.fixedIndependentlyOfSource candidate

def BackgroundContext.NoFixedPhysicalBackground
    (context :
      BackgroundContext
        Structure Source Model Description Reexpression) : Prop :=
  ∀ candidate,
    context.physicalStructure candidate →
      context.dynamicallyRelevant candidate →
        ¬context.fixedIndependentlyOfSource candidate

def BackgroundContext.HasDynamicalStructure
    (context :
      BackgroundContext
        Structure Source Model Description Reexpression) : Prop :=
  ∃ candidate model, context.DynamicalStructureIn candidate model

def BackgroundContext.BackgroundIndependent
    (context :
      BackgroundContext
        Structure Source Model Description Reexpression) : Prop :=
  context.HasDynamicalStructure ∧
    context.NoFixedPhysicalBackground

def BackgroundContext.SourceResponseBridge
    (context :
      BackgroundContext
        Structure Source Model Description Reexpression) : Prop :=
  ∀ source candidate model,
    context.sourcePresent source model →
      context.governedByFieldEquation candidate model →
        ∃ changedModel,
          context.sourceChangesStructure
            source candidate model changedModel

theorem background_independence_excludes_fixed_physical_background
    (context :
      BackgroundContext
        Structure Source Model Description Reexpression)
    (independent : context.BackgroundIndependent)
    (candidate : Structure) :
    ¬context.FixedPhysicalBackground candidate := by
  intro fixed
  exact independent.2 candidate fixed.1 fixed.2.1 fixed.2.2

theorem background_independence_has_a_dynamical_witness
    (context :
      BackgroundContext
        Structure Source Model Description Reexpression)
    (independent : context.BackgroundIndependent) :
    ∃ candidate model,
      context.DynamicalStructureIn candidate model :=
  independent.1

theorem sourced_dynamical_structure_responds_through_field_bridge
    (context :
      BackgroundContext
        Structure Source Model Description Reexpression)
    (source : Source) (candidate : Structure) (model : Model)
    (dynamical : context.DynamicalStructureIn candidate model)
    (sourcePresent : context.sourcePresent source model)
    (bridge : context.SourceResponseBridge) :
    ∃ changedModel,
      context.sourceChangesStructure
        source candidate model changedModel :=
  bridge source candidate model sourcePresent dynamical.2.2.1

namespace Countermodels

inductive TestRegion where
  | ordinary
  | curved
deriving DecidableEq

def locallyInertialCurvedSpacetime :
    LocalGeometryContext Unit TestRegion where
  regionIn := fun _ _ => True
  locallyInertial := fun _ _ => True
  curvatureDetected := fun region _ => region = .curved

theorem every_region_is_locally_inertial :
    locallyInertialCurvedSpacetime.LocallyInertialEverywhere () := by
  intro region inSpacetime
  trivial

theorem locally_inertial_behavior_does_not_imply_global_flatness :
    locallyInertialCurvedSpacetime.LocallyInertialEverywhere () ∧
      locallyInertialCurvedSpacetime.HasGlobalCurvature () := by
  exact
    ⟨every_region_is_locally_inertial,
      ⟨.curved, trivial, rfl⟩⟩

inductive TestStructure where
  | flatMetric
  | dynamicalMetric
deriving DecidableEq

inductive TestModel where
  | empty
  | sourced
deriving DecidableEq

def covariantFixedBackground :
    BackgroundContext TestStructure Unit TestModel Unit Unit where
  admissibleReexpression := fun _ => True
  reexpresses := fun _ _ _ => True
  lawSatisfied := fun _ => True
  physicalStructure := fun candidate =>
    candidate = .flatMetric
  dynamicallyRelevant := fun candidate =>
    candidate = .flatMetric
  fixedIndependentlyOfSource := fun candidate =>
    candidate = .flatMetric
  governedByFieldEquation := fun _ _ => False
  sourcePresent := fun _ _ => False
  sourceChangesStructure := fun _ _ _ _ => False

theorem covariant_law_form_does_not_imply_background_independence :
    covariantFixedBackground.LawFormCovariant ∧
      covariantFixedBackground.FixedPhysicalBackground
        .flatMetric ∧
      ¬covariantFixedBackground.BackgroundIndependent := by
  refine ⟨?_, ⟨rfl, rfl, rfl⟩, ?_⟩
  · intro reexpression first second admissible reexpresses
    exact ⟨fun _ => trivial, fun _ => trivial⟩
  intro independent
  exact independent.2 .flatMetric rfl rfl rfl

def sourceResponsiveGeometry :
    BackgroundContext TestStructure Unit TestModel Unit Unit where
  admissibleReexpression := fun _ => True
  reexpresses := fun _ _ _ => True
  lawSatisfied := fun _ => True
  physicalStructure := fun candidate =>
    candidate = .dynamicalMetric
  dynamicallyRelevant := fun candidate =>
    candidate = .dynamicalMetric
  fixedIndependentlyOfSource := fun _ => False
  governedByFieldEquation := fun candidate model =>
    candidate = .dynamicalMetric ∧ model = .sourced
  sourcePresent := fun _ model => model = .sourced
  sourceChangesStructure := fun _ candidate initial final =>
    candidate = .dynamicalMetric ∧
      initial = .sourced ∧ final = .empty

theorem dynamical_metric_in_sourced_model :
    sourceResponsiveGeometry.DynamicalStructureIn
      .dynamicalMetric .sourced :=
  ⟨rfl, rfl, ⟨rfl, rfl⟩, id⟩

theorem source_responsive_geometry_is_background_independent :
    sourceResponsiveGeometry.BackgroundIndependent := by
  constructor
  · exact ⟨.dynamicalMetric, .sourced,
      dynamical_metric_in_sourced_model⟩
  · intro candidate physical relevant fixed
    exact fixed

theorem source_responsive_geometry_bridge :
    sourceResponsiveGeometry.SourceResponseBridge := by
  intro source candidate model present governed
  refine ⟨.empty, governed.1, present, rfl⟩

theorem sourced_metric_has_explicit_dynamical_response :
    ∃ changedModel,
      sourceResponsiveGeometry.sourceChangesStructure
        () .dynamicalMetric .sourced changedModel :=
  sourced_dynamical_structure_responds_through_field_bridge
    sourceResponsiveGeometry () .dynamicalMetric .sourced
      dynamical_metric_in_sourced_model rfl
      source_responsive_geometry_bridge

def noDeclaredPhysicalStructure :
    BackgroundContext TestStructure Unit TestModel Unit Unit where
  admissibleReexpression := fun _ => True
  reexpresses := fun _ _ _ => True
  lawSatisfied := fun _ => True
  physicalStructure := fun _ => False
  dynamicallyRelevant := fun _ => False
  fixedIndependentlyOfSource := fun _ => False
  governedByFieldEquation := fun _ _ => False
  sourcePresent := fun _ _ => False
  sourceChangesStructure := fun _ _ _ _ => False

theorem empty_context_has_no_fixed_physical_background :
    noDeclaredPhysicalStructure.NoFixedPhysicalBackground := by
  intro candidate physical
  exact False.elim physical

theorem empty_context_has_no_dynamical_structure :
    ¬noDeclaredPhysicalStructure.HasDynamicalStructure := by
  rintro ⟨candidate, model, physical, _relevant, _governed, _notFixed⟩
  exact physical

theorem absence_of_fixed_background_without_a_dynamical_witness_is_not_background_independence :
    noDeclaredPhysicalStructure.NoFixedPhysicalBackground ∧
      ¬noDeclaredPhysicalStructure.BackgroundIndependent := by
  constructor
  · exact empty_context_has_no_fixed_physical_background
  · intro independent
    exact empty_context_has_no_dynamical_structure independent.1

def mixedFixedAndDynamicalStructure :
    BackgroundContext TestStructure Unit TestModel Unit Unit where
  admissibleReexpression := fun _ => True
  reexpresses := fun _ _ _ => True
  lawSatisfied := fun _ => True
  physicalStructure := fun _ => True
  dynamicallyRelevant := fun _ => True
  fixedIndependentlyOfSource := fun candidate =>
    candidate = .flatMetric
  governedByFieldEquation := fun candidate model =>
    candidate = .dynamicalMetric ∧ model = .sourced
  sourcePresent := fun _ model => model = .sourced
  sourceChangesStructure := fun _ candidate initial final =>
    candidate = .dynamicalMetric ∧
      initial = .sourced ∧ final = .empty

theorem mixed_context_has_dynamical_metric :
    mixedFixedAndDynamicalStructure.DynamicalStructureIn
      .dynamicalMetric .sourced := by
  refine ⟨trivial, trivial, ⟨rfl, rfl⟩, ?_⟩
  intro fixed
  cases fixed

theorem mixed_context_has_fixed_flat_metric :
    mixedFixedAndDynamicalStructure.FixedPhysicalBackground
      .flatMetric :=
  ⟨trivial, trivial, rfl⟩

theorem dynamical_structure_does_not_imply_background_independence :
    mixedFixedAndDynamicalStructure.DynamicalStructureIn
        .dynamicalMetric .sourced ∧
      mixedFixedAndDynamicalStructure.FixedPhysicalBackground
        .flatMetric ∧
      ¬mixedFixedAndDynamicalStructure.BackgroundIndependent := by
  refine ⟨mixed_context_has_dynamical_metric,
    mixed_context_has_fixed_flat_metric, ?_⟩
  intro independent
  exact
    (background_independence_excludes_fixed_physical_background
      mixedFixedAndDynamicalStructure independent .flatMetric)
      mixed_context_has_fixed_flat_metric

end Countermodels

end PhysicsLogic.Paradigm.SpacetimeAndBackground
