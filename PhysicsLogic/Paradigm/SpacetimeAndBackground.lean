import PhysicsLogic.Philosophy.Covariance

/-!
# Local Spacetime Structure and Background Dependence

Local inertial descriptions do not imply global flatness. Physical background
structure, law-form covariance, and source response are independent exact
contracts. Background independence requires a witnessed dynamical physical
structure as well as the absence of any fixed dynamically relevant physical
candidate.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.SpacetimeAndBackground

open PhysicsLogic.Philosophy.Covariance

universe uSpacetime uRegion

structure LocalGeometryContext
    (Spacetime : Type uSpacetime) (Region : Type uRegion) where
  regionIn : Region -> Spacetime -> Prop
  locallyInertial : Region -> Spacetime -> Prop
  curvatureDetected : Region -> Spacetime -> Prop

variable
  {Spacetime : Type uSpacetime} {Region : Type uRegion}

def LocalGeometryContext.LocallyInertialEverywhere
    (context : LocalGeometryContext Spacetime Region)
    (spacetime : Spacetime) : Prop :=
  forall region,
    context.regionIn region spacetime ->
      context.locallyInertial region spacetime

def LocalGeometryContext.GloballyFlat
    (context : LocalGeometryContext Spacetime Region)
    (spacetime : Spacetime) : Prop :=
  forall region,
    context.regionIn region spacetime ->
      ¬context.curvatureDetected region spacetime

def LocalGeometryContext.HasGlobalCurvature
    (context : LocalGeometryContext Spacetime Region)
    (spacetime : Spacetime) : Prop :=
  exists region,
    context.regionIn region spacetime /\
      context.curvatureDetected region spacetime

theorem global_flatness_excludes_detected_curvature
    (context : LocalGeometryContext Spacetime Region)
    (spacetime : Spacetime)
    (flat : context.GloballyFlat spacetime) :
    ¬context.HasGlobalCurvature spacetime := by
  intro curved
  obtain ⟨region, inSpacetime, curvature⟩ := curved
  exact flat region inSpacetime curvature

universe uStructure uSource uModel

/-- Exact physical and dynamical status of candidate background structures. -/
structure BackgroundStructureContext
    (Structure : Type uStructure) (Model : Type uModel) where
  physicalStructure : Structure -> Prop
  dynamicallyRelevant : Structure -> Prop
  fixedIndependentlyOfSource : Structure -> Prop
  governedByFieldEquation : Structure -> Model -> Prop

/-- Source response extends background structure without adding covariance. -/
structure SourceResponseContext
    (Structure : Type uStructure) (Source : Type uSource)
    (Model : Type uModel) extends
      BackgroundStructureContext Structure Model where
  sourcePresent : Source -> Model -> Prop
  sourceChangesStructure :
    Source -> Structure -> Model -> Model -> Prop

variable
  {Structure : Type uStructure} {Source : Type uSource}
  {Model : Type uModel}

def BackgroundStructureContext.FixedPhysicalBackground
    (context : BackgroundStructureContext Structure Model)
    (candidate : Structure) : Prop :=
  context.physicalStructure candidate /\
    context.dynamicallyRelevant candidate /\
      context.fixedIndependentlyOfSource candidate

def BackgroundStructureContext.DynamicalStructureIn
    (context : BackgroundStructureContext Structure Model)
    (candidate : Structure) (model : Model) : Prop :=
  context.physicalStructure candidate /\
    context.dynamicallyRelevant candidate /\
      context.governedByFieldEquation candidate model /\
        ¬context.fixedIndependentlyOfSource candidate

def BackgroundStructureContext.NoFixedPhysicalBackground
    (context : BackgroundStructureContext Structure Model) : Prop :=
  forall candidate,
    context.physicalStructure candidate ->
      context.dynamicallyRelevant candidate ->
        ¬context.fixedIndependentlyOfSource candidate

def BackgroundStructureContext.HasDynamicalStructure
    (context : BackgroundStructureContext Structure Model) : Prop :=
  exists candidate model, context.DynamicalStructureIn candidate model

def BackgroundStructureContext.BackgroundIndependent
    (context : BackgroundStructureContext Structure Model) : Prop :=
  context.HasDynamicalStructure /\
    context.NoFixedPhysicalBackground

def SourceResponseContext.SourceResponseBridge
    (context : SourceResponseContext Structure Source Model) : Prop :=
  forall source candidate model,
    context.sourcePresent source model ->
      context.governedByFieldEquation candidate model ->
        exists changedModel,
          context.sourceChangesStructure
            source candidate model changedModel

theorem background_independence_excludes_fixed_physical_background
    (context : BackgroundStructureContext Structure Model)
    (independent : context.BackgroundIndependent)
    (candidate : Structure) :
    ¬context.FixedPhysicalBackground candidate := by
  intro fixed
  exact independent.2 candidate fixed.1 fixed.2.1 fixed.2.2

theorem background_independence_has_a_dynamical_witness
    (context : BackgroundStructureContext Structure Model)
    (independent : context.BackgroundIndependent) :
    exists candidate model,
      context.DynamicalStructureIn candidate model :=
  independent.1

theorem sourced_dynamical_structure_responds_through_field_bridge
    (context : SourceResponseContext Structure Source Model)
    (source : Source) (candidate : Structure) (model : Model)
    (dynamical : context.DynamicalStructureIn candidate model)
    (sourcePresent : context.sourcePresent source model)
    (bridge : context.SourceResponseBridge) :
    exists changedModel,
      context.sourceChangesStructure
        source candidate model changedModel :=
  bridge source candidate model sourcePresent dynamical.2.2.1

namespace Countermodels

inductive TestRegion where
  | ordinary
  | curved
  | control
deriving DecidableEq

inductive TestSpacetime where
  | selected
  | flat
  | control
deriving DecidableEq

def locallyInertialCurvedSpacetime :
    LocalGeometryContext TestSpacetime TestRegion where
  regionIn
    | .ordinary, .selected => True
    | .curved, .selected => True
    | .ordinary, .flat => True
    | .control, .control => True
    | _, _ => False
  locallyInertial
    | .ordinary, .selected => True
    | .curved, .selected => True
    | .ordinary, .flat => True
    | .control, .control => True
    | _, _ => False
  curvatureDetected
    | .curved, .selected => True
    | _, _ => False

theorem every_region_is_locally_inertial :
    locallyInertialCurvedSpacetime.LocallyInertialEverywhere .selected := by
  intro region inSpacetime
  cases region <;> exact inSpacetime

theorem locally_inertial_behavior_does_not_imply_global_flatness :
    locallyInertialCurvedSpacetime.LocallyInertialEverywhere .selected /\
      locallyInertialCurvedSpacetime.HasGlobalCurvature .selected :=
  ⟨every_region_is_locally_inertial, ⟨.curved, trivial, trivial⟩⟩

theorem local_geometry_distinguishes_spacetimes_regions_curvature_and_controls :
    locallyInertialCurvedSpacetime.regionIn .ordinary .selected /\
      locallyInertialCurvedSpacetime.regionIn .curved .selected /\
      ¬locallyInertialCurvedSpacetime.regionIn .curved .flat /\
      locallyInertialCurvedSpacetime.curvatureDetected .curved .selected /\
      ¬locallyInertialCurvedSpacetime.curvatureDetected .ordinary .flat /\
      locallyInertialCurvedSpacetime.GloballyFlat .flat /\
      locallyInertialCurvedSpacetime.regionIn .control .control /\
      locallyInertialCurvedSpacetime.locallyInertial .control .control := by
  refine ⟨trivial, trivial, id, trivial, id, ?_, trivial, trivial⟩
  intro region contained curvature
  cases region <;> exact curvature

inductive TestStructure where
  | flatMetric
  | dynamicalMetric
  | controlStructure
  | excluded
deriving DecidableEq

inductive TestModel where
  | empty
  | sourced
  | control
deriving DecidableEq

inductive CoordinateDescription where
  | first
  | second
  | control
deriving DecidableEq

inductive CoordinateTransformation where
  | coordinateChange
  | excludedChange
  | controlChange
deriving DecidableEq

inductive TestLaw where
  | selected
  | control
deriving DecidableEq

inductive TestSource where
  | selected
  | control
deriving DecidableEq

def covariantLaw :
    LawCovarianceContext
      CoordinateDescription CoordinateTransformation TestLaw where
  admissibleReexpression
    | .coordinateChange => True
    | .controlChange => True
    | .excludedChange => False
  reexpresses
    | .coordinateChange, .first, .second => True
    | .coordinateChange, .second, .first => True
    | .controlChange, .control, .control => True
    | _, _, _ => False
  lawSatisfied
    | .selected, .first => True
    | .selected, .second => True
    | .control, .control => True
    | _, _ => False

def fixedBackground :
    BackgroundStructureContext TestStructure TestModel where
  physicalStructure := fun candidate => candidate = .flatMetric
  dynamicallyRelevant := fun candidate => candidate = .flatMetric
  fixedIndependentlyOfSource := fun candidate => candidate = .flatMetric
  governedByFieldEquation := fun _ _ => False

theorem covariant_law_form_does_not_imply_background_independence :
    covariantLaw.LawCovariant .selected /\
      fixedBackground.FixedPhysicalBackground .flatMetric /\
        ¬fixedBackground.BackgroundIndependent := by
  refine ⟨?_, ⟨rfl, rfl, rfl⟩, ?_⟩
  · intro reexpression leftDescription rightDescription admissible reexpresses
    cases reexpression <;> cases leftDescription <;> cases rightDescription <;>
      simp [covariantLaw] at admissible reexpresses ⊢
  · intro independent
    exact independent.2 .flatMetric rfl rfl rfl

theorem law_covariance_does_not_supply_a_field_equation :
    covariantLaw.LawCovariant .selected /\
      ¬(exists candidate model,
        fixedBackground.governedByFieldEquation candidate model) := by
  constructor
  · exact covariant_law_form_does_not_imply_background_independence.1
  · simp [fixedBackground]

theorem law_covariance_retains_distinct_coordinate_changes_and_control_law :
    covariantLaw.admissibleReexpression .coordinateChange /\
      ¬covariantLaw.admissibleReexpression .excludedChange /\
      covariantLaw.reexpresses .coordinateChange .first .second /\
      ¬covariantLaw.reexpresses .coordinateChange .first .control /\
      covariantLaw.lawSatisfied .selected .first /\
      covariantLaw.lawSatisfied .selected .second /\
      ¬covariantLaw.lawSatisfied .selected .control /\
      covariantLaw.admissibleReexpression .controlChange /\
      covariantLaw.reexpresses .controlChange .control .control /\
      covariantLaw.lawSatisfied .control .control := by
  simp [covariantLaw]

def sourceResponsiveGeometry :
    SourceResponseContext TestStructure TestSource TestModel where
  physicalStructure := fun candidate =>
    candidate = .dynamicalMetric ∨ candidate = .controlStructure
  dynamicallyRelevant := fun candidate =>
    candidate = .dynamicalMetric ∨ candidate = .controlStructure
  fixedIndependentlyOfSource := fun candidate => candidate = .flatMetric
  governedByFieldEquation := fun candidate model =>
    (candidate = .dynamicalMetric /\ model = .sourced) ∨
      (candidate = .controlStructure /\ model = .control)
  sourcePresent := fun source model =>
    (source = .selected /\ model = .sourced) ∨
      (source = .control /\ model = .control)
  sourceChangesStructure := fun source candidate initial final =>
    (source = .selected /\ candidate = .dynamicalMetric /\
      initial = .sourced /\ final = .empty) ∨
      (source = .control /\ candidate = .controlStructure /\
        initial = .control /\ final = .control)

theorem dynamical_metric_in_sourced_model :
    sourceResponsiveGeometry.DynamicalStructureIn
      .dynamicalMetric .sourced :=
  ⟨Or.inl rfl, Or.inl rfl, Or.inl ⟨rfl, rfl⟩,
    fun fixed => TestStructure.noConfusion fixed⟩

theorem source_responsive_geometry_is_background_independent :
    sourceResponsiveGeometry.BackgroundIndependent := by
  constructor
  · exact ⟨.dynamicalMetric, .sourced,
      dynamical_metric_in_sourced_model⟩
  · intro candidate physical relevant fixed
    rcases physical with dynamic | control
    · exact TestStructure.noConfusion (dynamic.symm.trans fixed)
    · exact TestStructure.noConfusion (control.symm.trans fixed)

theorem source_responsive_geometry_bridge :
    sourceResponsiveGeometry.SourceResponseBridge := by
  intro source candidate model present governed
  rcases present with selected | control
  · rcases selected with ⟨rfl, rfl⟩
    rcases governed with dynamic | wrongModel
    · rcases dynamic with ⟨rfl, _⟩
      exact ⟨.empty, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact False.elim (TestModel.noConfusion wrongModel.2)
  · rcases control with ⟨rfl, rfl⟩
    rcases governed with wrongModel | dynamic
    · exact False.elim (TestModel.noConfusion wrongModel.2)
    · rcases dynamic with ⟨rfl, _⟩
      exact ⟨.control, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

theorem sourced_metric_has_explicit_dynamical_response :
    exists changedModel,
      sourceResponsiveGeometry.sourceChangesStructure
        .selected .dynamicalMetric .sourced changedModel :=
  sourced_dynamical_structure_responds_through_field_bridge
    sourceResponsiveGeometry .selected .dynamicalMetric .sourced
      dynamical_metric_in_sourced_model (Or.inl ⟨rfl, rfl⟩)
      source_responsive_geometry_bridge

theorem sourced_geometry_distinguishes_sources_structures_models_and_controls :
    sourceResponsiveGeometry.physicalStructure .dynamicalMetric /\
      sourceResponsiveGeometry.physicalStructure .controlStructure /\
      ¬sourceResponsiveGeometry.physicalStructure .flatMetric /\
      sourceResponsiveGeometry.governedByFieldEquation
        .dynamicalMetric .sourced /\
      ¬sourceResponsiveGeometry.governedByFieldEquation
        .dynamicalMetric .control /\
      sourceResponsiveGeometry.sourcePresent .selected .sourced /\
      sourceResponsiveGeometry.sourceChangesStructure
        .selected .dynamicalMetric .sourced .empty /\
      sourceResponsiveGeometry.governedByFieldEquation
        .controlStructure .control /\
      sourceResponsiveGeometry.sourcePresent .control .control /\
      sourceResponsiveGeometry.sourceChangesStructure
        .control .controlStructure .control .control := by
  simp [sourceResponsiveGeometry]

def noDeclaredPhysicalStructure :
    BackgroundStructureContext TestStructure TestModel where
  physicalStructure := fun _ => False
  dynamicallyRelevant := fun candidate => candidate = .controlStructure
  fixedIndependentlyOfSource := fun candidate => candidate = .flatMetric
  governedByFieldEquation := fun candidate model =>
    candidate = .controlStructure /\ model = .control

theorem empty_context_has_no_fixed_physical_background :
    noDeclaredPhysicalStructure.NoFixedPhysicalBackground := by
  intro candidate physical
  exact False.elim physical

theorem empty_context_has_no_dynamical_structure :
    ¬noDeclaredPhysicalStructure.HasDynamicalStructure := by
  rintro ⟨candidate, model, physical, _relevant, _governed, _notFixed⟩
  exact physical

theorem absence_of_fixed_background_without_a_dynamical_witness_is_not_background_independence :
    noDeclaredPhysicalStructure.NoFixedPhysicalBackground /\
      ¬noDeclaredPhysicalStructure.BackgroundIndependent := by
  constructor
  · exact empty_context_has_no_fixed_physical_background
  · intro independent
    exact empty_context_has_no_dynamical_structure independent.1

def mixedFixedAndDynamicalStructure :
    BackgroundStructureContext TestStructure TestModel where
  physicalStructure := fun candidate => candidate ≠ .excluded
  dynamicallyRelevant := fun candidate => candidate ≠ .excluded
  fixedIndependentlyOfSource := fun candidate => candidate = .flatMetric
  governedByFieldEquation := fun candidate model =>
    (candidate = .dynamicalMetric /\ model = .sourced) ∨
      (candidate = .controlStructure /\ model = .control)

theorem mixed_context_has_dynamical_metric :
    mixedFixedAndDynamicalStructure.DynamicalStructureIn
      .dynamicalMetric .sourced := by
  refine
    ⟨fun excluded => TestStructure.noConfusion excluded,
      fun excluded => TestStructure.noConfusion excluded,
      Or.inl ⟨rfl, rfl⟩, ?_⟩
  intro fixed
  cases fixed

theorem mixed_context_has_fixed_flat_metric :
    mixedFixedAndDynamicalStructure.FixedPhysicalBackground .flatMetric :=
  ⟨fun excluded => TestStructure.noConfusion excluded,
    fun excluded => TestStructure.noConfusion excluded, rfl⟩

theorem physically_empty_background_retains_distinct_dynamical_control_relation :
    ¬noDeclaredPhysicalStructure.physicalStructure .controlStructure /\
      noDeclaredPhysicalStructure.dynamicallyRelevant .controlStructure /\
      noDeclaredPhysicalStructure.governedByFieldEquation
        .controlStructure .control /\
      sourceResponsiveGeometry.DynamicalStructureIn
        .controlStructure .control /\
      mixedFixedAndDynamicalStructure.DynamicalStructureIn
        .controlStructure .control /\
      ¬mixedFixedAndDynamicalStructure.physicalStructure .excluded := by
  refine ⟨id, rfl, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨Or.inr rfl, Or.inr rfl, Or.inr ⟨rfl, rfl⟩, ?_⟩
    intro fixed
    exact TestStructure.noConfusion fixed
  · refine
      ⟨fun excluded => TestStructure.noConfusion excluded,
        fun excluded => TestStructure.noConfusion excluded,
        Or.inr ⟨rfl, rfl⟩, ?_⟩
    intro fixed
    exact TestStructure.noConfusion fixed
  · simp [mixedFixedAndDynamicalStructure]

theorem dynamical_structure_does_not_imply_background_independence :
    mixedFixedAndDynamicalStructure.DynamicalStructureIn
        .dynamicalMetric .sourced /\
      mixedFixedAndDynamicalStructure.FixedPhysicalBackground .flatMetric /\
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
