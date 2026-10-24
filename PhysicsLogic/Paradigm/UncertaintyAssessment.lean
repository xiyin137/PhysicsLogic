/-!
# Scoped Uncertainty Assessment

Physics papers commonly report a result together with an uncertainty whose
sources have been assessed only within an explicit scope. That differs from
assessing every relevant source, closing every unquantified alternative, or
licensing a statistical coverage interpretation.

The context below is neutral about probability distributions, numerical
error propagation, confidence constructions, detector models, and the
physical meaning of a result. Paper-local calculations supply those details.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.UncertaintyAssessment

universe uResult uAssessment uUncertainty uSource uRegime

/-- Proof-free relation families for one uncertainty-assessment problem. -/
structure UncertaintyAssessmentContext
    (Result : Type uResult) (Assessment : Type uAssessment)
    (Uncertainty : Type uUncertainty) (Source : Type uSource)
    (Regime : Type uRegime) where
  resultEstablishedAt : Result -> Regime -> Prop
  uncertaintyAssignedAt : Uncertainty -> Result -> Regime -> Prop
  sourceRelevantAt : Source -> Assessment -> Result -> Regime -> Prop
  sourceAssessedAt :
    Source -> Assessment -> Uncertainty -> Result -> Regime -> Prop
  resultStableUnderAssessmentAt :
    Assessment -> Uncertainty -> Result -> Regime -> Prop
  sourceUnquantifiedAt : Source -> Assessment -> Result -> Regime -> Prop
  statisticalCoverageLicensedAt : Uncertainty -> Result -> Regime -> Prop

namespace UncertaintyAssessmentContext

variable
  {Result : Type uResult} {Assessment : Type uAssessment}
  {Uncertainty : Type uUncertainty} {Source : Type uSource}
  {Regime : Type uRegime}

/-- A selected source family is nonempty and every selected source is relevant. -/
def SelectedSourceFamilyAt
    (context : UncertaintyAssessmentContext
      Result Assessment Uncertainty Source Regime)
    (selected : Source -> Prop) (assessment : Assessment)
    (result : Result) (regime : Regime) : Prop :=
  (exists source, selected source) /\
    forall source,
      selected source ->
        context.sourceRelevantAt source assessment result regime

/-- Every source in the selected nonempty family has been assessed. -/
def SelectedSourcesAssessedAt
    (context : UncertaintyAssessmentContext
      Result Assessment Uncertainty Source Regime)
    (selected : Source -> Prop) (assessment : Assessment)
    (uncertainty : Uncertainty) (result : Result) (regime : Regime) : Prop :=
  context.SelectedSourceFamilyAt selected assessment result regime /\
    forall source,
      selected source ->
        context.sourceAssessedAt
          source assessment uncertainty result regime

/-- Every relevant source, not merely a selected subset, has been assessed. -/
def EveryRelevantSourceAssessedAt
    (context : UncertaintyAssessmentContext
      Result Assessment Uncertainty Source Regime)
    (assessment : Assessment) (uncertainty : Uncertainty)
    (result : Result) (regime : Regime) : Prop :=
  forall source,
    context.sourceRelevantAt source assessment result regime ->
      context.sourceAssessedAt
        source assessment uncertainty result regime

/-- The selected family contains every source declared relevant to the result. -/
def SelectionCoversEveryRelevantSourceAt
    (context : UncertaintyAssessmentContext
      Result Assessment Uncertainty Source Regime)
    (selected : Source -> Prop) (assessment : Assessment)
    (result : Result) (regime : Regime) : Prop :=
  forall source,
    context.sourceRelevantAt source assessment result regime ->
      selected source

/-- A relevant source remains explicitly unquantified in this assessment. -/
def SourceRemainsUnquantifiedAt
    (context : UncertaintyAssessmentContext
      Result Assessment Uncertainty Source Regime)
    (source : Source) (assessment : Assessment)
    (result : Result) (regime : Regime) : Prop :=
  context.sourceRelevantAt source assessment result regime /\
    context.sourceUnquantifiedAt source assessment result regime

/-- No relevant source remains explicitly unquantified. -/
def NoRelevantSourceRemainsUnquantifiedAt
    (context : UncertaintyAssessmentContext
      Result Assessment Uncertainty Source Regime)
    (assessment : Assessment) (result : Result) (regime : Regime) : Prop :=
  forall source,
    context.sourceRelevantAt source assessment result regime ->
      Not (context.sourceUnquantifiedAt source assessment result regime)

/--
The result is established, an uncertainty is assigned, every selected source
is assessed, and the result is stable under that scoped assessment.
-/
def ScopedUncertaintyAssessmentAt
    (context : UncertaintyAssessmentContext
      Result Assessment Uncertainty Source Regime)
    (selected : Source -> Prop) (assessment : Assessment)
    (uncertainty : Uncertainty) (result : Result) (regime : Regime) : Prop :=
  context.resultEstablishedAt result regime /\
    context.uncertaintyAssignedAt uncertainty result regime /\
      context.SelectedSourcesAssessedAt
          selected assessment uncertainty result regime /\
        context.resultStableUnderAssessmentAt
          assessment uncertainty result regime

/-- A scoped assessment that explicitly retains at least one open source. -/
def OpenScopedUncertaintyAssessmentAt
    (context : UncertaintyAssessmentContext
      Result Assessment Uncertainty Source Regime)
    (selected : Source -> Prop) (assessment : Assessment)
    (uncertainty : Uncertainty) (result : Result) (regime : Regime) : Prop :=
  context.ScopedUncertaintyAssessmentAt
      selected assessment uncertainty result regime /\
    exists source,
      context.SourceRemainsUnquantifiedAt
        source assessment result regime

/--
An exhaustive assessment needs both assessment of every relevant source and
the absence of any explicitly unquantified relevant source.
-/
def ExhaustiveUncertaintyAssessmentAt
    (context : UncertaintyAssessmentContext
      Result Assessment Uncertainty Source Regime)
    (selected : Source -> Prop) (assessment : Assessment)
    (uncertainty : Uncertainty) (result : Result) (regime : Regime) : Prop :=
  context.ScopedUncertaintyAssessmentAt
      selected assessment uncertainty result regime /\
    context.EveryRelevantSourceAssessedAt
        assessment uncertainty result regime /\
      context.NoRelevantSourceRemainsUnquantifiedAt
        assessment result regime

/-- Statistical coverage is an additional interpretation, not part of scope. -/
def StatisticallyLicensedUncertaintyAssessmentAt
    (context : UncertaintyAssessmentContext
      Result Assessment Uncertainty Source Regime)
    (selected : Source -> Prop) (assessment : Assessment)
    (uncertainty : Uncertainty) (result : Result) (regime : Regime) : Prop :=
  context.ScopedUncertaintyAssessmentAt
      selected assessment uncertainty result regime /\
    context.statisticalCoverageLicensedAt uncertainty result regime

theorem selected_sources_with_coverage_yield_every_relevant_source_assessed
    (context : UncertaintyAssessmentContext
      Result Assessment Uncertainty Source Regime)
    (selected : Source -> Prop) (assessment : Assessment)
    (uncertainty : Uncertainty) (result : Result) (regime : Regime)
    (assessed : context.SelectedSourcesAssessedAt
      selected assessment uncertainty result regime)
    (covers : context.SelectionCoversEveryRelevantSourceAt
      selected assessment result regime) :
    context.EveryRelevantSourceAssessedAt
      assessment uncertainty result regime := by
  intro source relevant
  exact assessed.2 source (covers source relevant)

theorem established_result_and_scoped_inputs_yield_uncertainty_assessment
    (context : UncertaintyAssessmentContext
      Result Assessment Uncertainty Source Regime)
    (selected : Source -> Prop) (assessment : Assessment)
    (uncertainty : Uncertainty) (result : Result) (regime : Regime)
    (established : context.resultEstablishedAt result regime)
    (assigned : context.uncertaintyAssignedAt uncertainty result regime)
    (assessed : context.SelectedSourcesAssessedAt
      selected assessment uncertainty result regime)
    (stable : context.resultStableUnderAssessmentAt
      assessment uncertainty result regime) :
    context.ScopedUncertaintyAssessmentAt
      selected assessment uncertainty result regime :=
  ⟨established, assigned, assessed, stable⟩

theorem open_scoped_assessment_retains_result_stability_and_open_source
    (context : UncertaintyAssessmentContext
      Result Assessment Uncertainty Source Regime)
    (selected : Source -> Prop) (assessment : Assessment)
    (uncertainty : Uncertainty) (result : Result) (regime : Regime)
    (openAssessment : context.OpenScopedUncertaintyAssessmentAt
      selected assessment uncertainty result regime) :
    context.resultEstablishedAt result regime /\
      context.uncertaintyAssignedAt uncertainty result regime /\
        context.resultStableUnderAssessmentAt
            assessment uncertainty result regime /\
          exists source,
            context.SourceRemainsUnquantifiedAt
              source assessment result regime :=
  ⟨openAssessment.1.1, openAssessment.1.2.1,
    openAssessment.1.2.2.2, openAssessment.2⟩

theorem open_scoped_assessment_is_not_exhaustive
    (context : UncertaintyAssessmentContext
      Result Assessment Uncertainty Source Regime)
    (selected : Source -> Prop) (assessment : Assessment)
    (uncertainty : Uncertainty) (result : Result) (regime : Regime)
    (openAssessment : context.OpenScopedUncertaintyAssessmentAt
      selected assessment uncertainty result regime) :
    Not (context.ExhaustiveUncertaintyAssessmentAt
      selected assessment uncertainty result regime) := by
  intro exhaustive
  obtain ⟨source, relevant, unquantified⟩ := openAssessment.2
  exact exhaustive.2.2 source relevant unquantified

theorem scoped_assessment_with_coverage_license_is_statistically_licensed
    (context : UncertaintyAssessmentContext
      Result Assessment Uncertainty Source Regime)
    (selected : Source -> Prop) (assessment : Assessment)
    (uncertainty : Uncertainty) (result : Result) (regime : Regime)
    (scopedAssessment : context.ScopedUncertaintyAssessmentAt
      selected assessment uncertainty result regime)
    (coverage : context.statisticalCoverageLicensedAt
      uncertainty result regime) :
    context.StatisticallyLicensedUncertaintyAssessmentAt
      selected assessment uncertainty result regime :=
  ⟨scopedAssessment, coverage⟩

namespace Countermodels

inductive TestSource where
  | selected
  | unquantified
  | control
deriving DecidableEq

inductive TestResult where
  | selected
  | control
deriving DecidableEq

inductive TestAssessment where
  | selected
  | control
deriving DecidableEq

inductive TestUncertainty where
  | selected
  | control
deriving DecidableEq

inductive TestRegime where
  | selected
  | control
deriving DecidableEq

def selectiveAssessment :
    UncertaintyAssessmentContext
      TestResult TestAssessment TestUncertainty TestSource TestRegime where
  resultEstablishedAt
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False
  uncertaintyAssignedAt
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  sourceRelevantAt
    | .selected, .selected, .selected, .selected => True
    | .unquantified, .selected, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  sourceAssessedAt
    | .selected, .selected, .selected, .selected, .selected => True
    | .control, .control, .control, .control, .control => True
    | _, _, _, _, _ => False
  resultStableUnderAssessmentAt
    | .selected, .selected, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  sourceUnquantifiedAt
    | .unquantified, .selected, .selected, .selected => True
    | _, _, _, _ => False
  statisticalCoverageLicensedAt
    | .control, .control, .control => True
    | _, _, _ => False

def selectedSource (source : TestSource) : Prop :=
  source = .selected

theorem selected_sources_are_assessed :
    selectiveAssessment.SelectedSourcesAssessedAt
      selectedSource .selected .selected .selected .selected := by
  constructor
  · constructor
    · exact ⟨.selected, rfl⟩
    · intro source selected
      subst source
      exact trivial
  · intro source selected
    subst source
    exact trivial

theorem scoped_assessment_is_established :
    selectiveAssessment.ScopedUncertaintyAssessmentAt
      selectedSource .selected .selected .selected .selected :=
  ⟨trivial, trivial, selected_sources_are_assessed, trivial⟩

theorem open_scoped_assessment_is_established :
    selectiveAssessment.OpenScopedUncertaintyAssessmentAt
      selectedSource .selected .selected .selected .selected :=
  ⟨scoped_assessment_is_established, ⟨.unquantified, trivial, trivial⟩⟩

theorem assigned_uncertainty_does_not_assess_a_relevant_source :
    selectiveAssessment.uncertaintyAssignedAt
        .selected .selected .selected /\
      selectiveAssessment.sourceRelevantAt
        .unquantified .selected .selected .selected /\
        Not (selectiveAssessment.sourceAssessedAt
          .unquantified .selected .selected .selected .selected) := by
  refine ⟨trivial, trivial, ?_⟩
  exact id

theorem selected_source_assessment_does_not_assess_every_relevant_source :
    selectiveAssessment.SelectedSourcesAssessedAt
        selectedSource .selected .selected .selected .selected /\
      Not (selectiveAssessment.EveryRelevantSourceAssessedAt
        .selected .selected .selected .selected) := by
  refine ⟨selected_sources_are_assessed, ?_⟩
  intro everySource
  have assessedOpen := everySource .unquantified trivial
  exact assessedOpen

theorem scoped_stability_can_retain_an_unquantified_source :
    selectiveAssessment.ScopedUncertaintyAssessmentAt
        selectedSource .selected .selected .selected .selected /\
      (exists source,
        selectiveAssessment.SourceRemainsUnquantifiedAt
          source .selected .selected .selected) :=
  ⟨scoped_assessment_is_established,
    open_scoped_assessment_is_established.2⟩

theorem scoped_assessment_does_not_supply_statistical_coverage :
    selectiveAssessment.ScopedUncertaintyAssessmentAt
        selectedSource .selected .selected .selected .selected /\
      Not (selectiveAssessment.StatisticallyLicensedUncertaintyAssessmentAt
        selectedSource .selected .selected .selected .selected) := by
  refine ⟨scoped_assessment_is_established, ?_⟩
  intro licensed
  exact licensed.2

def statisticallyLicensedOpenAssessment :
    UncertaintyAssessmentContext
      TestResult TestAssessment TestUncertainty TestSource TestRegime :=
  { selectiveAssessment with
      statisticalCoverageLicensedAt
        | .selected, .selected, .selected => True
        | .control, .control, .control => True
        | _, _, _ => False }

theorem statistical_coverage_does_not_close_unquantified_sources :
    statisticallyLicensedOpenAssessment.StatisticallyLicensedUncertaintyAssessmentAt
        selectedSource .selected .selected .selected .selected /\
      Not (statisticallyLicensedOpenAssessment.ExhaustiveUncertaintyAssessmentAt
        selectedSource .selected .selected .selected .selected) := by
  have scopedAssessment :
      statisticallyLicensedOpenAssessment.ScopedUncertaintyAssessmentAt
        selectedSource .selected .selected .selected .selected :=
    ⟨trivial, trivial, selected_sources_are_assessed, trivial⟩
  have openAssessment :
      statisticallyLicensedOpenAssessment.OpenScopedUncertaintyAssessmentAt
        selectedSource .selected .selected .selected .selected :=
    ⟨scopedAssessment, ⟨.unquantified, trivial, trivial⟩⟩
  exact
    ⟨⟨scopedAssessment, trivial⟩,
      statisticallyLicensedOpenAssessment
        |>.open_scoped_assessment_is_not_exhaustive
          selectedSource .selected .selected .selected .selected
            openAssessment⟩

theorem uncertainty_roles_distinguish_results_sources_licenses_and_control_scopes :
    selectiveAssessment.resultEstablishedAt .selected .selected /\
      ¬selectiveAssessment.resultEstablishedAt .selected .control /\
      selectiveAssessment.sourceRelevantAt
        .selected .selected .selected .selected /\
      selectiveAssessment.sourceRelevantAt
        .unquantified .selected .selected .selected /\
      ¬selectiveAssessment.sourceAssessedAt
        .unquantified .selected .selected .selected .selected /\
      ¬selectiveAssessment.statisticalCoverageLicensedAt
        .selected .selected .selected /\
      selectiveAssessment.resultEstablishedAt .control .control /\
      selectiveAssessment.sourceAssessedAt
        .control .control .control .control .control /\
      selectiveAssessment.statisticalCoverageLicensedAt
        .control .control .control /\
      statisticallyLicensedOpenAssessment.statisticalCoverageLicensedAt
        .selected .selected .selected := by
  simp [selectiveAssessment, statisticallyLicensedOpenAssessment]

end Countermodels

end UncertaintyAssessmentContext

end PhysicsLogic.Paradigm.UncertaintyAssessment
