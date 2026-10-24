import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.Evidence
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Controlled Resonance Tests of Selected Physical Models

Pound and Rebka's 1960 gravitational-redshift experiment and Hughes,
Robinson, and Beltran-Lopez's 1960 nuclear-resonance anisotropy experiment
share a narrow experimental structure. Both compare a selected resonance
across genuinely different physical configurations, protect the relevant
frequency reference, retain finite experimental sensitivity, and require an
independent paper-local model calculation before reaching a scoped result.

The branches are not interchangeable. Pound and Rebka compare a calibrated
gamma-ray redshift against an imported gravitational prediction; Hughes and
collaborators use a protected nuclear resonance to bound one selected
galactic P2 anisotropy. Exact equality, exact isotropy, unrestricted angular
coverage, and support for a complete parent theory are not common results.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.Evidence
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uModel uExperiment uResonance uConfiguration uReference uReadout
  uOutcome uSensitivity uRegime uDerivation

/-- A finite affirmative redshift test is not an anisotropy null bound. -/
inductive ControlledResonanceTestBranch where
  | reversalFiniteUncertaintyAgreement
  | orientationNullFiniteBound
deriving DecidableEq, Repr

/-- Selected physical indices without any setup, observation, or conclusion. -/
structure ControlledResonanceModelTestConstraint
    (Model : Type uModel)
    (Experiment : Type uExperiment)
    (Resonance : Type uResonance)
    (Configuration : Type uConfiguration)
    (Reference : Type uReference)
    (Readout : Type uReadout)
    (Outcome : Type uOutcome)
    (Sensitivity : Type uSensitivity)
    (Regime : Type uRegime) where
  model : Model
  experiment : Experiment
  resonance : Resonance
  firstConfiguration : Configuration
  secondConfiguration : Configuration
  reference : Reference
  readout : Readout
  outcome : Outcome
  sensitivity : Sensitivity
  regime : Regime
  branch : ControlledResonanceTestBranch

/-- The same selected experiment together with independent source provenance. -/
structure ControlledResonanceModelTestSourceConstraint
    (Model : Type uModel)
    (Experiment : Type uExperiment)
    (Resonance : Type uResonance)
    (Configuration : Type uConfiguration)
    (Reference : Type uReference)
    (Readout : Type uReadout)
    (Outcome : Type uOutcome)
    (Sensitivity : Type uSensitivity)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  experimentalConstraint :
    ControlledResonanceModelTestConstraint
      Model Experiment Resonance Configuration Reference Readout Outcome
        Sensitivity Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- The actual branch-specific observed result, separate from its explanation. -/
structure ControlledResonanceModelTestPhenomenon
    (Model : Type uModel)
    (Experiment : Type uExperiment)
    (Resonance : Type uResonance)
    (Configuration : Type uConfiguration)
    (Reference : Type uReference)
    (Readout : Type uReadout)
    (Outcome : Type uOutcome)
    (Sensitivity : Type uSensitivity)
    (Regime : Type uRegime) where
  model : Model
  experiment : Experiment
  resonance : Resonance
  firstConfiguration : Configuration
  secondConfiguration : Configuration
  reference : Reference
  readout : Readout
  outcome : Outcome
  sensitivity : Sensitivity
  regime : Regime
  branch : ControlledResonanceTestBranch

/--
Proof-free physical selections and object-indexed experimental relations.
Neither a protected reference, finite readout, calculated model result,
nor evidence support is stored as a proof.
-/
structure ControlledResonanceModelTestContext
    (Model : Type uModel)
    (Experiment : Type uExperiment)
    (Resonance : Type uResonance)
    (Configuration : Type uConfiguration)
    (Reference : Type uReference)
    (Readout : Type uReadout)
    (Outcome : Type uOutcome)
    (Sensitivity : Type uSensitivity)
    (Regime : Type uRegime) where
  selectedModel : Model
  selectedExperiment : Experiment
  selectedResonance : Resonance
  selectedFirstConfiguration : Configuration
  selectedSecondConfiguration : Configuration
  selectedReference : Reference
  selectedReadout : Readout
  selectedOutcome : Outcome
  selectedSensitivity : Sensitivity
  selectedRegime : Regime
  selectedBranch : ControlledResonanceTestBranch
  validity : ValidityContext Model Regime
  resonanceSelectedAt : Resonance -> Experiment -> Model -> Regime -> Prop
  configurationsComparedAt :
    Configuration -> Configuration -> Experiment -> Regime -> Prop
  referenceProtectedAt :
    Reference -> Resonance -> Experiment -> Regime -> Prop
  resonanceMeasuredAcrossConfigurationsAt :
    Resonance -> Configuration -> Configuration -> Reference ->
      Experiment -> Regime -> Prop
  finiteSensitivityEstablishedAt :
    Sensitivity -> Readout -> Resonance -> Experiment -> Regime -> Prop
  observedReadoutObtainedAt :
    Readout -> Resonance -> Configuration -> Configuration -> Experiment ->
      Regime -> Prop
  sourceModelCalculationCompletedAt :
    ControlledResonanceTestBranch -> Model -> Resonance -> Readout ->
      Sensitivity -> Outcome -> Regime -> Prop
  modelTestConclusionObtainsAt :
    ControlledResonanceTestBranch -> Model -> Experiment -> Resonance ->
      Readout -> Outcome -> Sensitivity -> Regime -> Prop
  evidenceAccessibleAt : Experiment -> Regime -> Prop
  evidenceObtainedAt : Experiment -> Regime -> Prop
  evidenceSupportsModelAt : Experiment -> Model -> Regime -> Prop

namespace ControlledResonanceModelTestContext

variable
  {Model : Type uModel}
  {Experiment : Type uExperiment}
  {Resonance : Type uResonance}
  {Configuration : Type uConfiguration}
  {Reference : Type uReference}
  {Readout : Type uReadout}
  {Outcome : Type uOutcome}
  {Sensitivity : Type uSensitivity}
  {Regime : Type uRegime}

def selectedControlledResonanceModelTestConstraint
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime) :
    ControlledResonanceModelTestConstraint
      Model Experiment Resonance Configuration Reference Readout Outcome
        Sensitivity Regime where
  model := context.selectedModel
  experiment := context.selectedExperiment
  resonance := context.selectedResonance
  firstConfiguration := context.selectedFirstConfiguration
  secondConfiguration := context.selectedSecondConfiguration
  reference := context.selectedReference
  readout := context.selectedReadout
  outcome := context.selectedOutcome
  sensitivity := context.selectedSensitivity
  regime := context.selectedRegime
  branch := context.selectedBranch

def selectedControlledResonanceModelTestSourceConstraint
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ControlledResonanceModelTestSourceConstraint
      Model Experiment Resonance Configuration Reference Readout Outcome
        Sensitivity Regime Derivation where
  experimentalConstraint := context.selectedControlledResonanceModelTestConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedControlledResonanceModelTestPhenomenon
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime) :
    ControlledResonanceModelTestPhenomenon
      Model Experiment Resonance Configuration Reference Readout Outcome
        Sensitivity Regime where
  model := context.selectedModel
  experiment := context.selectedExperiment
  resonance := context.selectedResonance
  firstConfiguration := context.selectedFirstConfiguration
  secondConfiguration := context.selectedSecondConfiguration
  reference := context.selectedReference
  readout := context.selectedReadout
  outcome := context.selectedOutcome
  sensitivity := context.selectedSensitivity
  regime := context.selectedRegime
  branch := context.selectedBranch

/-- Exact scope, a real resonance, distinct configurations, and a protected reference. -/
def SelectedControlledResonanceSetupAt
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime) : Prop :=
  context.validity.validAt context.selectedModel context.selectedRegime /\
    context.selectedFirstConfiguration ≠ context.selectedSecondConfiguration /\
      context.resonanceSelectedAt
          context.selectedResonance context.selectedExperiment
            context.selectedModel context.selectedRegime /\
        context.configurationsComparedAt
            context.selectedFirstConfiguration
              context.selectedSecondConfiguration context.selectedExperiment
                context.selectedRegime /\
          context.referenceProtectedAt
              context.selectedReference context.selectedResonance
                context.selectedExperiment context.selectedRegime /\
            context.resonanceMeasuredAcrossConfigurationsAt
              context.selectedResonance context.selectedFirstConfiguration
                context.selectedSecondConfiguration context.selectedReference
                  context.selectedExperiment context.selectedRegime

/-- The selected observation exists and has its separately established finite sensitivity. -/
def SelectedFiniteSensitivityResonanceReadoutAt
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime) : Prop :=
  context.finiteSensitivityEstablishedAt
      context.selectedSensitivity context.selectedReadout
        context.selectedResonance context.selectedExperiment
          context.selectedRegime /\
    context.observedReadoutObtainedAt
      context.selectedReadout context.selectedResonance
        context.selectedFirstConfiguration context.selectedSecondConfiguration
          context.selectedExperiment context.selectedRegime

/-- An independent source calculation and its branch-specific model conclusion. -/
def SelectedCalculatedResonanceModelConclusionAt
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime) : Prop :=
  context.sourceModelCalculationCompletedAt
      context.selectedBranch context.selectedModel context.selectedResonance
        context.selectedReadout context.selectedSensitivity
          context.selectedOutcome context.selectedRegime /\
    context.modelTestConclusionObtainsAt
      context.selectedBranch context.selectedModel context.selectedExperiment
        context.selectedResonance context.selectedReadout
          context.selectedOutcome context.selectedSensitivity
            context.selectedRegime

/-- The complete selected physical experiment, rather than an implication or label. -/
def NonvacuousControlledResonanceModelTestAt
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime) : Prop :=
  context.SelectedControlledResonanceSetupAt /\
    context.SelectedFiniteSensitivityResonanceReadoutAt /\
      context.SelectedCalculatedResonanceModelConclusionAt

theorem
    selected_setup_readout_and_calculation_realize_nonvacuous_controlled_resonance_test
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime)
    (setup : context.SelectedControlledResonanceSetupAt)
    (readout : context.SelectedFiniteSensitivityResonanceReadoutAt)
    (conclusion : context.SelectedCalculatedResonanceModelConclusionAt) :
    context.NonvacuousControlledResonanceModelTestAt :=
  ⟨setup, readout, conclusion⟩

theorem nonvacuous_controlled_resonance_test_retains_every_component
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime)
    (nonvacuous : context.NonvacuousControlledResonanceModelTestAt) :
    context.SelectedControlledResonanceSetupAt /\
      context.finiteSensitivityEstablishedAt
          context.selectedSensitivity context.selectedReadout
            context.selectedResonance context.selectedExperiment
              context.selectedRegime /\
        context.observedReadoutObtainedAt
            context.selectedReadout context.selectedResonance
              context.selectedFirstConfiguration
                context.selectedSecondConfiguration context.selectedExperiment
                  context.selectedRegime /\
          context.sourceModelCalculationCompletedAt
              context.selectedBranch context.selectedModel
                context.selectedResonance context.selectedReadout
                  context.selectedSensitivity context.selectedOutcome
                    context.selectedRegime /\
            context.modelTestConclusionObtainsAt
              context.selectedBranch context.selectedModel
                context.selectedExperiment context.selectedResonance
                  context.selectedReadout context.selectedOutcome
                    context.selectedSensitivity context.selectedRegime :=
  ⟨nonvacuous.1, nonvacuous.2.1.1, nonvacuous.2.1.2,
    nonvacuous.2.2.1, nonvacuous.2.2.2⟩

theorem nonvacuous_controlled_resonance_test_has_distinct_configurations
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime)
    (nonvacuous : context.NonvacuousControlledResonanceModelTestAt) :
    context.selectedFirstConfiguration ≠
      context.selectedSecondConfiguration :=
  nonvacuous.1.2.1

def toStructuralExplanationContext
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime) :
    StructuralExplanationContext
      (ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime)
      (ControlledResonanceModelTestConstraint
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime)
      (ControlledResonanceModelTestPhenomenon
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint = candidate.selectedControlledResonanceModelTestConstraint /\
        regime = candidate.selectedRegime /\
          candidate.NonvacuousControlledResonanceModelTestAt
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = context /\
      phenomenon = candidate.selectedControlledResonanceModelTestPhenomenon /\
        regime = candidate.selectedRegime /\
          candidate.SelectedCalculatedResonanceModelConclusionAt

def toSourceStructuralExplanationContext
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime)
      (ControlledResonanceModelTestSourceConstraint
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime Derivation)
      (ControlledResonanceModelTestPhenomenon
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint =
          context.selectedControlledResonanceModelTestSourceConstraint
            sourceDerivation derivationObtains /\
        regime = context.selectedRegime /\
          derivationObtains sourceDerivation /\
            context.toStructuralExplanationContext.satisfies
              candidate context.selectedControlledResonanceModelTestConstraint
                regime
  phenomenonObtains := context.toStructuralExplanationContext.phenomenonObtains

def DirectStructuralControlledResonanceModelTestExplanationAt
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime) : Prop :=
  context.toStructuralExplanationContext.StructurallyExplains
    context context.selectedControlledResonanceModelTestPhenomenon
      context.selectedRegime

def SourceStructuralControlledResonanceModelTestExplanationAt
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    |>.StructurallyExplains
      context context.selectedControlledResonanceModelTestPhenomenon
        context.selectedRegime

theorem nonvacuous_controlled_resonance_test_realizes_structural_explanation
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime)
    (nonvacuous : context.NonvacuousControlledResonanceModelTestAt) :
    context.DirectStructuralControlledResonanceModelTestExplanationAt := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    context.toStructuralExplanationContext context
      context.selectedControlledResonanceModelTestConstraint
        context.selectedControlledResonanceModelTestPhenomenon
          context.selectedRegime
  · exact ⟨rfl, rfl, rfl, nonvacuous⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, realized⟩
    exact ⟨rfl, rfl, rfl, realized.2.2⟩

theorem
    source_derivation_and_nonvacuous_resonance_test_realize_source_structural_explanation
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (nonvacuous : context.NonvacuousControlledResonanceModelTestAt) :
    context.SourceStructuralControlledResonanceModelTestExplanationAt
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    context
    (context.selectedControlledResonanceModelTestSourceConstraint
      sourceDerivation derivationObtains)
    context.selectedControlledResonanceModelTestPhenomenon
      context.selectedRegime
  · exact ⟨rfl, rfl, rfl, sourceRealized, rfl, rfl, rfl, nonvacuous⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime, realized⟩
    exact ⟨rfl, rfl, rfl, realized.2.2⟩

theorem source_structural_resonance_test_explanation_exposes_derivation
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralControlledResonanceModelTestExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

theorem source_structural_resonance_test_explanation_entails_ordinary_explanation
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralControlledResonanceModelTestExplanationAt
        sourceDerivation derivationObtains) :
    context.DirectStructuralControlledResonanceModelTestExplanationAt := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context.nonvacuous_controlled_resonance_test_realizes_structural_explanation
      satisfies.2.2.2.2.2.2.2

def toModelEvidenceContext
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime) :
    ModelEvidenceContext Model Experiment Regime where
  accessible := context.evidenceAccessibleAt
  obtains := context.evidenceObtainedAt
  supportsModel := context.evidenceSupportsModelAt

theorem controlled_resonance_model_support_requires_independent_evidence_bridge
    (context :
      ControlledResonanceModelTestContext
        Model Experiment Resonance Configuration Reference Readout Outcome
          Sensitivity Regime)
    (nonvacuous : context.NonvacuousControlledResonanceModelTestAt)
    (accessible :
      context.evidenceAccessibleAt
        context.selectedExperiment context.selectedRegime)
    (obtained :
      context.evidenceObtainedAt
        context.selectedExperiment context.selectedRegime)
    (bridge :
      context.NonvacuousControlledResonanceModelTestAt ->
        context.evidenceSupportsModelAt
          context.selectedExperiment context.selectedModel
            context.selectedRegime) :
    context.toModelEvidenceContext.SupportsModel
      context.selectedExperiment context.selectedModel
        context.selectedRegime :=
  ⟨accessible, obtained, bridge nonvacuous⟩

namespace Countermodels

inductive PhysicalResonanceModel where
  | terrestrialEinsteinRedshift
  | boundedGalacticP2Anisotropy
  | exactIsotropyOverclaim
deriving DecidableEq, Repr

inductive PhysicalResonanceExperiment where
  | iron57VerticalGammaReversal
  | lithium7SiderealNuclearScan
  | uncontrolledFrequencyComparison
deriving DecidableEq, Repr

inductive PhysicalResonanceSystem where
  | recoilFreeIron57GammaTransition
  | lithium7GroundStateNuclearTransition
  | unrelatedAtomicControl
deriving DecidableEq, Repr

inductive PhysicalResonanceConfiguration where
  | upwardGammaPropagation
  | downwardGammaPropagation
  | nearGalacticCenter22Degrees
  | farGalacticCenter104Degrees
deriving DecidableEq, Repr

inductive PhysicalResonanceReference where
  | oppositeDopplerSensitivityCalibration
  | protectedAtomichronAndProtonReference
  | anisotropySensitiveCrystalOscillator
deriving DecidableEq, Repr

inductive PhysicalResonanceReadout where
  | temperatureCorrectedTwoWayGammaShift
  | singleLithiumResonanceLine
  | uncorrectedFrequencyDifference
deriving DecidableEq, Repr

inductive PhysicalResonanceOutcome where
  | finiteEinsteinRedshiftAgreement
  | finiteGalacticP2AnisotropyBound
  | exactUniversalMassIsotropy
deriving DecidableEq, Repr

inductive PhysicalResonanceSensitivity where
  | reportedGammaShiftStatisticalUncertainty
  | finiteLithiumExcessLineWidth
  | absentSensitivity
deriving DecidableEq, Repr

inductive PhysicalResonanceRegime where
  | terrestrialVerticalGammaComparison
  | galacticP2SiderealNuclearComparison
  | uncontrolledComparison
deriving DecidableEq, Repr

abbrev PhysicalControlledResonanceModelTestContext :=
  ControlledResonanceModelTestContext
    PhysicalResonanceModel PhysicalResonanceExperiment PhysicalResonanceSystem
      PhysicalResonanceConfiguration PhysicalResonanceReference
        PhysicalResonanceReadout PhysicalResonanceOutcome
          PhysicalResonanceSensitivity PhysicalResonanceRegime

def physicalPoundRebkaResonanceContext :
    PhysicalControlledResonanceModelTestContext where
  selectedModel := .terrestrialEinsteinRedshift
  selectedExperiment := .iron57VerticalGammaReversal
  selectedResonance := .recoilFreeIron57GammaTransition
  selectedFirstConfiguration := .upwardGammaPropagation
  selectedSecondConfiguration := .downwardGammaPropagation
  selectedReference := .oppositeDopplerSensitivityCalibration
  selectedReadout := .temperatureCorrectedTwoWayGammaShift
  selectedOutcome := .finiteEinsteinRedshiftAgreement
  selectedSensitivity := .reportedGammaShiftStatisticalUncertainty
  selectedRegime := .terrestrialVerticalGammaComparison
  selectedBranch := .reversalFiniteUncertaintyAgreement
  validity.validAt := fun model regime =>
    match model, regime with
    | .terrestrialEinsteinRedshift, .terrestrialVerticalGammaComparison => True
    | .boundedGalacticP2Anisotropy,
        .galacticP2SiderealNuclearComparison => True
    | _, _ => False
  resonanceSelectedAt := fun resonance experiment model regime =>
    match resonance, experiment, model, regime with
    | .recoilFreeIron57GammaTransition, .iron57VerticalGammaReversal,
        .terrestrialEinsteinRedshift, .terrestrialVerticalGammaComparison => True
    | .lithium7GroundStateNuclearTransition,
        .lithium7SiderealNuclearScan, .boundedGalacticP2Anisotropy,
          .galacticP2SiderealNuclearComparison => True
    | _, _, _, _ => False
  configurationsComparedAt := fun first second experiment regime =>
    match first, second, experiment, regime with
    | .upwardGammaPropagation, .downwardGammaPropagation,
        .iron57VerticalGammaReversal, .terrestrialVerticalGammaComparison => True
    | .nearGalacticCenter22Degrees, .farGalacticCenter104Degrees,
        .lithium7SiderealNuclearScan,
          .galacticP2SiderealNuclearComparison => True
    | _, _, _, _ => False
  referenceProtectedAt := fun reference resonance experiment regime =>
    match reference, resonance, experiment, regime with
    | .oppositeDopplerSensitivityCalibration,
        .recoilFreeIron57GammaTransition, .iron57VerticalGammaReversal,
          .terrestrialVerticalGammaComparison => True
    | .protectedAtomichronAndProtonReference,
        .lithium7GroundStateNuclearTransition,
          .lithium7SiderealNuclearScan,
            .galacticP2SiderealNuclearComparison => True
    | _, _, _, _ => False
  resonanceMeasuredAcrossConfigurationsAt :=
    fun resonance first second reference experiment regime =>
      match resonance, first, second, reference, experiment, regime with
      | .recoilFreeIron57GammaTransition,
          .upwardGammaPropagation, .downwardGammaPropagation,
            .oppositeDopplerSensitivityCalibration,
              .iron57VerticalGammaReversal,
                .terrestrialVerticalGammaComparison => True
      | .lithium7GroundStateNuclearTransition,
          .nearGalacticCenter22Degrees, .farGalacticCenter104Degrees,
            .protectedAtomichronAndProtonReference,
              .lithium7SiderealNuclearScan,
                .galacticP2SiderealNuclearComparison => True
      | _, _, _, _, _, _ => False
  finiteSensitivityEstablishedAt :=
    fun sensitivity readout resonance experiment regime =>
      match sensitivity, readout, resonance, experiment, regime with
      | .reportedGammaShiftStatisticalUncertainty,
          .temperatureCorrectedTwoWayGammaShift,
            .recoilFreeIron57GammaTransition,
              .iron57VerticalGammaReversal,
                .terrestrialVerticalGammaComparison => True
      | .finiteLithiumExcessLineWidth, .singleLithiumResonanceLine,
          .lithium7GroundStateNuclearTransition,
            .lithium7SiderealNuclearScan,
              .galacticP2SiderealNuclearComparison => True
      | _, _, _, _, _ => False
  observedReadoutObtainedAt :=
    fun readout resonance first second experiment regime =>
      match readout, resonance, first, second, experiment, regime with
      | .temperatureCorrectedTwoWayGammaShift,
          .recoilFreeIron57GammaTransition, .upwardGammaPropagation,
            .downwardGammaPropagation, .iron57VerticalGammaReversal,
              .terrestrialVerticalGammaComparison => True
      | .singleLithiumResonanceLine, .lithium7GroundStateNuclearTransition,
          .nearGalacticCenter22Degrees, .farGalacticCenter104Degrees,
            .lithium7SiderealNuclearScan,
              .galacticP2SiderealNuclearComparison => True
      | _, _, _, _, _, _ => False
  sourceModelCalculationCompletedAt :=
    fun branch model resonance readout sensitivity outcome regime =>
      match branch, model, resonance, readout, sensitivity, outcome, regime with
      | .reversalFiniteUncertaintyAgreement,
          .terrestrialEinsteinRedshift, .recoilFreeIron57GammaTransition,
            .temperatureCorrectedTwoWayGammaShift,
              .reportedGammaShiftStatisticalUncertainty,
                .finiteEinsteinRedshiftAgreement,
                  .terrestrialVerticalGammaComparison => True
      | .orientationNullFiniteBound,
          .boundedGalacticP2Anisotropy,
            .lithium7GroundStateNuclearTransition,
              .singleLithiumResonanceLine, .finiteLithiumExcessLineWidth,
                .finiteGalacticP2AnisotropyBound,
                  .galacticP2SiderealNuclearComparison => True
      | _, _, _, _, _, _, _ => False
  modelTestConclusionObtainsAt :=
    fun branch model experiment resonance readout outcome sensitivity regime =>
      match branch, model, experiment, resonance, readout, outcome,
          sensitivity, regime with
      | .reversalFiniteUncertaintyAgreement,
          .terrestrialEinsteinRedshift, .iron57VerticalGammaReversal,
            .recoilFreeIron57GammaTransition,
              .temperatureCorrectedTwoWayGammaShift,
                .finiteEinsteinRedshiftAgreement,
                  .reportedGammaShiftStatisticalUncertainty,
                    .terrestrialVerticalGammaComparison => True
      | .orientationNullFiniteBound,
          .boundedGalacticP2Anisotropy,
            .lithium7SiderealNuclearScan,
              .lithium7GroundStateNuclearTransition,
                .singleLithiumResonanceLine,
                  .finiteGalacticP2AnisotropyBound,
                    .finiteLithiumExcessLineWidth,
                      .galacticP2SiderealNuclearComparison => True
      | _, _, _, _, _, _, _, _ => False
  evidenceAccessibleAt := fun experiment regime =>
    match experiment, regime with
    | .iron57VerticalGammaReversal, .terrestrialVerticalGammaComparison => True
    | .lithium7SiderealNuclearScan,
        .galacticP2SiderealNuclearComparison => True
    | _, _ => False
  evidenceObtainedAt := fun experiment regime =>
    match experiment, regime with
    | .iron57VerticalGammaReversal, .terrestrialVerticalGammaComparison => True
    | .lithium7SiderealNuclearScan,
        .galacticP2SiderealNuclearComparison => True
    | _, _ => False
  evidenceSupportsModelAt := fun experiment model regime =>
    match experiment, model, regime with
    | .iron57VerticalGammaReversal, .terrestrialEinsteinRedshift,
        .terrestrialVerticalGammaComparison => True
    | .lithium7SiderealNuclearScan, .boundedGalacticP2Anisotropy,
        .galacticP2SiderealNuclearComparison => True
    | _, _, _ => False

def physicalHughesNuclearResonanceContext :
    PhysicalControlledResonanceModelTestContext :=
  { physicalPoundRebkaResonanceContext with
    selectedModel := .boundedGalacticP2Anisotropy
    selectedExperiment := .lithium7SiderealNuclearScan
    selectedResonance := .lithium7GroundStateNuclearTransition
    selectedFirstConfiguration := .nearGalacticCenter22Degrees
    selectedSecondConfiguration := .farGalacticCenter104Degrees
    selectedReference := .protectedAtomichronAndProtonReference
    selectedReadout := .singleLithiumResonanceLine
    selectedOutcome := .finiteGalacticP2AnisotropyBound
    selectedSensitivity := .finiteLithiumExcessLineWidth
    selectedRegime := .galacticP2SiderealNuclearComparison
    selectedBranch := .orientationNullFiniteBound }

theorem physical_pound_rebka_reversal_resonance_test_is_nonvacuous :
    physicalPoundRebkaResonanceContext
      |>.NonvacuousControlledResonanceModelTestAt := by
  simp [NonvacuousControlledResonanceModelTestAt,
    SelectedControlledResonanceSetupAt,
    SelectedFiniteSensitivityResonanceReadoutAt,
    SelectedCalculatedResonanceModelConclusionAt,
    physicalPoundRebkaResonanceContext]

theorem physical_hughes_sidereal_nuclear_resonance_test_is_nonvacuous :
    physicalHughesNuclearResonanceContext
      |>.NonvacuousControlledResonanceModelTestAt := by
  simp [NonvacuousControlledResonanceModelTestAt,
    SelectedControlledResonanceSetupAt,
    SelectedFiniteSensitivityResonanceReadoutAt,
    SelectedCalculatedResonanceModelConclusionAt,
    physicalHughesNuclearResonanceContext,
    physicalPoundRebkaResonanceContext]

def poundCollapsedReversalConfigurations :
    PhysicalControlledResonanceModelTestContext :=
  { physicalPoundRebkaResonanceContext with
    selectedSecondConfiguration := .upwardGammaPropagation }

def poundWithoutProtectedCalibration :
    PhysicalControlledResonanceModelTestContext :=
  { physicalPoundRebkaResonanceContext with
    referenceProtectedAt := fun _ _ _ _ => False }

def poundWithoutFiniteSensitivity :
    PhysicalControlledResonanceModelTestContext :=
  { physicalPoundRebkaResonanceContext with
    finiteSensitivityEstablishedAt := fun _ _ _ _ _ => False }

def hughesWithoutNuclearStructureConversion :
    PhysicalControlledResonanceModelTestContext :=
  { physicalHughesNuclearResonanceContext with
    sourceModelCalculationCompletedAt := fun _ _ _ _ _ _ _ => False }

def hughesWithRedshiftAgreementBranch :
    PhysicalControlledResonanceModelTestContext :=
  { physicalHughesNuclearResonanceContext with
    selectedBranch := .reversalFiniteUncertaintyAgreement }

def poundWithoutModelEvidenceSupport :
    PhysicalControlledResonanceModelTestContext :=
  { physicalPoundRebkaResonanceContext with
    evidenceSupportsModelAt := fun _ _ _ => False }

theorem collapsed_reversal_configurations_do_not_realize_a_controlled_test :
    poundCollapsedReversalConfigurations.validity.validAt
      poundCollapsedReversalConfigurations.selectedModel
          poundCollapsedReversalConfigurations.selectedRegime /\
      ¬(poundCollapsedReversalConfigurations
        |>.NonvacuousControlledResonanceModelTestAt) := by
  simp [NonvacuousControlledResonanceModelTestAt,
    SelectedControlledResonanceSetupAt,
    poundCollapsedReversalConfigurations,
    physicalPoundRebkaResonanceContext]

theorem unprotected_reference_does_not_realize_a_controlled_resonance_test :
    poundWithoutProtectedCalibration.SelectedFiniteSensitivityResonanceReadoutAt /\
      ¬(poundWithoutProtectedCalibration
        |>.NonvacuousControlledResonanceModelTestAt) := by
  simp [NonvacuousControlledResonanceModelTestAt,
    SelectedControlledResonanceSetupAt,
    SelectedFiniteSensitivityResonanceReadoutAt,
    poundWithoutProtectedCalibration,
    physicalPoundRebkaResonanceContext]

theorem observed_resonance_without_finite_sensitivity_is_not_a_controlled_test :
    poundWithoutFiniteSensitivity.SelectedControlledResonanceSetupAt /\
      ¬(poundWithoutFiniteSensitivity
        |>.NonvacuousControlledResonanceModelTestAt) := by
  simp [NonvacuousControlledResonanceModelTestAt,
    SelectedControlledResonanceSetupAt,
    SelectedFiniteSensitivityResonanceReadoutAt,
    poundWithoutFiniteSensitivity,
    physicalPoundRebkaResonanceContext]

theorem nuclear_null_observation_does_not_supply_its_structure_conversion :
    hughesWithoutNuclearStructureConversion.SelectedControlledResonanceSetupAt /\
      (hughesWithoutNuclearStructureConversion
          |>.SelectedFiniteSensitivityResonanceReadoutAt) /\
        ¬(hughesWithoutNuclearStructureConversion
          |>.NonvacuousControlledResonanceModelTestAt) := by
  simp [NonvacuousControlledResonanceModelTestAt,
    SelectedControlledResonanceSetupAt,
    SelectedFiniteSensitivityResonanceReadoutAt,
    SelectedCalculatedResonanceModelConclusionAt,
    hughesWithoutNuclearStructureConversion,
    physicalHughesNuclearResonanceContext,
    physicalPoundRebkaResonanceContext]

theorem nuclear_null_bound_is_not_a_redshift_agreement_branch :
    hughesWithRedshiftAgreementBranch.SelectedControlledResonanceSetupAt /\
      ¬(hughesWithRedshiftAgreementBranch
        |>.NonvacuousControlledResonanceModelTestAt) := by
  simp [NonvacuousControlledResonanceModelTestAt,
    SelectedControlledResonanceSetupAt,
    SelectedCalculatedResonanceModelConclusionAt,
    hughesWithRedshiftAgreementBranch,
    physicalHughesNuclearResonanceContext,
    physicalPoundRebkaResonanceContext]

theorem completed_resonance_test_does_not_manufacture_model_evidence_support :
    poundWithoutModelEvidenceSupport.NonvacuousControlledResonanceModelTestAt /\
      poundWithoutModelEvidenceSupport.evidenceAccessibleAt
          poundWithoutModelEvidenceSupport.selectedExperiment
            poundWithoutModelEvidenceSupport.selectedRegime /\
        poundWithoutModelEvidenceSupport.evidenceObtainedAt
            poundWithoutModelEvidenceSupport.selectedExperiment
              poundWithoutModelEvidenceSupport.selectedRegime /\
          ¬poundWithoutModelEvidenceSupport.toModelEvidenceContext.SupportsModel
            poundWithoutModelEvidenceSupport.selectedExperiment
              poundWithoutModelEvidenceSupport.selectedModel
                poundWithoutModelEvidenceSupport.selectedRegime := by
  simp [NonvacuousControlledResonanceModelTestAt,
    SelectedControlledResonanceSetupAt,
    SelectedFiniteSensitivityResonanceReadoutAt,
    SelectedCalculatedResonanceModelConclusionAt,
    ModelEvidenceContext.SupportsModel, toModelEvidenceContext,
    poundWithoutModelEvidenceSupport,
    physicalPoundRebkaResonanceContext]

inductive PhysicalControlledResonanceSource where
  | poundRebka1960
  | hughesRobinsonBeltranLopez1960
deriving DecidableEq, Repr

inductive PhysicalControlledResonanceDerivation where
  | dopplerReversalTemperatureOffsetAndFiniteRedshiftAgreement
  | protectedSiderealLithiumLineAndP2NuclearStructureBound
deriving DecidableEq, Repr

inductive PhysicalControlledResonanceScopeClaim where
  | finiteTerrestrialRedshiftAgreement
  | finiteSelectedGalacticP2Bound
  | exactMeasuredPredictedShiftEquality
  | exactMassIsotropy
  | everyAngularDependenceWasTested
  | everyPreferredDirectionWasTested
  | completeEinsteinGravityTheoryEstablished
  | completeMachianTheoryEstablished
deriving DecidableEq, Repr

/-- Physical journal values, finite controls, and separately qualified conclusions. -/
structure PhysicalControlledResonanceSourceReadout where
  source : PhysicalControlledResonanceSource
  derivation : PhysicalControlledResonanceDerivation
  context : PhysicalControlledResonanceModelTestContext
  firstConfigurationValue : Real
  secondConfigurationValue : Real
  physicalTowerBaselineFeet : Real
  reversalEffectiveBaselineFeet : Real
  offsetControlBaselineFeet : Real
  risingCorrectedShiftMantissa : Real
  fallingCorrectedShiftMantissa : Real
  orientationAverageShiftMantissa : Real
  temperatureResolutionCelsius : Real
  dopplerSensitivityCalibrated : Bool
  inherentOffsetStableUnderInversion : Bool
  measuredShiftMantissa : Real
  predictedShiftMantissa : Real
  shiftUncertaintyMantissa : Real
  reportedAgreementRatio : Real
  agreementRatioUncertainty : Real
  protectedAtomichronReference : Bool
  protectedProtonFieldReference : Bool
  halfSiderealHours : Real
  lithiumFieldGauss : Real
  lithiumObservedWidthPartsPerMillion : Real
  lithiumExpectedWidthPartsPerMillion : Real
  lithiumExpectedWidthUncertaintyPartsPerMillion : Real
  allowedExcessBroadeningCyclesPerSecond : Real
  galacticAngleCosineValue : Real
  legendreP2Value : Real
  selectedAnisotropyRatioValue : Real
  averageKineticEnergyValue : Real
  anisotropicBindingEnergyShiftValue : Real
  atomicBoundRatio : Real
  nuclearBoundRatio : Real
  galacticP2EstimateRatio : Real
  nuclearStructureConversionEstablished : Bool
  exactMassIsotropyEstablished : Bool
  otherAngularDependenceTested : Bool
  arbitraryDirectionTested : Bool
  completeParentTheoryEstablished : Bool

/-- Pound-Rebka pp. 339-341: controlled reversal, independent offset stability, finite agreement. -/
def PhysicalPoundRebkaControlledRedshiftAgreementAt
    (readout : PhysicalControlledResonanceSourceReadout) : Prop :=
  readout.source = .poundRebka1960 /\
    readout.derivation =
        .dopplerReversalTemperatureOffsetAndFiniteRedshiftAgreement /\
      readout.context = physicalPoundRebkaResonanceContext /\
        readout.firstConfigurationValue = 1 /\
          readout.secondConfigurationValue = -1 /\
            readout.physicalTowerBaselineFeet = 74 /\
              readout.reversalEffectiveBaselineFeet = 148 /\
                readout.reversalEffectiveBaselineFeet =
                    2 * readout.physicalTowerBaselineFeet /\
                  readout.offsetControlBaselineFeet = (1 : Real) / 2 /\
                    readout.offsetControlBaselineFeet ≠
                        readout.physicalTowerBaselineFeet /\
                      readout.risingCorrectedShiftMantissa =
                          -(197 / 10 : Real) /\
                        readout.fallingCorrectedShiftMantissa =
                            -(155 / 10 : Real) /\
                          readout.orientationAverageShiftMantissa =
                              (readout.risingCorrectedShiftMantissa +
                                readout.fallingCorrectedShiftMantissa) / 2 /\
                            0 < readout.temperatureResolutionCelsius /\
                              readout.temperatureResolutionCelsius ≤
                                  (3 : Real) / 100 /\
                                readout.dopplerSensitivityCalibrated = true /\
                                  readout.inherentOffsetStableUnderInversion =
                                      true /\
                                    readout.measuredShiftMantissa =
                                        -(513 / 100 : Real) /\
                                      readout.predictedShiftMantissa =
                                          -(492 / 100 : Real) /\
                                        readout.shiftUncertaintyMantissa =
                                            (51 : Real) / 100 /\
                                          |readout.measuredShiftMantissa -
                                              readout.predictedShiftMantissa| ≤
                                                readout.shiftUncertaintyMantissa /\
                                            readout.reportedAgreementRatio =
                                                (105 : Real) / 100 /\
                                              readout.agreementRatioUncertainty =
                                                  (10 : Real) / 100 /\
                                                readout.completeParentTheoryEstablished =
                                                  false

/-- Hughes et al. pp. 342-343: protected references, literal P2 law, finite nuclear null bound. -/
def PhysicalHughesControlledP2NuclearBoundAt
    (readout : PhysicalControlledResonanceSourceReadout) : Prop :=
  readout.source = .hughesRobinsonBeltranLopez1960 /\
    readout.derivation =
        .protectedSiderealLithiumLineAndP2NuclearStructureBound /\
      readout.context = physicalHughesNuclearResonanceContext /\
        readout.firstConfigurationValue = 22 /\
          readout.secondConfigurationValue = 104 /\
            readout.firstConfigurationValue ≠ readout.secondConfigurationValue /\
              readout.protectedAtomichronReference = true /\
                readout.protectedProtonFieldReference = true /\
                  readout.halfSiderealHours = 12 /\
                    readout.lithiumFieldGauss = 4700 /\
                      readout.lithiumObservedWidthPartsPerMillion =
                          (43 : Real) / 10 /\
                        readout.lithiumExpectedWidthPartsPerMillion = 5 /\
                          readout.lithiumExpectedWidthUncertaintyPartsPerMillion =
                              1 /\
                            |readout.lithiumObservedWidthPartsPerMillion -
                                readout.lithiumExpectedWidthPartsPerMillion| ≤
                                  readout.lithiumExpectedWidthUncertaintyPartsPerMillion /\
                              readout.allowedExcessBroadeningCyclesPerSecond = 8 /\
                                readout.galacticAngleCosineValue = 1 /\
                                  readout.legendreP2Value =
                                      (3 * readout.galacticAngleCosineValue ^ 2 -
                                        1) / 2 /\
                                    readout.anisotropicBindingEnergyShiftValue =
                                        readout.selectedAnisotropyRatioValue *
                                          readout.averageKineticEnergyValue *
                                            readout.legendreP2Value /\
                                      readout.atomicBoundRatio =
                                          (1 : Real) / 10 ^ 10 /\
                                        readout.nuclearBoundRatio =
                                            (1 : Real) / 10 ^ 20 /\
                                          readout.galacticP2EstimateRatio =
                                              (3 : Real) / 10 ^ 10 /\
                                            readout.nuclearBoundRatio <
                                                readout.atomicBoundRatio /\
                                              readout.atomicBoundRatio <
                                                  readout.galacticP2EstimateRatio /\
                                                readout.nuclearStructureConversionEstablished =
                                                    true /\
                                                  readout.exactMassIsotropyEstablished =
                                                      false /\
                                                    readout.otherAngularDependenceTested =
                                                        false /\
                                                      readout.arbitraryDirectionTested =
                                                          false /\
                                                        readout.completeParentTheoryEstablished =
                                                          false

noncomputable def physicalPoundRebka1960ResonanceReadout :
    PhysicalControlledResonanceSourceReadout where
  source := .poundRebka1960
  derivation := .dopplerReversalTemperatureOffsetAndFiniteRedshiftAgreement
  context := physicalPoundRebkaResonanceContext
  firstConfigurationValue := 1
  secondConfigurationValue := -1
  physicalTowerBaselineFeet := 74
  reversalEffectiveBaselineFeet := 148
  offsetControlBaselineFeet := (1 : Real) / 2
  risingCorrectedShiftMantissa := -(197 / 10 : Real)
  fallingCorrectedShiftMantissa := -(155 / 10 : Real)
  orientationAverageShiftMantissa := -(176 / 10 : Real)
  temperatureResolutionCelsius := (3 : Real) / 100
  dopplerSensitivityCalibrated := true
  inherentOffsetStableUnderInversion := true
  measuredShiftMantissa := -(513 / 100 : Real)
  predictedShiftMantissa := -(492 / 100 : Real)
  shiftUncertaintyMantissa := (51 : Real) / 100
  reportedAgreementRatio := (105 : Real) / 100
  agreementRatioUncertainty := (10 : Real) / 100
  protectedAtomichronReference := false
  protectedProtonFieldReference := false
  halfSiderealHours := 0
  lithiumFieldGauss := 0
  lithiumObservedWidthPartsPerMillion := 0
  lithiumExpectedWidthPartsPerMillion := 0
  lithiumExpectedWidthUncertaintyPartsPerMillion := 0
  allowedExcessBroadeningCyclesPerSecond := 0
  galacticAngleCosineValue := 0
  legendreP2Value := 0
  selectedAnisotropyRatioValue := 0
  averageKineticEnergyValue := 0
  anisotropicBindingEnergyShiftValue := 0
  atomicBoundRatio := 0
  nuclearBoundRatio := 0
  galacticP2EstimateRatio := 0
  nuclearStructureConversionEstablished := false
  exactMassIsotropyEstablished := false
  otherAngularDependenceTested := false
  arbitraryDirectionTested := false
  completeParentTheoryEstablished := false

noncomputable def physicalHughes1960NuclearResonanceReadout :
    PhysicalControlledResonanceSourceReadout where
  source := .hughesRobinsonBeltranLopez1960
  derivation := .protectedSiderealLithiumLineAndP2NuclearStructureBound
  context := physicalHughesNuclearResonanceContext
  firstConfigurationValue := 22
  secondConfigurationValue := 104
  physicalTowerBaselineFeet := 0
  reversalEffectiveBaselineFeet := 0
  offsetControlBaselineFeet := 0
  risingCorrectedShiftMantissa := 0
  fallingCorrectedShiftMantissa := 0
  orientationAverageShiftMantissa := 0
  temperatureResolutionCelsius := 0
  dopplerSensitivityCalibrated := false
  inherentOffsetStableUnderInversion := false
  measuredShiftMantissa := 0
  predictedShiftMantissa := 0
  shiftUncertaintyMantissa := 0
  reportedAgreementRatio := 0
  agreementRatioUncertainty := 0
  protectedAtomichronReference := true
  protectedProtonFieldReference := true
  halfSiderealHours := 12
  lithiumFieldGauss := 4700
  lithiumObservedWidthPartsPerMillion := (43 : Real) / 10
  lithiumExpectedWidthPartsPerMillion := 5
  lithiumExpectedWidthUncertaintyPartsPerMillion := 1
  allowedExcessBroadeningCyclesPerSecond := 8
  galacticAngleCosineValue := 1
  legendreP2Value := 1
  selectedAnisotropyRatioValue := (1 : Real) / 10 ^ 20
  averageKineticEnergyValue := 1
  anisotropicBindingEnergyShiftValue := (1 : Real) / 10 ^ 20
  atomicBoundRatio := (1 : Real) / 10 ^ 10
  nuclearBoundRatio := (1 : Real) / 10 ^ 20
  galacticP2EstimateRatio := (3 : Real) / 10 ^ 10
  nuclearStructureConversionEstablished := true
  exactMassIsotropyEstablished := false
  otherAngularDependenceTested := false
  arbitraryDirectionTested := false
  completeParentTheoryEstablished := false

theorem physical_pound_rebka_values_preserve_finite_reversal_agreement :
    PhysicalPoundRebkaControlledRedshiftAgreementAt
        physicalPoundRebka1960ResonanceReadout /\
      physicalPoundRebka1960ResonanceReadout.measuredShiftMantissa ≠
        physicalPoundRebka1960ResonanceReadout.predictedShiftMantissa := by
  norm_num [PhysicalPoundRebkaControlledRedshiftAgreementAt,
    physicalPoundRebka1960ResonanceReadout]

theorem physical_hughes_values_preserve_protected_p2_bound_and_open_scope :
    PhysicalHughesControlledP2NuclearBoundAt
        physicalHughes1960NuclearResonanceReadout /\
      physicalHughes1960NuclearResonanceReadout.nuclearBoundRatio <
        physicalHughes1960NuclearResonanceReadout.atomicBoundRatio := by
  have half : (1 : Real) = 2 * ((1 : Real) / 2) := by
    norm_num
  norm_num [PhysicalHughesControlledP2NuclearBoundAt,
    physicalHughes1960NuclearResonanceReadout, div_eq_mul_inv]
  exact half

noncomputable def poundWrongEffectiveBaselineReadout :
    PhysicalControlledResonanceSourceReadout :=
  { physicalPoundRebka1960ResonanceReadout with
    reversalEffectiveBaselineFeet := 74 }

noncomputable def poundDriftingInherentOffsetReadout :
    PhysicalControlledResonanceSourceReadout :=
  { physicalPoundRebka1960ResonanceReadout with
    inherentOffsetStableUnderInversion := false }

noncomputable def poundMissingDopplerCalibrationReadout :
    PhysicalControlledResonanceSourceReadout :=
  { physicalPoundRebka1960ResonanceReadout with
    dopplerSensitivityCalibrated := false }

noncomputable def poundWrongReportedRatioReadout :
    PhysicalControlledResonanceSourceReadout :=
  { physicalPoundRebka1960ResonanceReadout with
    reportedAgreementRatio := 0 }

noncomputable def hughesCollapsedGalacticOrientationsReadout :
    PhysicalControlledResonanceSourceReadout :=
  { physicalHughes1960NuclearResonanceReadout with
    secondConfigurationValue := 22 }

noncomputable def hughesUnprotectedAtomichronReadout :
    PhysicalControlledResonanceSourceReadout :=
  { physicalHughes1960NuclearResonanceReadout with
    protectedAtomichronReference := false }

noncomputable def hughesWrongP2PolynomialReadout :
    PhysicalControlledResonanceSourceReadout :=
  { physicalHughes1960NuclearResonanceReadout with
    legendreP2Value := 0 }

noncomputable def hughesWithoutNuclearConversionReadout :
    PhysicalControlledResonanceSourceReadout :=
  { physicalHughes1960NuclearResonanceReadout with
    nuclearStructureConversionEstablished := false }

noncomputable def hughesFalseExactIsotropyReadout :
    PhysicalControlledResonanceSourceReadout :=
  { physicalHughes1960NuclearResonanceReadout with
    exactMassIsotropyEstablished := true }

theorem resonance_source_controls_calibrations_formulas_and_scope_mutations_are_rejected :
    ¬PhysicalPoundRebkaControlledRedshiftAgreementAt
        poundWrongEffectiveBaselineReadout /\
      ¬PhysicalPoundRebkaControlledRedshiftAgreementAt
          poundDriftingInherentOffsetReadout /\
        ¬PhysicalPoundRebkaControlledRedshiftAgreementAt
            poundMissingDopplerCalibrationReadout /\
          ¬PhysicalPoundRebkaControlledRedshiftAgreementAt
              poundWrongReportedRatioReadout /\
            ¬PhysicalHughesControlledP2NuclearBoundAt
                hughesCollapsedGalacticOrientationsReadout /\
              ¬PhysicalHughesControlledP2NuclearBoundAt
                  hughesUnprotectedAtomichronReadout /\
                ¬PhysicalHughesControlledP2NuclearBoundAt
                    hughesWrongP2PolynomialReadout /\
                  ¬PhysicalHughesControlledP2NuclearBoundAt
                      hughesWithoutNuclearConversionReadout /\
                    ¬PhysicalHughesControlledP2NuclearBoundAt
                      hughesFalseExactIsotropyReadout := by
  norm_num [PhysicalPoundRebkaControlledRedshiftAgreementAt,
    PhysicalHughesControlledP2NuclearBoundAt,
    poundWrongEffectiveBaselineReadout,
    poundDriftingInherentOffsetReadout,
    poundMissingDopplerCalibrationReadout,
    poundWrongReportedRatioReadout,
    hughesCollapsedGalacticOrientationsReadout,
    hughesUnprotectedAtomichronReadout,
    hughesWrongP2PolynomialReadout,
    hughesWithoutNuclearConversionReadout,
    hughesFalseExactIsotropyReadout,
    physicalPoundRebka1960ResonanceReadout,
    physicalHughes1960NuclearResonanceReadout]

def physicalControlledResonanceEstablishment :
    EstablishmentStatusContext
      PhysicalControlledResonanceScopeClaim PhysicalControlledResonanceSource where
  establishedAt := fun claim source =>
    match claim, source with
    | .finiteTerrestrialRedshiftAgreement, .poundRebka1960 => True
    | .finiteSelectedGalacticP2Bound,
        .hughesRobinsonBeltranLopez1960 => True
    | _, _ => False

theorem controlled_resonance_source_overclaims_remain_epistemically_unestablished :
    ¬physicalControlledResonanceEstablishment.establishedAt
        .exactMeasuredPredictedShiftEquality .poundRebka1960 /\
      ¬physicalControlledResonanceEstablishment.establishedAt
          .completeEinsteinGravityTheoryEstablished .poundRebka1960 /\
        ¬physicalControlledResonanceEstablishment.establishedAt
            .exactMassIsotropy .hughesRobinsonBeltranLopez1960 /\
          ¬physicalControlledResonanceEstablishment.establishedAt
              .everyAngularDependenceWasTested
                .hughesRobinsonBeltranLopez1960 /\
            ¬physicalControlledResonanceEstablishment.establishedAt
                .everyPreferredDirectionWasTested
                  .hughesRobinsonBeltranLopez1960 /\
              ¬physicalControlledResonanceEstablishment.establishedAt
                .completeMachianTheoryEstablished
                  .hughesRobinsonBeltranLopez1960 := by
  simp [physicalControlledResonanceEstablishment]

inductive MissingControlledResonanceSourceDerivation where
  | absent

def missingControlledResonanceSourceDerivationObtains :
    MissingControlledResonanceSourceDerivation -> Prop :=
  fun _ => False

theorem completed_resonance_test_without_source_derivation_has_no_source_explanation :
    physicalPoundRebkaResonanceContext.NonvacuousControlledResonanceModelTestAt /\
      (physicalPoundRebkaResonanceContext
          |>.DirectStructuralControlledResonanceModelTestExplanationAt) /\
        ¬(physicalPoundRebkaResonanceContext
            |>.SourceStructuralControlledResonanceModelTestExplanationAt
              .absent missingControlledResonanceSourceDerivationObtains) := by
  have realized := physical_pound_rebka_reversal_resonance_test_is_nonvacuous
  refine ⟨realized,
    physicalPoundRebkaResonanceContext
      |>.nonvacuous_controlled_resonance_test_realizes_structural_explanation
        realized,
    ?_⟩
  intro explanation
  exact
    physicalPoundRebkaResonanceContext
      |>.source_structural_resonance_test_explanation_exposes_derivation
        explanation

theorem
    resonance_sources_distinguish_gamma_reversal_p2_null_bounds_references_and_open_scope :
    PhysicalPoundRebkaControlledRedshiftAgreementAt
        physicalPoundRebka1960ResonanceReadout /\
      PhysicalHughesControlledP2NuclearBoundAt
          physicalHughes1960NuclearResonanceReadout /\
        (physicalPoundRebka1960ResonanceReadout.context
            |>.NonvacuousControlledResonanceModelTestAt) /\
          (physicalHughes1960NuclearResonanceReadout.context
              |>.NonvacuousControlledResonanceModelTestAt) /\
            physicalPoundRebka1960ResonanceReadout.measuredShiftMantissa ≠
                physicalPoundRebka1960ResonanceReadout.predictedShiftMantissa /\
              ¬PhysicalPoundRebkaControlledRedshiftAgreementAt
                  poundDriftingInherentOffsetReadout /\
                ¬PhysicalHughesControlledP2NuclearBoundAt
                    hughesUnprotectedAtomichronReadout /\
                  ¬PhysicalHughesControlledP2NuclearBoundAt
                      hughesWithoutNuclearConversionReadout /\
                    ¬physicalControlledResonanceEstablishment.establishedAt
                        .exactMassIsotropy
                          .hughesRobinsonBeltranLopez1960 /\
                      ¬physicalControlledResonanceEstablishment.establishedAt
                        .completeEinsteinGravityTheoryEstablished
                          .poundRebka1960 := by
  obtain ⟨_wrongBaseline, drifting, _uncalibrated, _ratio,
      _collapsed, unprotected, _wrongP2, noConversion, _falseIsotropy⟩ :=
    resonance_source_controls_calibrations_formulas_and_scope_mutations_are_rejected
  obtain ⟨_noEquality, noGravityTheory, noExactIsotropy,
      _noAngular, _noDirections, _noMachTheory⟩ :=
    controlled_resonance_source_overclaims_remain_epistemically_unestablished
  exact
    ⟨physical_pound_rebka_values_preserve_finite_reversal_agreement.1,
      physical_hughes_values_preserve_protected_p2_bound_and_open_scope.1,
      physical_pound_rebka_reversal_resonance_test_is_nonvacuous,
      physical_hughes_sidereal_nuclear_resonance_test_is_nonvacuous,
      physical_pound_rebka_values_preserve_finite_reversal_agreement.2,
      drifting, unprotected, noConversion, noExactIsotropy, noGravityTheory⟩

end Countermodels

end ControlledResonanceModelTestContext

end PhysicsLogic.Framework
