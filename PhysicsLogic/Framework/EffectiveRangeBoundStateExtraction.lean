import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Philosophy.Evidence
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Framework.LowEnergyEffectiveRangeReduction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Effective-Range Bound-State Extraction

Bethe 1949 and Blatt-Jackson 1949 independently use a second inference after
establishing their order-`k^2` effective-range laws and before their later
shape-correction analyses. A selected bound state belongs to the same neutral
S-wave channel under an uncoupled-channel approximation, a paper-local
calculation relates that bound state to the effective-range parameters with
controlled approximation status, and an aggregate package of measured binding
and scattering evidence then determines a qualified parameter estimate.

This module composes with `LowEnergyEffectiveRangeReduction`. It does not
define a complete deuteron, an S matrix, analytic continuation, or an
experimental reduction. Its radial-mode realization separates a decaying
asymptotic comparison from a regular full wavefunction and exposes the
error in extracting a range from a truncated binding relation. Bethe's
comparison-wave argument and Blatt-Jackson's explicit S-matrix continuation
remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.Evidence
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

namespace NeutralBoundState

open Filter MeasureTheory
open scoped Topology

noncomputable section

def decayingFactor (inverseLength radius : Real) : Real :=
  Real.exp (-inverseLength * radius)

def growingFactor (inverseLength radius : Real) : Real :=
  Real.exp (inverseLength * radius)

/-- These are asymptotic radial modes, not the regular interior solution. -/
structure RadialMode where
  inverseLength : Real
  decayingAmplitude : Complex
  growingAmplitude : Complex

namespace RadialMode

def valueAt (mode : RadialMode) (radius : Real) : Complex :=
  mode.decayingAmplitude * (decayingFactor mode.inverseLength radius : Complex) +
    mode.growingAmplitude * (growingFactor mode.inverseLength radius : Complex)

def DecaysAtInfinity (mode : RadialMode) : Prop :=
  Tendsto mode.valueAt atTop (𝓝 0)

def NonvacuousBoundMode (mode : RadialMode) : Prop :=
  0 < mode.inverseLength ∧ mode.decayingAmplitude ≠ 0 ∧ mode.DecaysAtInfinity

def RegularAtOrigin (mode : RadialMode) : Prop := mode.valueAt 0 = 0

def radialWeight (mode : RadialMode) : Real :=
  ∫ radius in Set.Ioi (0 : Real), Complex.normSq (mode.valueAt radius)

/-- The physical exterior weight starts at the matching radius, not at the
origin to which the asymptotic comparison can be extrapolated. -/
def radialWeightBeyond (mode : RadialMode) (boundary : Real) : Real :=
  ∫ radius in Set.Ioi boundary, Complex.normSq (mode.valueAt radius)

end RadialMode

theorem decaying_factor_has_derivative (inverseLength radius : Real) :
    HasDerivAt (decayingFactor inverseLength)
      (-inverseLength * decayingFactor inverseLength radius) radius := by
  change HasDerivAt (fun value : Real => Real.exp (-inverseLength * value))
    (-inverseLength * Real.exp (-inverseLength * radius)) radius
  simpa [mul_comm] using
    ((hasDerivAt_id radius).const_mul (-inverseLength)).exp

theorem decaying_factor_origin_data (inverseLength : Real) :
    decayingFactor inverseLength 0 = 1 ∧
      deriv (decayingFactor inverseLength) 0 = -inverseLength := by
  constructor
  · simp [decayingFactor]
  · rw [(decaying_factor_has_derivative inverseLength 0).deriv]
    simp [decayingFactor]

theorem positive_inverse_length_gives_decay (inverseLength : Real)
    (positive : 0 < inverseLength) :
    Tendsto (decayingFactor inverseLength) atTop (𝓝 0) := by
  have exponent : Tendsto (fun radius : Real => -inverseLength * radius) atTop atBot :=
    tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr positive) tendsto_id
  exact Real.tendsto_exp_atBot.comp exponent

namespace RadialMode

theorem scaled_value_separates_the_growing_coefficient (mode : RadialMode) (radius : Real) :
    (decayingFactor mode.inverseLength radius : Complex) * mode.valueAt radius =
      mode.decayingAmplitude * (decayingFactor (2 * mode.inverseLength) radius : Complex) +
        mode.growingAmplitude := by
  have inverse : (decayingFactor mode.inverseLength radius : Complex) *
      (growingFactor mode.inverseLength radius : Complex) = 1 := by
    rw [← Complex.ofReal_mul, decayingFactor, growingFactor, ← Real.exp_add]
    simp
  have twice : (decayingFactor mode.inverseLength radius : Complex) *
      (decayingFactor mode.inverseLength radius : Complex) =
      (decayingFactor (2 * mode.inverseLength) radius : Complex) := by
    rw [← Complex.ofReal_mul]
    congr 1
    unfold decayingFactor
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = mode.decayingAmplitude *
        ((decayingFactor mode.inverseLength radius : Complex) *
          (decayingFactor mode.inverseLength radius : Complex)) +
      mode.growingAmplitude *
        ((decayingFactor mode.inverseLength radius : Complex) *
          (growingFactor mode.inverseLength radius : Complex)) := by unfold valueAt; ring
    _ = _ := by rw [twice, inverse, mul_one]

theorem scaled_mode_tends_to_growing_amplitude (mode : RadialMode)
    (positive : 0 < mode.inverseLength) :
    Tendsto (fun radius => (decayingFactor mode.inverseLength radius : Complex) * mode.valueAt radius)
      atTop (𝓝 mode.growingAmplitude) := by
  have decay : Tendsto (fun radius => (decayingFactor (2 * mode.inverseLength) radius : Complex))
      atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).comp
      (positive_inverse_length_gives_decay (2 * mode.inverseLength) (by positivity))
  simpa only [mode.scaled_value_separates_the_growing_coefficient, mul_zero, zero_add] using
    (decay.const_mul mode.decayingAmplitude).add_const mode.growingAmplitude

theorem decay_iff_growing_amplitude_zero (mode : RadialMode)
    (positive : 0 < mode.inverseLength) :
    mode.DecaysAtInfinity ↔ mode.growingAmplitude = 0 := by
  have decay : Tendsto (fun radius => (decayingFactor mode.inverseLength radius : Complex))
      atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).comp
      (positive_inverse_length_gives_decay mode.inverseLength positive)
  constructor
  · intro bound
    exact tendsto_nhds_unique (mode.scaled_mode_tends_to_growing_amplitude positive)
      (by simpa using decay.mul bound)
  · intro absent
    change Tendsto (fun radius => mode.decayingAmplitude *
      (decayingFactor mode.inverseLength radius : Complex) + mode.growingAmplitude *
        (growingFactor mode.inverseLength radius : Complex)) atTop (𝓝 0)
    simpa only [absent, zero_mul, add_zero, mul_zero] using decay.const_mul mode.decayingAmplitude

theorem no_growing_component_realizes_bound_mode (mode : RadialMode)
    (positive : 0 < mode.inverseLength) (active : mode.decayingAmplitude ≠ 0)
    (absent : mode.growingAmplitude = 0) : mode.NonvacuousBoundMode :=
  ⟨positive, active, (mode.decay_iff_growing_amplitude_zero positive).mpr absent⟩

theorem decaying_mode_norm_square (mode : RadialMode)
    (absent : mode.growingAmplitude = 0) (radius : Real) :
    Complex.normSq (mode.valueAt radius) =
      Complex.normSq mode.decayingAmplitude * Real.exp (-(2 * mode.inverseLength) * radius) := by
  rw [valueAt, absent, zero_mul, add_zero, Complex.normSq_mul, Complex.normSq_ofReal]
  unfold decayingFactor
  rw [← Real.exp_add]
  congr 2
  ring

theorem bound_mode_has_integrable_radial_weight (mode : RadialMode)
    (bound : mode.NonvacuousBoundMode) :
    IntegrableOn (fun radius => Complex.normSq (mode.valueAt radius)) (Set.Ioi 0) := by
  have absent := (mode.decay_iff_growing_amplitude_zero bound.1).mp bound.2.2
  have integrable := (integrableOn_exp_mul_Ioi
    (a := -(2 * mode.inverseLength)) (by linarith [bound.1]) 0).const_mul
      (Complex.normSq mode.decayingAmplitude)
  simpa only [mode.decaying_mode_norm_square absent] using integrable

theorem bound_mode_radial_weight_is_computed (mode : RadialMode)
    (bound : mode.NonvacuousBoundMode) :
    mode.radialWeight = Complex.normSq mode.decayingAmplitude / (2 * mode.inverseLength) := by
  have absent := (mode.decay_iff_growing_amplitude_zero bound.1).mp bound.2.2
  unfold radialWeight
  simp_rw [mode.decaying_mode_norm_square absent]
  calc
    _ = Complex.normSq mode.decayingAmplitude *
        (∫ radius in Set.Ioi (0 : Real), Real.exp (-(2 * mode.inverseLength) * radius)) :=
      integral_const_mul _ _
    _ = _ := by
      rw [integral_exp_mul_Ioi (by linarith [bound.1])]
      simp [div_eq_mul_inv]

theorem bound_mode_has_positive_radial_weight (mode : RadialMode)
    (bound : mode.NonvacuousBoundMode) : 0 < mode.radialWeight := by
  rw [mode.bound_mode_radial_weight_is_computed bound]
  exact div_pos (Complex.normSq_pos.mpr bound.2.1) (mul_pos (by norm_num) bound.1)

theorem bound_mode_has_integrable_exterior_weight (mode : RadialMode)
    (bound : mode.NonvacuousBoundMode) (boundary : Real) :
    IntegrableOn (fun radius => Complex.normSq (mode.valueAt radius)) (Set.Ioi boundary) := by
  have absent := (mode.decay_iff_growing_amplitude_zero bound.1).mp bound.2.2
  have integrable := (integrableOn_exp_mul_Ioi
    (a := -(2 * mode.inverseLength)) (by linarith [bound.1]) boundary).const_mul
      (Complex.normSq mode.decayingAmplitude)
  simpa only [mode.decaying_mode_norm_square absent] using integrable

theorem bound_mode_exterior_weight_is_computed (mode : RadialMode)
    (bound : mode.NonvacuousBoundMode) (boundary : Real) :
    mode.radialWeightBeyond boundary = Complex.normSq mode.decayingAmplitude *
      Real.exp (-(2 * mode.inverseLength) * boundary) / (2 * mode.inverseLength) := by
  have absent := (mode.decay_iff_growing_amplitude_zero bound.1).mp bound.2.2
  unfold radialWeightBeyond
  simp_rw [mode.decaying_mode_norm_square absent]
  calc
    _ = Complex.normSq mode.decayingAmplitude *
        (∫ radius in Set.Ioi boundary, Real.exp (-(2 * mode.inverseLength) * radius)) :=
      integral_const_mul _ _
    _ = _ := by
      rw [integral_exp_mul_Ioi (by linarith [bound.1])]
      ring

theorem bound_mode_exterior_weight_is_positive (mode : RadialMode)
    (bound : mode.NonvacuousBoundMode) (boundary : Real) :
    0 < mode.radialWeightBeyond boundary := by
  rw [mode.bound_mode_exterior_weight_is_computed bound]
  exact div_pos (mul_pos (Complex.normSq_pos.mpr bound.2.1) (Real.exp_pos _))
    (mul_pos (by norm_num) bound.1)

/-- A normalized asymptotic comparison must not be mistaken for the regular
radial solution at the origin. The interior matching problem is separate. -/
theorem nonvacuous_bound_mode_is_not_regular_at_origin (mode : RadialMode)
    (bound : mode.NonvacuousBoundMode) : ¬mode.RegularAtOrigin := by
  have absent := (mode.decay_iff_growing_amplitude_zero bound.1).mp bound.2.2
  simpa [RegularAtOrigin, valueAt, decayingFactor, growingFactor, absent] using bound.2.1

end RadialMode

def bindingEnergy (hbar reducedMass inverseLength : Real) : Real :=
  -(hbar ^ 2 * inverseLength ^ 2) / (2 * reducedMass)

theorem positive_binding_scale_has_negative_energy (hbar reducedMass inverseLength : Real)
    (planck : 0 < hbar) (mass : 0 < reducedMass) (positive : 0 < inverseLength) :
    bindingEnergy hbar reducedMass inverseLength < 0 := by
  unfold bindingEnergy
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sq_pos_of_pos planck)
    (sq_pos_of_pos positive))) (mul_pos (by norm_num) mass)

def effectiveRangeResidual (inverseScatteringLength effectiveRange inverseLength : Real) : Real :=
  inverseLength - inverseScatteringLength - effectiveRange / 2 * inverseLength ^ 2

def extractedRange (inverseScatteringLength inverseLength : Real) : Real :=
  2 * (inverseLength - inverseScatteringLength) / inverseLength ^ 2

theorem exact_range_replacement_has_explicit_residual
    (inverseScatteringLength exactRange effectiveRange inverseLength : Real)
    (relation : inverseScatteringLength = inverseLength - inverseLength ^ 2 / 2 * exactRange) :
    effectiveRangeResidual inverseScatteringLength effectiveRange inverseLength =
      inverseLength ^ 2 / 2 * (exactRange - effectiveRange) := by
  rw [effectiveRangeResidual, relation]
  ring

theorem range_extraction_error_is_scaled_binding_residual
    (inverseScatteringLength effectiveRange inverseLength : Real) (nonzero : inverseLength ≠ 0) :
    extractedRange inverseScatteringLength inverseLength - effectiveRange =
      2 / inverseLength ^ 2 * effectiveRangeResidual inverseScatteringLength effectiveRange inverseLength := by
  unfold extractedRange effectiveRangeResidual
  field_simp [nonzero]

theorem controlled_binding_residual_bounds_range_error
    (inverseScatteringLength effectiveRange inverseLength tolerance : Real)
    (positive : 0 < inverseLength)
    (controlled : |effectiveRangeResidual inverseScatteringLength effectiveRange inverseLength| ≤ tolerance) :
    |extractedRange inverseScatteringLength inverseLength - effectiveRange| ≤
      2 / inverseLength ^ 2 * tolerance := by
  rw [range_extraction_error_is_scaled_binding_residual _ _ _ positive.ne', abs_mul,
    abs_of_nonneg (by positivity : (0 : Real) ≤ 2 / inverseLength ^ 2)]
  exact mul_le_mul_of_nonneg_left controlled (by positivity)

namespace Countermodels

def decayingComparison : RadialMode := ⟨1, 1, 0⟩

theorem normalized_decaying_comparison_is_not_a_regular_interior_wave :
    decayingComparison.NonvacuousBoundMode ∧ ¬decayingComparison.RegularAtOrigin := by
  have bound : decayingComparison.NonvacuousBoundMode :=
    decayingComparison.no_growing_component_realizes_bound_mode (by norm_num [decayingComparison])
      (by norm_num [decayingComparison]) rfl
  exact ⟨bound, decayingComparison.nonvacuous_bound_mode_is_not_regular_at_origin bound⟩

def growingContamination : RadialMode := ⟨1, 1, 1⟩

theorem negative_energy_does_not_exclude_a_growing_radial_mode :
    bindingEnergy 1 (1 / 2) growingContamination.inverseLength = -1 ∧
      growingContamination.decayingAmplitude ≠ 0 ∧ ¬growingContamination.DecaysAtInfinity := by
  refine ⟨?_, by norm_num [growingContamination], ?_⟩
  · norm_num [bindingEnergy, growingContamination]
    exact div_one (-1 : Real)
  · rw [growingContamination.decay_iff_growing_amplitude_zero (by norm_num [growingContamination])]
    norm_num [growingContamination]

theorem truncated_binding_equation_has_two_positive_roots :
    effectiveRangeResidual (7 / 32) 1 (1 / 4) = 0 ∧
      effectiveRangeResidual (7 / 32) 1 (7 / 4) = 0 ∧
        (0 : Real) < 1 / 4 ∧ (0 : Real) < 7 / 4 ∧
          (1 : Real) * (1 / 4) < 1 ∧ ¬(1 : Real) * (7 / 4) < 1 := by
  norm_num [effectiveRangeResidual]
  rfl

end Countermodels

end
end NeutralBoundState

universe
  uChannel uEnergy uRegime uParameterization uExperiment uParameter
  uTheory uWorld uDerivation

/--
Proof-free data selected by the shared bound-state extraction. The exact
parent reduction is retained as one component, together with the three new
physical indices and all eight extraction-specific relation families used by
this route. `Experiment` denotes a paper-local evidence package and may
aggregate several measurements rather than one apparatus or run.
-/
structure EffectiveRangeBoundStateExtractionModel
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Parameterization : Type uParameterization)
    (Experiment : Type uExperiment)
    (Parameter : Type uParameter) where
  reduction :
    EffectiveRangeReductionCalculationModel
      Channel Energy Regime Parameterization
  boundStateEnergy : Energy
  experiment : Experiment
  extractedParameter : Parameter
  boundStateAt : Channel → Energy → Regime → Prop
  uncoupledSWaveApproximationAt : Channel → Energy → Regime → Prop
  boundStateRelationCalculatedAt : Channel → Energy → Regime → Prop
  boundStateRelationControlledAt : Channel → Energy → Regime → Prop
  bindingDatumMeasuredAt :
    Experiment → Channel → Energy → Regime → Prop
  lowEnergyScatteringDatumMeasuredAt :
    Experiment → Channel → Energy → Regime → Prop
  parameterExtractedAt :
    Experiment → Channel → Parameter → Regime → Prop
  parameterEstimateQualifiedAt :
    Experiment → Channel → Parameter → Regime → Prop

/--
The channel-indexed parameter estimate supported by one completed extraction.
The evidence projection below keeps this estimate distinct from the full
technical calculation model and from any claim that the estimate is exact.
-/
structure QualifiedEffectiveRangeParameterEstimate
    (Channel : Type uChannel) (Parameter : Type uParameter) where
  channel : Channel
  parameter : Parameter

/--
Proof-free constraint selected by the common bound-state extraction route.
It retains the exact technical model but no proof that the route applies and
no extracted-parameter output.
-/
structure EffectiveRangeBoundStateExtractionConstraint
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Parameterization : Type uParameterization)
    (Experiment : Type uExperiment)
    (Parameter : Type uParameter) where
  model :
    EffectiveRangeBoundStateExtractionModel
      Channel Energy Regime Parameterization Experiment Parameter

/--
Proof-free source constraint for one paper-local bound-state extraction.
The typed token and its proposition-valued interpretation distinguish routes
with the same effective-range estimate without storing evidence that either
the source or the extraction output obtains.
-/
structure EffectiveRangeBoundStateExtractionSourceConstraint
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Parameterization : Type uParameterization)
    (Experiment : Type uExperiment)
    (Parameter : Type uParameter)
    (Derivation : Type uDerivation) where
  model :
    EffectiveRangeBoundStateExtractionModel
      Channel Energy Regime Parameterization Experiment Parameter
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

namespace EffectiveRangeBoundStateExtractionModel

variable
  {Channel : Type uChannel}
  {Energy : Type uEnergy}
  {Regime : Type uRegime}
  {Parameterization : Type uParameterization}
  {Experiment : Type uExperiment}
  {Parameter : Type uParameter}

/-
The direct physical content of the composed extraction, independent of a
paper-boundary equality certificate. The parent order-`k^2` law must itself be
nonvacuously active before the selected bound state, approximation scope,
controlled relation, measured inputs, and qualified extracted parameter can
count as a completed route.
-/
def NonvacuousEffectiveRangeBoundStateExtractionAt
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) : Prop :=
  model.reduction.NonvacuousTwoParameterEffectiveRangeLawAt ∧
    model.boundStateAt model.reduction.channel model.boundStateEnergy
        model.reduction.regime ∧
      model.uncoupledSWaveApproximationAt
          model.reduction.channel model.boundStateEnergy
            model.reduction.regime ∧
        model.boundStateRelationCalculatedAt
            model.reduction.channel model.boundStateEnergy
              model.reduction.regime ∧
          model.boundStateRelationControlledAt
              model.reduction.channel model.boundStateEnergy
                model.reduction.regime ∧
            model.bindingDatumMeasuredAt model.experiment
              model.reduction.channel model.boundStateEnergy
                model.reduction.regime ∧
              model.lowEnergyScatteringDatumMeasuredAt model.experiment
                  model.reduction.channel model.reduction.selectedEnergy
                    model.reduction.regime ∧
                model.parameterExtractedAt model.experiment
                    model.reduction.channel model.extractedParameter
                      model.reduction.regime ∧
                  model.parameterEstimateQualifiedAt model.experiment
                    model.reduction.channel model.extractedParameter
                      model.reduction.regime

/-- The channel and parameter selected by this exact extraction model. -/
def selectedQualifiedParameterEstimate
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) :
    QualifiedEffectiveRangeParameterEstimate Channel Parameter where
  channel := model.reduction.channel
  parameter := model.extractedParameter

/-- Exact proof-free route constraint selected by this extraction model. -/
def selectedEffectiveRangeBoundStateExtractionConstraint
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) :
    EffectiveRangeBoundStateExtractionConstraint
      Channel Energy Regime Parameterization Experiment Parameter where
  model := model

/-- Exact proof-free source constraint selected by a model and derivation. -/
def selectedEffectiveRangeBoundStateExtractionSourceConstraint
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    EffectiveRangeBoundStateExtractionSourceConstraint
      Channel Energy Regime Parameterization Experiment Parameter Derivation
    where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/--
Interpret the aggregate binding-and-scattering package as evidence for one
qualified effective-range parameter estimate.

Accessibility fixes the selected evidence package and regime. Obtaining the
evidence requires both measured inputs. The support relation additionally
retains the nonvacuous parent law, selected bound state and uncoupled scope,
calculated and controlled bound-state relation, extraction, and qualification.
It asserts neither exactness of the estimate nor truth of a larger theory.
-/
def toQualifiedParameterEvidenceContext
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) :
    ModelEvidenceContext
      (QualifiedEffectiveRangeParameterEstimate Channel Parameter)
      Experiment Regime where
  accessible := fun evidence regime =>
    evidence = model.experiment ∧ regime = model.reduction.regime
  obtains := fun evidence regime =>
    model.bindingDatumMeasuredAt evidence model.reduction.channel
        model.boundStateEnergy regime ∧
      model.lowEnergyScatteringDatumMeasuredAt evidence
        model.reduction.channel model.reduction.selectedEnergy regime
  supportsModel := fun evidence estimate regime =>
    estimate = model.selectedQualifiedParameterEstimate ∧
      model.reduction.NonvacuousTwoParameterEffectiveRangeLawAt ∧
        model.boundStateAt estimate.channel model.boundStateEnergy regime ∧
          model.uncoupledSWaveApproximationAt
              estimate.channel model.boundStateEnergy regime ∧
            model.boundStateRelationCalculatedAt
                estimate.channel model.boundStateEnergy regime ∧
              model.boundStateRelationControlledAt
                  estimate.channel model.boundStateEnergy regime ∧
                model.parameterExtractedAt evidence estimate.channel
                    estimate.parameter regime ∧
                  model.parameterEstimateQualifiedAt evidence estimate.channel
                    estimate.parameter regime

/-- Direct evidence support for the selected qualified parameter estimate. -/
def QualifiedParameterEvidenceSupportAt
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) : Prop :=
  model.toQualifiedParameterEvidenceContext.SupportsModel
    model.experiment model.selectedQualifiedParameterEstimate
      model.reduction.regime

/--
A completed bound-state extraction realizes evidence support for its selected
qualified parameter estimate without promoting that support to exactness,
theory truth, or prediction.
-/
theorem nonvacuous_bound_state_extraction_realizes_qualified_parameter_evidence_support
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter)
    (established : model.NonvacuousEffectiveRangeBoundStateExtractionAt) :
    model.QualifiedParameterEvidenceSupportAt := by
  rcases established with
    ⟨parentLaw, boundState, uncoupled, relation, controlled,
      bindingDatum, scatteringDatum, extracted, qualified⟩
  exact
    ⟨⟨rfl, rfl⟩, ⟨bindingDatum, scatteringDatum⟩,
      ⟨rfl, parentLaw, boundState, uncoupled, relation, controlled,
        extracted, qualified⟩⟩

end EffectiveRangeBoundStateExtractionModel

structure EffectiveRangeBoundStateExtractionTheory
    (Theory : Type uTheory)
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Parameterization : Type uParameterization)
    (Experiment : Type uExperiment)
    (Parameter : Type uParameter) where
  theory : Theory
  calculation :
    EffectiveRangeBoundStateExtractionModel
      Channel Energy Regime Parameterization Experiment Parameter

structure EffectiveRangeBoundStateExtractionWorld
    (World : Type uWorld)
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Parameterization : Type uParameterization)
    (Experiment : Type uExperiment)
    (Parameter : Type uParameter) where
  world : World
  calculation :
    EffectiveRangeBoundStateExtractionModel
      Channel Energy Regime Parameterization Experiment Parameter

inductive EffectiveRangeBoundStateExtractionClaim where
  | selectedEffectiveRangeBoundStateExtractionSemantics
  | twoParameterEffectiveRangeLawEstablished
  | boundStateSelected
  | uncoupledSWaveApproximation
  | boundStateRelationCalculation
  | boundStateRelationCalculated
  | boundStateRelationControlled
  | empiricalInputsAvailable
  | parameterExtractionCalculation
  | parameterExtracted
  | parameterEstimateQualified
  | establishedExtraction
deriving DecidableEq, Repr

/-- Explicit bridges from the shared calculation to theory and world claims. -/
structure EffectiveRangeBoundStateExtractionInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Parameterization : Type uParameterization)
    (Experiment : Type uExperiment)
    (Parameter : Type uParameter) where
  theoryUsesExtractionModel :
    Theory →
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter →
      Prop
  extractionModelRepresentsWorld :
    EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter →
      World → Prop
  theoryClaim :
    Theory →
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter →
      EffectiveRangeBoundStateExtractionClaim → Prop
  physicalClaim :
    World →
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter →
      EffectiveRangeBoundStateExtractionClaim → Prop

/--
Shared semantics for extracting a qualified low-energy parameter estimate from
a bound-state relation and empirical scattering data. `Experiment` is an opaque
paper-local evidence package, so one selected value may aggregate binding,
cross-section, and amplitude measurements.
-/
structure EffectiveRangeBoundStateExtractionContext
    (Channel : Type uChannel)
    (Energy : Type uEnergy)
    (Regime : Type uRegime)
    (Parameterization : Type uParameterization)
    (Experiment : Type uExperiment)
    (Parameter : Type uParameter) where
  reduction :
    LowEnergyEffectiveRangeContext
      Channel Energy Regime Parameterization
  selectedBoundStateEnergy : Energy
  selectedExperiment : Experiment
  selectedExtractedParameter : Parameter
  boundStateAt : Channel → Energy → Regime → Prop
  uncoupledSWaveApproximationAt : Channel → Energy → Regime → Prop
  boundStateRelationCalculatedAt : Channel → Energy → Regime → Prop
  boundStateRelationControlledAt : Channel → Energy → Regime → Prop
  bindingDatumMeasuredAt :
    Experiment → Channel → Energy → Regime → Prop
  lowEnergyScatteringDatumMeasuredAt :
    Experiment → Channel → Energy → Regime → Prop
  parameterExtractedAt :
    Experiment → Channel → Parameter → Regime → Prop
  parameterEstimateQualifiedAt :
    Experiment → Channel → Parameter → Regime → Prop

namespace EffectiveRangeBoundStateExtractionContext

variable
  {Channel : Type uChannel}
  {Energy : Type uEnergy}
  {Regime : Type uRegime}
  {Parameterization : Type uParameterization}
  {Experiment : Type uExperiment}
  {Parameter : Type uParameter}
  (context :
    EffectiveRangeBoundStateExtractionContext
      Channel Energy Regime Parameterization Experiment Parameter)

def modelAt
    (reduction :
      EffectiveRangeReductionCalculationModel
        Channel Energy Regime Parameterization)
    (boundStateEnergy : Energy)
    (experiment : Experiment)
    (parameter : Parameter) :
    EffectiveRangeBoundStateExtractionModel
      Channel Energy Regime Parameterization Experiment Parameter where
  reduction := reduction
  boundStateEnergy := boundStateEnergy
  experiment := experiment
  extractedParameter := parameter
  boundStateAt := context.boundStateAt
  uncoupledSWaveApproximationAt :=
    context.uncoupledSWaveApproximationAt
  boundStateRelationCalculatedAt :=
    context.boundStateRelationCalculatedAt
  boundStateRelationControlledAt :=
    context.boundStateRelationControlledAt
  bindingDatumMeasuredAt := context.bindingDatumMeasuredAt
  lowEnergyScatteringDatumMeasuredAt :=
    context.lowEnergyScatteringDatumMeasuredAt
  parameterExtractedAt := context.parameterExtractedAt
  parameterEstimateQualifiedAt := context.parameterEstimateQualifiedAt

/--
The unique child model fixed by the context's exact parent reduction, three
new physical selections, and eight extraction-specific relation families.
-/
def selectedModel :
    EffectiveRangeBoundStateExtractionModel
      Channel Energy Regime Parameterization Experiment Parameter :=
  context.modelAt context.reduction.selectedModel
    context.selectedBoundStateEnergy context.selectedExperiment
      context.selectedExtractedParameter

/--
Exact child semantics requires the supplied model to be the context's unique
composed model, not one reconstructed from its own parent or child indices.
-/
def SelectedEffectiveRangeBoundStateExtractionSemanticsAt
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) : Prop :=
  model = context.selectedModel

def BoundStateSetupAt
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) : Prop :=
  context.reduction.EstablishedTwoParameterEffectiveRangeLawAt
      model.reduction ∧
    model.boundStateAt model.reduction.channel model.boundStateEnergy
        model.reduction.regime ∧
      model.uncoupledSWaveApproximationAt
        model.reduction.channel model.boundStateEnergy model.reduction.regime

def BoundStateRelationCalculationAt
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) : Prop :=
  context.BoundStateSetupAt model →
    model.boundStateRelationCalculatedAt
        model.reduction.channel model.boundStateEnergy model.reduction.regime ∧
      model.boundStateRelationControlledAt
        model.reduction.channel model.boundStateEnergy model.reduction.regime

def EmpiricalExtractionSetupAt
    (_context :
      EffectiveRangeBoundStateExtractionContext
        Channel Energy Regime Parameterization Experiment Parameter)
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) : Prop :=
  model.bindingDatumMeasuredAt model.experiment model.reduction.channel
      model.boundStateEnergy model.reduction.regime ∧
    model.lowEnergyScatteringDatumMeasuredAt model.experiment
      model.reduction.channel model.reduction.selectedEnergy
        model.reduction.regime

/--
The exact pre-output child setup used for theory/model/world grounding. It
requires the context-selected composed model, an established parent
two-parameter law, the selected bound state, the uncoupled S-wave scope, and
both measured inputs. It assumes neither the bound-state relation calculation
nor the extracted and qualified parameter estimate.
-/
def SelectedEffectiveRangeBoundStateExtractionSetupAt
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) : Prop :=
  context.SelectedEffectiveRangeBoundStateExtractionSemanticsAt model ∧
    context.BoundStateSetupAt model ∧
      context.EmpiricalExtractionSetupAt model

def ParameterExtractionCalculationAt
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) : Prop :=
  context.BoundStateSetupAt model →
    model.boundStateRelationCalculatedAt
        model.reduction.channel model.boundStateEnergy model.reduction.regime →
      model.boundStateRelationControlledAt
          model.reduction.channel model.boundStateEnergy
            model.reduction.regime →
        context.EmpiricalExtractionSetupAt model →
          model.parameterExtractedAt model.experiment model.reduction.channel
                model.extractedParameter model.reduction.regime ∧
            model.parameterEstimateQualifiedAt model.experiment
              model.reduction.channel model.extractedParameter
                model.reduction.regime

def EffectiveRangeBoundStateExtractionRouteApplicableAt
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) : Prop :=
  context.SelectedEffectiveRangeBoundStateExtractionSemanticsAt model ∧
    context.BoundStateSetupAt model ∧
      context.BoundStateRelationCalculationAt model ∧
        context.EmpiricalExtractionSetupAt model ∧
          context.ParameterExtractionCalculationAt model

/-!
The route structural projection explains one qualified parameter estimate,
not an exact interaction, a detailed potential shape, or a whole nuclear
theory. Satisfaction requires the exact context-selected child model and the
complete parent-law, bound-state, relation, empirical, and extraction route.
-/
def toStructuralExplanationContext
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) :
    StructuralExplanationContext
      (EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter)
      (EffectiveRangeBoundStateExtractionConstraint
        Channel Energy Regime Parameterization Experiment Parameter)
      (QualifiedEffectiveRangeParameterEstimate Channel Parameter)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedEffectiveRangeBoundStateExtractionConstraint ∧
        regime = model.reduction.regime ∧
          context.EffectiveRangeBoundStateExtractionRouteApplicableAt
            candidate
  phenomenonObtains := fun candidate estimate regime =>
    candidate = model ∧
      estimate = model.selectedQualifiedParameterEstimate ∧
        regime = model.reduction.regime ∧
          candidate.NonvacuousEffectiveRangeBoundStateExtractionAt

/-!
The source-sensitive projection keeps the same route and qualified estimate
but additionally requires one realized typed paper derivation. Thus Bethe's
comparison-wave specialization and Blatt-Jackson's scattering-matrix
continuation cannot be exchanged merely because they yield the same relation.
-/
def toSourceStructuralExplanationContext
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter)
      (EffectiveRangeBoundStateExtractionSourceConstraint
        Channel Energy Regime Parameterization Experiment Parameter
          Derivation)
      (QualifiedEffectiveRangeParameterEstimate Channel Parameter)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedEffectiveRangeBoundStateExtractionSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.reduction.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate
                model.selectedEffectiveRangeBoundStateExtractionConstraint
                  regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Structural explanation by the complete shared technical route. -/
def RouteStructuralEffectiveRangeBoundStateExtractionExplanationAt
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedQualifiedParameterEstimate model.reduction.regime

/-- Source-sensitive explanation by one typed paper-local derivation. -/
def SourceStructuralEffectiveRangeBoundStateExtractionExplanationAt
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model model.selectedQualifiedParameterEstimate
      model.reduction.regime

def EstablishedEffectiveRangeBoundStateExtractionAt
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) : Prop :=
  context.SelectedEffectiveRangeBoundStateExtractionSemanticsAt model ∧
    model.NonvacuousEffectiveRangeBoundStateExtractionAt

theorem established_extraction_iff_selected_and_nonvacuous
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter} :
    context.EstablishedEffectiveRangeBoundStateExtractionAt model ↔
      context.SelectedEffectiveRangeBoundStateExtractionSemanticsAt model ∧
        model.NonvacuousEffectiveRangeBoundStateExtractionAt :=
  Iff.rfl

def SharedClaimHoldsAt
    (calculation :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) :
    EffectiveRangeBoundStateExtractionClaim → Prop
  | .selectedEffectiveRangeBoundStateExtractionSemantics =>
      context.SelectedEffectiveRangeBoundStateExtractionSemanticsAt calculation
  | .twoParameterEffectiveRangeLawEstablished =>
      context.reduction.EstablishedTwoParameterEffectiveRangeLawAt
        calculation.reduction
  | .boundStateSelected =>
      calculation.boundStateAt
        calculation.reduction.channel calculation.boundStateEnergy
          calculation.reduction.regime
  | .uncoupledSWaveApproximation =>
      calculation.uncoupledSWaveApproximationAt
        calculation.reduction.channel calculation.boundStateEnergy
          calculation.reduction.regime
  | .boundStateRelationCalculation =>
      context.BoundStateRelationCalculationAt calculation
  | .boundStateRelationCalculated =>
      calculation.boundStateRelationCalculatedAt
        calculation.reduction.channel calculation.boundStateEnergy
          calculation.reduction.regime
  | .boundStateRelationControlled =>
      calculation.boundStateRelationControlledAt
        calculation.reduction.channel calculation.boundStateEnergy
          calculation.reduction.regime
  | .empiricalInputsAvailable =>
      context.EmpiricalExtractionSetupAt calculation
  | .parameterExtractionCalculation =>
      context.ParameterExtractionCalculationAt calculation
  | .parameterExtracted =>
      calculation.parameterExtractedAt
        calculation.experiment calculation.reduction.channel
          calculation.extractedParameter calculation.reduction.regime
  | .parameterEstimateQualified =>
      calculation.parameterEstimateQualifiedAt
        calculation.experiment calculation.reduction.channel
          calculation.extractedParameter calculation.reduction.regime
  | .establishedExtraction =>
      context.EstablishedEffectiveRangeBoundStateExtractionAt calculation

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveRangeBoundStateExtractionInterpretation
        Theory World Channel Energy Regime Parameterization Experiment
          Parameter) :
    TheoryModelContext
      (EffectiveRangeBoundStateExtractionWorld
        World Channel Energy Regime Parameterization Experiment Parameter)
      (EffectiveRangeBoundStateExtractionTheory
        Theory Channel Energy Regime Parameterization Experiment Parameter)
      (EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter)
      EffectiveRangeBoundStateExtractionClaim
      Unit where
  modelOf calculation theoryUse :=
    theoryUse.calculation = calculation ∧
      context.SelectedEffectiveRangeBoundStateExtractionSetupAt
          calculation ∧
        interpretation.theoryUsesExtractionModel
          theoryUse.theory calculation
  represents calculation representedWorld _ :=
    representedWorld.calculation = calculation ∧
      context.SelectedEffectiveRangeBoundStateExtractionSetupAt
          calculation ∧
        interpretation.extractionModelRepresentsWorld
          calculation representedWorld.world
  modelEntails calculation claim _ :=
    context.SharedClaimHoldsAt calculation claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesExtractionModel
        theoryUse.theory theoryUse.calculation ∧
      interpretation.theoryClaim
        theoryUse.theory theoryUse.calculation claim
  trueIn representedWorld claim _ :=
    interpretation.extractionModelRepresentsWorld
        representedWorld.calculation representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.calculation claim

def extractionTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (calculation :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) :
    EffectiveRangeBoundStateExtractionTheory
      Theory Channel Energy Regime Parameterization Experiment Parameter :=
  ⟨theory, calculation⟩

def extractionWorldAt
    {World : Type uWorld}
    (world : World)
    (calculation :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) :
    EffectiveRangeBoundStateExtractionWorld
      World Channel Energy Regime Parameterization Experiment Parameter :=
  ⟨world, calculation⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveRangeBoundStateExtractionInterpretation
        Theory World Channel Energy Regime Parameterization Experiment
          Parameter)
    (theory : Theory) (world : World)
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) : Prop :=
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory
        model (extractionTheoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (extractionWorldAt world model) ())

def TheoryModelGroundedEffectiveRangeBoundStateExtractionAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveRangeBoundStateExtractionInterpretation
        Theory World Channel Energy Regime Parameterization Experiment
          Parameter)
    (theory : Theory) (world : World)
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) : Prop :=
  context.EstablishedEffectiveRangeBoundStateExtractionAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

theorem setup_calculations_and_data_make_route_applicable
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (selected :
      context.SelectedEffectiveRangeBoundStateExtractionSemanticsAt model)
    (setup :
      context.BoundStateSetupAt model)
    (relationCalculation :
      context.BoundStateRelationCalculationAt model)
    (data :
      context.EmpiricalExtractionSetupAt model)
    (extractionCalculation :
      context.ParameterExtractionCalculationAt model) :
    context.EffectiveRangeBoundStateExtractionRouteApplicableAt model :=
  ⟨selected, setup, relationCalculation, data, extractionCalculation⟩

theorem applicable_route_establishes_effective_range_bound_state_extraction
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (applicable :
      context.EffectiveRangeBoundStateExtractionRouteApplicableAt model) :
    context.EstablishedEffectiveRangeBoundStateExtractionAt model := by
  rcases applicable with
    ⟨selected, setup, relationCalculation, data, extractionCalculation⟩
  rcases relationCalculation setup with ⟨relation, controlled⟩
  rcases extractionCalculation setup relation controlled data with
      ⟨extracted, qualified⟩
  exact
    ⟨selected,
      setup.1.2, setup.2.1, setup.2.2, relation, controlled, data.1, data.2,
        extracted, qualified⟩

/--
The selected route constraint necessitates the qualified parameter estimate.
The proof executes the raw route and does not consume an established,
nonvacuous, evidence-support, or explanation endpoint.
-/
theorem
    selected_effective_range_bound_state_extraction_constraint_necessitates_qualified_estimate
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter) :
    (context.toStructuralExplanationContext model).ConstraintNecessitates
      model.selectedEffectiveRangeBoundStateExtractionConstraint
        model.selectedQualifiedParameterEstimate model.reduction.regime := by
  intro candidate satisfied
  rcases satisfied with
    ⟨candidateEq, _constraintEq, _regimeEq, route⟩
  subst candidate
  have established :=
    context
      |>.applicable_route_establishes_effective_range_bound_state_extraction
        route
  exact ⟨rfl, rfl, rfl, established.2⟩

/-- The raw applicable route structurally explains its qualified estimate. -/
theorem
    applicable_route_realizes_structural_effective_range_bound_state_extraction_explanation
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (route :
      context.EffectiveRangeBoundStateExtractionRouteApplicableAt model) :
    context.RouteStructuralEffectiveRangeBoundStateExtractionExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedEffectiveRangeBoundStateExtractionConstraint
        model.selectedQualifiedParameterEstimate model.reduction.regime
  · exact ⟨rfl, rfl, rfl, route⟩
  · exact
      context
        |>.selected_effective_range_bound_state_extraction_constraint_necessitates_qualified_estimate
          model

/--
A realized paper derivation and the raw applicable route explain the selected
qualified estimate without consuming an established shared extraction,
nonvacuous endpoint, ordinary explanation, or evidence-support endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_structural_effective_range_bound_state_extraction_explanation
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route :
      context.EffectiveRangeBoundStateExtractionRouteApplicableAt model) :
    context.SourceStructuralEffectiveRangeBoundStateExtractionExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedEffectiveRangeBoundStateExtractionSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedQualifiedParameterEstimate model.reduction.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized, ⟨rfl, rfl, rfl, route⟩⟩
  · intro candidate satisfied
    exact
      context
        |>.selected_effective_range_bound_state_extraction_constraint_necessitates_qualified_estimate
          model candidate satisfied.2.2.2.2

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_effective_range_bound_state_extraction_explanation_exposes_derivation
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.SourceStructuralEffectiveRangeBoundStateExtractionExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary qualified
effective-range extraction explanation.
-/
theorem
    source_structural_effective_range_bound_state_extraction_explanation_entails_ordinary_explanation
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.SourceStructuralEffectiveRangeBoundStateExtractionExplanationAt
        model sourceDerivation derivationObtains) :
    context.RouteStructuralEffectiveRangeBoundStateExtractionExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  have ordinarySatisfies := satisfied.2.2.2.2
  exact
    context
      |>.applicable_route_realizes_structural_effective_range_bound_state_extraction_explanation
        ordinarySatisfies.2.2.2

/-- Route explanation entails the complete nonvacuous extraction endpoint. -/
theorem
    structural_effective_range_bound_state_extraction_explanation_entails_nonvacuous_extraction
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (explanation :
      context.RouteStructuralEffectiveRangeBoundStateExtractionExplanationAt
        model) :
    model.NonvacuousEffectiveRangeBoundStateExtractionAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedQualifiedParameterEstimate model.reduction.regime
          explanation
  exact obtains.2.2.2

/-- Source-sensitive explanation entails the same qualified endpoint. -/
theorem
    source_structural_effective_range_bound_state_extraction_explanation_entails_nonvacuous_extraction
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.SourceStructuralEffectiveRangeBoundStateExtractionExplanationAt
        model sourceDerivation derivationObtains) :
    model.NonvacuousEffectiveRangeBoundStateExtractionAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedQualifiedParameterEstimate model.reduction.regime
        explanation
  exact obtains.2.2.2

/--
Source-sensitive structural explanation also realizes the existing evidence
semantics for the selected qualified parameter estimate.
-/
theorem
    source_structural_effective_range_bound_state_extraction_explanation_entails_qualified_parameter_evidence_support
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.SourceStructuralEffectiveRangeBoundStateExtractionExplanationAt
        model sourceDerivation derivationObtains) :
    model.QualifiedParameterEvidenceSupportAt :=
  model.nonvacuous_bound_state_extraction_realizes_qualified_parameter_evidence_support
    (context
      |>.source_structural_effective_range_bound_state_extraction_explanation_entails_nonvacuous_extraction
        explanation)

theorem established_extraction_exposes_selected_semantics
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (established :
      context.EstablishedEffectiveRangeBoundStateExtractionAt model) :
    context.SelectedEffectiveRangeBoundStateExtractionSemanticsAt model :=
  established.1

theorem established_extraction_exposes_two_parameter_effective_range_law
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (established :
      context.EstablishedEffectiveRangeBoundStateExtractionAt model) :
    context.reduction.EstablishedTwoParameterEffectiveRangeLawAt
      model.reduction := by
  have parentSelected :
      context.reduction.SelectedEffectiveRangeReductionSemanticsAt
        model.reduction := by
    rw [established.1]
    rfl
  exact ⟨parentSelected, established.2.1⟩

theorem established_extraction_exposes_complete_route
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (established :
      context.EstablishedEffectiveRangeBoundStateExtractionAt model) :
    context.EffectiveRangeBoundStateExtractionRouteApplicableAt model :=
  by
    have parentEstablished :=
      context.established_extraction_exposes_two_parameter_effective_range_law
        established
    rcases established with
      ⟨selected, _parentLaw, boundState, uncoupled, relation, controlled,
        bindingDatum, scatteringDatum, extracted, qualified⟩
    exact
      ⟨selected, ⟨parentEstablished, boundState, uncoupled⟩,
        fun _setup => ⟨relation, controlled⟩,
        ⟨bindingDatum, scatteringDatum⟩,
        fun _setup _relation _controlled _data => ⟨extracted, qualified⟩⟩

theorem
    established_extraction_exhibits_nonvacuous_bound_state_extraction
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (established :
      context.EstablishedEffectiveRangeBoundStateExtractionAt model) :
    model.NonvacuousEffectiveRangeBoundStateExtractionAt :=
  established.2

/--
An exactly selected established extraction supports its qualified parameter
estimate through the generic evidence semantics.
-/
theorem established_extraction_realizes_qualified_parameter_evidence_support
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (established :
      context.EstablishedEffectiveRangeBoundStateExtractionAt model) :
    model.QualifiedParameterEvidenceSupportAt :=
  model.nonvacuous_bound_state_extraction_realizes_qualified_parameter_evidence_support
    established.2

theorem established_extraction_exposes_controlled_relation_and_qualified_parameter
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (established :
      context.EstablishedEffectiveRangeBoundStateExtractionAt model) :
    model.boundStateRelationCalculatedAt
        model.reduction.channel model.boundStateEnergy model.reduction.regime ∧
        model.boundStateRelationControlledAt
          model.reduction.channel model.boundStateEnergy
            model.reduction.regime ∧
        model.parameterExtractedAt model.experiment model.reduction.channel
            model.extractedParameter model.reduction.regime ∧
          model.parameterEstimateQualifiedAt model.experiment
            model.reduction.channel model.extractedParameter
              model.reduction.regime := by
  rcases established with
    ⟨_selected, _parentLaw, _boundState, _uncoupled, relation, controlled,
      _bindingDatum, _scatteringDatum, extracted, qualified⟩
  exact ⟨relation, controlled, extracted, qualified⟩

theorem established_extraction_realizes_every_shared_claim
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (established :
      context.EstablishedEffectiveRangeBoundStateExtractionAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  intro claim
  have route := context.established_extraction_exposes_complete_route established
  have parentEstablished :=
    context.established_extraction_exposes_two_parameter_effective_range_law
      established
  rcases established with
    ⟨selected, parentLaw, boundState, uncoupled, relation, controlled,
      bindingDatum, scatteringDatum, extracted, qualified⟩
  rcases route with
    ⟨_selected, _setup, relationCalculation, _data,
      extractionCalculation⟩
  cases claim with
  | selectedEffectiveRangeBoundStateExtractionSemantics => exact selected
  | twoParameterEffectiveRangeLawEstablished =>
      exact parentEstablished
  | boundStateSelected => exact boundState
  | uncoupledSWaveApproximation => exact uncoupled
  | boundStateRelationCalculation => exact relationCalculation
  | boundStateRelationCalculated => exact relation
  | boundStateRelationControlled => exact controlled
  | empiricalInputsAvailable => exact ⟨bindingDatum, scatteringDatum⟩
  | parameterExtractionCalculation => exact extractionCalculation
  | parameterExtracted => exact extracted
  | parameterEstimateQualified => exact qualified
  | establishedExtraction =>
      exact
        ⟨selected, parentLaw, boundState, uncoupled, relation, controlled,
          bindingDatum, scatteringDatum, extracted, qualified⟩

/--
Ground one exactly selected bound-state extraction setup through explicit
theory and world bridges. The setup includes the established parent
two-parameter law, selected bound state, uncoupled S-wave scope, and measured
inputs. The conditional transfers assume no
bound-state relation calculation, relation control, parameter extraction,
estimate qualification, technical route, or established child result.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveRangeBoundStateExtractionInterpretation
        Theory World Channel Energy Regime Parameterization Experiment
          Parameter)
    {theory : Theory} {world : World}
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (selectedSetup :
      context.SelectedEffectiveRangeBoundStateExtractionSetupAt model)
    (theoryUse :
      interpretation.theoryUsesExtractionModel theory model)
    (worldRepresentation :
      interpretation.extractionModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (extractionTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (extractionWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact
        ⟨worldRepresentation,
          physicalTransfer claim modelConclusion⟩

theorem grounding_exposes_selected_extraction_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EffectiveRangeBoundStateExtractionInterpretation
        Theory World Channel Energy Regime Parameterization Experiment
          Parameter}
    {theory : Theory} {world : World}
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.SelectedEffectiveRangeBoundStateExtractionSetupAt model :=
  grounding.1.1.2.1

theorem established_extraction_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveRangeBoundStateExtractionInterpretation
        Theory World Channel Energy Regime Parameterization Experiment
          Parameter)
    {theory : Theory} {world : World}
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (established :
      context.EstablishedEffectiveRangeBoundStateExtractionAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedEffectiveRangeBoundStateExtractionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_extraction_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EffectiveRangeBoundStateExtractionInterpretation
        Theory World Channel Energy Regime Parameterization Experiment
          Parameter}
    {theory : Theory} {world : World}
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (grounded :
      context.TheoryModelGroundedEffectiveRangeBoundStateExtractionAt
        interpretation theory world model) :
    context.EffectiveRangeBoundStateExtractionRouteApplicableAt model :=
  context.established_extraction_exposes_complete_route grounded.1

theorem grounded_extraction_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EffectiveRangeBoundStateExtractionInterpretation
        Theory World Channel Energy Regime Parameterization Experiment
          Parameter}
    {theory : Theory} {world : World}
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (grounded :
      context.TheoryModelGroundedEffectiveRangeBoundStateExtractionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_extraction_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EffectiveRangeBoundStateExtractionInterpretation
        Theory World Channel Energy Regime Parameterization Experiment
          Parameter)
    {theory : Theory} {world : World}
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    (grounded :
      context.TheoryModelGroundedEffectiveRangeBoundStateExtractionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (extractionTheoryAt theory model)
          claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (extractionWorldAt world model)
          claim () := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    context.established_extraction_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

open LowEnergyEffectiveRangeContext.Countermodels

def completeReduction :
    LowEnergyEffectiveRangeContext Unit Unit Unit Unit where
  selectedChannel := ()
  selectedZeroEnergy := ()
  selectedEnergy := ()
  selectedRegime := ()
  selectedTwoParameterLaw := ()
  validity := { validAt := fun _ _ => True }
  neutralSWaveChannelAt := fun _ _ => True
  shortRangeInteractionAt := fun _ _ => True
  lowEnergyRelativeToInteractionRangeAt := fun _ _ _ => True
  zeroEnergyReferenceControlledAt := fun _ _ _ _ => True
  scatteringLengthDefinedAt := fun _ _ => True
  effectiveRangeDefinedAt := fun _ _ => True
  twoParameterPhaseLawObtainedAt := fun _ _ _ _ => True
  higherOrderCorrectionCalculatedAt := fun _ _ _ => True
  higherOrderCorrectionSmallAt := fun _ _ _ => True
  detailedInteractionShapeResolvedAt := fun _ _ _ => False

def completeContext :
    EffectiveRangeBoundStateExtractionContext
      Unit Unit Unit Unit Unit Unit where
  reduction := completeReduction
  selectedBoundStateEnergy := ()
  selectedExperiment := ()
  selectedExtractedParameter := ()
  boundStateAt := fun _ _ _ => True
  uncoupledSWaveApproximationAt := fun _ _ _ => True
  boundStateRelationCalculatedAt := fun _ _ _ => True
  boundStateRelationControlledAt := fun _ _ _ => True
  bindingDatumMeasuredAt := fun _ _ _ _ => True
  lowEnergyScatteringDatumMeasuredAt := fun _ _ _ _ => True
  parameterExtractedAt := fun _ _ _ _ => True
  parameterEstimateQualifiedAt := fun _ _ _ _ => True

def completeReductionModel :
    EffectiveRangeReductionCalculationModel Unit Unit Unit Unit :=
  completeReduction.selectedModel

theorem complete_reduction_is_established :
    completeReduction.EstablishedEffectiveRangeReductionAt
      completeReductionModel := by
  apply completeReduction.applicable_route_establishes_effective_range_reduction
  simp [LowEnergyEffectiveRangeContext.EffectiveRangeReductionRouteApplicableAt,
    LowEnergyEffectiveRangeContext.SelectedEffectiveRangeReductionSemanticsAt,
    EffectiveRangeReductionCalculationModel.TechnicalRouteApplicable,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    EffectiveRangeReductionCalculationModel.ZeroEnergyReferenceCalculation,
    EffectiveRangeReductionCalculationModel.TwoParameterReductionCalculation,
    EffectiveRangeReductionCalculationModel.HigherOrderAssessmentCalculation,
    completeReductionModel, LowEnergyEffectiveRangeContext.selectedModel,
    LowEnergyEffectiveRangeContext.modelAt,
    completeReduction]

theorem complete_two_parameter_law_is_established :
    completeReduction.EstablishedTwoParameterEffectiveRangeLawAt
      completeReductionModel := by
  refine ⟨rfl, ?_⟩
  change
    (True ∧ True ∧ True ∧ True) ∧
      True ∧ True ∧ True ∧ True
  exact
    ⟨⟨trivial, trivial, trivial, trivial⟩,
      trivial, trivial, trivial, trivial⟩

def completeModel :
    EffectiveRangeBoundStateExtractionModel
      Unit Unit Unit Unit Unit Unit :=
  completeContext.selectedModel

/-- The complete child route constructed directly in the finite model. -/
def completeExtractionRoute :
    completeContext.EffectiveRangeBoundStateExtractionRouteApplicableAt
      completeModel := by
  refine
    ⟨rfl, ⟨complete_two_parameter_law_is_established, ?_, ?_⟩,
      ?_, ?_, ?_⟩
  · change True
    trivial
  · change True
    trivial
  · intro _setup
    change True ∧ True
    exact ⟨trivial, trivial⟩
  · change True ∧ True
    exact ⟨trivial, trivial⟩
  · intro _setup _relation _controlled _data
    change True ∧ True
    exact ⟨trivial, trivial⟩

theorem complete_extraction_is_established :
    completeContext.EstablishedEffectiveRangeBoundStateExtractionAt
      completeModel :=
  completeContext
    |>.applicable_route_establishes_effective_range_bound_state_extraction
      completeExtractionRoute

/--
A complete technical route, qualified estimate, ordinary structural
explanation, and evidence support do not manufacture either paper's typed
derivation.
-/
theorem
    complete_extraction_explanation_and_evidence_without_source_derivation_have_no_source_structural_explanation :
    completeContext.EstablishedEffectiveRangeBoundStateExtractionAt
        completeModel ∧
      completeContext.EffectiveRangeBoundStateExtractionRouteApplicableAt
          completeModel ∧
        completeContext.RouteStructuralEffectiveRangeBoundStateExtractionExplanationAt
            completeModel ∧
          completeModel.QualifiedParameterEvidenceSupportAt ∧
            ((completeContext.toSourceStructuralExplanationContext
                completeModel () (fun _ : Unit => False))
              |>.phenomenonObtains completeModel
                completeModel.selectedQualifiedParameterEstimate
                  completeModel.reduction.regime) ∧
              ¬completeContext.SourceStructuralEffectiveRangeBoundStateExtractionExplanationAt
                completeModel () (fun _ : Unit => False) := by
  have ordinary :=
    completeContext
      |>.applicable_route_realizes_structural_effective_range_bound_state_extraction_explanation
        completeExtractionRoute
  have evidence :=
    completeContext
      |>.established_extraction_realizes_qualified_parameter_evidence_support
        complete_extraction_is_established
  have phenomenon :
      (completeContext.toSourceStructuralExplanationContext
          completeModel () (fun _ : Unit => False))
        |>.phenomenonObtains completeModel
          completeModel.selectedQualifiedParameterEstimate
            completeModel.reduction.regime := by
    exact
      structural_explanation_entails_explained_phenomenon
        (completeContext.toStructuralExplanationContext completeModel)
        completeModel completeModel.selectedQualifiedParameterEstimate
          completeModel.reduction.regime ordinary
  refine
    ⟨complete_extraction_is_established, completeExtractionRoute,
      ordinary, evidence, phenomenon, ?_⟩
  intro sourceExplanation
  rcases sourceExplanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

def noBoundStateContext :
    EffectiveRangeBoundStateExtractionContext
      Unit Unit Unit Unit Unit Unit :=
  { completeContext with
      boundStateAt := fun _ _ _ => False }

def noBoundStateModel :
    EffectiveRangeBoundStateExtractionModel
      Unit Unit Unit Unit Unit Unit :=
  noBoundStateContext.selectedModel

theorem an_effective_range_reduction_does_not_supply_a_bound_state :
    completeReduction.EstablishedEffectiveRangeReductionAt
        completeReductionModel ∧
      ¬noBoundStateContext.BoundStateSetupAt noBoundStateModel := by
  constructor
  · exact complete_reduction_is_established
  · simp [EffectiveRangeBoundStateExtractionContext.BoundStateSetupAt,
      noBoundStateModel, selectedModel, noBoundStateContext, completeContext,
      modelAt, LowEnergyEffectiveRangeContext.selectedModel,
      LowEnergyEffectiveRangeContext.modelAt, completeReduction]

def noUncoupledApproximationContext :
    EffectiveRangeBoundStateExtractionContext
      Unit Unit Unit Unit Unit Unit :=
  { completeContext with
      uncoupledSWaveApproximationAt := fun _ _ _ => False }

def noUncoupledApproximationModel :
    EffectiveRangeBoundStateExtractionModel
      Unit Unit Unit Unit Unit Unit :=
  noUncoupledApproximationContext.selectedModel

theorem a_bound_state_does_not_supply_the_uncoupled_s_wave_approximation :
    noUncoupledApproximationModel.boundStateAt () () () ∧
      ¬noUncoupledApproximationModel.uncoupledSWaveApproximationAt () () () ∧
        ¬noUncoupledApproximationContext.BoundStateSetupAt
          noUncoupledApproximationModel := by
  simp [EffectiveRangeBoundStateExtractionContext.BoundStateSetupAt,
    noUncoupledApproximationModel, noUncoupledApproximationContext,
    selectedModel, completeContext, modelAt,
    LowEnergyEffectiveRangeContext.selectedModel,
    LowEnergyEffectiveRangeContext.modelAt, completeReduction]

def noRelationContext :
    EffectiveRangeBoundStateExtractionContext
      Unit Unit Unit Unit Unit Unit :=
  { completeContext with
      boundStateRelationCalculatedAt := fun _ _ _ => False }

def noRelationModel :
    EffectiveRangeBoundStateExtractionModel
      Unit Unit Unit Unit Unit Unit :=
  noRelationContext.selectedModel

theorem a_selected_bound_state_does_not_perform_the_relation_calculation :
    noRelationModel.boundStateAt () () () ∧
      ¬noRelationContext.BoundStateRelationCalculationAt noRelationModel := by
  constructor
  · simp [noRelationModel, selectedModel, noRelationContext, completeContext,
      modelAt, LowEnergyEffectiveRangeContext.selectedModel,
      LowEnergyEffectiveRangeContext.modelAt, completeReduction]
  · intro calculation
    have setup : noRelationContext.BoundStateSetupAt noRelationModel :=
      ⟨complete_two_parameter_law_is_established, by
        simp [noRelationModel, selectedModel, noRelationContext,
          completeContext, modelAt,
          LowEnergyEffectiveRangeContext.selectedModel,
          LowEnergyEffectiveRangeContext.modelAt, completeReduction], by
        simp [noRelationModel, selectedModel, noRelationContext,
          completeContext, modelAt,
          LowEnergyEffectiveRangeContext.selectedModel,
          LowEnergyEffectiveRangeContext.modelAt, completeReduction]⟩
    exact (calculation setup).1

def noDataContext :
    EffectiveRangeBoundStateExtractionContext
      Unit Unit Unit Unit Unit Unit :=
  { completeContext with
      bindingDatumMeasuredAt := fun _ _ _ _ => False
      lowEnergyScatteringDatumMeasuredAt := fun _ _ _ _ => False }

def noDataModel :
    EffectiveRangeBoundStateExtractionModel
      Unit Unit Unit Unit Unit Unit :=
  noDataContext.selectedModel

theorem a_controlled_bound_state_relation_does_not_supply_empirical_inputs :
    noDataModel.boundStateRelationCalculatedAt () () () ∧
      noDataModel.boundStateRelationControlledAt () () () ∧
        ¬noDataContext.EmpiricalExtractionSetupAt noDataModel := by
  simp [EffectiveRangeBoundStateExtractionContext.EmpiricalExtractionSetupAt,
    noDataModel, selectedModel, noDataContext, completeContext, modelAt,
    LowEnergyEffectiveRangeContext.selectedModel,
    LowEnergyEffectiveRangeContext.modelAt, completeReduction]

/--
Extraction and qualification labels do not constitute evidence support when
the binding and scattering data were not obtained.
-/
theorem extracted_and_qualified_parameter_without_measured_inputs_is_not_evidence_support :
    noDataModel.parameterExtractedAt () () () () ∧
      noDataModel.parameterEstimateQualifiedAt () () () () ∧
        ¬noDataModel.QualifiedParameterEvidenceSupportAt := by
  refine ⟨?_, ?_, ?_⟩
  · simp [noDataModel, selectedModel, noDataContext, completeContext, modelAt,
      LowEnergyEffectiveRangeContext.selectedModel,
      LowEnergyEffectiveRangeContext.modelAt, completeReduction]
  · simp [noDataModel, selectedModel, noDataContext, completeContext, modelAt,
      LowEnergyEffectiveRangeContext.selectedModel,
      LowEnergyEffectiveRangeContext.modelAt, completeReduction]
  · intro support
    exact support.2.1.1

def unqualifiedEstimateContext :
    EffectiveRangeBoundStateExtractionContext
      Unit Unit Unit Unit Unit Unit :=
  { completeContext with
      parameterEstimateQualifiedAt := fun _ _ _ _ => False }

def unqualifiedEstimateModel :
    EffectiveRangeBoundStateExtractionModel
      Unit Unit Unit Unit Unit Unit :=
  unqualifiedEstimateContext.selectedModel

theorem an_extracted_parameter_does_not_qualify_the_reported_estimate :
    unqualifiedEstimateModel.parameterExtractedAt () () () () ∧
      ¬unqualifiedEstimateModel.parameterEstimateQualifiedAt () () () () := by
  simp [unqualifiedEstimateModel, unqualifiedEstimateContext,
    selectedModel, completeContext, modelAt,
    LowEnergyEffectiveRangeContext.selectedModel,
    LowEnergyEffectiveRangeContext.modelAt, completeReduction]

theorem an_extracted_parameter_does_not_resolve_the_interaction_shape :
    completeContext.EstablishedEffectiveRangeBoundStateExtractionAt
        completeModel ∧
      ¬completeModel.reduction.detailedInteractionShapeResolvedAt
        () () () := by
  exact
    ⟨complete_extraction_is_established, by
      simp [completeModel, selectedModel,
        completeContext, modelAt, LowEnergyEffectiveRangeContext.selectedModel,
        LowEnergyEffectiveRangeContext.modelAt,
        completeReduction]⟩

def vacuousCalculationsWithoutReduction :
    EffectiveRangeBoundStateExtractionContext
      Unit Unit Unit Unit Unit Unit where
  reduction :=
    { completeReduction with
        validity := { validAt := fun _ _ => False } }
  selectedBoundStateEnergy := ()
  selectedExperiment := ()
  selectedExtractedParameter := ()
  boundStateAt := fun _ _ _ => True
  uncoupledSWaveApproximationAt := fun _ _ _ => True
  boundStateRelationCalculatedAt := fun _ _ _ => True
  boundStateRelationControlledAt := fun _ _ _ => True
  bindingDatumMeasuredAt := fun _ _ _ _ => True
  lowEnergyScatteringDatumMeasuredAt := fun _ _ _ _ => True
  parameterExtractedAt := fun _ _ _ _ => True
  parameterEstimateQualifiedAt := fun _ _ _ _ => True

theorem implication_valued_calculations_without_reduction_are_not_applicable :
    let model := vacuousCalculationsWithoutReduction.selectedModel
    ¬(vacuousCalculationsWithoutReduction
      |>.EffectiveRangeBoundStateExtractionRouteApplicableAt model) := by
  dsimp
  intro applicable
  exact applicable.2.1.1.2.1.1

def rejectedInterpretation :
    EffectiveRangeBoundStateExtractionInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesExtractionModel := fun _ _ => False
  extractionModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_extraction_does_not_supply_theory_model_grounding :
    completeContext.EstablishedEffectiveRangeBoundStateExtractionAt
        completeModel ∧
      ¬completeContext.TheoryModelGroundingAt
        rejectedInterpretation () () completeModel := by
  constructor
  · exact an_extracted_parameter_does_not_resolve_the_interaction_shape.1
  · intro grounding
    exact grounding.1.1.2.2

def claimsTrueWithoutRoute :
    EffectiveRangeBoundStateExtractionInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesExtractionModel := fun _ _ => True
  extractionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def noTechnicalExtractionModel :
    EffectiveRangeBoundStateExtractionModel
      Unit Unit Unit Unit Unit Unit :=
  vacuousCalculationsWithoutReduction.selectedModel

/-- An exactly selected child cannot be grounded over a false parent setup. -/
theorem false_parent_reduction_setup_cannot_ground_selected_extraction :
    ¬vacuousCalculationsWithoutReduction.TheoryModelGroundingAt
      claimsTrueWithoutRoute () () noTechnicalExtractionModel := by
  intro grounding
  have selectedSetup :=
    vacuousCalculationsWithoutReduction
      |>.grounding_exposes_selected_extraction_setup grounding
  exact selectedSetup.2.1.1.2.1.1

theorem no_relation_model_has_selected_extraction_setup :
    noRelationContext.SelectedEffectiveRangeBoundStateExtractionSetupAt
      noRelationModel := by
  refine ⟨rfl, ?_, ?_⟩
  · exact
      ⟨complete_two_parameter_law_is_established, by
        simp [noRelationModel, selectedModel, noRelationContext,
          completeContext, modelAt,
          LowEnergyEffectiveRangeContext.selectedModel,
          LowEnergyEffectiveRangeContext.modelAt, completeReduction], by
        simp [noRelationModel, selectedModel, noRelationContext,
          completeContext, modelAt,
          LowEnergyEffectiveRangeContext.selectedModel,
          LowEnergyEffectiveRangeContext.modelAt, completeReduction]⟩
  · simp [EmpiricalExtractionSetupAt, noRelationModel, selectedModel,
      noRelationContext, completeContext, modelAt,
      LowEnergyEffectiveRangeContext.selectedModel,
      LowEnergyEffectiveRangeContext.modelAt, completeReduction]

def declaredExtractionClaimsGroundingWithoutTechnicalRoute :
    noRelationContext.TheoryModelGroundingAt
      claimsTrueWithoutRoute () () noRelationModel := by
  apply
    noRelationContext
      |>.theory_model_inputs_establish_grounding
        claimsTrueWithoutRoute
  · exact no_relation_model_has_selected_extraction_setup
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_technical_route :
    noRelationContext.TheoryModelGroundingAt
        claimsTrueWithoutRoute () () noRelationModel ∧
      ¬(noRelationContext
        |>.EffectiveRangeBoundStateExtractionRouteApplicableAt
          noRelationModel) := by
  refine ⟨declaredExtractionClaimsGroundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact (route.2.2.1 route.2.1).1

theorem theory_and_world_claims_do_not_reconstruct_the_technical_route :
    (∀ claim,
      claimsTrueWithoutRoute.theoryClaim
        () noRelationModel claim) ∧
    (∀ claim,
      claimsTrueWithoutRoute.physicalClaim
        () noRelationModel claim) ∧
    ¬(noRelationContext
      |>.EffectiveRangeBoundStateExtractionRouteApplicableAt
        noRelationModel) := by
  refine ⟨fun _ => trivial, fun _ => trivial, ?_⟩
  intro route
  exact (route.2.2.1 route.2.1).1

/- A finite inhabited model in which both the parent and child routes act. -/
def directRouteActiveModel :
    EffectiveRangeBoundStateExtractionModel
      Bool Bool Bool Bool Bool Bool where
  reduction :=
    LowEnergyEffectiveRangeContext.Countermodels.routeActiveModel
  boundStateEnergy := false
  experiment := true
  extractedParameter := true
  boundStateAt := fun channel energy regime =>
    channel = false ∧ energy = false ∧ regime = false
  uncoupledSWaveApproximationAt := fun channel energy regime =>
    channel = false ∧ energy = false ∧ regime = false
  boundStateRelationCalculatedAt := fun channel energy regime =>
    channel = false ∧ energy = false ∧ regime = false
  boundStateRelationControlledAt := fun channel energy regime =>
    channel = false ∧ energy = false ∧ regime = false
  bindingDatumMeasuredAt := fun experiment channel energy regime =>
    experiment = true ∧ channel = false ∧ energy = false ∧
      regime = false
  lowEnergyScatteringDatumMeasuredAt :=
    fun experiment channel energy regime =>
      experiment = true ∧ channel = false ∧ energy = true ∧
        regime = false
  parameterExtractedAt := fun experiment channel parameter regime =>
    experiment = true ∧ channel = false ∧ parameter = true ∧
      regime = false
  parameterEstimateQualifiedAt := fun experiment channel parameter regime =>
    experiment = true ∧ channel = false ∧ parameter = true ∧
      regime = false

theorem
    direct_route_active_model_realizes_nonvacuous_bound_state_extraction :
    directRouteActiveModel.NonvacuousEffectiveRangeBoundStateExtractionAt := by
  simp [
    EffectiveRangeBoundStateExtractionModel.NonvacuousEffectiveRangeBoundStateExtractionAt,
    EffectiveRangeReductionCalculationModel.NonvacuousTwoParameterEffectiveRangeLawAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    directRouteActiveModel,
    LowEnergyEffectiveRangeContext.Countermodels.routeActiveModel,
    LowEnergyEffectiveRangeContext.Countermodels.routeActiveContext,
    LowEnergyEffectiveRangeContext.selectedModel,
    LowEnergyEffectiveRangeContext.modelAt]

inductive DirectEffectiveRangeBoundStateExtractionIndex where
  | boundStateEnergy
  | experiment
  | extractedParameter

def modelWithChangedDirectEffectiveRangeBoundStateExtractionIndex :
    DirectEffectiveRangeBoundStateExtractionIndex →
      EffectiveRangeBoundStateExtractionModel Bool Bool Bool Bool Bool Bool
  | .boundStateEnergy =>
      { directRouteActiveModel with boundStateEnergy := true }
  | .experiment => { directRouteActiveModel with experiment := false }
  | .extractedParameter =>
      { directRouteActiveModel with extractedParameter := false }

inductive DirectEffectiveRangeBoundStateExtractionRelation where
  | boundState
  | uncoupledSWaveApproximation
  | boundStateRelationCalculation
  | boundStateRelationControl
  | bindingDatumMeasurement
  | lowEnergyScatteringDatumMeasurement
  | parameterExtraction
  | parameterEstimateQualification

def modelWithChangedDirectEffectiveRangeBoundStateExtractionRelation :
    DirectEffectiveRangeBoundStateExtractionRelation →
      EffectiveRangeBoundStateExtractionModel Bool Bool Bool Bool Bool Bool
  | .boundState =>
      { directRouteActiveModel with boundStateAt := fun _ _ _ => False }
  | .uncoupledSWaveApproximation =>
      {
        directRouteActiveModel with
        uncoupledSWaveApproximationAt := fun _ _ _ => False
      }
  | .boundStateRelationCalculation =>
      {
        directRouteActiveModel with
        boundStateRelationCalculatedAt := fun _ _ _ => False
      }
  | .boundStateRelationControl =>
      {
        directRouteActiveModel with
        boundStateRelationControlledAt := fun _ _ _ => False
      }
  | .bindingDatumMeasurement =>
      {
        directRouteActiveModel with
        bindingDatumMeasuredAt := fun _ _ _ _ => False
      }
  | .lowEnergyScatteringDatumMeasurement =>
      {
        directRouteActiveModel with
        lowEnergyScatteringDatumMeasuredAt := fun _ _ _ _ => False
      }
  | .parameterExtraction =>
      {
        directRouteActiveModel with
        parameterExtractedAt := fun _ _ _ _ => False
      }
  | .parameterEstimateQualification =>
      {
        directRouteActiveModel with
        parameterEstimateQualifiedAt := fun _ _ _ _ => False
      }

def modelWithChangedDirectParentReductionIndex
    (index : DirectEffectiveRangeReductionIndex) :
    EffectiveRangeBoundStateExtractionModel Bool Bool Bool Bool Bool Bool :=
  {
    directRouteActiveModel with
    reduction :=
      modelWithChangedDirectEffectiveRangeReductionIndex index
  }

def modelWithChangedDirectParentReductionRelation
    (relation : DirectTwoParameterEffectiveRangeRelation) :
    EffectiveRangeBoundStateExtractionModel Bool Bool Bool Bool Bool Bool :=
  {
    directRouteActiveModel with
    reduction :=
      modelWithChangedDirectTwoParameterEffectiveRangeRelation relation
  }

theorem all_thirteen_parent_two_parameter_components_are_directly_active :
    (∀ index : DirectEffectiveRangeReductionIndex,
      ¬(modelWithChangedDirectParentReductionIndex index).NonvacuousEffectiveRangeBoundStateExtractionAt) ∧
      ∀ relation : DirectTwoParameterEffectiveRangeRelation,
        ¬(modelWithChangedDirectParentReductionRelation relation).NonvacuousEffectiveRangeBoundStateExtractionAt := by
  constructor
  · intro index active
    exact
      all_five_effective_range_reduction_indices_are_directly_active_in_two_parameter_law
        index active.1
  · intro relation active
    exact
      all_eight_two_parameter_effective_range_relations_are_directly_active
        relation active.1

theorem all_three_extraction_indices_are_directly_active :
    ∀ index : DirectEffectiveRangeBoundStateExtractionIndex,
      ¬(modelWithChangedDirectEffectiveRangeBoundStateExtractionIndex index).NonvacuousEffectiveRangeBoundStateExtractionAt := by
  intro index
  cases index <;>
  simp [
    EffectiveRangeBoundStateExtractionModel.NonvacuousEffectiveRangeBoundStateExtractionAt,
    modelWithChangedDirectEffectiveRangeBoundStateExtractionIndex,
    directRouteActiveModel]

theorem all_eight_extraction_relations_are_directly_active :
    ∀ relation : DirectEffectiveRangeBoundStateExtractionRelation,
      ¬(modelWithChangedDirectEffectiveRangeBoundStateExtractionRelation
          relation).NonvacuousEffectiveRangeBoundStateExtractionAt := by
  intro relation
  cases relation <;>
  simp [
    EffectiveRangeBoundStateExtractionModel.NonvacuousEffectiveRangeBoundStateExtractionAt,
    modelWithChangedDirectEffectiveRangeBoundStateExtractionRelation,
    directRouteActiveModel]

theorem all_eleven_extraction_specific_components_are_directly_active :
    (∀ index : DirectEffectiveRangeBoundStateExtractionIndex,
      ¬(modelWithChangedDirectEffectiveRangeBoundStateExtractionIndex index).NonvacuousEffectiveRangeBoundStateExtractionAt) ∧
      ∀ relation : DirectEffectiveRangeBoundStateExtractionRelation,
        ¬(modelWithChangedDirectEffectiveRangeBoundStateExtractionRelation
            relation).NonvacuousEffectiveRangeBoundStateExtractionAt :=
  ⟨all_three_extraction_indices_are_directly_active,
    all_eight_extraction_relations_are_directly_active⟩

theorem all_twenty_four_composed_extraction_components_are_directly_active :
    ((∀ index : DirectEffectiveRangeReductionIndex,
      ¬(modelWithChangedDirectParentReductionIndex index).NonvacuousEffectiveRangeBoundStateExtractionAt) ∧
      ∀ relation : DirectTwoParameterEffectiveRangeRelation,
        ¬(modelWithChangedDirectParentReductionRelation relation).NonvacuousEffectiveRangeBoundStateExtractionAt) ∧
      (∀ index : DirectEffectiveRangeBoundStateExtractionIndex,
        ¬(modelWithChangedDirectEffectiveRangeBoundStateExtractionIndex index).NonvacuousEffectiveRangeBoundStateExtractionAt) ∧
        ∀ relation : DirectEffectiveRangeBoundStateExtractionRelation,
          ¬(modelWithChangedDirectEffectiveRangeBoundStateExtractionRelation
              relation).NonvacuousEffectiveRangeBoundStateExtractionAt :=
  ⟨all_thirteen_parent_two_parameter_components_are_directly_active,
    all_eleven_extraction_specific_components_are_directly_active⟩

def selectedReductionContext :
    LowEnergyEffectiveRangeContext Bool Bool Bool Bool where
  selectedChannel := false
  selectedZeroEnergy := false
  selectedEnergy := false
  selectedRegime := false
  selectedTwoParameterLaw := false
  validity.validAt := fun _ _ => False
  neutralSWaveChannelAt := fun _ _ => False
  shortRangeInteractionAt := fun _ _ => False
  lowEnergyRelativeToInteractionRangeAt := fun _ _ _ => False
  zeroEnergyReferenceControlledAt := fun _ _ _ _ => False
  scatteringLengthDefinedAt := fun _ _ => False
  effectiveRangeDefinedAt := fun _ _ => False
  twoParameterPhaseLawObtainedAt := fun _ _ _ _ => False
  higherOrderCorrectionCalculatedAt := fun _ _ _ => False
  higherOrderCorrectionSmallAt := fun _ _ _ => False
  detailedInteractionShapeResolvedAt := fun _ _ _ => False

def selectedReductionModel :
    EffectiveRangeReductionCalculationModel Bool Bool Bool Bool :=
  selectedReductionContext.selectedModel

def selectedSemanticsContext :
    EffectiveRangeBoundStateExtractionContext
      Bool Bool Bool Bool Bool Bool where
  reduction := selectedReductionContext
  selectedBoundStateEnergy := false
  selectedExperiment := false
  selectedExtractedParameter := false
  boundStateAt := fun _ _ _ => False
  uncoupledSWaveApproximationAt := fun _ _ _ => False
  boundStateRelationCalculatedAt := fun _ _ _ => False
  boundStateRelationControlledAt := fun _ _ _ => False
  bindingDatumMeasuredAt := fun _ _ _ _ => False
  lowEnergyScatteringDatumMeasuredAt := fun _ _ _ _ => False
  parameterExtractedAt := fun _ _ _ _ => False
  parameterEstimateQualifiedAt := fun _ _ _ _ => False

def selectedSemanticsModel :
    EffectiveRangeBoundStateExtractionModel
      Bool Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedReductionModel :
    EffectiveRangeBoundStateExtractionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      reduction := { selectedReductionModel with channel := true } }

def changedBoundStateEnergyModel :
    EffectiveRangeBoundStateExtractionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with boundStateEnergy := true }

def changedExperimentModel :
    EffectiveRangeBoundStateExtractionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with experiment := true }

def changedExtractedParameterModel :
    EffectiveRangeBoundStateExtractionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with extractedParameter := true }

def changedBoundStateModel :
    EffectiveRangeBoundStateExtractionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with boundStateAt := fun _ _ _ => True }

def changedUncoupledApproximationModel :
    EffectiveRangeBoundStateExtractionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      uncoupledSWaveApproximationAt := fun _ _ _ => True }

def changedRelationCalculatedModel :
    EffectiveRangeBoundStateExtractionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      boundStateRelationCalculatedAt := fun _ _ _ => True }

def changedRelationControlledModel :
    EffectiveRangeBoundStateExtractionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      boundStateRelationControlledAt := fun _ _ _ => True }

def changedBindingDatumModel :
    EffectiveRangeBoundStateExtractionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      bindingDatumMeasuredAt := fun _ _ _ _ => True }

def changedScatteringDatumModel :
    EffectiveRangeBoundStateExtractionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      lowEnergyScatteringDatumMeasuredAt := fun _ _ _ _ => True }

def changedParameterExtractionModel :
    EffectiveRangeBoundStateExtractionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      parameterExtractedAt := fun _ _ _ _ => True }

def changedParameterQualificationModel :
    EffectiveRangeBoundStateExtractionModel
      Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      parameterEstimateQualifiedAt := fun _ _ _ _ => True }

theorem all_four_selected_extraction_indices_are_observable :
    (selectedSemanticsContext
      |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
        selectedSemanticsModel) ∧
      (¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedReductionModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedBoundStateEnergyModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedExperimentModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedExtractedParameterModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg (fun model => model.reduction.channel) selected
    simp [changedReductionModel, selectedSemanticsModel,
      selectedReductionModel, selectedModel, selectedSemanticsContext,
      selectedReductionContext, modelAt,
      LowEnergyEffectiveRangeContext.selectedModel,
      LowEnergyEffectiveRangeContext.modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.boundStateEnergy) selected
    simp [changedBoundStateEnergyModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.experiment) selected
    simp [changedExperimentModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.extractedParameter) selected
    simp [changedExtractedParameterModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed

theorem selected_extraction_relations_are_not_semantically_inert :
    ¬(selectedSemanticsContext
      |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
        changedBoundStateModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedUncoupledApproximationModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedRelationCalculatedModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedRelationControlledModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedBindingDatumModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedScatteringDatumModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedParameterExtractionModel) ∧
        ¬(selectedSemanticsContext
          |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
            changedParameterQualificationModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun (congrArg (fun model => model.boundStateAt) selected)
            false)
          false)
        false
    simp [changedBoundStateModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg
              (fun model => model.uncoupledSWaveApproximationAt) selected)
            false)
          false)
        false
    simp [changedUncoupledApproximationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg (fun model => model.boundStateRelationCalculatedAt)
              selected)
            false)
          false)
        false
    simp [changedRelationCalculatedModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg (fun model => model.boundStateRelationControlledAt)
              selected)
            false)
          false)
        false
    simp [changedRelationControlledModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrArg (fun model => model.bindingDatumMeasuredAt) selected)
              false)
            false)
          false)
        false
    simp [changedBindingDatumModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrArg
                (fun model => model.lowEnergyScatteringDatumMeasuredAt)
                selected)
              false)
            false)
          false)
        false
    simp [changedScatteringDatumModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrArg (fun model => model.parameterExtractedAt) selected)
              false)
            false)
          false)
        false
    simp [changedParameterExtractionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrArg
                (fun model => model.parameterEstimateQualifiedAt) selected)
              false)
            false)
          false)
        false
    simp [changedParameterQualificationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse

theorem selected_extraction_indices_and_relations_are_not_semantically_inert :
    ((selectedSemanticsContext
      |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
        selectedSemanticsModel) ∧
      (¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedReductionModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedBoundStateEnergyModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedExperimentModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedExtractedParameterModel)) ∧
    (¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedBoundStateModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedUncoupledApproximationModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedRelationCalculatedModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedRelationControlledModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedBindingDatumModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedScatteringDatumModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
          changedParameterExtractionModel) ∧
        ¬(selectedSemanticsContext
          |>.SelectedEffectiveRangeBoundStateExtractionSemanticsAt
            changedParameterQualificationModel)) :=
  ⟨all_four_selected_extraction_indices_are_observable,
    selected_extraction_relations_are_not_semantically_inert⟩

inductive PhysicalNuclearExtractionChannel where
  | neutronProtonTriplet
  | neutronProtonSinglet
  | protonProtonSinglet
deriving DecidableEq, Repr

inductive PhysicalNuclearExtractionEnergy where
  | zeroScatteringEnergy
  | selectedLowScatteringEnergy
  | deuteronBoundEnergy
  | outsideControlledScatteringWindow
deriving DecidableEq, Repr

inductive PhysicalNuclearExtractionRegime where
  | neutralUncoupledSWave
  | coulombCorrectedProtonScattering
  | coupledTensorWaveExtension
deriving DecidableEq, Repr

inductive PhysicalNuclearExtractionParameterization where
  | tripletTwoParameterEffectiveRangeLaw
  | singletTwoParameterEffectiveRangeLaw
  | coulombModifiedEffectiveRangeLaw
deriving DecidableEq, Repr

inductive PhysicalNuclearExtractionEvidence where
  | betheBindingFreeProtonAndParahydrogen
  | blattJacksonBindingEpithermalAndCoherent
  | betheWithoutFreeProtonScattering
  | betheWithoutParahydrogenScattering
  | blattJacksonWithoutEpithermalScattering
  | blattJacksonWithoutCoherentAmplitude
  | deuteronBindingOnly
deriving DecidableEq, Repr

inductive PhysicalNuclearExtractionDatum where
  | deuteronBindingEnergy
  | freeProtonScatteringCrossSection
  | parahydrogenScatteringCrossSection
  | epithermalTripletCrossSection
  | coherentNeutronProtonScatteringAmplitude
deriving DecidableEq, Repr

inductive PhysicalNuclearExtractionParameter where
  | neutronProtonTripletEffectiveRange
  | neutronProtonSingletEffectiveRange
  | protonProtonSingletEffectiveRange
  | intrinsicPotentialRange
deriving DecidableEq, Repr

inductive PhysicalNuclearExtractionSource where
  | betheComparisonGroundStateSpecialization
  | blattJacksonVariationalScatteringMatrixContinuation
deriving DecidableEq, Repr

inductive PhysicalNuclearExtractionBridge where
  | exactRadialComparisonWronskianIdentity
  | deuteronGroundStateComparisonSpecialization
  | stationarySchwingerVariationalFunctional
  | controlledZeroEnergyTrialWave
  | analyticContinuationToImaginaryBoundMomentum
  | scatteringMatrixZeroAtDeuteronPole
  | measuredTripletBindingAndScatteringPackage
  | tensorForceExplicitlyDeferred
  | singletRangeUnderdeterminedByAvailableData
  | potentialShapeUndeterminedByTwoLowEnergyParameters
deriving DecidableEq, Repr

inductive PhysicalNuclearExtractionScope where
  | neutronProtonTripletEffectiveRangeEstimate
  | neutronProtonSingletEffectiveRangeEstimate
  | detailedNuclearPotentialShapeInference
  | coupledTensorWaveContribution
  | exactAllOrdersBoundStateRelation
  | protonProtonVersusNeutronProtonSingletComparison
deriving DecidableEq, Repr

inductive PhysicalNuclearExtractionStatus where
  | qualifiedEstimateEstablished
  | underdeterminedByAvailableData
  | borrowedUsingApproximateChargeEquality
  | explicitlyDeferred
  | controlledTruncationOnly
  | qualifiedChargeDifferenceReported
  | outsideSelectedSourceScope
deriving DecidableEq, Repr

inductive PhysicalNuclearPotentialShape where
  | squareWell
  | gaussianWell
  | exponentialWell
  | yukawaWell
deriving DecidableEq, Repr

inductive PhysicalNuclearPoleQuantity where
  | bindingMomentumNumerator
  | reciprocalScatteringLengthNumerator
  | effectiveRangeNumerator
  | effectiveRangeDenominator
  | controlledRemainderNumerator
  | controlledRemainderDenominator
deriving DecidableEq, Repr

def physicalNuclearExtractionSourceBridgeAt :
    PhysicalNuclearExtractionSource → PhysicalNuclearExtractionBridge → Prop
  | .betheComparisonGroundStateSpecialization,
      .exactRadialComparisonWronskianIdentity => True
  | .betheComparisonGroundStateSpecialization,
      .deuteronGroundStateComparisonSpecialization => True
  | .betheComparisonGroundStateSpecialization,
      .measuredTripletBindingAndScatteringPackage => True
  | .betheComparisonGroundStateSpecialization,
      .tensorForceExplicitlyDeferred => True
  | .betheComparisonGroundStateSpecialization,
      .singletRangeUnderdeterminedByAvailableData => True
  | .betheComparisonGroundStateSpecialization,
      .potentialShapeUndeterminedByTwoLowEnergyParameters => True
  | .blattJacksonVariationalScatteringMatrixContinuation,
      .stationarySchwingerVariationalFunctional => True
  | .blattJacksonVariationalScatteringMatrixContinuation,
      .controlledZeroEnergyTrialWave => True
  | .blattJacksonVariationalScatteringMatrixContinuation,
      .analyticContinuationToImaginaryBoundMomentum => True
  | .blattJacksonVariationalScatteringMatrixContinuation,
      .scatteringMatrixZeroAtDeuteronPole => True
  | .blattJacksonVariationalScatteringMatrixContinuation,
      .measuredTripletBindingAndScatteringPackage => True
  | .blattJacksonVariationalScatteringMatrixContinuation,
      .tensorForceExplicitlyDeferred => True
  | .blattJacksonVariationalScatteringMatrixContinuation,
      .singletRangeUnderdeterminedByAvailableData => True
  | .blattJacksonVariationalScatteringMatrixContinuation,
      .potentialShapeUndeterminedByTwoLowEnergyParameters => True
  | _, _ => False

def physicalNuclearExtractionEvidenceContainsAt :
    PhysicalNuclearExtractionEvidence → PhysicalNuclearExtractionDatum → Prop
  | .betheBindingFreeProtonAndParahydrogen, .deuteronBindingEnergy => True
  | .betheBindingFreeProtonAndParahydrogen,
      .freeProtonScatteringCrossSection => True
  | .betheBindingFreeProtonAndParahydrogen,
      .parahydrogenScatteringCrossSection => True
  | .blattJacksonBindingEpithermalAndCoherent,
      .deuteronBindingEnergy => True
  | .blattJacksonBindingEpithermalAndCoherent,
      .epithermalTripletCrossSection => True
  | .blattJacksonBindingEpithermalAndCoherent,
      .coherentNeutronProtonScatteringAmplitude => True
  | .betheWithoutFreeProtonScattering, .deuteronBindingEnergy => True
  | .betheWithoutFreeProtonScattering,
      .parahydrogenScatteringCrossSection => True
  | .betheWithoutParahydrogenScattering, .deuteronBindingEnergy => True
  | .betheWithoutParahydrogenScattering,
      .freeProtonScatteringCrossSection => True
  | .blattJacksonWithoutEpithermalScattering,
      .deuteronBindingEnergy => True
  | .blattJacksonWithoutEpithermalScattering,
      .coherentNeutronProtonScatteringAmplitude => True
  | .blattJacksonWithoutCoherentAmplitude,
      .deuteronBindingEnergy => True
  | .blattJacksonWithoutCoherentAmplitude,
      .epithermalTripletCrossSection => True
  | .deuteronBindingOnly, .deuteronBindingEnergy => True
  | _, _ => False

def physicalNuclearExtractionScopeStatusAt :
    PhysicalNuclearExtractionSource → PhysicalNuclearExtractionScope →
      PhysicalNuclearExtractionStatus
  | _, .neutronProtonTripletEffectiveRangeEstimate =>
      .qualifiedEstimateEstablished
  | .betheComparisonGroundStateSpecialization,
      .neutronProtonSingletEffectiveRangeEstimate =>
        .borrowedUsingApproximateChargeEquality
  | .blattJacksonVariationalScatteringMatrixContinuation,
      .neutronProtonSingletEffectiveRangeEstimate =>
        .underdeterminedByAvailableData
  | _, .detailedNuclearPotentialShapeInference =>
      .underdeterminedByAvailableData
  | _, .coupledTensorWaveContribution => .explicitlyDeferred
  | _, .exactAllOrdersBoundStateRelation => .controlledTruncationOnly
  | .betheComparisonGroundStateSpecialization,
      .protonProtonVersusNeutronProtonSingletComparison =>
        .qualifiedChargeDifferenceReported
  | .blattJacksonVariationalScatteringMatrixContinuation,
      .protonProtonVersusNeutronProtonSingletComparison =>
        .outsideSelectedSourceScope

def physicalNuclearPotentialShapeConsistentAt :
    PhysicalNuclearExtractionSource → PhysicalNuclearPotentialShape → Prop
  | _, .squareWell => True
  | _, .gaussianWell => True
  | _, .exponentialWell => True
  | _, .yukawaWell => True

def physicalNuclearPotentialShapeUniquelyResolvedAt
    (_source : PhysicalNuclearExtractionSource) : Prop := False

def physicalNuclearSingletRangeDeterminedAt
    (_source : PhysicalNuclearExtractionSource) : Prop := False

def physicalNuclearTensorContributionIncludedAt
    (_source : PhysicalNuclearExtractionSource) : Prop := False

/- Rational witness values retain a nonzero controlled remainder without
   presenting historical experimental numbers as exact measurements. -/
def physicalNuclearPoleQuantityAt :
    PhysicalNuclearExtractionSource → PhysicalNuclearPoleQuantity → Nat
  | _, .bindingMomentumNumerator => 2
  | _, .reciprocalScatteringLengthNumerator => 1
  | _, .effectiveRangeNumerator => 1
  | _, .effectiveRangeDenominator => 4
  | _, .controlledRemainderNumerator => 1
  | _, .controlledRemainderDenominator => 2

def physicalNuclearControlledRemainderAt
    (source : PhysicalNuclearExtractionSource) : Prop :=
  0 < physicalNuclearPoleQuantityAt source .controlledRemainderNumerator ∧
    physicalNuclearPoleQuantityAt source .controlledRemainderNumerator <
      physicalNuclearPoleQuantityAt source .controlledRemainderDenominator

def physicalNuclearScaledBoundStateRelationAt
    (source : PhysicalNuclearExtractionSource) : Prop :=
  let bindingMomentum :=
    physicalNuclearPoleQuantityAt source .bindingMomentumNumerator
  let reciprocalScatteringLength :=
    physicalNuclearPoleQuantityAt source .reciprocalScatteringLengthNumerator
  let rangeNumerator :=
    physicalNuclearPoleQuantityAt source .effectiveRangeNumerator
  let rangeDenominator :=
    physicalNuclearPoleQuantityAt source .effectiveRangeDenominator
  let remainderNumerator :=
    physicalNuclearPoleQuantityAt source .controlledRemainderNumerator
  let remainderDenominator :=
    physicalNuclearPoleQuantityAt source .controlledRemainderDenominator
  2 * rangeDenominator * remainderDenominator * bindingMomentum =
    2 * rangeDenominator * remainderDenominator * reciprocalScatteringLength +
      remainderDenominator * rangeNumerator * bindingMomentum ^ 2 +
        2 * rangeDenominator * remainderNumerator

def physicalNuclearZeroRemainderBoundStateRelationAt
    (source : PhysicalNuclearExtractionSource) : Prop :=
  let bindingMomentum :=
    physicalNuclearPoleQuantityAt source .bindingMomentumNumerator
  let reciprocalScatteringLength :=
    physicalNuclearPoleQuantityAt source .reciprocalScatteringLengthNumerator
  let rangeNumerator :=
    physicalNuclearPoleQuantityAt source .effectiveRangeNumerator
  let rangeDenominator :=
    physicalNuclearPoleQuantityAt source .effectiveRangeDenominator
  2 * rangeDenominator * bindingMomentum =
    2 * rangeDenominator * reciprocalScatteringLength +
      rangeNumerator * bindingMomentum ^ 2

def physicalNuclearTripletParentEffectiveRangeContext :
    LowEnergyEffectiveRangeContext
      PhysicalNuclearExtractionChannel PhysicalNuclearExtractionEnergy
        PhysicalNuclearExtractionRegime
          PhysicalNuclearExtractionParameterization where
  selectedChannel := .neutronProtonTriplet
  selectedZeroEnergy := .zeroScatteringEnergy
  selectedEnergy := .selectedLowScatteringEnergy
  selectedRegime := .neutralUncoupledSWave
  selectedTwoParameterLaw := .tripletTwoParameterEffectiveRangeLaw
  validity.validAt
    | (.neutronProtonTriplet, .selectedLowScatteringEnergy),
        .neutralUncoupledSWave => True
    | (.neutronProtonSinglet, .selectedLowScatteringEnergy),
        .neutralUncoupledSWave => True
    | _, _ => False
  neutralSWaveChannelAt
    | .neutronProtonTriplet, .neutralUncoupledSWave => True
    | .neutronProtonSinglet, .neutralUncoupledSWave => True
    | _, _ => False
  shortRangeInteractionAt
    | .neutronProtonTriplet, .neutralUncoupledSWave => True
    | .neutronProtonSinglet, .neutralUncoupledSWave => True
    | _, _ => False
  lowEnergyRelativeToInteractionRangeAt
    | .neutronProtonTriplet, .selectedLowScatteringEnergy,
        .neutralUncoupledSWave => True
    | .neutronProtonSinglet, .selectedLowScatteringEnergy,
        .neutralUncoupledSWave => True
    | _, _, _ => False
  zeroEnergyReferenceControlledAt
    | .neutronProtonTriplet, .zeroScatteringEnergy,
        .selectedLowScatteringEnergy, .neutralUncoupledSWave => True
    | .neutronProtonSinglet, .zeroScatteringEnergy,
        .selectedLowScatteringEnergy, .neutralUncoupledSWave => True
    | _, _, _, _ => False
  scatteringLengthDefinedAt
    | .neutronProtonTriplet, .neutralUncoupledSWave => True
    | .neutronProtonSinglet, .neutralUncoupledSWave => True
    | _, _ => False
  effectiveRangeDefinedAt
    | .neutronProtonTriplet, .neutralUncoupledSWave => True
    | .neutronProtonSinglet, .neutralUncoupledSWave => True
    | _, _ => False
  twoParameterPhaseLawObtainedAt
    | .tripletTwoParameterEffectiveRangeLaw, .neutronProtonTriplet,
        .selectedLowScatteringEnergy, .neutralUncoupledSWave => True
    | .singletTwoParameterEffectiveRangeLaw, .neutronProtonSinglet,
        .selectedLowScatteringEnergy, .neutralUncoupledSWave => True
    | _, _, _, _ => False
  higherOrderCorrectionCalculatedAt
    | .neutronProtonTriplet, .selectedLowScatteringEnergy,
        .neutralUncoupledSWave => True
    | _, _, _ => False
  higherOrderCorrectionSmallAt
    | .neutronProtonTriplet, .selectedLowScatteringEnergy,
        .neutralUncoupledSWave => True
    | _, _, _ => False
  detailedInteractionShapeResolvedAt := fun _ _ _ => False

def physicalNuclearDeuteronBoundStateAt :
    PhysicalNuclearExtractionChannel → PhysicalNuclearExtractionEnergy →
      PhysicalNuclearExtractionRegime → Prop
  | .neutronProtonTriplet, .deuteronBoundEnergy,
      .neutralUncoupledSWave => True
  | _, _, _ => False

def physicalNuclearUncoupledDeuteronScopeAt :
    PhysicalNuclearExtractionChannel → PhysicalNuclearExtractionEnergy →
      PhysicalNuclearExtractionRegime → Prop
  | .neutronProtonTriplet, .deuteronBoundEnergy,
      .neutralUncoupledSWave => True
  | _, _, _ => False

def physicalNuclearSourceBoundStateDerivationAt
    (source : PhysicalNuclearExtractionSource)
    (channel : PhysicalNuclearExtractionChannel)
    (energy : PhysicalNuclearExtractionEnergy)
    (regime : PhysicalNuclearExtractionRegime) : Prop :=
  channel = .neutronProtonTriplet ∧
    energy = .deuteronBoundEnergy ∧
      regime = .neutralUncoupledSWave ∧
        match source with
        | .betheComparisonGroundStateSpecialization =>
            physicalNuclearExtractionSourceBridgeAt source
                .exactRadialComparisonWronskianIdentity ∧
              physicalNuclearExtractionSourceBridgeAt source
                .deuteronGroundStateComparisonSpecialization
        | .blattJacksonVariationalScatteringMatrixContinuation =>
            physicalNuclearExtractionSourceBridgeAt source
                .stationarySchwingerVariationalFunctional ∧
              physicalNuclearExtractionSourceBridgeAt source
                  .controlledZeroEnergyTrialWave ∧
                physicalNuclearExtractionSourceBridgeAt source
                    .analyticContinuationToImaginaryBoundMomentum ∧
                  physicalNuclearExtractionSourceBridgeAt source
                    .scatteringMatrixZeroAtDeuteronPole

def physicalNuclearSourceBoundStateControlAt
    (source : PhysicalNuclearExtractionSource)
    (channel : PhysicalNuclearExtractionChannel)
    (energy : PhysicalNuclearExtractionEnergy)
    (regime : PhysicalNuclearExtractionRegime) : Prop :=
  physicalNuclearSourceBoundStateDerivationAt source channel energy regime ∧
    physicalNuclearExtractionScopeStatusAt source
      .exactAllOrdersBoundStateRelation = .controlledTruncationOnly

def physicalNuclearBindingDatumAt
    (evidence : PhysicalNuclearExtractionEvidence)
    (channel : PhysicalNuclearExtractionChannel)
    (energy : PhysicalNuclearExtractionEnergy)
    (regime : PhysicalNuclearExtractionRegime) : Prop :=
  channel = .neutronProtonTriplet ∧
    energy = .deuteronBoundEnergy ∧
      regime = .neutralUncoupledSWave ∧
        physicalNuclearExtractionEvidenceContainsAt evidence
          .deuteronBindingEnergy

def physicalNuclearScatteringPackageAt
    (evidence : PhysicalNuclearExtractionEvidence)
    (channel : PhysicalNuclearExtractionChannel)
    (energy : PhysicalNuclearExtractionEnergy)
    (regime : PhysicalNuclearExtractionRegime) : Prop :=
  channel = .neutronProtonTriplet ∧
    energy = .selectedLowScatteringEnergy ∧
      regime = .neutralUncoupledSWave ∧
        match evidence with
        | .betheBindingFreeProtonAndParahydrogen
        | .betheWithoutFreeProtonScattering
        | .betheWithoutParahydrogenScattering =>
            physicalNuclearExtractionEvidenceContainsAt evidence
                .freeProtonScatteringCrossSection ∧
              physicalNuclearExtractionEvidenceContainsAt evidence
                .parahydrogenScatteringCrossSection
        | .blattJacksonBindingEpithermalAndCoherent
        | .blattJacksonWithoutEpithermalScattering
        | .blattJacksonWithoutCoherentAmplitude =>
            physicalNuclearExtractionEvidenceContainsAt evidence
                .epithermalTripletCrossSection ∧
              physicalNuclearExtractionEvidenceContainsAt evidence
                .coherentNeutronProtonScatteringAmplitude
        | .deuteronBindingOnly => False

def physicalNuclearTripletRangeExtractedAt
    (evidence : PhysicalNuclearExtractionEvidence)
    (channel : PhysicalNuclearExtractionChannel)
    (parameter : PhysicalNuclearExtractionParameter)
    (regime : PhysicalNuclearExtractionRegime) : Prop :=
  channel = .neutronProtonTriplet ∧
    parameter = .neutronProtonTripletEffectiveRange ∧
      regime = .neutralUncoupledSWave ∧
        match evidence with
        | .betheBindingFreeProtonAndParahydrogen => True
        | .blattJacksonBindingEpithermalAndCoherent => True
        | _ => False

def physicalNuclearTripletRangeQualifiedAt
    (evidence : PhysicalNuclearExtractionEvidence)
    (channel : PhysicalNuclearExtractionChannel)
    (parameter : PhysicalNuclearExtractionParameter)
    (regime : PhysicalNuclearExtractionRegime) : Prop :=
  physicalNuclearTripletRangeExtractedAt evidence channel parameter regime

def physicalBetheGroundStateExtractionContext :
    EffectiveRangeBoundStateExtractionContext
      PhysicalNuclearExtractionChannel PhysicalNuclearExtractionEnergy
        PhysicalNuclearExtractionRegime
          PhysicalNuclearExtractionParameterization
            PhysicalNuclearExtractionEvidence PhysicalNuclearExtractionParameter where
  reduction := physicalNuclearTripletParentEffectiveRangeContext
  selectedBoundStateEnergy := .deuteronBoundEnergy
  selectedExperiment := .betheBindingFreeProtonAndParahydrogen
  selectedExtractedParameter := .neutronProtonTripletEffectiveRange
  boundStateAt := physicalNuclearDeuteronBoundStateAt
  uncoupledSWaveApproximationAt := physicalNuclearUncoupledDeuteronScopeAt
  boundStateRelationCalculatedAt :=
    physicalNuclearSourceBoundStateDerivationAt
      .betheComparisonGroundStateSpecialization
  boundStateRelationControlledAt :=
    physicalNuclearSourceBoundStateControlAt
      .betheComparisonGroundStateSpecialization
  bindingDatumMeasuredAt := physicalNuclearBindingDatumAt
  lowEnergyScatteringDatumMeasuredAt := physicalNuclearScatteringPackageAt
  parameterExtractedAt := physicalNuclearTripletRangeExtractedAt
  parameterEstimateQualifiedAt := physicalNuclearTripletRangeQualifiedAt

def physicalBetheGroundStateExtractionModel :=
  physicalBetheGroundStateExtractionContext.selectedModel

def physicalBlattJacksonPoleExtractionContext :
    EffectiveRangeBoundStateExtractionContext
      PhysicalNuclearExtractionChannel PhysicalNuclearExtractionEnergy
        PhysicalNuclearExtractionRegime
          PhysicalNuclearExtractionParameterization
            PhysicalNuclearExtractionEvidence PhysicalNuclearExtractionParameter :=
  { physicalBetheGroundStateExtractionContext with
    selectedExperiment := .blattJacksonBindingEpithermalAndCoherent
    boundStateRelationCalculatedAt :=
      physicalNuclearSourceBoundStateDerivationAt
        .blattJacksonVariationalScatteringMatrixContinuation
    boundStateRelationControlledAt :=
      physicalNuclearSourceBoundStateControlAt
        .blattJacksonVariationalScatteringMatrixContinuation }

def physicalBlattJacksonPoleExtractionModel :=
  physicalBlattJacksonPoleExtractionContext.selectedModel

def physicalBetheWithoutFreeProtonDatumContext :=
  { physicalBetheGroundStateExtractionContext with
    selectedExperiment :=
      PhysicalNuclearExtractionEvidence.betheWithoutFreeProtonScattering }

def physicalBetheWithoutFreeProtonDatumModel :=
  physicalBetheWithoutFreeProtonDatumContext.selectedModel

def physicalBetheWithoutParahydrogenDatumContext :=
  { physicalBetheGroundStateExtractionContext with
    selectedExperiment :=
      PhysicalNuclearExtractionEvidence.betheWithoutParahydrogenScattering }

def physicalBetheWithoutParahydrogenDatumModel :=
  physicalBetheWithoutParahydrogenDatumContext.selectedModel

def physicalBetheWithBlattJacksonPoleSubstitutionContext :=
  { physicalBetheGroundStateExtractionContext with
    boundStateRelationCalculatedAt := fun channel energy regime =>
      physicalNuclearSourceBoundStateDerivationAt
          .betheComparisonGroundStateSpecialization
            channel energy regime ∧
        physicalNuclearExtractionSourceBridgeAt
          .betheComparisonGroundStateSpecialization
            .scatteringMatrixZeroAtDeuteronPole }

def physicalBetheWithBlattJacksonPoleSubstitutionModel :=
  physicalBetheWithBlattJacksonPoleSubstitutionContext.selectedModel

def physicalBetheWithoutZeroEnergyReferenceContext :=
  { physicalBetheGroundStateExtractionContext with
    reduction :=
      { physicalNuclearTripletParentEffectiveRangeContext with
        zeroEnergyReferenceControlledAt := fun _ _ _ _ => False } }

def physicalBetheWithoutZeroEnergyReferenceModel :=
  physicalBetheWithoutZeroEnergyReferenceContext.selectedModel

def physicalBetheWithSingletDeuteronSubstitutionContext :=
  { physicalBetheGroundStateExtractionContext with
    reduction :=
      { physicalNuclearTripletParentEffectiveRangeContext with
        selectedChannel := PhysicalNuclearExtractionChannel.neutronProtonSinglet
        selectedTwoParameterLaw :=
          PhysicalNuclearExtractionParameterization.singletTwoParameterEffectiveRangeLaw } }

def physicalBetheWithSingletDeuteronSubstitutionModel :=
  physicalBetheWithSingletDeuteronSubstitutionContext.selectedModel

def physicalBlattJacksonWithoutEpithermalDatumContext :=
  { physicalBlattJacksonPoleExtractionContext with
    selectedExperiment :=
      PhysicalNuclearExtractionEvidence.blattJacksonWithoutEpithermalScattering }

def physicalBlattJacksonWithoutEpithermalDatumModel :=
  physicalBlattJacksonWithoutEpithermalDatumContext.selectedModel

def physicalBlattJacksonWithoutCoherentAmplitudeContext :=
  { physicalBlattJacksonPoleExtractionContext with
    selectedExperiment :=
      PhysicalNuclearExtractionEvidence.blattJacksonWithoutCoherentAmplitude }

def physicalBlattJacksonWithoutCoherentAmplitudeModel :=
  physicalBlattJacksonWithoutCoherentAmplitudeContext.selectedModel

def physicalBlattJacksonWithBetheGroundStateSubstitutionContext :=
  { physicalBlattJacksonPoleExtractionContext with
    boundStateRelationCalculatedAt := fun channel energy regime =>
      physicalNuclearSourceBoundStateDerivationAt
          .blattJacksonVariationalScatteringMatrixContinuation
            channel energy regime ∧
        physicalNuclearExtractionSourceBridgeAt
          .blattJacksonVariationalScatteringMatrixContinuation
            .deuteronGroundStateComparisonSpecialization }

def physicalBlattJacksonWithBetheGroundStateSubstitutionModel :=
  physicalBlattJacksonWithBetheGroundStateSubstitutionContext.selectedModel

def physicalBlattJacksonWithoutControlledRelationContext :=
  { physicalBlattJacksonPoleExtractionContext with
    boundStateRelationControlledAt := fun _ _ _ => False }

def physicalBlattJacksonWithoutControlledRelationModel :=
  physicalBlattJacksonWithoutControlledRelationContext.selectedModel

def physicalBlattJacksonWithTensorExtensionContext :=
  { physicalBlattJacksonPoleExtractionContext with
    reduction :=
      { physicalNuclearTripletParentEffectiveRangeContext with
        selectedRegime :=
          PhysicalNuclearExtractionRegime.coupledTensorWaveExtension } }

def physicalBlattJacksonWithTensorExtensionModel :=
  physicalBlattJacksonWithTensorExtensionContext.selectedModel

def physicalBlattJacksonWithSingletRangeClaimContext :=
  { physicalBlattJacksonPoleExtractionContext with
    selectedExtractedParameter :=
      PhysicalNuclearExtractionParameter.neutronProtonSingletEffectiveRange }

def physicalBlattJacksonWithSingletRangeClaimModel :=
  physicalBlattJacksonWithSingletRangeClaimContext.selectedModel

theorem physical_nuclear_triplet_parent_effective_range_law_is_nonvacuous :
    physicalNuclearTripletParentEffectiveRangeContext
      |>.EstablishedTwoParameterEffectiveRangeLawAt
        physicalNuclearTripletParentEffectiveRangeContext.selectedModel := by
  simp [LowEnergyEffectiveRangeContext.EstablishedTwoParameterEffectiveRangeLawAt,
    LowEnergyEffectiveRangeContext.SelectedEffectiveRangeReductionSemanticsAt,
    EffectiveRangeReductionCalculationModel.NonvacuousTwoParameterEffectiveRangeLawAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    physicalNuclearTripletParentEffectiveRangeContext,
    LowEnergyEffectiveRangeContext.selectedModel,
    LowEnergyEffectiveRangeContext.modelAt]

theorem physical_bethe_ground_state_extraction_is_nonvacuous :
    physicalBetheGroundStateExtractionModel
      |>.NonvacuousEffectiveRangeBoundStateExtractionAt := by
  simp [EffectiveRangeBoundStateExtractionModel.NonvacuousEffectiveRangeBoundStateExtractionAt,
    EffectiveRangeReductionCalculationModel.NonvacuousTwoParameterEffectiveRangeLawAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    physicalBetheGroundStateExtractionModel,
    physicalBetheGroundStateExtractionContext,
    physicalNuclearTripletParentEffectiveRangeContext,
    physicalNuclearDeuteronBoundStateAt,
    physicalNuclearUncoupledDeuteronScopeAt,
    physicalNuclearSourceBoundStateDerivationAt,
    physicalNuclearSourceBoundStateControlAt,
    physicalNuclearExtractionSourceBridgeAt,
    physicalNuclearExtractionScopeStatusAt,
    physicalNuclearBindingDatumAt,
    physicalNuclearScatteringPackageAt,
    physicalNuclearExtractionEvidenceContainsAt,
    physicalNuclearTripletRangeExtractedAt,
    physicalNuclearTripletRangeQualifiedAt,
    selectedModel, modelAt,
    LowEnergyEffectiveRangeContext.selectedModel,
    LowEnergyEffectiveRangeContext.modelAt]

theorem physical_blatt_jackson_pole_extraction_is_nonvacuous :
    physicalBlattJacksonPoleExtractionModel
      |>.NonvacuousEffectiveRangeBoundStateExtractionAt := by
  simp [EffectiveRangeBoundStateExtractionModel.NonvacuousEffectiveRangeBoundStateExtractionAt,
    EffectiveRangeReductionCalculationModel.NonvacuousTwoParameterEffectiveRangeLawAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    physicalBlattJacksonPoleExtractionModel,
    physicalBlattJacksonPoleExtractionContext,
    physicalBetheGroundStateExtractionContext,
    physicalNuclearTripletParentEffectiveRangeContext,
    physicalNuclearDeuteronBoundStateAt,
    physicalNuclearUncoupledDeuteronScopeAt,
    physicalNuclearSourceBoundStateDerivationAt,
    physicalNuclearSourceBoundStateControlAt,
    physicalNuclearExtractionSourceBridgeAt,
    physicalNuclearExtractionScopeStatusAt,
    physicalNuclearBindingDatumAt,
    physicalNuclearScatteringPackageAt,
    physicalNuclearExtractionEvidenceContainsAt,
    physicalNuclearTripletRangeExtractedAt,
    physicalNuclearTripletRangeQualifiedAt,
    selectedModel, modelAt,
    LowEnergyEffectiveRangeContext.selectedModel,
    LowEnergyEffectiveRangeContext.modelAt]

theorem controlled_nuclear_bound_state_remainder_does_not_imply_exact_relation :
    physicalNuclearScaledBoundStateRelationAt
        .betheComparisonGroundStateSpecialization ∧
      physicalNuclearControlledRemainderAt
          .betheComparisonGroundStateSpecialization ∧
        ¬physicalNuclearZeroRemainderBoundStateRelationAt
            .betheComparisonGroundStateSpecialization ∧
          physicalNuclearScaledBoundStateRelationAt
              .blattJacksonVariationalScatteringMatrixContinuation ∧
            physicalNuclearControlledRemainderAt
                .blattJacksonVariationalScatteringMatrixContinuation ∧
              ¬physicalNuclearZeroRemainderBoundStateRelationAt
                  .blattJacksonVariationalScatteringMatrixContinuation := by
  simp [physicalNuclearScaledBoundStateRelationAt,
    physicalNuclearControlledRemainderAt,
    physicalNuclearZeroRemainderBoundStateRelationAt,
    physicalNuclearPoleQuantityAt]

theorem
    nuclear_bound_state_extraction_distinguishes_comparison_poles_triplet_data_and_open_scopes :
    PhysicalNuclearExtractionSource.betheComparisonGroundStateSpecialization ≠
        .blattJacksonVariationalScatteringMatrixContinuation ∧
      physicalBetheGroundStateExtractionModel.experiment ≠
          physicalBlattJacksonPoleExtractionModel.experiment ∧
        physicalBetheGroundStateExtractionModel.reduction.channel =
            .neutronProtonTriplet ∧
          physicalBlattJacksonPoleExtractionModel.reduction.channel =
              .neutronProtonTriplet ∧
            physicalBetheGroundStateExtractionModel.reduction.selectedEnergy ≠
                physicalBetheGroundStateExtractionModel.boundStateEnergy ∧
              physicalNuclearExtractionSourceBridgeAt
                  .betheComparisonGroundStateSpecialization
                    .exactRadialComparisonWronskianIdentity ∧
                physicalNuclearExtractionSourceBridgeAt
                    .betheComparisonGroundStateSpecialization
                      .deuteronGroundStateComparisonSpecialization ∧
                  ¬physicalNuclearExtractionSourceBridgeAt
                      .betheComparisonGroundStateSpecialization
                        .scatteringMatrixZeroAtDeuteronPole ∧
                    physicalNuclearExtractionSourceBridgeAt
                        .blattJacksonVariationalScatteringMatrixContinuation
                          .stationarySchwingerVariationalFunctional ∧
                      physicalNuclearExtractionSourceBridgeAt
                          .blattJacksonVariationalScatteringMatrixContinuation
                            .controlledZeroEnergyTrialWave ∧
                        physicalNuclearExtractionSourceBridgeAt
                            .blattJacksonVariationalScatteringMatrixContinuation
                              .analyticContinuationToImaginaryBoundMomentum ∧
                          physicalNuclearExtractionSourceBridgeAt
                              .blattJacksonVariationalScatteringMatrixContinuation
                                .scatteringMatrixZeroAtDeuteronPole ∧
                            ¬physicalNuclearExtractionSourceBridgeAt
                                .blattJacksonVariationalScatteringMatrixContinuation
                                  .deuteronGroundStateComparisonSpecialization ∧
                              physicalNuclearExtractionEvidenceContainsAt
                                  .betheBindingFreeProtonAndParahydrogen
                                    .freeProtonScatteringCrossSection ∧
                                physicalNuclearExtractionEvidenceContainsAt
                                    .betheBindingFreeProtonAndParahydrogen
                                      .parahydrogenScatteringCrossSection ∧
                                  ¬physicalNuclearExtractionEvidenceContainsAt
                                      .betheBindingFreeProtonAndParahydrogen
                                        .coherentNeutronProtonScatteringAmplitude ∧
                                    physicalNuclearExtractionEvidenceContainsAt
                                        .blattJacksonBindingEpithermalAndCoherent
                                          .epithermalTripletCrossSection ∧
                                      physicalNuclearExtractionEvidenceContainsAt
                                          .blattJacksonBindingEpithermalAndCoherent
                                            .coherentNeutronProtonScatteringAmplitude ∧
                                        ¬physicalNuclearExtractionEvidenceContainsAt
                                            .blattJacksonBindingEpithermalAndCoherent
                                              .parahydrogenScatteringCrossSection ∧
                                          physicalNuclearExtractionScopeStatusAt
                                              .betheComparisonGroundStateSpecialization
                                                .neutronProtonTripletEffectiveRangeEstimate =
                                                  .qualifiedEstimateEstablished ∧
                                            physicalNuclearExtractionScopeStatusAt
                                                .betheComparisonGroundStateSpecialization
                                                  .neutronProtonSingletEffectiveRangeEstimate =
                                                    .borrowedUsingApproximateChargeEquality ∧
                                              physicalNuclearExtractionScopeStatusAt
                                                  .blattJacksonVariationalScatteringMatrixContinuation
                                                    .neutronProtonSingletEffectiveRangeEstimate =
                                                      .underdeterminedByAvailableData ∧
                                                physicalNuclearExtractionScopeStatusAt
                                                    .betheComparisonGroundStateSpecialization
                                                      .protonProtonVersusNeutronProtonSingletComparison =
                                                        .qualifiedChargeDifferenceReported ∧
                                                  physicalNuclearExtractionScopeStatusAt
                                                      .blattJacksonVariationalScatteringMatrixContinuation
                                                        .protonProtonVersusNeutronProtonSingletComparison =
                                                          .outsideSelectedSourceScope ∧
                                                    physicalNuclearExtractionScopeStatusAt
                                                        .betheComparisonGroundStateSpecialization
                                                          .coupledTensorWaveContribution =
                                                            .explicitlyDeferred ∧
                                                      physicalNuclearExtractionScopeStatusAt
                                                          .blattJacksonVariationalScatteringMatrixContinuation
                                                            .coupledTensorWaveContribution =
                                                              .explicitlyDeferred ∧
                                                        physicalNuclearExtractionScopeStatusAt
                                                            .betheComparisonGroundStateSpecialization
                                                              .exactAllOrdersBoundStateRelation =
                                                                .controlledTruncationOnly ∧
                                                          physicalNuclearExtractionScopeStatusAt
                                                              .blattJacksonVariationalScatteringMatrixContinuation
                                                                .exactAllOrdersBoundStateRelation =
                                                                  .controlledTruncationOnly ∧
                                                            ¬physicalNuclearSingletRangeDeterminedAt
                                                                .betheComparisonGroundStateSpecialization ∧
                                                              ¬physicalNuclearSingletRangeDeterminedAt
                                                                  .blattJacksonVariationalScatteringMatrixContinuation ∧
                                                                ¬physicalNuclearTensorContributionIncludedAt
                                                                    .betheComparisonGroundStateSpecialization ∧
                                                                  ¬physicalNuclearTensorContributionIncludedAt
                                                                      .blattJacksonVariationalScatteringMatrixContinuation ∧
                                                                    physicalNuclearPotentialShapeConsistentAt
                                                                        .blattJacksonVariationalScatteringMatrixContinuation
                                                                          .squareWell ∧
                                                                      physicalNuclearPotentialShapeConsistentAt
                                                                          .blattJacksonVariationalScatteringMatrixContinuation
                                                                            .yukawaWell ∧
                                                                        ¬physicalNuclearPotentialShapeUniquelyResolvedAt
                                                                            .betheComparisonGroundStateSpecialization ∧
                                                                          ¬physicalNuclearPotentialShapeUniquelyResolvedAt
                                                                              .blattJacksonVariationalScatteringMatrixContinuation ∧
                                                                            physicalNuclearScaledBoundStateRelationAt
                                                                                .betheComparisonGroundStateSpecialization ∧
                                                                              ¬physicalNuclearZeroRemainderBoundStateRelationAt
                                                                                  .betheComparisonGroundStateSpecialization ∧
                                                                                physicalNuclearScaledBoundStateRelationAt
                                                                                    .blattJacksonVariationalScatteringMatrixContinuation ∧
                                                                                  ¬physicalNuclearZeroRemainderBoundStateRelationAt
                                                                                      .blattJacksonVariationalScatteringMatrixContinuation ∧
                                                                                    ¬physicalBetheWithoutFreeProtonDatumModel.NonvacuousEffectiveRangeBoundStateExtractionAt ∧
                                                                                      ¬physicalBetheWithoutParahydrogenDatumModel.NonvacuousEffectiveRangeBoundStateExtractionAt ∧
                                                                                        ¬physicalBetheWithBlattJacksonPoleSubstitutionModel.NonvacuousEffectiveRangeBoundStateExtractionAt ∧
                                                                                          ¬physicalBetheWithoutZeroEnergyReferenceModel.NonvacuousEffectiveRangeBoundStateExtractionAt ∧
                                                                                            ¬physicalBetheWithSingletDeuteronSubstitutionModel.NonvacuousEffectiveRangeBoundStateExtractionAt ∧
                                                                                              ¬physicalBlattJacksonWithoutEpithermalDatumModel.NonvacuousEffectiveRangeBoundStateExtractionAt ∧
                                                                                                ¬physicalBlattJacksonWithoutCoherentAmplitudeModel.NonvacuousEffectiveRangeBoundStateExtractionAt ∧
                                                                                                  ¬physicalBlattJacksonWithBetheGroundStateSubstitutionModel.NonvacuousEffectiveRangeBoundStateExtractionAt ∧
                                                                                                    ¬physicalBlattJacksonWithoutControlledRelationModel.NonvacuousEffectiveRangeBoundStateExtractionAt ∧
                                                                                                      ¬physicalBlattJacksonWithTensorExtensionModel.NonvacuousEffectiveRangeBoundStateExtractionAt ∧
                                                                                                        ¬physicalBlattJacksonWithSingletRangeClaimModel.NonvacuousEffectiveRangeBoundStateExtractionAt ∧
                                                                                                          physicalBetheGroundStateExtractionModel.QualifiedParameterEvidenceSupportAt ∧
                                                                                                            physicalBlattJacksonPoleExtractionModel.QualifiedParameterEvidenceSupportAt ∧
                                                                                                              physicalBetheGroundStateExtractionContext.EstablishedEffectiveRangeBoundStateExtractionAt
                                                                                                                  physicalBetheGroundStateExtractionModel ∧
                                                                                                                physicalBlattJacksonPoleExtractionContext.EstablishedEffectiveRangeBoundStateExtractionAt
                                                                                                                    physicalBlattJacksonPoleExtractionModel := by
  have betheNonvacuous := physical_bethe_ground_state_extraction_is_nonvacuous
  have blattJacksonNonvacuous := physical_blatt_jackson_pole_extraction_is_nonvacuous
  have betheEvidence :=
    physicalBetheGroundStateExtractionModel
      |>.nonvacuous_bound_state_extraction_realizes_qualified_parameter_evidence_support
        betheNonvacuous
  have blattJacksonEvidence :=
    physicalBlattJacksonPoleExtractionModel
      |>.nonvacuous_bound_state_extraction_realizes_qualified_parameter_evidence_support
        blattJacksonNonvacuous
  have betheEstablished :
      physicalBetheGroundStateExtractionContext
        |>.EstablishedEffectiveRangeBoundStateExtractionAt
          physicalBetheGroundStateExtractionModel :=
    ⟨rfl, betheNonvacuous⟩
  have blattJacksonEstablished :
      physicalBlattJacksonPoleExtractionContext
        |>.EstablishedEffectiveRangeBoundStateExtractionAt
          physicalBlattJacksonPoleExtractionModel :=
    ⟨rfl, blattJacksonNonvacuous⟩
  have poleControls :=
    controlled_nuclear_bound_state_remainder_does_not_imply_exact_relation
  simp only [betheEvidence, blattJacksonEvidence,
    betheEstablished, blattJacksonEstablished,
    poleControls.1, poleControls.2.2.1,
    poleControls.2.2.2.1, poleControls.2.2.2.2.2,
    and_self, and_true, true_and]
  simp [EffectiveRangeBoundStateExtractionModel.NonvacuousEffectiveRangeBoundStateExtractionAt,
    EffectiveRangeReductionCalculationModel.NonvacuousTwoParameterEffectiveRangeLawAt,
    EffectiveRangeReductionCalculationModel.LowEnergySetup,
    physicalBetheGroundStateExtractionModel,
    physicalBetheGroundStateExtractionContext,
    physicalBlattJacksonPoleExtractionModel,
    physicalBlattJacksonPoleExtractionContext,
    physicalBetheWithoutFreeProtonDatumModel,
    physicalBetheWithoutFreeProtonDatumContext,
    physicalBetheWithoutParahydrogenDatumModel,
    physicalBetheWithoutParahydrogenDatumContext,
    physicalBetheWithBlattJacksonPoleSubstitutionModel,
    physicalBetheWithBlattJacksonPoleSubstitutionContext,
    physicalBetheWithoutZeroEnergyReferenceModel,
    physicalBetheWithoutZeroEnergyReferenceContext,
    physicalBetheWithSingletDeuteronSubstitutionModel,
    physicalBetheWithSingletDeuteronSubstitutionContext,
    physicalBlattJacksonWithoutEpithermalDatumModel,
    physicalBlattJacksonWithoutEpithermalDatumContext,
    physicalBlattJacksonWithoutCoherentAmplitudeModel,
    physicalBlattJacksonWithoutCoherentAmplitudeContext,
    physicalBlattJacksonWithBetheGroundStateSubstitutionModel,
    physicalBlattJacksonWithBetheGroundStateSubstitutionContext,
    physicalBlattJacksonWithoutControlledRelationModel,
    physicalBlattJacksonWithoutControlledRelationContext,
    physicalBlattJacksonWithTensorExtensionModel,
    physicalBlattJacksonWithTensorExtensionContext,
    physicalBlattJacksonWithSingletRangeClaimModel,
    physicalBlattJacksonWithSingletRangeClaimContext,
    physicalNuclearTripletParentEffectiveRangeContext,
    physicalNuclearDeuteronBoundStateAt,
    physicalNuclearUncoupledDeuteronScopeAt,
    physicalNuclearSourceBoundStateDerivationAt,
    physicalNuclearSourceBoundStateControlAt,
    physicalNuclearExtractionSourceBridgeAt,
    physicalNuclearExtractionEvidenceContainsAt,
    physicalNuclearExtractionScopeStatusAt,
    physicalNuclearPotentialShapeConsistentAt,
    physicalNuclearPotentialShapeUniquelyResolvedAt,
    physicalNuclearSingletRangeDeterminedAt,
    physicalNuclearTensorContributionIncludedAt,
    physicalNuclearBindingDatumAt,
    physicalNuclearScatteringPackageAt,
    physicalNuclearTripletRangeExtractedAt,
    physicalNuclearTripletRangeQualifiedAt,
    selectedModel, modelAt,
    LowEnergyEffectiveRangeContext.selectedModel,
    LowEnergyEffectiveRangeContext.modelAt]

end Countermodels

/--
Source-sensitive deuteron extraction retains the exact selected composed
model, its inhabited effective-range/bound-state result, the independently
sourced parent reduction, the independently sourced extraction, and a third
paper-local derivation connecting the low-energy law to the measured bound
state. In particular, extraction provenance cannot fabricate the separate
higher-order shape-control assumptions of a reduction provenance.
-/
def SourceSensitiveEffectiveRangeBoundStateExtractionAt
    (model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter)
    {ReductionDerivation ExtractionDerivation HandoffDerivation :
      Type uDerivation}
    (reductionSource : ReductionDerivation)
    (reductionObtains : ReductionDerivation -> Prop)
    (extractionSource : ExtractionDerivation)
    (extractionObtains : ExtractionDerivation -> Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation -> Prop) : Prop :=
  context.SelectedEffectiveRangeBoundStateExtractionSemanticsAt model ∧
    model.NonvacuousEffectiveRangeBoundStateExtractionAt ∧
      context.reduction.DirectSourceStructuralEffectiveRangeReductionExplanationAt
          model.reduction reductionSource reductionObtains ∧
        context.SourceStructuralEffectiveRangeBoundStateExtractionExplanationAt
            model extractionSource extractionObtains ∧
          handoffObtains handoffSource

/-- The two source explanations do not remove the independent joining duty. -/
theorem
    reduction_extraction_and_handoff_sources_realize_source_sensitive_bound_state_extraction
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    {ReductionDerivation ExtractionDerivation HandoffDerivation :
      Type uDerivation}
    (reductionSource : ReductionDerivation)
    (reductionObtains : ReductionDerivation -> Prop)
    (extractionSource : ExtractionDerivation)
    (extractionObtains : ExtractionDerivation -> Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation -> Prop)
    (selected :
      context.SelectedEffectiveRangeBoundStateExtractionSemanticsAt model)
    (extracted : model.NonvacuousEffectiveRangeBoundStateExtractionAt)
    (reduction :
      context.reduction.DirectSourceStructuralEffectiveRangeReductionExplanationAt
        model.reduction reductionSource reductionObtains)
    (extraction :
      context.SourceStructuralEffectiveRangeBoundStateExtractionExplanationAt
        model extractionSource extractionObtains)
    (handoff : handoffObtains handoffSource) :
    context.SourceSensitiveEffectiveRangeBoundStateExtractionAt
      model reductionSource reductionObtains extractionSource
        extractionObtains handoffSource handoffObtains :=
  ⟨selected, extracted, reduction, extraction, handoff⟩

/-- The effective-range reduction preserves its independent source proof. -/
theorem source_sensitive_bound_state_extraction_exposes_reduction_derivation
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    {ReductionDerivation ExtractionDerivation HandoffDerivation :
      Type uDerivation}
    {reductionSource : ReductionDerivation}
    {reductionObtains : ReductionDerivation -> Prop}
    {extractionSource : ExtractionDerivation}
    {extractionObtains : ExtractionDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveEffectiveRangeBoundStateExtractionAt
        model reductionSource reductionObtains extractionSource
          extractionObtains handoffSource handoffObtains) :
    reductionObtains reductionSource :=
  context.reduction
    |>.source_structural_effective_range_reduction_explanation_exposes_derivation
      model.reduction composition.2.2.1

/-- The measured bound-state extraction preserves its own source proof. -/
theorem source_sensitive_bound_state_extraction_exposes_extraction_derivation
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    {ReductionDerivation ExtractionDerivation HandoffDerivation :
      Type uDerivation}
    {reductionSource : ReductionDerivation}
    {reductionObtains : ReductionDerivation -> Prop}
    {extractionSource : ExtractionDerivation}
    {extractionObtains : ExtractionDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveEffectiveRangeBoundStateExtractionAt
        model reductionSource reductionObtains extractionSource
          extractionObtains handoffSource handoffObtains) :
    extractionObtains extractionSource :=
  context
    |>.source_structural_effective_range_bound_state_extraction_explanation_exposes_derivation
      composition.2.2.2.1

/-- Neither child source supplies an independently missing joining proof. -/
theorem source_sensitive_bound_state_extraction_exposes_handoff_derivation
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    {ReductionDerivation ExtractionDerivation HandoffDerivation :
      Type uDerivation}
    {reductionSource : ReductionDerivation}
    {reductionObtains : ReductionDerivation -> Prop}
    {extractionSource : ExtractionDerivation}
    {extractionObtains : ExtractionDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveEffectiveRangeBoundStateExtractionAt
        model reductionSource reductionObtains extractionSource
          extractionObtains handoffSource handoffObtains) :
    handoffObtains handoffSource :=
  composition.2.2.2.2

/-- Source provenance strengthens, but never replaces, the physical result. -/
theorem source_sensitive_bound_state_extraction_entails_nonvacuous_extraction
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    {ReductionDerivation ExtractionDerivation HandoffDerivation :
      Type uDerivation}
    {reductionSource : ReductionDerivation}
    {reductionObtains : ReductionDerivation -> Prop}
    {extractionSource : ExtractionDerivation}
    {extractionObtains : ExtractionDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveEffectiveRangeBoundStateExtractionAt
        model reductionSource reductionObtains extractionSource
          extractionObtains handoffSource handoffObtains) :
    model.NonvacuousEffectiveRangeBoundStateExtractionAt :=
  composition.2.1

/--
The source-sensitive result preserves both distinct evidence slots, the
controlled bound-state relation, and the qualified inferred parameter.
Nothing in the conclusion identifies the positive-energy scattering datum
with the negative-energy bound state or promotes a controlled approximation
to an exact all-orders relation.
-/
theorem
    source_sensitive_bound_state_extraction_retains_scattering_binding_and_qualified_parameter
    {model :
      EffectiveRangeBoundStateExtractionModel
        Channel Energy Regime Parameterization Experiment Parameter}
    {ReductionDerivation ExtractionDerivation HandoffDerivation :
      Type uDerivation}
    {reductionSource : ReductionDerivation}
    {reductionObtains : ReductionDerivation -> Prop}
    {extractionSource : ExtractionDerivation}
    {extractionObtains : ExtractionDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveEffectiveRangeBoundStateExtractionAt
        model reductionSource reductionObtains extractionSource
          extractionObtains handoffSource handoffObtains) :
    model.boundStateRelationControlledAt
        model.reduction.channel model.boundStateEnergy
          model.reduction.regime ∧
      model.bindingDatumMeasuredAt model.experiment
          model.reduction.channel model.boundStateEnergy
            model.reduction.regime ∧
        model.lowEnergyScatteringDatumMeasuredAt model.experiment
            model.reduction.channel model.reduction.selectedEnergy
              model.reduction.regime ∧
          model.parameterExtractedAt model.experiment
              model.reduction.channel model.extractedParameter
                model.reduction.regime ∧
            model.parameterEstimateQualifiedAt model.experiment
              model.reduction.channel model.extractedParameter
                model.reduction.regime := by
  rcases composition.2.1 with
    ⟨_reduction, _boundState, _uncoupledApproximation,
      _boundRelation, controlledRelation, bindingDatum,
      scatteringDatum, extractedParameter, qualifiedEstimate⟩
  exact
    ⟨controlledRelation, bindingDatum, scatteringDatum,
      extractedParameter, qualifiedEstimate⟩

namespace Countermodels

/--
Distinct positive-energy scattering and deuteron bound-state slots, different
historical evidence packages, a completed qualified extraction, and both
independently realized child explanations still do not imply a missing
paper-local argument connecting the effective-range law to that bound state.
-/
theorem
    completed_nuclear_extraction_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    physicalBetheGroundStateExtractionModel.reduction.selectedEnergy ≠
        physicalBetheGroundStateExtractionModel.boundStateEnergy ∧
      physicalBetheGroundStateExtractionModel.experiment ≠
          physicalBlattJacksonPoleExtractionModel.experiment ∧
        physicalBetheGroundStateExtractionModel.NonvacuousEffectiveRangeBoundStateExtractionAt ∧
          (physicalNuclearTripletParentEffectiveRangeContext
            |>.DirectSourceStructuralEffectiveRangeReductionExplanationAt
              physicalBetheGroundStateExtractionModel.reduction
                () (fun _ : Unit => True)) ∧
            (physicalBetheGroundStateExtractionContext
              |>.SourceStructuralEffectiveRangeBoundStateExtractionExplanationAt
                physicalBetheGroundStateExtractionModel
                  () (fun _ : Unit => True)) ∧
              ¬(physicalBetheGroundStateExtractionContext
                |>.SourceSensitiveEffectiveRangeBoundStateExtractionAt
                  physicalBetheGroundStateExtractionModel
                    () (fun _ : Unit => True)
                    () (fun _ : Unit => True)
                    () (fun _ : Unit => False)) := by
  have extracted := physical_bethe_ground_state_extraction_is_nonvacuous
  have established :
      physicalBetheGroundStateExtractionContext
        |>.EstablishedEffectiveRangeBoundStateExtractionAt
          physicalBetheGroundStateExtractionModel :=
    ⟨rfl, extracted⟩
  have parentEstablished :
      physicalNuclearTripletParentEffectiveRangeContext
        |>.EstablishedEffectiveRangeReductionAt
          physicalBetheGroundStateExtractionModel.reduction := by
    simp [LowEnergyEffectiveRangeContext.EstablishedEffectiveRangeReductionAt,
      LowEnergyEffectiveRangeContext.SelectedEffectiveRangeReductionSemanticsAt,
      EffectiveRangeReductionCalculationModel.NonvacuousEffectiveRangeReductionAt,
      EffectiveRangeReductionCalculationModel.LowEnergySetup,
      physicalBetheGroundStateExtractionModel,
      physicalBetheGroundStateExtractionContext,
      physicalNuclearTripletParentEffectiveRangeContext,
      selectedModel, modelAt,
      LowEnergyEffectiveRangeContext.selectedModel,
      LowEnergyEffectiveRangeContext.modelAt]
  have parentRoute :=
    physicalNuclearTripletParentEffectiveRangeContext
      |>.established_reduction_exposes_complete_route parentEstablished
  have reductionSource :=
    physicalNuclearTripletParentEffectiveRangeContext
      |>.source_derivation_and_applicable_route_realize_source_structural_effective_range_reduction_explanation
        physicalBetheGroundStateExtractionModel.reduction
          () (fun _ : Unit => True) trivial parentRoute
  have extractionSource :=
    physicalBetheGroundStateExtractionContext
      |>.source_derivation_and_applicable_route_realize_structural_effective_range_bound_state_extraction_explanation
        () (fun _ : Unit => True) trivial
          (physicalBetheGroundStateExtractionContext
            |>.established_extraction_exposes_complete_route established)
  refine ⟨?_, ?_, extracted, reductionSource, extractionSource, ?_⟩
  · change
      PhysicalNuclearExtractionEnergy.selectedLowScatteringEnergy ≠
        PhysicalNuclearExtractionEnergy.deuteronBoundEnergy
    intro equalEnergies
    cases equalEnergies
  · change
      PhysicalNuclearExtractionEvidence.betheBindingFreeProtonAndParahydrogen ≠
        PhysicalNuclearExtractionEvidence.blattJacksonBindingEpithermalAndCoherent
    intro equalEvidence
    cases equalEvidence
  · intro sourced
    exact
      physicalBetheGroundStateExtractionContext
        |>.source_sensitive_bound_state_extraction_exposes_handoff_derivation
          sourced

end Countermodels

end EffectiveRangeBoundStateExtractionContext

end PhysicsLogic.Framework
