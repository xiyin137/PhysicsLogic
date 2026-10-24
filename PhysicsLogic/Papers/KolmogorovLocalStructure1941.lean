import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Order.Field
import PhysicsLogic.Framework.IncompressibleVelocityCorrelation
import PhysicsLogic.Paradigm.DimensionalAnalysis
import PhysicsLogic.Paradigm.ReductionAndEmergence
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel

/-!
# Formal Logic of Kolmogorov's 1941 Local-Turbulence Paper

This module parses the argument of A. N. Kolmogorov, *Local structure of
turbulence in an incompressible viscous fluid for very large Reynolds
numbers* (1941).

The paper first defines local homogeneity and local isotropy for conditional
laws of velocity increments. It then states two similarity hypotheses and
derives selected dimensional consequences. The hypotheses, dimensional
calculations, incompressibility calculations, and experimental interpretation
remain explicit theorem parameters. The formalization does not import the
later energy-spectrum formulation or the four-fifths law, and it does not
turn the paper's nested-ripple sketch into a proved cascade mechanism.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KolmogorovLocalStructure1941

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.DimensionalAnalysis
open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.TheoryModel

universe u

namespace VelocityIncrements

open MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev Space := EuclideanSpace Real (Fin 3)
abbrev Event := Space × Real

noncomputable def axis (component : Fin 3) : Space :=
  EuclideanSpace.single component 1

/-- Original equations (1)-(2): the moving coordinates depend on the
conditioned base velocity, not merely on the base position. -/
noncomputable def relativeEvent (base : Event) (baseVelocity : Space) (point : Event) : Event :=
  (point.1 - base.1 - (point.2 - base.2) • baseVelocity, point.2 - base.2)

noncomputable def eventFromRelative (base : Event) (baseVelocity : Space) (relative : Event) : Event :=
  (base.1 + relative.1 + relative.2 • baseVelocity, base.2 + relative.2)

theorem relative_event_recovers_prescribed_coordinates
    (base : Event) (baseVelocity : Space) (relative : Event) :
    relativeEvent base baseVelocity (eventFromRelative base baseVelocity relative) =
      relative := by
  apply Prod.ext
  · simp only [relativeEvent, eventFromRelative, add_sub_cancel_left]
    abel
  · simp [relativeEvent, eventFromRelative]

theorem prescribed_coordinates_recover_the_actual_event
    (base : Event) (baseVelocity : Space) (point : Event) :
    eventFromRelative base baseVelocity (relativeEvent base baseVelocity point) =
      point := by
  apply Prod.ext
  · dsimp [relativeEvent, eventFromRelative]
    abel
  · simp [relativeEvent, eventFromRelative]

noncomputable def rotateEvent (rotation : Space ≃ₗᵢ[Real] Space) (point : Event) : Event :=
  (rotation point.1, point.2)

theorem orthogonal_changes_rotate_relative_positions_and_velocities
    (rotation : Space ≃ₗᵢ[Real] Space) (base : Event)
    (baseVelocity : Space) (relative : Event) :
    eventFromRelative (rotateEvent rotation base) (rotation baseVelocity)
        (rotateEvent rotation relative) =
      rotateEvent rotation (eventFromRelative base baseVelocity relative) := by
  simp [rotateEvent, eventFromRelative, map_add, map_smul]

/-- A random vector field and its measure. Normalization, regularity, and
physical interpretation are separate propositions, not proof fields. -/
structure RandomField where
  Sample : Type u
  sampleMeasurable : MeasurableSpace Sample
  law : @Measure Sample sampleMeasurable
  value : Sample → Event → Space

attribute [instance] RandomField.sampleMeasurable

namespace RandomField

def JointlyMeasurable (field : RandomField) : Prop :=
  Measurable (fun pair : field.Sample × Event => field.value pair.1 pair.2)

noncomputable def increment (field : RandomField) (base point : Event) (sample : field.Sample) : Space :=
  field.value sample point - field.value sample base

theorem increment_at_the_base_is_zero (field : RandomField)
    (base : Event) (sample : field.Sample) :
    field.increment base base sample = 0 := by
  simp [increment]

theorem reversing_the_pair_negates_the_actual_increment (field : RandomField)
    (base point : Event) (sample : field.Sample) :
    field.increment point base sample = -field.increment base point sample := by
  simp [increment]

theorem actual_increments_obey_the_three_point_identity (field : RandomField)
    (first second third : Event) (sample : field.Sample) :
    field.increment first third sample =
      field.increment first second sample + field.increment second third sample := by
  dsimp [increment]
  abel

noncomputable def movingIncrementFamily (field : RandomField) {n : Nat}
    (base : Event) (relative : Fin n → Event) (sample : field.Sample) : Fin n → Space :=
  fun index => field.increment base
    (eventFromRelative base (field.value sample base) (relative index)) sample

noncomputable def unconditionalMovingLaw (field : RandomField) {n : Nat}
    (base : Event) (relative : Fin n → Event) : Measure (Fin n → Space) :=
  field.law.map (field.movingIncrementFamily base relative)

noncomputable def gradientComponent (field : RandomField) (sample : field.Sample)
    (point : Event) (component direction : Fin 3) : Real :=
  deriv (fun displacement : Real =>
    field.value sample (point.1 + displacement • axis direction, point.2) component) 0

noncomputable def meanSquare (field : RandomField) (point : Event)
    (component : Fin 3) : Real :=
  ∫ sample, (field.value sample point component) ^ 2 ∂field.law

noncomputable def gradientMeanSquare (field : RandomField) (point : Event)
    (component direction : Fin 3) : Real :=
  ∫ sample, (field.gradientComponent sample point component direction) ^ 2 ∂field.law

/-- The finite, locally bounded squared moments printed on original p. 477.
Directional differentiability guards the totalized partial derivatives. -/
def RegularOn (field : RandomField) (region : Set Event) : Prop :=
  IsProbabilityMeasure field.law ∧ field.JointlyMeasurable ∧
    (∀ point ∈ region, ∀ component direction, ∀ᵐ sample ∂field.law,
      DifferentiableAt Real (fun displacement : Real =>
        field.value sample (point.1 + displacement • axis direction, point.2) component) 0) ∧
    (∀ point ∈ region, ∀ component,
      MemLp (fun sample => field.value sample point component) 2 field.law ∧
        ∀ direction,
          MemLp (fun sample => field.gradientComponent sample point component direction)
            2 field.law) ∧
    ∀ subregion : Set Event, subregion ⊆ region → Bornology.IsBounded subregion →
      ∃ bound : Real, 0 ≤ bound ∧ ∀ point ∈ subregion, ∀ component,
        field.meanSquare point component ≤ bound ∧
          ∀ direction, field.gradientMeanSquare point component direction ≤ bound

def IncompressibleOn (field : RandomField) (region : Set Event) : Prop :=
  ∀ point ∈ region, ∀ᵐ sample ∂field.law,
    (∑ component : Fin 3, field.gradientComponent sample point component component) = 0

noncomputable def finitePointLaw (field : RandomField) {n : Nat}
    (points : Fin n → Event) : Measure (Fin n → Space) :=
  field.law.map (fun sample index => field.value sample (points index))

noncomputable def firstMoment (field : RandomField) (point : Event)
    (component : Fin 3) : Real :=
  ∫ sample, field.value sample point component ∂field.law

/-- Original equation (5), evaluated on one joint ensemble, not a table of
independently assigned second-moment values. -/
noncomputable def secondMoment (field : RandomField) (first second : Event)
    (firstComponent secondComponent : Fin 3) : Real :=
  ∫ sample, field.value sample first firstComponent *
    field.value sample second secondComponent ∂field.law

noncomputable def longitudinalMoment (field : RandomField) (radius : Real) : Real :=
  field.secondMoment (radius • axis 0, 0) (radius • axis 0, 0) 0 0

noncomputable def transverseMoment (field : RandomField) (radius : Real) : Real :=
  field.secondMoment (radius • axis 0, 0) (radius • axis 0, 0) 1 1

theorem longitudinal_moment_is_nonnegative (field : RandomField) (radius : Real) :
    0 ≤ field.longitudinalMoment radius := by
  exact integral_nonneg (fun _ => mul_self_nonneg _)

theorem transverse_moment_is_nonnegative (field : RandomField) (radius : Real) :
    0 ≤ field.transverseMoment radius := by
  exact integral_nonneg (fun _ => mul_self_nonneg _)

theorem longitudinal_moment_is_its_actual_squared_increment (field : RandomField)
    (radius : Real) :
    field.longitudinalMoment radius =
      ∫ sample, (field.value sample (radius • axis 0, 0) 0) ^ 2 ∂field.law := by
  simp only [longitudinalMoment, secondMoment, pow_two]

/-- Original equation (14) before its isotropic reduction: the symmetric
velocity-gradient tensor determines viscous dissipation per unit mass. -/
noncomputable def strainDissipation (field : RandomField) (viscosity : Real) : Real :=
  (viscosity / 2) * ∑ first : Fin 3, ∑ second : Fin 3,
    ∫ sample, (field.gradientComponent sample (0, 0) first second +
      field.gradientComponent sample (0, 0) second first) ^ 2 ∂field.law

def CenteredOn (field : RandomField) (offsets : Set Space) : Prop :=
  ∀ offset ∈ offsets, ∀ component, field.firstMoment (offset, 0) component = 0

/-- Original equation (6) involves one joint two-point moment, not the
product of two independently assigned one-point means. -/
def TwoPointReductionOn (field : RandomField) (offsets : Set Space) : Prop :=
  ∀ first ∈ offsets, ∀ second ∈ offsets, second - first ∈ offsets →
    ∀ firstComponent secondComponent,
      field.secondMoment (first, 0) (second, 0) firstComponent secondComponent =
        (field.secondMoment (first, 0) (first, 0) firstComponent secondComponent +
          field.secondMoment (second, 0) (second, 0) firstComponent secondComponent -
          field.secondMoment (second - first, 0) (second - first, 0)
            firstComponent secondComponent) / 2

/-- Original equations (7)-(9): rotate the separation and tensor indices
together; a fixed-separation covariance need not be a scalar matrix. -/
def IsotropicTensorOn (field : RandomField) (offsets : Set Space) : Prop :=
  ∀ offset ∈ offsets, offset ≠ 0 → ∀ first second,
    field.secondMoment (offset, 0) (offset, 0) first second =
      (field.longitudinalMoment ‖offset‖ - field.transverseMoment ‖offset‖) *
          offset first * offset second / ‖offset‖ ^ 2 +
        if first = second then field.transverseMoment ‖offset‖ else 0

/-- The diagonal radial representation is the actual moment tensor along
the selected axis, conditional on the original isotropic tensor calculation. -/
theorem isotropic_axial_tensor_uses_actual_moments
    (field : RandomField) (offsets : Set Space)
    (isotropic : field.IsotropicTensorOn offsets)
    (radius : Real) (positive : 0 < radius)
    (admissible : radius • axis 0 ∈ offsets) :
    (fun first second =>
      field.secondMoment (radius • axis 0, 0) (radius • axis 0, 0) first second) =
      Matrix.diagonal (fun component : Fin 3 =>
        if component = 0 then field.longitudinalMoment radius
        else field.transverseMoment radius) := by
  have magnitude : ‖radius • axis 0‖ = radius := by
    simp [norm_smul, axis, EuclideanSpace.norm_single, Real.norm_eq_abs,
      abs_of_pos positive]
  have nonzero : radius • axis 0 ≠ 0 := by
    intro zero
    rw [zero, norm_zero] at magnitude
    exact positive.ne' magnitude.symm
  ext first second
  rw [isotropic _ admissible nonzero first second, magnitude]
  fin_cases first <;> fin_cases second <;>
    norm_num [axis, EuclideanSpace.single_apply, Matrix.diagonal_apply] <;>
    field_simp [positive.ne'] <;> ring

/-- Original equations (10)-(11), including the actual derivatives at the
origin. These moment-differentiation calculations remain explicit inputs. -/
def OriginMomentCalculations (field : RandomField) : Prop :=
  field.longitudinalMoment 0 = 0 ∧ field.transverseMoment 0 = 0 ∧
    HasDerivAt field.longitudinalMoment 0 0 ∧
      HasDerivAt field.transverseMoment 0 0 ∧
        HasDerivAt (deriv field.longitudinalMoment)
          (2 * field.gradientMeanSquare (0, 0) 0 0) 0 ∧
        HasDerivAt (deriv field.transverseMoment)
          (2 * field.gradientMeanSquare (0, 0) 1 0) 0

end RandomField

abbrev ConditionalDescription :=
  (n : Nat) → Event → Space → (Fin n → Event) → Measure (Fin n → Space)

abbrev FiniteConditionalKernels :=
  (n : Nat) → Event → (Fin n → Event) → Kernel Space (Fin n → Space)

def Admissible (region : Set Event) {n : Nat} (base : Event)
    (baseVelocity : Space) (relative : Fin n → Event) : Prop :=
  base ∈ region ∧ ∀ index, eventFromRelative base baseVelocity (relative index) ∈ region

/-- Conditional laws are related to the actual field through the full joint
measure. Conditioning on a null velocity is not defined by division by zero. -/
def ConditionalFinitePointLawAt (field : RandomField) {n : Nat}
    (conditional : Kernel Space (Fin n → Space))
    (base : Event) (relative : Fin n → Event) : Prop :=
  IsProbabilityMeasure field.law ∧
    Measurable (fun sample => field.value sample base) ∧
      Measurable (field.movingIncrementFamily base relative) ∧
        IsMarkovKernel conditional ∧
          field.law.map (fun sample =>
            (field.value sample base, field.movingIncrementFamily base relative sample)) =
            (field.law.map (fun sample => field.value sample base)).compProd conditional

/-- Only the finite-dimensional conditional laws required by the source
are constructed. No regular conditional law on the entire sample space is needed. -/
noncomputable def canonicalFiniteConditionalLaw (field : RandomField)
    (normalized : IsProbabilityMeasure field.law) : FiniteConditionalKernels := by
  letI : IsProbabilityMeasure field.law := normalized
  exact fun _count base relative =>
    condDistrib (field.movingIncrementFamily base relative)
      (fun sample => field.value sample base) field.law

theorem canonical_finite_kernels_reconstruct_the_actual_joint_law
    (field : RandomField) (normalized : IsProbabilityMeasure field.law)
    {n : Nat} (base : Event) (relative : Fin n → Event)
    (baseMeasurable : Measurable (fun sample => field.value sample base))
    (incrementsMeasurable : Measurable (field.movingIncrementFamily base relative)) :
    ConditionalFinitePointLawAt field (canonicalFiniteConditionalLaw field normalized n base relative)
      base relative := by
  letI : IsProbabilityMeasure field.law := normalized
  refine ⟨normalized, baseMeasurable, incrementsMeasurable, ?_, ?_⟩
  · change IsMarkovKernel (condDistrib (field.movingIncrementFamily base relative)
      (fun sample => field.value sample base) field.law)
    infer_instance
  · exact (compProd_map_condDistrib incrementsMeasurable.aemeasurable).symm

namespace ConditionalVersions

open scoped Topology

noncomputable def baseVelocityDistribution (field : RandomField) (base : Event) : Measure Space :=
  field.law.map (fun sample => field.value sample base)

noncomputable def baseIncrementJointDistribution (field : RandomField) {count : Nat}
    (base : Event) (relative : Fin count → Event) : Measure (Space × (Fin count → Space)) :=
  field.law.map (fun sample =>
    (field.value sample base, field.movingIncrementFamily base relative sample))

/-- A conditional version is unique only almost everywhere in the actual
base-velocity distribution. The selected velocity need not be an atom. -/
theorem actual_conditional_versions_agree_almost_everywhere
    (field : RandomField) {count : Nat} (base : Event) (relative : Fin count → Event)
    (first second : Kernel Space (Fin count → Space))
    (firstVersion : ConditionalFinitePointLawAt field first base relative)
    (secondVersion : ConditionalFinitePointLawAt field second base relative) :
    first =ᵐ[baseVelocityDistribution field base] second := by
  letI : IsProbabilityMeasure field.law := firstVersion.1
  letI : IsProbabilityMeasure (baseVelocityDistribution field base) :=
    Measure.isProbabilityMeasure_map firstVersion.2.1.aemeasurable
  letI : IsMarkovKernel first := firstVersion.2.2.2.1
  letI : IsMarkovKernel second := secondVersion.2.2.2.1
  exact Kernel.ae_eq_of_compProd_eq
    (firstVersion.2.2.2.2.symm.trans secondVersion.2.2.2.2)

theorem conditional_versions_agree_at_almost_every_realized_base_velocity
    (field : RandomField) {count : Nat} (base : Event) (relative : Fin count → Event)
    (first second : Kernel Space (Fin count → Space))
    (firstVersion : ConditionalFinitePointLawAt field first base relative)
    (secondVersion : ConditionalFinitePointLawAt field second base relative) :
    ∀ᵐ sample ∂field.law,
      first (field.value sample base) = second (field.value sample base) :=
  ae_of_ae_map firstVersion.2.1.aemeasurable
    (actual_conditional_versions_agree_almost_everywhere
      field base relative first second firstVersion secondVersion)

/-- Countable probe families have one common full-probability set of
actual samples. No exchange with an uncountable configuration family is asserted. -/
theorem countably_many_probes_have_a_common_full_probability_version_agreement
    (field : RandomField) (counts : Nat → Nat) (bases : Nat → Event)
    (relatives : (probe : Nat) → Fin (counts probe) → Event)
    (first second : (probe : Nat) → Kernel Space (Fin (counts probe) → Space))
    (firstVersions : ∀ probe,
      ConditionalFinitePointLawAt field (first probe) (bases probe) (relatives probe))
    (secondVersions : ∀ probe,
      ConditionalFinitePointLawAt field (second probe) (bases probe) (relatives probe)) :
    ∀ᵐ sample ∂field.law, ∀ probe,
      first probe (field.value sample (bases probe)) =
        second probe (field.value sample (bases probe)) := by
  apply ae_all_iff.mpr
  intro probe
  exact conditional_versions_agree_at_almost_every_realized_base_velocity
    field (bases probe) (relatives probe) _ _ (firstVersions probe) (secondVersions probe)

theorem a_positive_velocity_atom_fixes_the_conditional_law
    (field : RandomField) {count : Nat} (base : Event) (relative : Fin count → Event)
    (first second : Kernel Space (Fin count → Space))
    (firstVersion : ConditionalFinitePointLawAt field first base relative)
    (secondVersion : ConditionalFinitePointLawAt field second base relative)
    (velocity : Space) (positive : 0 < baseVelocityDistribution field base {velocity}) :
    first velocity = second velocity := by
  have agreement := actual_conditional_versions_agree_almost_everywhere
    field base relative first second firstVersion secondVersion
  by_contra different
  have null : baseVelocityDistribution field base {velocity} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr different) (ae_iff.mp agreement)
  exact positive.ne' null

/-- Weak continuity refers to all bounded continuous physical readouts,
not continuity of the probabilities of every measurable event. -/
def WeaklyContinuousAt {count : Nat} (conditional : Kernel Space (Fin count → Space))
    (velocity : Space) : Prop :=
  ∀ readout : BoundedContinuousFunction (Fin count → Space) Real,
    ContinuousAt (fun value => ∫ increments, readout increments ∂conditional value) velocity

theorem continuous_readouts_agree_at_a_supported_velocity
    (distribution : Measure Space) (first second : Space → Real)
    (agreement : first =ᵐ[distribution] second)
    (velocity : Space) (supported : velocity ∈ distribution.support)
    (firstContinuous : ContinuousAt first velocity)
    (secondContinuous : ContinuousAt second velocity) :
    first velocity = second velocity := by
  apply tendsto_nhds_unique_of_frequently_eq firstContinuous secondContinuous
  by_contra absent
  have neighborhood : {value | first value ≠ second value} ∈ 𝓝 velocity := by
    simpa only [Filter.not_frequently] using absent
  have positive := (Measure.mem_support_iff_forall velocity).mp supported _ neighborhood
  exact positive.ne' (ae_iff.mp agreement)

theorem weakly_continuous_versions_agree_at_a_supported_velocity
    (field : RandomField) {count : Nat} (base : Event) (relative : Fin count → Event)
    (first second : Kernel Space (Fin count → Space))
    (firstVersion : ConditionalFinitePointLawAt field first base relative)
    (secondVersion : ConditionalFinitePointLawAt field second base relative)
    (velocity : Space) (supported : velocity ∈ (baseVelocityDistribution field base).support)
    (firstContinuous : WeaklyContinuousAt first velocity)
    (secondContinuous : WeaklyContinuousAt second velocity) :
    first velocity = second velocity := by
  letI : IsMarkovKernel first := firstVersion.2.2.2.1
  letI : IsMarkovKernel second := secondVersion.2.2.2.1
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro readout
  apply continuous_readouts_agree_at_a_supported_velocity
    (baseVelocityDistribution field base) _ _ _ velocity supported
    (firstContinuous readout) (secondContinuous readout)
  filter_upwards [actual_conditional_versions_agree_almost_everywhere
    field base relative first second firstVersion secondVersion] with value equality
  rw [equality]

def FiniteMassConditioningCell (distribution : Measure Space) (cell : Set Space) : Prop :=
  MeasurableSet cell ∧ 0 < distribution cell ∧ distribution cell < ∞

/-- An unobserved or nonmeasurable velocity cell does not define a
zero-variance physical law. The optional law records that distinction. -/
noncomputable def kernelCellDistribution {count : Nat} (distribution : Measure Space)
    (conditional : Kernel Space (Fin count → Space)) (cell : Set Space) :
    Option (Measure (Fin count → Space)) := by
  classical
  exact if FiniteMassConditioningCell distribution cell then
    some (((distribution cell)⁻¹ • (distribution.restrict cell).compProd conditional).map Prod.snd)
  else none

noncomputable def actualCellDistribution (field : RandomField) {count : Nat}
    (base : Event) (relative : Fin count → Event) (cell : Set Space) :
    Option (Measure (Fin count → Space)) := by
  classical
  exact if FiniteMassConditioningCell (baseVelocityDistribution field base) cell then
    some ((((baseVelocityDistribution field base) cell)⁻¹ •
      (baseIncrementJointDistribution field base relative).restrict (cell ×ˢ Set.univ)).map Prod.snd)
  else none

theorem restricting_the_joint_law_selects_the_actual_velocity_cell
    (distribution : Measure Space) [IsFiniteMeasure distribution] {count : Nat}
    (conditional : Kernel Space (Fin count → Space)) [IsMarkovKernel conditional]
    (cell : Set Space) (cellMeasurable : MeasurableSet cell) :
    (distribution.compProd conditional).restrict (cell ×ˢ Set.univ) =
      (distribution.restrict cell).compProd conditional := by
  ext event eventMeasurable
  rw [Measure.restrict_apply eventMeasurable,
    Measure.compProd_apply (eventMeasurable.inter (cellMeasurable.prod MeasurableSet.univ)),
    Measure.compProd_apply eventMeasurable, ← lintegral_indicator cellMeasurable]
  apply lintegral_congr
  intro velocity
  by_cases inside : velocity ∈ cell
  · have preimage : Prod.mk velocity ⁻¹' (event ∩ (cell ×ˢ Set.univ)) =
        Prod.mk velocity ⁻¹' event := by
      ext increments
      simp [inside]
    simp [preimage, Set.indicator, inside]
  · have preimage : Prod.mk velocity ⁻¹' (event ∩ (cell ×ˢ Set.univ)) = ∅ := by
      ext increments
      simp [inside]
    simp [preimage, Set.indicator, inside]

theorem a_valid_velocity_cell_has_a_normalized_conditional_distribution
    (distribution : Measure Space) [IsFiniteMeasure distribution] {count : Nat}
    (conditional : Kernel Space (Fin count → Space)) [IsMarkovKernel conditional]
    (cell : Set Space) (valid : FiniteMassConditioningCell distribution cell) :
    ∃ law, kernelCellDistribution distribution conditional cell = some law ∧
      IsProbabilityMeasure law := by
  let weightedJoint : Measure (Space × (Fin count → Space)) :=
    (distribution cell)⁻¹ • (distribution.restrict cell).compProd conditional
  have normalized : IsProbabilityMeasure weightedJoint := by
    constructor
    change ((distribution cell)⁻¹ • (distribution.restrict cell).compProd conditional) Set.univ = 1
    rw [Measure.smul_apply, Measure.compProd_apply_univ, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel valid.2.1.ne' valid.2.2.ne
  letI : IsProbabilityMeasure weightedJoint := normalized
  refine ⟨weightedJoint.map Prod.snd, ?_,
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable⟩
  simp [kernelCellDistribution, valid, weightedJoint]

theorem almost_everywhere_equal_versions_have_identical_cell_laws
    (distribution : Measure Space) {count : Nat}
    (first second : Kernel Space (Fin count → Space))
    [IsMarkovKernel first] [IsMarkovKernel second]
    (agreement : first =ᵐ[distribution] second) (cell : Set Space) :
    kernelCellDistribution distribution first cell =
      kernelCellDistribution distribution second cell := by
  unfold kernelCellDistribution
  rw [Measure.compProd_congr (ae_restrict_of_ae agreement)]

theorem a_reconstructing_kernel_computes_the_actual_cell_distribution
    (field : RandomField) {count : Nat} (base : Event) (relative : Fin count → Event)
    (conditional : Kernel Space (Fin count → Space))
    (version : ConditionalFinitePointLawAt field conditional base relative)
    (cell : Set Space) :
    actualCellDistribution field base relative cell =
      kernelCellDistribution (baseVelocityDistribution field base) conditional cell := by
  letI : IsProbabilityMeasure field.law := version.1
  letI : IsProbabilityMeasure (baseVelocityDistribution field base) :=
    Measure.isProbabilityMeasure_map version.2.1.aemeasurable
  letI : IsMarkovKernel conditional := version.2.2.2.1
  have disintegration : baseIncrementJointDistribution field base relative =
      (baseVelocityDistribution field base).compProd conditional := version.2.2.2.2
  by_cases valid : FiniteMassConditioningCell (baseVelocityDistribution field base) cell
  · simp only [actualCellDistribution, kernelCellDistribution, if_pos valid]
    rw [disintegration, restricting_the_joint_law_selects_the_actual_velocity_cell
      _ conditional cell valid.1]
  · simp [actualCellDistribution, kernelCellDistribution, valid]

theorem finite_resolution_conditioning_is_version_independent
    (field : RandomField) {count : Nat} (base : Event) (relative : Fin count → Event)
    (first second : Kernel Space (Fin count → Space))
    (firstVersion : ConditionalFinitePointLawAt field first base relative)
    (secondVersion : ConditionalFinitePointLawAt field second base relative)
    (cell : Set Space) :
    kernelCellDistribution (baseVelocityDistribution field base) first cell =
      kernelCellDistribution (baseVelocityDistribution field base) second cell := by
  rw [← a_reconstructing_kernel_computes_the_actual_cell_distribution
    field base relative first firstVersion cell,
    ← a_reconstructing_kernel_computes_the_actual_cell_distribution
      field base relative second secondVersion cell]

theorem a_null_velocity_cell_does_not_define_a_conditioned_distribution
    (field : RandomField) {count : Nat} (base : Event) (relative : Fin count → Event)
    (cell : Set Space) (null : baseVelocityDistribution field base cell = 0) :
    actualCellDistribution field base relative cell = none := by
  simp [actualCellDistribution, FiniteMassConditioningCell, null]

theorem conditioning_on_all_velocities_recovers_the_actual_unconditional_law
    (field : RandomField) {count : Nat} (base : Event) (relative : Fin count → Event)
    (conditional : Kernel Space (Fin count → Space))
    (version : ConditionalFinitePointLawAt field conditional base relative) :
    actualCellDistribution field base relative Set.univ =
      some (field.unconditionalMovingLaw base relative) := by
  letI : IsProbabilityMeasure field.law := version.1
  letI : IsProbabilityMeasure (baseVelocityDistribution field base) :=
    Measure.isProbabilityMeasure_map version.2.1.aemeasurable
  have valid : FiniteMassConditioningCell (baseVelocityDistribution field base) Set.univ := by
    simp [FiniteMassConditioningCell]
  simp only [actualCellDistribution, if_pos valid, measure_univ, inv_one,
    Set.univ_prod_univ, Measure.restrict_univ, one_smul, Option.some.injEq]
  unfold baseIncrementJointDistribution RandomField.unconditionalMovingLaw
  rw [Measure.map_map measurable_snd (version.2.1.prodMk version.2.2.1)]
  rfl

end ConditionalVersions

/-- A constant conditional kernel gives independence only after the kernel
has been identified with the actual joint measure. -/
theorem a_constant_disintegrated_increment_kernel_gives_independence
    {Sample BaseValue IncrementValue : Type*}
    [MeasurableSpace Sample] [MeasurableSpace BaseValue] [MeasurableSpace IncrementValue]
    (law : Measure Sample) [IsProbabilityMeasure law]
    (baseValue : Sample → BaseValue) (increment : Sample → IncrementValue)
    (baseMeasurable : Measurable baseValue) (incrementMeasurable : Measurable increment)
    (conditional : Kernel BaseValue IncrementValue) [IsMarkovKernel conditional]
    (disintegration : law.map (fun sample => (baseValue sample, increment sample)) =
      (law.map baseValue).compProd conditional)
    (baseIndependent : conditional =ᵐ[law.map baseValue]
      Kernel.const BaseValue (law.map increment)) :
    IndepFun baseValue increment law := by
  letI : IsProbabilityMeasure (law.map baseValue) :=
    Measure.isProbabilityMeasure_map baseMeasurable.aemeasurable
  letI : IsProbabilityMeasure (law.map increment) :=
    Measure.isProbabilityMeasure_map incrementMeasurable.aemeasurable
  apply (indepFun_iff_map_prod_eq_prod_map_map
    baseMeasurable.aemeasurable incrementMeasurable.aemeasurable).2
  calc
    law.map (fun sample => (baseValue sample, increment sample)) =
        (law.map baseValue).compProd conditional := disintegration
    _ = (law.map baseValue).compProd
        (Kernel.const BaseValue (law.map increment)) :=
      Measure.compProd_congr baseIndependent
    _ = (law.map baseValue).prod (law.map increment) := Measure.compProd_const

/-- An audit of an exact finite-variance strengthening, not a theorem that
Kolmogorov's approximately local physics has zero fluctuations. -/
theorem a_centered_difference_independent_of_both_endpoints_has_zero_second_moment
    {Sample : Type*} [MeasurableSpace Sample]
    (law : Measure Sample) [IsProbabilityMeasure law]
    (first second : Sample → Real)
    (firstMeasurable : AEStronglyMeasurable first law)
    (secondMeasurable : AEStronglyMeasurable second law)
    (firstProduct : Integrable (fun sample =>
      first sample * (second sample - first sample)) law)
    (secondProduct : Integrable (fun sample =>
      second sample * (second sample - first sample)) law)
    (centered : (∫ sample, second sample - first sample ∂law) = 0)
    (independentOfFirst : IndepFun first (fun sample => second sample - first sample) law)
    (independentOfSecond : IndepFun second (fun sample => second sample - first sample) law) :
    (∫ sample, (second sample - first sample) ^ 2 ∂law) = 0 := by
  have firstZero := independentOfFirst.integral_fun_mul_eq_mul_integral
    firstMeasurable (secondMeasurable.sub firstMeasurable)
  have secondZero := independentOfSecond.integral_fun_mul_eq_mul_integral
    secondMeasurable (secondMeasurable.sub firstMeasurable)
  rw [centered, mul_zero] at firstZero secondZero
  calc
    (∫ sample, (second sample - first sample) ^ 2 ∂law) =
        ∫ sample, second sample * (second sample - first sample) -
          first sample * (second sample - first sample) ∂law := by
      apply integral_congr_ae
      filter_upwards [] with sample using by ring
    _ = (∫ sample, second sample * (second sample - first sample) ∂law) -
        (∫ sample, first sample * (second sample - first sample) ∂law) :=
      integral_sub secondProduct firstProduct
    _ = 0 := by rw [firstZero, secondZero, sub_self]

noncomputable def actualDescription (conditional : FiniteConditionalKernels) :
    ConditionalDescription :=
  fun count base baseVelocity relative => conditional count base relative baseVelocity

/-- An ideal increment description need not reconstruct one global finite-
variance absolute-velocity field. Its correspondence with that field is a
separate, generally approximate assertion. -/
noncomputable def retainedDescription (increments : RandomField) : ConditionalDescription :=
  fun _n _base _baseVelocity relative => increments.finitePointLaw relative

/-- Original Definition 1 includes base time and conditioned base velocity,
not only spatial translation of unconditioned second moments. -/
def LocallyHomogeneous (description : ConditionalDescription) (region : Set Event) : Prop :=
  ∀ n (relative : Fin n → Event) base baseVelocity otherBase otherVelocity,
    Admissible region base baseVelocity relative →
      Admissible region otherBase otherVelocity relative →
        description n base baseVelocity relative =
          description n otherBase otherVelocity relative

/-- Original Definition 2 acts on both relative positions and vector values.
All orthogonal maps are included, including orientation-reversing ones. -/
def OrthogonallyCovariant (description : ConditionalDescription)
    (region : Set Event) : Prop :=
  ∀ n (relative : Fin n → Event) base baseVelocity
    (rotation : Space ≃ₗᵢ[Real] Space),
    Admissible region base baseVelocity relative →
      Admissible region base (rotation baseVelocity) (rotateEvent rotation ∘ relative) →
        description n base (rotation baseVelocity) (rotateEvent rotation ∘ relative) =
          (description n base baseVelocity relative).map
            (fun values index => rotation (values index))

def LocallyIsotropic (description : ConditionalDescription) (region : Set Event) : Prop :=
  LocallyHomogeneous description region ∧ OrthogonallyCovariant description region

theorem retained_description_is_base_independent (increments : RandomField)
    (region : Set Event) : LocallyHomogeneous (retainedDescription increments) region := by
  intro n relative base baseVelocity otherBase otherVelocity _ _
  rfl

/-- This version-invariant property is weaker than the source's pointwise
definition. It is kept separate rather than substituted for Definition 1. -/
def LawClassLocallyHomogeneous (field : RandomField)
    (conditional : FiniteConditionalKernels) (region : Set Event) : Prop :=
  ∀ count (relative : Fin count → Event) base otherBase,
    base ∈ region → otherBase ∈ region →
      ∀ᵐ velocity ∂ConditionalVersions.baseVelocityDistribution field base,
        ∀ᵐ otherVelocity ∂ConditionalVersions.baseVelocityDistribution field otherBase,
          Admissible region base velocity relative →
          Admissible region otherBase otherVelocity relative →
          conditional count base relative velocity = conditional count otherBase relative otherVelocity

theorem pointwise_local_homogeneity_implies_law_class_homogeneity
    (field : RandomField) (conditional : FiniteConditionalKernels) (region : Set Event)
    (pointwise : LocallyHomogeneous (actualDescription conditional) region) :
    LawClassLocallyHomogeneous field conditional region := by
  intro count relative base otherBase _ _
  filter_upwards [] with velocity
  filter_upwards [] with otherVelocity
  exact pointwise count relative base velocity otherBase otherVelocity

theorem law_class_local_homogeneity_is_invariant_under_version_changes
    (field : RandomField) (first second : FiniteConditionalKernels) (region : Set Event)
    (firstVersions : ∀ count base, base ∈ region → ∀ relative : Fin count → Event,
      ConditionalFinitePointLawAt field (first count base relative) base relative)
    (secondVersions : ∀ count base, base ∈ region → ∀ relative : Fin count → Event,
      ConditionalFinitePointLawAt field (second count base relative) base relative)
    (homogeneous : LawClassLocallyHomogeneous field first region) :
    LawClassLocallyHomogeneous field second region := by
  intro count relative base otherBase baseInside otherInside
  have baseAgreement := ConditionalVersions.actual_conditional_versions_agree_almost_everywhere
    field base relative _ _ (firstVersions count base baseInside relative)
      (secondVersions count base baseInside relative)
  have otherAgreement := ConditionalVersions.actual_conditional_versions_agree_almost_everywhere
    field otherBase relative _ _ (firstVersions count otherBase otherInside relative)
      (secondVersions count otherBase otherInside relative)
  filter_upwards [homogeneous count relative base otherBase baseInside otherInside,
    baseAgreement] with velocity sameBase firstEquality
  filter_upwards [sameBase, otherAgreement] with otherVelocity sameLaw secondEquality
  intro admissible otherAdmissible
  rw [← firstEquality, ← secondEquality]
  exact sameLaw admissible otherAdmissible

/-- The selected actual field, conditional version, and retained description
are distinct data. No field asserts local isotropy or a scaling result. -/
structure SourceData (sampleCount : Nat) where
  actualVelocity : RandomField.{u}
  conditionalIncrements : FiniteConditionalKernels
  retainedIncrements : RandomField.{u}
  region : Set Event
  base : Event
  baseVelocity : Space
  relative : Fin sampleCount → Event
  lawTolerance : Real
  momentTolerance : Real

namespace SourceData

open ConditionalVersions

def ActualSetup {n : Nat} (data : SourceData n) : Prop :=
  data.actualVelocity.RegularOn data.region ∧
    (∀ count base, base ∈ data.region → ∀ relative : Fin count → Event,
      ConditionalFinitePointLawAt data.actualVelocity
        (data.conditionalIncrements count base relative) base relative) ∧
    IsOpen data.region ∧
      Admissible data.region data.base data.baseVelocity data.relative

/-- The original pointwise description remains a selected version. These
are checked limits on the information fixed by the actual joint measure. -/
def ConditionalVersionScope {n : Nat} (data : SourceData n) : Prop :=
  ∀ count base, base ∈ data.region → ∀ relative : Fin count → Event,
    ∀ alternative : Kernel Space (Fin count → Space),
      ConditionalFinitePointLawAt data.actualVelocity alternative base relative →
      (data.conditionalIncrements count base relative
        =ᵐ[baseVelocityDistribution data.actualVelocity base] alternative) ∧
      (∀ velocity, 0 < baseVelocityDistribution data.actualVelocity base {velocity} →
        data.conditionalIncrements count base relative velocity = alternative velocity) ∧
      (∀ velocity, velocity ∈ (baseVelocityDistribution data.actualVelocity base).support →
        WeaklyContinuousAt (data.conditionalIncrements count base relative) velocity →
        WeaklyContinuousAt alternative velocity →
        data.conditionalIncrements count base relative velocity = alternative velocity) ∧
      ∀ cell, kernelCellDistribution (baseVelocityDistribution data.actualVelocity base)
          alternative cell = actualCellDistribution data.actualVelocity base relative cell

theorem actual_setup_exposes_the_conditional_version_scope
    {n : Nat} (data : SourceData n) (setup : data.ActualSetup) :
    data.ConditionalVersionScope := by
  intro count base baseInside relative alternative alternativeVersion
  have selected := setup.2.1 count base baseInside relative
  refine ⟨actual_conditional_versions_agree_almost_everywhere
    data.actualVelocity base relative _ _ selected alternativeVersion, ?_, ?_, ?_⟩
  · intro velocity positive
    exact a_positive_velocity_atom_fixes_the_conditional_law
      data.actualVelocity base relative _ _ selected alternativeVersion velocity positive
  · intro velocity supported selectedContinuous alternativeContinuous
    exact weakly_continuous_versions_agree_at_a_supported_velocity
      data.actualVelocity base relative _ _ selected alternativeVersion velocity supported
        selectedContinuous alternativeContinuous
  · intro cell
    exact (a_reconstructing_kernel_computes_the_actual_cell_distribution
      data.actualVelocity base relative alternative alternativeVersion cell).symm

def SelectedVersionComparisonAccess {n : Nat} (data : SourceData n)
    (alternative : Kernel Space (Fin n → Space)) : Prop :=
  0 < baseVelocityDistribution data.actualVelocity data.base {data.baseVelocity} ∨
    data.baseVelocity ∈ (baseVelocityDistribution data.actualVelocity data.base).support ∧
      WeaklyContinuousAt (data.conditionalIncrements n data.base data.relative) data.baseVelocity ∧
      WeaklyContinuousAt alternative data.baseVelocity

/-- A velocity cell must retain the sampled events inside the source's
local region almost surely, not only at its nominal center. -/
def PhysicallyAdmissibleConditioningCell {n : Nat} (data : SourceData n)
    (cell : Set Space) : Prop :=
  FiniteMassConditioningCell (baseVelocityDistribution data.actualVelocity data.base) cell ∧
    ∀ᵐ velocity ∂(baseVelocityDistribution data.actualVelocity data.base).restrict cell,
      Admissible data.region data.base velocity data.relative

theorem a_physical_cell_keeps_actual_sampled_events_inside_the_source_region
    {n : Nat} (data : SourceData n) (setup : data.ActualSetup)
    (cell : Set Space) (physical : data.PhysicallyAdmissibleConditioningCell cell) :
    ∀ᵐ sample ∂data.actualVelocity.law.restrict
        {sample | data.actualVelocity.value sample data.base ∈ cell},
      ∀ index, eventFromRelative data.base (data.actualVelocity.value sample data.base)
        (data.relative index) ∈ data.region := by
  have selected := setup.2.1 n data.base setup.2.2.2.1 data.relative
  have admissible := ae_of_ae_map selected.2.1.aemeasurable
    (ae_imp_of_ae_restrict physical.2)
  have cellMeasurable : MeasurableSet
      {sample | data.actualVelocity.value sample data.base ∈ cell} :=
    selected.2.1 physical.1.1
  filter_upwards [ae_restrict_of_ae admissible, ae_restrict_mem cellMeasurable]
    with sample inside cellMember
  exact (inside cellMember).2

theorem supported_admissible_velocity_has_a_positive_local_resolution_cell
    {n : Nat} (data : SourceData n) (setup : data.ActualSetup)
    (supported : data.baseVelocity ∈ (baseVelocityDistribution data.actualVelocity data.base).support) :
    ∃ radius : Real, 0 < radius ∧
      data.PhysicallyAdmissibleConditioningCell (Metric.ball data.baseVelocity radius) := by
  letI : IsProbabilityMeasure data.actualVelocity.law := setup.1.1
  have selected := setup.2.1 n data.base setup.2.2.2.1 data.relative
  letI : IsProbabilityMeasure (baseVelocityDistribution data.actualVelocity data.base) :=
    Measure.isProbabilityMeasure_map selected.2.1.aemeasurable
  have admissibleOpen : IsOpen {velocity | Admissible data.region data.base velocity data.relative} := by
    have description : {velocity | Admissible data.region data.base velocity data.relative} =
        ⋂ index : Fin n,
          (fun velocity => eventFromRelative data.base velocity (data.relative index)) ⁻¹' data.region := by
      ext velocity
      simp [Admissible, setup.2.2.2.1]
    rw [description]
    apply isOpen_iInter_of_finite
    intro index
    exact setup.2.2.1.preimage (by dsimp [eventFromRelative]; fun_prop)
  obtain ⟨radius, positive, inside⟩ :=
    Metric.isOpen_iff.mp admissibleOpen data.baseVelocity setup.2.2.2
  have cellMeasurable : MeasurableSet (Metric.ball data.baseVelocity radius) :=
    measurableSet_ball
  have cellPositive : 0 < baseVelocityDistribution data.actualVelocity data.base
      (Metric.ball data.baseVelocity radius) :=
    (Measure.mem_support_iff_forall data.baseVelocity).mp supported _
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self positive))
  refine ⟨radius, positive, ⟨cellMeasurable, cellPositive, measure_lt_top _ _⟩, ?_⟩
  filter_upwards [ae_restrict_mem cellMeasurable] with velocity cellMember
  exact inside cellMember

theorem physical_velocity_cells_have_normalized_version_independent_predictions
    {n : Nat} (data : SourceData n) (setup : data.ActualSetup)
    (cell : Set Space) (physical : data.PhysicallyAdmissibleConditioningCell cell) :
    ∃ law, actualCellDistribution data.actualVelocity data.base data.relative cell = some law ∧
      IsProbabilityMeasure law ∧
      ∀ alternative : Kernel Space (Fin n → Space),
        ConditionalFinitePointLawAt data.actualVelocity alternative data.base data.relative →
        kernelCellDistribution (baseVelocityDistribution data.actualVelocity data.base)
          alternative cell = some law := by
  letI : IsProbabilityMeasure data.actualVelocity.law := setup.1.1
  have selected := setup.2.1 n data.base setup.2.2.2.1 data.relative
  letI : IsProbabilityMeasure (baseVelocityDistribution data.actualVelocity data.base) :=
    Measure.isProbabilityMeasure_map selected.2.1.aemeasurable
  letI : IsMarkovKernel (data.conditionalIncrements n data.base data.relative) := selected.2.2.2.1
  obtain ⟨law, computed, normalized⟩ :=
    a_valid_velocity_cell_has_a_normalized_conditional_distribution
      (baseVelocityDistribution data.actualVelocity data.base)
      (data.conditionalIncrements n data.base data.relative) cell physical.1
  have actual : actualCellDistribution data.actualVelocity data.base data.relative cell = some law :=
    (a_reconstructing_kernel_computes_the_actual_cell_distribution
      data.actualVelocity data.base data.relative _ selected cell).trans computed
  refine ⟨law, actual, normalized, ?_⟩
  intro alternative version
  exact (a_reconstructing_kernel_computes_the_actual_cell_distribution
    data.actualVelocity data.base data.relative alternative version cell).symm.trans actual

def RetainedSetup {n : Nat} (data : SourceData n) : Prop :=
  IsProbabilityMeasure data.retainedIncrements.law ∧
    data.retainedIncrements.JointlyMeasurable ∧
      (∀ point : Event, ∀ component,
        MemLp (fun sample => data.retainedIncrements.value sample point component)
          2 data.retainedIncrements.law) ∧
      (∀ᵐ sample ∂data.retainedIncrements.law,
        data.retainedIncrements.value sample (0, 0) = 0) ∧
      (∀ component direction, ∀ᵐ sample ∂data.retainedIncrements.law,
        DifferentiableAt Real (fun displacement : Real =>
          data.retainedIncrements.value sample (displacement • axis direction, 0) component) 0) ∧
      ∀ first second,
        MemLp (fun sample =>
          data.retainedIncrements.gradientComponent sample (0, 0) first second)
          2 data.retainedIncrements.law

def spatialOffsets {n : Nat} (data : SourceData n) : Set Space :=
  {offset | eventFromRelative data.base data.baseVelocity (offset, 0) ∈ data.region}

noncomputable def selectedActualLaw {n : Nat} (data : SourceData n) : Measure (Fin n → Space) :=
  actualDescription data.conditionalIncrements n
    data.base data.baseVelocity data.relative

noncomputable def selectedRetainedLaw {n : Nat} (data : SourceData n) : Measure (Fin n → Space) :=
  data.retainedIncrements.finitePointLaw data.relative

theorem selected_conditional_law_is_invariant_under_qualified_replacement
    {n : Nat} (data : SourceData n) (setup : data.ActualSetup)
    (alternative : Kernel Space (Fin n → Space))
    (version : ConditionalFinitePointLawAt data.actualVelocity alternative data.base data.relative)
    (access : data.SelectedVersionComparisonAccess alternative) :
    data.selectedActualLaw = alternative data.baseVelocity := by
  have scope := data.actual_setup_exposes_the_conditional_version_scope setup
    n data.base setup.2.2.2.1 data.relative alternative version
  rcases access with positive | ⟨supported, selectedContinuous, alternativeContinuous⟩
  · exact scope.2.1 data.baseVelocity positive
  · exact scope.2.2.1 data.baseVelocity supported selectedContinuous alternativeContinuous

theorem actual_setup_normalizes_the_selected_conditional_law
    {n : Nat} (data : SourceData n) (setup : data.ActualSetup) :
    IsProbabilityMeasure data.selectedActualLaw := by
  have conditional := setup.2.1 n data.base setup.2.2.2.1 data.relative
  letI : IsMarkovKernel (data.conditionalIncrements n data.base data.relative) :=
    conditional.2.2.2.1
  change IsProbabilityMeasure
    (data.conditionalIncrements n data.base data.relative data.baseVelocity)
  infer_instance

theorem retained_setup_normalizes_the_selected_finite_point_law
    {n : Nat} (data : SourceData n) (setup : data.RetainedSetup) :
    IsProbabilityMeasure data.selectedRetainedLaw := by
  letI : IsProbabilityMeasure data.retainedIncrements.law := setup.1
  have fieldMeasurable :
      Measurable (fun pair : data.retainedIncrements.Sample × Event =>
        data.retainedIncrements.value pair.1 pair.2) := setup.2.1
  apply Measure.isProbabilityMeasure_map
  apply Measurable.aemeasurable
  apply measurable_pi_iff.mpr
  intro index
  exact fieldMeasurable.comp (measurable_id.prodMk measurable_const)

/-- One explicit accuracy criterion for the selected finite-point law. The
paper supplies no numerical tolerance or proof of this correspondence. -/
def SelectedLawCorrespondence {n : Nat} (data : SourceData n) : Prop :=
  0 ≤ data.lawTolerance ∧ data.lawTolerance < 1 ∧
    IsProbabilityMeasure data.selectedActualLaw ∧
      IsProbabilityMeasure data.selectedRetainedLaw ∧
        ∀ event : Set (Fin n → Space), MeasurableSet event →
          |(data.selectedActualLaw event).toReal - (data.selectedRetainedLaw event).toReal| ≤
            data.lawTolerance

def RetainedLocalIsotropy {n : Nat} (data : SourceData n) : Prop :=
  LocallyIsotropic (retainedDescription data.retainedIncrements) data.region

noncomputable def actualSelectedSecondMoment {n : Nat} (data : SourceData n)
    (index : Fin n) (component : Fin 3) : Real :=
  ∫ values, (values index component) ^ 2 ∂data.selectedActualLaw

noncomputable def retainedSelectedSecondMoment {n : Nat} (data : SourceData n)
    (index : Fin n) (component : Fin 3) : Real :=
  ∫ values, (values index component) ^ 2 ∂data.selectedRetainedLaw

theorem the_selected_retained_moment_uses_one_joint_ensemble
    {n : Nat} (data : SourceData n) (setup : data.RetainedSetup)
    (index : Fin n) (component : Fin 3) :
    data.retainedSelectedSecondMoment index component =
      ∫ sample, (data.retainedIncrements.value sample (data.relative index) component) ^ 2
        ∂data.retainedIncrements.law := by
  have fieldMeasurable :
      Measurable (fun pair : data.retainedIncrements.Sample × Event =>
        data.retainedIncrements.value pair.1 pair.2) := setup.2.1
  have jointMeasurable : Measurable
      (fun sample index => data.retainedIncrements.value sample (data.relative index)) :=
    measurable_pi_iff.mpr (fun index =>
      fieldMeasurable.comp (measurable_id.prodMk measurable_const))
  have squaredMeasurable : Measurable
      (fun values : Fin n → Space => (values index component) ^ 2) := by fun_prop
  exact integral_map jointMeasurable.aemeasurable squaredMeasurable.aestronglyMeasurable

theorem probability_accuracy_transfers_a_positive_probability_margin
    {n : Nat} (data : SourceData n) (correspondence : data.SelectedLawCorrespondence)
    (event : Set (Fin n → Space)) (eventMeasurable : MeasurableSet event)
    (margin : data.lawTolerance < (data.selectedRetainedLaw event).toReal) :
    data.selectedActualLaw event ≠ 0 := by
  have bound := correspondence.2.2.2.2 event eventMeasurable
  intro zero
  rw [zero, ENNReal.toReal_zero] at bound
  have lower := (abs_le.mp bound).1
  linarith
/-- Probability error alone does not control an unbounded squared velocity.
Moment correspondence therefore has its own explicit integrability and bound. -/
def SelectedMomentCorrespondence {n : Nat} (data : SourceData n) : Prop :=
  0 ≤ data.momentTolerance ∧ ∀ index component,
    Integrable (fun values : Fin n → Space => (values index component) ^ 2)
        data.selectedActualLaw ∧
      Integrable (fun values : Fin n → Space => (values index component) ^ 2)
          data.selectedRetainedLaw ∧
        |data.actualSelectedSecondMoment index component -
          data.retainedSelectedSecondMoment index component| ≤ data.momentTolerance

theorem moment_correspondence_retains_an_actual_prediction_interval
    {n : Nat} (data : SourceData n) (correspondence : data.SelectedMomentCorrespondence)
    (index : Fin n) (component : Fin 3) :
    data.retainedSelectedSecondMoment index component - data.momentTolerance ≤
        data.actualSelectedSecondMoment index component ∧
      data.actualSelectedSecondMoment index component ≤
        data.retainedSelectedSecondMoment index component + data.momentTolerance := by
  have bounds := abs_le.mp (correspondence.2 index component).2.2
  constructor <;> linarith [bounds.1, bounds.2]

theorem selected_longitudinal_moment_accuracy_gives_an_actual_prediction_interval
    {n : Nat} (data : SourceData n) (setup : data.RetainedSetup)
    (correspondence : data.SelectedMomentCorrespondence) (index : Fin n) (radius : Real)
    (selected : data.relative index = (radius • axis 0, 0)) :
    data.retainedIncrements.longitudinalMoment radius - data.momentTolerance ≤
        data.actualSelectedSecondMoment index 0 ∧
      data.actualSelectedSecondMoment index 0 ≤
        data.retainedIncrements.longitudinalMoment radius + data.momentTolerance := by
  have identity : data.retainedSelectedSecondMoment index 0 =
      data.retainedIncrements.longitudinalMoment radius := by
    rw [data.the_selected_retained_moment_uses_one_joint_ensemble setup index 0, selected]
    exact (data.retainedIncrements.longitudinal_moment_is_its_actual_squared_increment radius).symm
  have interval := data.moment_correspondence_retains_an_actual_prediction_interval
    correspondence index 0
  rwa [identity] at interval

theorem qualified_version_changes_preserve_the_actual_moment_prediction_interval
    {n : Nat} (data : SourceData n) (setup : data.ActualSetup)
    (correspondence : data.SelectedMomentCorrespondence)
    (alternative : Kernel Space (Fin n → Space))
    (version : ConditionalFinitePointLawAt data.actualVelocity alternative data.base data.relative)
    (access : data.SelectedVersionComparisonAccess alternative)
    (index : Fin n) (component : Fin 3) :
    Integrable (fun increments : Fin n → Space => (increments index component) ^ 2)
        (alternative data.baseVelocity) ∧
      data.retainedSelectedSecondMoment index component - data.momentTolerance ≤
        ∫ increments, (increments index component) ^ 2 ∂alternative data.baseVelocity ∧
      (∫ increments, (increments index component) ^ 2 ∂alternative data.baseVelocity) ≤
        data.retainedSelectedSecondMoment index component + data.momentTolerance := by
  have bounds := data.moment_correspondence_retains_an_actual_prediction_interval
    correspondence index component
  have equality := data.selected_conditional_law_is_invariant_under_qualified_replacement
    setup alternative version access
  constructor
  · simpa only [equality] using (correspondence.2 index component).1
  · unfold actualSelectedSecondMoment at bounds
    rwa [equality] at bounds

end SourceData

namespace Countermodels

noncomputable def signLaw : Measure Real :=
  (1 / 2 : ENNReal) • Measure.dirac (-1) + (1 / 2 : ENNReal) • Measure.dirac 1

instance signLaw_isProbabilityMeasure : IsProbabilityMeasure signLaw where
  measure_univ := by norm_num [signLaw, ENNReal.inv_two_add_inv_two]

theorem signLaw_integrable (value : Real → Real) : Integrable value signLaw := by
  apply integrable_add_measure.mpr
  constructor
  · exact (integrable_dirac enorm_lt_top :
      Integrable value (Measure.dirac (-1))).smul_measure (by norm_num)
  · exact (integrable_dirac enorm_lt_top :
      Integrable value (Measure.dirac 1)).smul_measure (by norm_num)

theorem signLaw_integral (value : Real → Real) :
    (∫ sample, value sample ∂signLaw) = (value (-1) + value 1) / 2 := by
  have minus : Integrable value ((1 / 2 : ENNReal) • Measure.dirac (-1)) :=
    (integrable_dirac enorm_lt_top).smul_measure (by norm_num)
  have plus : Integrable value ((1 / 2 : ENNReal) • Measure.dirac 1) :=
    (integrable_dirac enorm_lt_top).smul_measure (by norm_num)
  rw [signLaw, integral_add_measure minus plus]
  norm_num [integral_smul_measure, integral_dirac]
  ring

theorem signLaw_has_zero_mean_and_unit_second_moment :
    (∫ sample : Real, sample ∂signLaw) = 0 ∧
      (∫ sample : Real, sample ^ 2 ∂signLaw) = 1 := by
  constructor <;> rw [signLaw_integral] <;> norm_num

noncomputable def shearVelocity : RandomField where
  Sample := Real
  sampleMeasurable := inferInstance
  law := signLaw
  value := fun sample point => (sample * point.1 0) • axis 1

noncomputable def constantDrift : RandomField where
  Sample := Real
  sampleMeasurable := inferInstance
  law := Measure.dirac 0
  value := fun _sample _point => axis 0

noncomputable def axialIncrement : RandomField where
  Sample := Real
  sampleMeasurable := inferInstance
  law := Measure.dirac 0
  value := fun _sample point => (point.1 0) ^ 2 • axis 0

noncomputable def properHalfTurn : Space ≃ₗᵢ[Real] Space :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun component : Fin 3 =>
    if component = 2 then LinearIsometryEquiv.refl Real Real
    else LinearIsometryEquiv.neg Real)

noncomputable def firstAxisMirror : Space ≃ₗᵢ[Real] Space :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun component : Fin 3 =>
    if component = 0 then LinearIsometryEquiv.neg Real
    else LinearIsometryEquiv.refl Real Real)

noncomputable def frameMatrix (rotation : Space ≃ₗᵢ[Real] Space) :
    Matrix (Fin 3) (Fin 3) Real :=
  fun first second => rotation (axis second) first

theorem the_test_frames_have_the_declared_orientations :
    (frameMatrix properHalfTurn).det = 1 ∧
      (frameMatrix firstAxisMirror).det = -1 := by
  have zero_ne_one : (0 : Fin 3) ≠ 1 := by decide
  have zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
  have one_ne_two : (1 : Fin 3) ≠ 2 := by decide
  constructor <;>
    norm_num [frameMatrix, Matrix.det_fin_three, properHalfTurn, firstAxisMirror,
      LinearIsometryEquiv.piLpCongrRight_apply, axis, EuclideanSpace.single_apply,
      zero_ne_one, zero_ne_two, one_ne_two, Ne.symm zero_ne_one, Ne.symm zero_ne_two,
      Ne.symm one_ne_two]
  change (1 : Real) - 0 * 0 = 1
  norm_num

theorem both_test_frames_reverse_the_first_axis :
    properHalfTurn (axis 0) = -axis 0 ∧ firstAxisMirror (axis 0) = -axis 0 := by
  have zero_ne_one : (0 : Fin 3) ≠ 1 := by decide
  have zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
  have one_ne_two : (1 : Fin 3) ≠ 2 := by decide
  constructor <;> ext component <;> fin_cases component <;>
    norm_num [properHalfTurn, firstAxisMirror, LinearIsometryEquiv.piLpCongrRight_apply,
      axis, EuclideanSpace.single_apply, zero_ne_one, zero_ne_two, one_ne_two,
      Ne.symm zero_ne_one, Ne.symm zero_ne_two, Ne.symm one_ne_two]
  rfl

def CovariantUnder (description : ConditionalDescription) (region : Set Event)
    (rotation : Space ≃ₗᵢ[Real] Space) : Prop :=
  ∀ count (relative : Fin count → Event) base baseVelocity,
    Admissible region base baseVelocity relative →
      Admissible region base (rotation baseVelocity) (rotateEvent rotation ∘ relative) →
        description count base (rotation baseVelocity) (rotateEvent rotation ∘ relative) =
          (description count base baseVelocity relative).map
            (fun values index => rotation (values index))

def RotationallyCovariant (description : ConditionalDescription) (region : Set Event) : Prop :=
  ∀ rotation : Space ≃ₗᵢ[Real] Space, (frameMatrix rotation).det = 1 →
    CovariantUnder description region rotation

def ReflectionCovariant (description : ConditionalDescription) (region : Set Event) : Prop :=
  ∀ rotation : Space ≃ₗᵢ[Real] Space, (frameMatrix rotation).det = -1 →
    CovariantUnder description region rotation

theorem orthogonal_covariance_includes_rotations_and_reflections
    (description : ConditionalDescription) (region : Set Event)
    (covariance : OrthogonallyCovariant description region) :
    RotationallyCovariant description region ∧ ReflectionCovariant description region := by
  constructor <;> intro rotation _orientation count relative base baseVelocity first second
  · exact covariance count relative base baseVelocity rotation first second
  · exact covariance count relative base baseVelocity rotation first second

theorem an_axis_differs_from_its_negative (component : Fin 3) :
    axis component ≠ -axis component := by
  intro equality
  have coordinate := congrArg (fun vector : Space => vector component) equality
  norm_num [axis, EuclideanSpace.single_apply] at coordinate

theorem axial_increment_law_is_an_actual_dirac_law
    {count : Nat} (relative : Fin count → Event) :
    axialIncrement.finitePointLaw relative =
      Measure.dirac (fun index => ((relative index).1 0) ^ 2 • axis 0) := by
  change (Measure.dirac (0 : Real)).map
    (fun _ : Real => fun index => ((relative index).1 0) ^ 2 • axis 0) = _
  exact Measure.map_dirac measurable_const 0

theorem axial_increment_law_rejects_axis_reversal
    (rotation : Space ≃ₗᵢ[Real] Space) (reversed : rotation (axis 0) = -axis 0) :
    ¬CovariantUnder (retainedDescription axialIncrement) Set.univ rotation := by
  intro covariance
  have equality := covariance 1 (fun _ => (axis 0, 0)) (0, 0) 0
    (by simp [Admissible]) (by simp [Admissible])
  change axialIncrement.finitePointLaw
      (rotateEvent rotation ∘ (fun _ : Fin 1 => (axis 0, 0))) =
    (axialIncrement.finitePointLaw (fun _ : Fin 1 => (axis 0, 0))).map
      (fun values index => rotation (values index)) at equality
  rw [axial_increment_law_is_an_actual_dirac_law,
    axial_increment_law_is_an_actual_dirac_law,
    Measure.map_dirac (by fun_prop)] at equality
  have vectors := injective_dirac equality
  have coordinate := congrArg (fun values : Fin 1 → Space => values 0 0) vectors
  have basisValue : axis 0 0 = 1 := by simp [axis, EuclideanSpace.single_apply]
  simp [rotateEvent, reversed, basisValue] at coordinate
  change (1 : Real) = -1 at coordinate
  norm_num at coordinate

theorem retained_base_independence_does_not_supply_rotations_or_reflections :
    LocallyHomogeneous (retainedDescription axialIncrement) Set.univ ∧
      ¬RotationallyCovariant (retainedDescription axialIncrement) Set.univ ∧
        ¬ReflectionCovariant (retainedDescription axialIncrement) Set.univ := by
  refine ⟨retained_description_is_base_independent _ _, ?_, ?_⟩
  · intro covariance
    exact axial_increment_law_rejects_axis_reversal properHalfTurn
      both_test_frames_reverse_the_first_axis.1
      (covariance properHalfTurn the_test_frames_have_the_declared_orientations.1)
  · intro covariance
    exact axial_increment_law_rejects_axis_reversal firstAxisMirror
      both_test_frames_reverse_the_first_axis.2
      (covariance firstAxisMirror the_test_frames_have_the_declared_orientations.2)

theorem constant_drift_has_zero_actual_increments
    {count : Nat} (base : Event) (relative : Fin count → Event) (sample : Real) :
    constantDrift.movingIncrementFamily base relative sample = 0 := by
  ext index component
  simp [RandomField.movingIncrementFamily, RandomField.increment, constantDrift]

theorem constant_drift_has_zero_partial_gradients
    (sample : Real) (point : Event) (component direction : Fin 3) :
    constantDrift.gradientComponent sample point component direction = 0 := by
  simp [RandomField.gradientComponent, constantDrift]

theorem constant_drift_is_regular_and_incompressible :
    constantDrift.RegularOn Set.univ ∧ constantDrift.IncompressibleOn Set.univ := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change IsProbabilityMeasure (Measure.dirac (0 : Real))
      infer_instance
    · exact measurable_const
    · intro point _ component direction
      filter_upwards [] with sample
      exact differentiableAt_const _
    · intro point _ component
      constructor
      · change MemLp (fun _ : Real => axis 0 component) 2 (Measure.dirac (0 : Real))
        exact memLp_const _
      · intro direction
        simp only [constant_drift_has_zero_partial_gradients]
        change MemLp (fun _ : Real => (0 : Real)) 2 (Measure.dirac (0 : Real))
        exact memLp_const _
    · intro subregion _ _bounded
      refine ⟨1, by norm_num, ?_⟩
      intro point _ component
      constructor
      · change (∫ _sample : Real, (axis 0 component) ^ 2
          ∂(Measure.dirac (0 : Real))) ≤ 1
        rw [integral_dirac]
        simp only [axis, EuclideanSpace.single_apply]
        split_ifs <;> norm_num
      · intro direction
        simp [RandomField.gradientMeanSquare, constant_drift_has_zero_partial_gradients]
  · intro point _
    filter_upwards [] with sample
    simp [constant_drift_has_zero_partial_gradients]

noncomputable def constantDriftConditional : FiniteConditionalKernels :=
  fun count _base _relative => Kernel.const Space (Measure.dirac (0 : Fin count → Space))

theorem constant_drift_conditional_laws_reconstruct_its_actual_joint_laws
    {count : Nat} (base : Event) (relative : Fin count → Event) :
    ConditionalFinitePointLawAt constantDrift
      (constantDriftConditional count base relative) base relative := by
  refine ⟨constant_drift_is_regular_and_incompressible.1.1, measurable_const,
    ?_, ?_, ?_⟩
  · rw [show constantDrift.movingIncrementFamily base relative =
      (fun _ : Real => (0 : Fin count → Space)) from
        funext (constant_drift_has_zero_actual_increments base relative)]
    exact measurable_const
  · change IsMarkovKernel (Kernel.const Space (Measure.dirac (0 : Fin count → Space)))
    infer_instance
  · change (Measure.dirac (0 : Real)).map
      (fun sample : Real => (axis 0, constantDrift.movingIncrementFamily base relative sample)) =
        ((Measure.dirac (0 : Real)).map (fun _ : Real => axis 0)).compProd
          (Kernel.const Space (Measure.dirac (0 : Fin count → Space)))
    simp only [constant_drift_has_zero_actual_increments]
    rw [Measure.map_dirac measurable_const, Measure.map_dirac measurable_const,
      Measure.compProd_const, Measure.dirac_prod_dirac]

theorem constant_drift_has_locally_isotropic_actual_increment_laws :
    LocallyIsotropic (actualDescription constantDriftConditional) Set.univ := by
  constructor
  · intro count relative base baseVelocity otherBase otherVelocity _ _
    rfl
  · intro count relative base baseVelocity rotation _ _
    simp [actualDescription, constantDriftConditional,
      Measure.map_dirac (by fun_prop : Measurable
        (fun values : Fin count → Space => fun index => rotation (values index)))]
    rfl

theorem constant_drift_whole_velocity_law_is_dirac
    {count : Nat} (points : Fin count → Event) :
    constantDrift.finitePointLaw points = Measure.dirac (fun _ : Fin count => axis 0) := by
  change (Measure.dirac (0 : Real)).map (fun _ : Real => fun _ : Fin count => axis 0) = _
  exact Measure.map_dirac measurable_const 0

/-- A necessary whole-velocity isotropy condition, stated on actual finite-point
laws. The counterexample rejects even proper rotations, independently of any
additional homogeneity conditions in a whole-flow definition. -/
def WholeVelocityRotationallyCovariant (field : RandomField) : Prop :=
  ∀ count (points : Fin count → Event) (rotation : Space ≃ₗᵢ[Real] Space),
    (frameMatrix rotation).det = 1 →
      field.finitePointLaw (rotateEvent rotation ∘ points) =
        (field.finitePointLaw points).map (fun values index => rotation (values index))

theorem locally_isotropic_actual_increments_do_not_make_whole_velocities_isotropic :
    constantDrift.RegularOn Set.univ ∧
      constantDrift.IncompressibleOn Set.univ ∧
        (∀ count (base : Event) (relative : Fin count → Event),
          ConditionalFinitePointLawAt constantDrift
            (constantDriftConditional count base relative) base relative) ∧
        LocallyIsotropic (actualDescription constantDriftConditional) Set.univ ∧
          ¬WholeVelocityRotationallyCovariant constantDrift := by
  refine ⟨constant_drift_is_regular_and_incompressible.1,
    constant_drift_is_regular_and_incompressible.2,
    fun _count base relative =>
      constant_drift_conditional_laws_reconstruct_its_actual_joint_laws base relative,
    constant_drift_has_locally_isotropic_actual_increment_laws, ?_⟩
  intro covariance
  have equality := covariance 1 (fun _ => (0, 0)) properHalfTurn
    the_test_frames_have_the_declared_orientations.1
  have measurableAction : Measurable
      (fun values : Fin 1 → Space => fun index => properHalfTurn (values index)) := by
    fun_prop
  rw [constant_drift_whole_velocity_law_is_dirac,
    constant_drift_whole_velocity_law_is_dirac, Measure.map_dirac measurableAction] at equality
  have coordinate := congrArg (fun values : Fin 1 → Space => values 0)
    (injective_dirac equality)
  exact an_axis_differs_from_its_negative 0
    (coordinate.trans both_test_frames_reverse_the_first_axis.1)

theorem signLaw_map {Value : Type*} [MeasurableSpace Value]
    (value : Real → Value) (measurableValue : Measurable value) :
    signLaw.map value =
      (1 / 2 : ENNReal) • Measure.dirac (value (-1)) +
        (1 / 2 : ENNReal) • Measure.dirac (value 1) := by
  rw [signLaw, Measure.map_add _ _ measurableValue, Measure.map_smul,
    Measure.map_smul, Measure.map_dirac measurableValue, Measure.map_dirac measurableValue]

theorem signLaw_memLp_two (value : Real → Real) : MemLp value 2 signLaw := by
  exact (memLp_two_iff_integrable_sq (signLaw_integrable value).aestronglyMeasurable).2
    (signLaw_integrable (fun sample => value sample ^ 2))

theorem shear_has_actual_linear_partials (sample : Real) (point : Event)
    (component direction : Fin 3) :
    HasDerivAt (fun displacement : Real =>
      shearVelocity.value sample
        (point.1 + displacement • axis direction, point.2) component)
      (sample * axis direction 0 * axis 1 component) 0 := by
  change HasDerivAt
    (fun displacement : Real => (sample * (point.1 0 + displacement * axis direction 0)) *
      axis 1 component) _ 0
  simpa using ((((hasDerivAt_id (0 : Real)).mul_const (axis direction 0)).const_add
    (point.1 0)).const_mul sample).mul_const (axis 1 component)

theorem shear_partial_gradients_are_computed (sample : Real) (point : Event)
    (component direction : Fin 3) :
    shearVelocity.gradientComponent sample point component direction =
      sample * axis direction 0 * axis 1 component :=
  (shear_has_actual_linear_partials sample point component direction).deriv

theorem shear_moving_increments_are_base_independent
    {count : Nat} (base : Event) (relative : Fin count → Event) (sample : Real) :
    shearVelocity.movingIncrementFamily base relative sample =
      fun index => (sample * (relative index).1 0) • axis 1 := by
  have basisValue : axis 1 0 = 0 := by
    simp [axis, EuclideanSpace.single_apply, show (0 : Fin 3) ≠ 1 from by decide]
  ext index component
  simp only [RandomField.movingIncrementFamily, RandomField.increment, eventFromRelative,
    shearVelocity, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, basisValue]
  ring

theorem shear_base_velocity_is_measurable (base : Event) :
    Measurable (fun sample : Real => shearVelocity.value sample base) := by
  change Measurable (fun sample : Real => (sample * base.1 0) • axis 1)
  fun_prop

theorem shear_moving_increments_are_measurable
    {count : Nat} (base : Event) (relative : Fin count → Event) :
    Measurable (shearVelocity.movingIncrementFamily base relative) := by
  rw [show shearVelocity.movingIncrementFamily base relative =
    (fun sample : Real => fun index => (sample * (relative index).1 0) • axis 1) from
      funext (shear_moving_increments_are_base_independent base relative)]
  fun_prop

theorem shear_velocity_second_moments_are_computed (point : Event) (component : Fin 3) :
    shearVelocity.meanSquare point component = (point.1 0 * axis 1 component) ^ 2 := by
  change (∫ sample : Real, ((sample * point.1 0) * axis 1 component) ^ 2 ∂signLaw) = _
  rw [signLaw_integral]
  ring

theorem shear_gradient_second_moments_are_computed
    (point : Event) (component direction : Fin 3) :
    shearVelocity.gradientMeanSquare point component direction =
      (axis direction 0 * axis 1 component) ^ 2 := by
  simp only [RandomField.gradientMeanSquare, shear_partial_gradients_are_computed]
  change (∫ sample : Real, (sample * axis direction 0 * axis 1 component) ^ 2 ∂signLaw) = _
  rw [signLaw_integral]
  ring

theorem shear_is_regular_and_incompressible :
    shearVelocity.RegularOn Set.univ ∧ shearVelocity.IncompressibleOn Set.univ := by
  constructor
  · refine ⟨signLaw_isProbabilityMeasure, ?_, ?_, ?_, ?_⟩
    · change Measurable (fun pair : Real × Event => (pair.1 * pair.2.1 0) • axis 1)
      fun_prop
    · intro point _ component direction
      filter_upwards [] with sample
      exact (shear_has_actual_linear_partials sample point component direction).differentiableAt
    · intro point _ component
      constructor
      · exact signLaw_memLp_two _
      · intro direction
        exact signLaw_memLp_two _
    · intro subregion _ bounded
      obtain ⟨bound, boundOn⟩ := bounded.exists_norm_le
      refine ⟨bound ^ 2 + 1, by positivity, ?_⟩
      intro point pointIn component
      have coordinateBound : |point.1 0| ≤ bound := by
        calc
          |point.1 0| = ‖point.1 0‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖point.1‖ := PiLp.norm_apply_le _ _
          _ ≤ ‖point‖ := norm_fst_le _
          _ ≤ bound := boundOn point pointIn
      have boundNonnegative : 0 ≤ bound := (abs_nonneg _).trans coordinateBound
      have squareBound : (point.1 0) ^ 2 ≤ bound ^ 2 := by
        simpa only [sq_abs] using
          (sq_le_sq₀ (abs_nonneg (point.1 0)) boundNonnegative).2 coordinateBound
      constructor
      · rw [shear_velocity_second_moments_are_computed]
        simp only [axis, EuclideanSpace.single_apply]
        split_ifs <;> nlinarith [sq_nonneg bound]
      · intro direction
        rw [shear_gradient_second_moments_are_computed]
        simp only [axis, EuclideanSpace.single_apply]
        split_ifs <;> nlinarith [sq_nonneg bound]
  · intro point _
    filter_upwards [] with sample
    apply Finset.sum_eq_zero
    intro component _
    rw [shear_partial_gradients_are_computed]
    by_cases zero : component = 0
    · subst component
      simp [axis, EuclideanSpace.single_apply, show (0 : Fin 3) ≠ 1 from by decide]
    · simp [axis, EuclideanSpace.single_apply, Ne.symm zero]

def UnconditionallyBaseIndependent (field : RandomField) : Prop :=
  ∀ count (relative : Fin count → Event) firstBase secondBase,
    field.unconditionalMovingLaw firstBase relative =
      field.unconditionalMovingLaw secondBase relative

theorem shear_has_base_independent_unconditioned_increment_laws :
    UnconditionallyBaseIndependent shearVelocity := by
  intro count relative firstBase secondBase
  unfold RandomField.unconditionalMovingLaw
  congr 1
  funext sample
  rw [shear_moving_increments_are_base_independent,
    shear_moving_increments_are_base_independent]

noncomputable def shearConditional : FiniteConditionalKernels :=
  canonicalFiniteConditionalLaw shearVelocity signLaw_isProbabilityMeasure

theorem shear_conditional_laws_reconstruct_actual_joint_laws
    {count : Nat} (base : Event) (relative : Fin count → Event) :
    ConditionalFinitePointLawAt shearVelocity (shearConditional count base relative)
      base relative :=
  canonical_finite_kernels_reconstruct_the_actual_joint_law _ _ _ _
    (shear_base_velocity_is_measurable base) (shear_moving_increments_are_measurable base relative)

noncomputable def shearProbe : Fin 1 → Event := fun _ => (axis 0, 0)

noncomputable def selectedShearIncrement (sample : Real) : Fin 1 → Space :=
  fun _ => sample • axis 1

def positiveShearIncrement : Set (Fin 1 → Space) :=
  {values | values 0 1 = 1}

theorem positive_shear_increment_is_measurable :
    MeasurableSet positiveShearIncrement :=
  measurableSet_eq_fun (by fun_prop) measurable_const

theorem selected_shear_increment_is_measurable : Measurable selectedShearIncrement := by
  unfold selectedShearIncrement
  fun_prop

theorem the_positive_shear_sample_is_in_the_selected_event :
    selectedShearIncrement 1 ∈ positiveShearIncrement := by
  change ((1 : Real) • axis 1) 1 = 1
  simp [axis, EuclideanSpace.single_apply]

theorem shear_probe_is_the_same_actual_random_increment_at_every_base (base : Event) :
    shearVelocity.movingIncrementFamily base shearProbe = selectedShearIncrement := by
  funext sample
  rw [shear_moving_increments_are_base_independent]
  simp [shearProbe, axis, EuclideanSpace.single_apply]
  rfl

theorem shear_conditioning_velocities_at_the_two_bases :
    (fun sample : Real => shearVelocity.value sample (0, 0)) = (fun _ => 0) ∧
      (fun sample : Real => shearVelocity.value sample (axis 0, 0)) =
        (fun sample => sample • axis 1) := by
  constructor <;> funext sample
  · simp [shearVelocity]
  · simp [shearVelocity, axis, EuclideanSpace.single_apply]

theorem shear_probe_kernel_is_its_actual_conditional_distribution (base : Event) :
    shearConditional 1 base shearProbe =
      condDistrib selectedShearIncrement (fun sample : Real => shearVelocity.value sample base)
        signLaw := by
  change condDistrib (fun sample : Real =>
      shearVelocity.movingIncrementFamily base shearProbe sample)
    (fun sample : Real => shearVelocity.value sample base) signLaw = _
  rw [shear_probe_is_the_same_actual_random_increment_at_every_base]

theorem shear_base_conditioning_events_have_positive_mass :
    signLaw.map (fun sample : Real => shearVelocity.value sample (0, 0)) {0} = 1 ∧
      signLaw.map (fun sample : Real => shearVelocity.value sample (axis 0, 0)) {axis 1} =
        (1 / 2 : ENNReal) := by
  constructor
  · rw [shear_conditioning_velocities_at_the_two_bases.1]
    simp
  · rw [shear_conditioning_velocities_at_the_two_bases.2,
      signLaw_map _ (by fun_prop)]
    simp [Ne.symm (an_axis_differs_from_its_negative 1)]

theorem shear_probe_joint_events_have_half_probability :
    signLaw.map (fun sample : Real =>
      (shearVelocity.value sample (0, 0), selectedShearIncrement sample))
        ({0} ×ˢ positiveShearIncrement) = (1 / 2 : ENNReal) ∧
      signLaw.map (fun sample : Real =>
        (shearVelocity.value sample (axis 0, 0), selectedShearIncrement sample))
          ({axis 1} ×ˢ positiveShearIncrement) = (1 / 2 : ENNReal) := by
  constructor
  · rw [signLaw_map _
      ((shear_base_velocity_is_measurable (0, 0)).prodMk
        selected_shear_increment_is_measurable)]
    norm_num [shearVelocity, selectedShearIncrement, positiveShearIncrement,
      axis, EuclideanSpace.single_apply]
    dsimp only [shearVelocity, selectedShearIncrement]
    norm_num [axis, EuclideanSpace.single_apply]
    change (2 : ENNReal)⁻¹ * ({(0 : Space)} ×ˢ positiveShearIncrement).indicator
      (fun _ => (1 : ENNReal)) (0, selectedShearIncrement 1) = (2 : ENNReal)⁻¹
    rw [Set.indicator_of_mem (show ((0 : Space), selectedShearIncrement 1) ∈
      ({(0 : Space)} ×ˢ positiveShearIncrement) from
        ⟨by simp, the_positive_shear_sample_is_in_the_selected_event⟩)]
    simp
  · rw [signLaw_map _
      ((shear_base_velocity_is_measurable (axis 0, 0)).prodMk
        selected_shear_increment_is_measurable)]
    norm_num [shearVelocity, selectedShearIncrement, positiveShearIncrement,
      axis, EuclideanSpace.single_apply]
    dsimp only [shearVelocity, selectedShearIncrement]
    norm_num [axis, EuclideanSpace.single_apply]
    change (2 : ENNReal)⁻¹ * ({axis 1} ×ˢ positiveShearIncrement).indicator
      (fun _ => (1 : ENNReal)) (axis 1, selectedShearIncrement 1) = (2 : ENNReal)⁻¹
    rw [Set.indicator_of_mem (show (axis 1, selectedShearIncrement 1) ∈
      ({axis 1} ×ˢ positiveShearIncrement) from
        ⟨by simp, the_positive_shear_sample_is_in_the_selected_event⟩)]
    simp

/-- Both conditioning velocities are atoms of the actual base-velocity law;
the discrepancy is not an arbitrary null-event version of a conditional law. -/
theorem the_same_shear_increment_has_different_conditioned_probabilities :
    shearConditional 1 (0, 0) shearProbe 0 positiveShearIncrement = (1 / 2 : ENNReal) ∧
      shearConditional 1 (axis 0, 0) shearProbe (axis 1) positiveShearIncrement = 1 := by
  have firstMass := shear_base_conditioning_events_have_positive_mass.1
  have secondMass := shear_base_conditioning_events_have_positive_mass.2
  constructor
  · rw [shear_probe_kernel_is_its_actual_conditional_distribution,
      condDistrib_apply_of_ne_zero selected_shear_increment_is_measurable 0
        (by rw [firstMass]; norm_num), firstMass,
      shear_probe_joint_events_have_half_probability.1]
    simp
  · rw [shear_probe_kernel_is_its_actual_conditional_distribution,
      condDistrib_apply_of_ne_zero selected_shear_increment_is_measurable (axis 1)
        (by rw [secondMass]; norm_num), secondMass,
      shear_probe_joint_events_have_half_probability.2]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem unconditioned_homogeneity_does_not_supply_the_source_conditional_homogeneity :
    shearVelocity.RegularOn Set.univ ∧
      shearVelocity.IncompressibleOn Set.univ ∧
        (∀ count (base : Event) (relative : Fin count → Event),
          ConditionalFinitePointLawAt shearVelocity
            (shearConditional count base relative) base relative) ∧
        UnconditionallyBaseIndependent shearVelocity ∧
          ¬LocallyHomogeneous (actualDescription shearConditional) Set.univ := by
  refine ⟨shear_is_regular_and_incompressible.1, shear_is_regular_and_incompressible.2,
    fun _count base relative => shear_conditional_laws_reconstruct_actual_joint_laws base relative,
    shear_has_base_independent_unconditioned_increment_laws, ?_⟩
  intro homogeneous
  have laws := homogeneous 1 shearProbe (0, 0) 0 (axis 0, 0) (axis 1)
    (by simp [Admissible]) (by simp [Admissible])
  have probabilities := congrArg (fun law : Measure (Fin 1 → Space) =>
    law positiveShearIncrement) laws
  change shearConditional 1 (0, 0) shearProbe 0 positiveShearIncrement =
    shearConditional 1 (axis 0, 0) shearProbe (axis 1) positiveShearIncrement at probabilities
  rw [the_same_shear_increment_has_different_conditioned_probabilities.1,
    the_same_shear_increment_has_different_conditioned_probabilities.2] at probabilities
  have realProbabilities := congrArg ENNReal.toReal probabilities
  norm_num at realProbabilities

/-- A normalized finite-tail law when the supplied weight lies in [0,1].
This is a probability comparison control, not a complete turbulence model. -/
noncomputable def finiteTailLaw (weight amplitude : Real) : Measure Real :=
  ENNReal.ofReal (1 - weight) • Measure.dirac 0 +
    ENNReal.ofReal weight • Measure.dirac amplitude

theorem finite_tail_law_is_normalized (weight amplitude : Real)
    (nonnegative : 0 ≤ weight) (atMostOne : weight ≤ 1) :
    IsProbabilityMeasure (finiteTailLaw weight amplitude) := by
  constructor
  simp only [finiteTailLaw, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr atMostOne) nonnegative]
  norm_num

theorem finite_tail_law_has_uniform_event_probability_control
    (weight amplitude : Real) (nonnegative : 0 ≤ weight) (atMostOne : weight ≤ 1)
    (event : Set Real) :
    |((finiteTailLaw weight amplitude) event).toReal -
      ((Measure.dirac (0 : Real)) event).toReal| ≤ weight := by
  have complementNonnegative : 0 ≤ 1 - weight := sub_nonneg.mpr atMostOne
  have sumWeights : ENNReal.ofReal (1 - weight) + ENNReal.ofReal weight = 1 := by
    rw [← ENNReal.ofReal_add complementNonnegative nonnegative]
    norm_num
  by_cases zeroIn : (0 : Real) ∈ event <;> by_cases tailIn : amplitude ∈ event <;>
    simp [finiteTailLaw, zeroIn, tailIn, sumWeights,
      ENNReal.toReal_ofReal complementNonnegative, ENNReal.toReal_ofReal nonnegative,
      abs_of_nonneg nonnegative, abs_of_nonpos (neg_nonpos.mpr nonnegative)] <;>
      exact nonnegative

theorem finite_tail_second_moment_is_computed (weight amplitude : Real)
    (nonnegative : 0 ≤ weight) :
    (∫ velocity : Real, velocity ^ 2 ∂finiteTailLaw weight amplitude) =
      weight * amplitude ^ 2 := by
  have firstIntegrable : Integrable (fun velocity : Real => velocity ^ 2)
      (ENNReal.ofReal (1 - weight) • Measure.dirac 0) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have secondIntegrable : Integrable (fun velocity : Real => velocity ^ 2)
      (ENNReal.ofReal weight • Measure.dirac amplitude) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [finiteTailLaw, integral_add_measure firstIntegrable secondIntegrable]
  simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal nonnegative]

def SelectedTailProbabilityAccuracy : Prop :=
  IsProbabilityMeasure (finiteTailLaw (1 / 100) 100) ∧
    IsProbabilityMeasure (Measure.dirac (0 : Real)) ∧
      ∀ event : Set Real, MeasurableSet event →
        |((finiteTailLaw (1 / 100) 100) event).toReal -
          ((Measure.dirac (0 : Real)) event).toReal| ≤ (1 / 100 : Real)

def SelectedTailSquaredMomentAccuracy : Prop :=
  |(∫ velocity : Real, velocity ^ 2 ∂finiteTailLaw (1 / 100) 100) -
    (∫ velocity : Real, velocity ^ 2 ∂(Measure.dirac (0 : Real)))| ≤ (1 / 100 : Real)

theorem uniform_probability_accuracy_does_not_control_squared_velocity_moments :
    SelectedTailProbabilityAccuracy ∧ ¬SelectedTailSquaredMomentAccuracy := by
  constructor
  · refine ⟨finite_tail_law_is_normalized _ _ (by norm_num) (by norm_num),
      inferInstance, ?_⟩
    intro event _
    exact finite_tail_law_has_uniform_event_probability_control _ _
      (by norm_num) (by norm_num) event
  · unfold SelectedTailSquaredMomentAccuracy
    rw [finite_tail_second_moment_is_computed _ _ (by norm_num), integral_dirac]
    norm_num

noncomputable def shearScalarIncrement (sample : Real) : Real :=
  shearVelocity.increment (0, 0) (axis 0, 0) sample 1

theorem the_selected_shear_scalar_is_an_actual_velocity_difference (sample : Real) :
    shearScalarIncrement sample = sample := by
  simp [shearScalarIncrement, RandomField.increment, shearVelocity,
    axis, EuclideanSpace.single_apply]

def ExactShearEndpointIndependence : Prop :=
  IndepFun (fun sample : Real => shearVelocity.value sample (0, 0) 1)
      shearScalarIncrement signLaw ∧
    IndepFun (fun sample : Real => shearVelocity.value sample (axis 0, 0) 1)
      shearScalarIncrement signLaw

theorem nonzero_shear_variance_rejects_exact_two_endpoint_independence :
    (∫ sample : Real, shearScalarIncrement sample ∂signLaw) = 0 ∧
      (∫ sample : Real, shearScalarIncrement sample ^ 2 ∂signLaw) = 1 ∧
        ¬ExactShearEndpointIndependence := by
  have scalarIdentity : shearScalarIncrement = (fun sample : Real => sample) :=
    funext the_selected_shear_scalar_is_an_actual_velocity_difference
  refine ⟨?_, ?_, ?_⟩
  · rw [scalarIdentity]
    exact signLaw_has_zero_mean_and_unit_second_moment.1
  · rw [scalarIdentity]
    exact signLaw_has_zero_mean_and_unit_second_moment.2
  · intro independent
    have firstIdentity :
        (fun sample : Real => shearVelocity.value sample (0, 0) 1) = (fun _ => 0) := by
      funext sample
      simp [shearVelocity]
    have secondIdentity :
        (fun sample : Real => shearVelocity.value sample (axis 0, 0) 1) =
          (fun sample => sample) := by
      funext sample
      simp [shearVelocity, axis, EuclideanSpace.single_apply]
    unfold ExactShearEndpointIndependence at independent
    rw [firstIdentity, secondIdentity, scalarIdentity] at independent
    have vanishing :=
      a_centered_difference_independent_of_both_endpoints_has_zero_second_moment
        signLaw (fun _ : Real => 0) (fun sample : Real => sample)
        measurable_const.aestronglyMeasurable measurable_id.aestronglyMeasurable
        (signLaw_integrable _) (signLaw_integrable _)
        (by simpa using signLaw_has_zero_mean_and_unit_second_moment.1)
        (by simpa using independent.1) (by simpa using independent.2)
    simp only [sub_zero] at vanishing
    rw [signLaw_has_zero_mean_and_unit_second_moment.2] at vanishing
    norm_num at vanishing

noncomputable def obliqueShear : RandomField where
  Sample := Real
  sampleMeasurable := inferInstance
  law := signLaw
  value := fun sample point =>
    (sample * (point.1 0 - point.1 1)) • (axis 0 + axis 1)

theorem oblique_shear_has_actual_linear_partials
    (sample : Real) (point : Event) (component direction : Fin 3) :
    HasDerivAt (fun displacement : Real =>
      obliqueShear.value sample
        (point.1 + displacement • axis direction, point.2) component)
      (sample * (axis direction 0 - axis direction 1) * (axis 0 + axis 1) component) 0 := by
  change HasDerivAt (fun displacement : Real =>
    (sample * ((point.1 0 + displacement * axis direction 0) -
      (point.1 1 + displacement * axis direction 1))) * (axis 0 + axis 1) component) _ 0
  simpa using (((((hasDerivAt_id (0 : Real)).mul_const (axis direction 0)).const_add
    (point.1 0)).sub (((hasDerivAt_id (0 : Real)).mul_const (axis direction 1)).const_add
      (point.1 1))).const_mul sample).mul_const ((axis 0 + axis 1) component)

theorem oblique_shear_partial_gradients_are_computed
    (sample : Real) (point : Event) (component direction : Fin 3) :
    obliqueShear.gradientComponent sample point component direction =
      sample * (axis direction 0 - axis direction 1) * (axis 0 + axis 1) component :=
  (oblique_shear_has_actual_linear_partials sample point component direction).deriv

theorem oblique_shear_is_incompressible : obliqueShear.IncompressibleOn Set.univ := by
  intro point _
  filter_upwards [] with sample
  have zero_ne_one : (0 : Fin 3) ≠ 1 := by decide
  have zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
  have one_ne_two : (1 : Fin 3) ≠ 2 := by decide
  simp [oblique_shear_partial_gradients_are_computed, Fin.sum_univ_three,
    axis, EuclideanSpace.single_apply, zero_ne_one, zero_ne_two, one_ne_two,
    Ne.symm zero_ne_one, Ne.symm zero_ne_two, Ne.symm one_ne_two]

theorem oblique_shear_has_two_actual_quadratic_moment_profiles (radius : Real) :
    obliqueShear.longitudinalMoment radius = radius ^ 2 ∧
      obliqueShear.transverseMoment radius = radius ^ 2 := by
  have zero_ne_one : (0 : Fin 3) ≠ 1 := by decide
  have first (sample : Real) :
      obliqueShear.value sample (radius • axis 0, 0) 0 = sample * radius := by
    simp [obliqueShear, axis, EuclideanSpace.single_apply, zero_ne_one, Ne.symm zero_ne_one]
  have second (sample : Real) :
      obliqueShear.value sample (radius • axis 0, 0) 1 = sample * radius := by
    simp [obliqueShear, axis, EuclideanSpace.single_apply, Ne.symm zero_ne_one]
  constructor <;>
    simp only [RandomField.longitudinalMoment, RandomField.transverseMoment,
      RandomField.secondMoment, first, second]
  all_goals
    change (∫ sample : Real, (sample * radius) * (sample * radius) ∂signLaw) = radius ^ 2
    rw [signLaw_integral]
    ring

theorem oblique_shear_longitudinal_moment_has_its_actual_derivative :
    HasDerivAt obliqueShear.longitudinalMoment 2 1 := by
  rw [show obliqueShear.longitudinalMoment = (fun radius : Real => radius ^ 2) from
    funext (fun radius => (oblique_shear_has_two_actual_quadratic_moment_profiles radius).1)]
  convert (hasDerivAt_id (1 : Real)).mul (hasDerivAt_id (1 : Real)) using 1 <;>
    norm_num [pow_two, Pi.mul_apply, id_eq]
  rfl

def SurrogateRadialDerivativeControl : Prop :=
  IsProbabilityMeasure obliqueShear.law ∧
    obliqueShear.IncompressibleOn Set.univ ∧
      DifferentiableAt Real obliqueShear.longitudinalMoment 1 ∧
        0 < obliqueShear.longitudinalMoment 1 ∧
          (1 : Real) * 0 =
            2 * (obliqueShear.transverseMoment 1 - obliqueShear.longitudinalMoment 1)

def ActualRadialDerivativeEquation : Prop :=
  (1 : Real) * deriv obliqueShear.longitudinalMoment 1 =
    2 * (obliqueShear.transverseMoment 1 - obliqueShear.longitudinalMoment 1)

/-- The field is incompressible but anisotropic. This tests the derivative
binding, not the validity of Kolmogorov's isotropic radial deduction. -/
theorem an_assigned_derivative_can_satisfy_the_relation_while_the_actual_derivative_does_not :
    SurrogateRadialDerivativeControl ∧ ¬ActualRadialDerivativeEquation := by
  have profiles := oblique_shear_has_two_actual_quadratic_moment_profiles 1
  constructor
  · refine ⟨signLaw_isProbabilityMeasure, oblique_shear_is_incompressible,
      oblique_shear_longitudinal_moment_has_its_actual_derivative.differentiableAt, ?_, ?_⟩
    · rw [profiles.1]
      norm_num
    · rw [profiles.1, profiles.2]
      norm_num
  · unfold ActualRadialDerivativeEquation
    rw [oblique_shear_longitudinal_moment_has_its_actual_derivative.deriv,
      profiles.1, profiles.2]
    change (1 : Real) * 2 ≠ 2 * (1 ^ 2 - 1 ^ 2)
    norm_num
    exact (by norm_num : (2 : Real) ≠ 0)

noncomputable def rigidRotation : RandomField where
  Sample := Real
  sampleMeasurable := inferInstance
  law := signLaw
  value := fun sample point =>
    (-sample * point.1 1) • axis 0 + (sample * point.1 0) • axis 1

theorem rigid_rotation_is_jointly_measurable : rigidRotation.JointlyMeasurable := by
  change Measurable (fun pair : Real × Event =>
    (-pair.1 * pair.2.1 1) • axis 0 + (pair.1 * pair.2.1 0) • axis 1)
  fun_prop

theorem rigid_rotation_has_actual_linear_partials
    (sample : Real) (point : Event) (component direction : Fin 3) :
    HasDerivAt (fun displacement : Real =>
      rigidRotation.value sample
        (point.1 + displacement • axis direction, point.2) component)
      ((-sample * axis direction 1) * axis 0 component +
        (sample * axis direction 0) * axis 1 component) 0 := by
  change HasDerivAt (fun displacement : Real =>
    (-sample * (point.1 1 + displacement * axis direction 1)) * axis 0 component +
      (sample * (point.1 0 + displacement * axis direction 0)) * axis 1 component) _ 0
  simpa using
    (((((hasDerivAt_id (0 : Real)).mul_const (axis direction 1)).const_add
      (point.1 1)).const_mul (-sample)).mul_const (axis 0 component)).add
    (((((hasDerivAt_id (0 : Real)).mul_const (axis direction 0)).const_add
      (point.1 0)).const_mul sample).mul_const (axis 1 component))

theorem rigid_rotation_is_incompressible : rigidRotation.IncompressibleOn Set.univ := by
  intro point _
  filter_upwards [] with sample
  have partialDerivative (component : Fin 3) :=
    (rigid_rotation_has_actual_linear_partials sample point component component).deriv
  have zero_ne_one : (0 : Fin 3) ≠ 1 := by decide
  have zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
  have one_ne_two : (1 : Fin 3) ≠ 2 := by decide
  simp only [RandomField.gradientComponent, partialDerivative, Fin.sum_univ_three]
  simp [axis, EuclideanSpace.single_apply, zero_ne_one, zero_ne_two, one_ne_two,
    Ne.symm zero_ne_one, Ne.symm zero_ne_two, Ne.symm one_ne_two]

theorem rigid_rotation_base_velocity (sample : Real) :
    rigidRotation.value sample (axis 0, 0) = sample • axis 1 := by
  simp [rigidRotation, axis, EuclideanSpace.single_apply,
    show (1 : Fin 3) ≠ 0 from by decide]

theorem rigid_rotation_moving_increment (sample : Real) :
    rigidRotation.movingIncrementFamily (axis 0, 0)
        (fun _ : Fin 1 => ((0 : Space), (1 : Real))) sample 0 =
      (-sample ^ 2) • axis 0 := by
  have first : axis 0 0 = 1 := by simp [axis, EuclideanSpace.single_apply]
  have second : axis 1 1 = 1 := by simp [axis, EuclideanSpace.single_apply]
  have firstSecond : axis 0 1 = 0 := by
    simp [axis, EuclideanSpace.single_apply, show (1 : Fin 3) ≠ 0 from by decide]
  have secondFirst : axis 1 0 = 0 := by
    simp [axis, EuclideanSpace.single_apply, show (0 : Fin 3) ≠ 1 from by decide]
  ext component
  simp only [RandomField.movingIncrementFamily, RandomField.increment, eventFromRelative,
    rigidRotation, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul, first, second, firstSecond, secondFirst]
  ring

theorem rigid_rotation_frozen_point_increment (sample : Real) :
    rigidRotation.increment (axis 0, 0)
        (eventFromRelative (axis 0, 0) (axis 1) (0, 1)) sample =
      (-sample) • axis 0 := by
  have first : axis 0 0 = 1 := by simp [axis, EuclideanSpace.single_apply]
  have second : axis 1 1 = 1 := by simp [axis, EuclideanSpace.single_apply]
  have firstSecond : axis 0 1 = 0 := by
    simp [axis, EuclideanSpace.single_apply, show (1 : Fin 3) ≠ 0 from by decide]
  have secondFirst : axis 1 0 = 0 := by
    simp [axis, EuclideanSpace.single_apply, show (0 : Fin 3) ≠ 1 from by decide]
  ext component
  simp only [RandomField.increment, eventFromRelative, rigidRotation,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul, first, second, firstSecond, secondFirst]
  ring

def CoincidesWithFrozenSourcePointAt (sample : Real) : Prop :=
  rigidRotation.movingIncrementFamily (axis 0, 0)
      (fun _ : Fin 1 => ((0 : Space), (1 : Real))) sample 0 =
    rigidRotation.increment (axis 0, 0)
      (eventFromRelative (axis 0, 0) (axis 1) (0, 1)) sample

theorem rigid_rotation_agrees_on_the_conditioning_fiber :
    rigidRotation.value (1 : Real) (axis 0, 0) = axis 1 ∧ CoincidesWithFrozenSourcePointAt 1 := by
  constructor
  · simp [rigid_rotation_base_velocity]
  · unfold CoincidesWithFrozenSourcePointAt
    rw [rigid_rotation_moving_increment, rigid_rotation_frozen_point_increment]
    norm_num

theorem rigid_rotation_disagrees_at_the_other_atom : ¬CoincidesWithFrozenSourcePointAt (-1) := by
  intro agreement
  unfold CoincidesWithFrozenSourcePointAt at agreement
  rw [rigid_rotation_moving_increment, rigid_rotation_frozen_point_increment] at agreement
  have first := congrArg (fun vector : Space => vector 0) agreement
  norm_num [axis, EuclideanSpace.single_apply] at first
  change (-1 : Real) = 1 at first
  norm_num at first

theorem rigid_rotation_has_positive_conditioning_and_disagreement_probabilities :
    signLaw {sample : Real | rigidRotation.value sample (axis 0, 0) = axis 1} = (1 / 2 : ENNReal) ∧
      signLaw {sample : Real | ¬CoincidesWithFrozenSourcePointAt sample} = (1 / 2 : ENNReal) := by
  have opposite : rigidRotation.value (-1 : Real) (axis 0, 0) ≠ axis 1 := by
    intro equality
    rw [rigid_rotation_base_velocity] at equality
    have second := congrArg (fun vector : Space => vector 1) equality
    norm_num [axis, EuclideanSpace.single_apply] at second
  constructor
  · simp [signLaw, Measure.add_apply, Measure.smul_apply,
      rigid_rotation_agrees_on_the_conditioning_fiber.1, opposite]
  · simp [signLaw, Measure.add_apply, Measure.smul_apply,
      rigid_rotation_agrees_on_the_conditioning_fiber.2,
      rigid_rotation_disagrees_at_the_other_atom]

def ConditionedPointControl : Prop :=
  IsProbabilityMeasure rigidRotation.law ∧ rigidRotation.JointlyMeasurable ∧
    rigidRotation.IncompressibleOn Set.univ ∧
      rigidRotation.value (1 : Real) (axis 0, 0) = axis 1 ∧ CoincidesWithFrozenSourcePointAt 1 ∧
        0 < signLaw {sample : Real | rigidRotation.value sample (axis 0, 0) = axis 1}

/-- A kinematic control, not a model of high-Reynolds-number turbulence.
The conditioned identity cannot be promoted to an unconditional a.e. identity. -/
theorem a_conditioned_source_point_cannot_replace_sample_dependent_moving_points :
    ConditionedPointControl ∧ ¬(∀ᵐ sample ∂signLaw, CoincidesWithFrozenSourcePointAt sample) := by
  constructor
  · refine ⟨signLaw_isProbabilityMeasure, rigid_rotation_is_jointly_measurable,
      rigid_rotation_is_incompressible, rigid_rotation_agrees_on_the_conditioning_fiber.1,
      rigid_rotation_agrees_on_the_conditioning_fiber.2, ?_⟩
    rw [rigid_rotation_has_positive_conditioning_and_disagreement_probabilities.1]
    norm_num
  · intro unconditional
    have vanishing := ae_iff.mp unconditional
    rw [rigid_rotation_has_positive_conditioning_and_disagreement_probabilities.2] at vanishing
    norm_num at vanishing

namespace ConditionalAccess

open ConditionalVersions
open scoped Topology

noncomputable def uniformAmplitude : Measure Real :=
  volume.restrict (Set.Icc (-1 / 2) (1 / 2))

instance uniformAmplitude_isProbabilityMeasure : IsProbabilityMeasure uniformAmplitude where
  measure_univ := by
    norm_num [uniformAmplitude, Measure.restrict_apply_univ, Real.volume_Icc]
    rfl

noncomputable def uniformDrift : RandomField where
  Sample := Real
  sampleMeasurable := inferInstance
  law := uniformAmplitude
  value := fun sample _point => sample • axis 0

theorem uniform_drift_has_zero_actual_increments
    {count : Nat} (base : Event) (relative : Fin count → Event) (sample : Real) :
    uniformDrift.movingIncrementFamily base relative sample = 0 := by
  ext index component
  simp [RandomField.movingIncrementFamily, RandomField.increment, uniformDrift]

theorem uniform_drift_has_zero_actual_gradients
    (sample : Real) (point : Event) (component direction : Fin 3) :
    uniformDrift.gradientComponent sample point component direction = 0 := by
  simp [RandomField.gradientComponent, uniformDrift]

theorem uniform_drift_has_finite_velocity_moments (component : Fin 3) :
    MemLp (fun sample : Real => sample * axis 0 component) 2 uniformAmplitude := by
  apply MemLp.of_bound (by fun_prop) 1
  have samples : ∀ᵐ sample ∂uniformAmplitude, sample ∈ Set.Icc (-1 / 2 : Real) (1 / 2) :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [samples] with sample interval
  have bound : |sample| ≤ 1 := abs_le.mpr ⟨by linarith [interval.1], by linarith [interval.2]⟩
  simp only [axis, EuclideanSpace.single_apply]
  split_ifs
  · simpa [Real.norm_eq_abs] using bound
  · simp

theorem uniform_drift_is_regular_and_incompressible :
    uniformDrift.RegularOn Set.univ ∧ uniformDrift.IncompressibleOn Set.univ := by
  constructor
  · refine ⟨uniformAmplitude_isProbabilityMeasure, ?_, ?_, ?_, ?_⟩
    · change Measurable (fun pair : Real × Event => pair.1 • axis 0)
      fun_prop
    · intro point _ component direction
      filter_upwards [] with sample
      exact differentiableAt_const _
    · intro point _ component
      constructor
      · exact uniform_drift_has_finite_velocity_moments component
      · intro direction
        simp only [uniform_drift_has_zero_actual_gradients]
        change MemLp (fun _ : Real => (0 : Real)) 2 uniformAmplitude
        exact memLp_const _
    · intro subregion _ _bounded
      have nonnegative : 0 ≤ ∫ sample : Real, sample ^ 2 ∂uniformAmplitude :=
        integral_nonneg (fun sample => sq_nonneg sample)
      refine ⟨∫ sample : Real, sample ^ 2 ∂uniformAmplitude, nonnegative, ?_⟩
      intro point _ component
      constructor
      · change (∫ sample : Real, ((sample * axis 0 component) ^ 2 : Real) ∂uniformAmplitude) ≤
          ∫ sample : Real, sample ^ 2 ∂uniformAmplitude
        by_cases active : component = 0
        · subst component
          have axisValue : axis 0 0 = (1 : Real) := by simp [axis, EuclideanSpace.single_apply]
          rw [axisValue]
          simpa only [mul_one] using
            (le_refl (∫ sample : Real, sample ^ 2 ∂uniformAmplitude))
        · simpa [axis, EuclideanSpace.single_apply, active] using nonnegative
      · intro direction
        simpa [RandomField.gradientMeanSquare, uniform_drift_has_zero_actual_gradients]
          using nonnegative
  · intro point _
    filter_upwards [] with sample
    simp [uniform_drift_has_zero_actual_gradients]

theorem zero_amplitude_is_in_the_continuous_distribution_support :
    (0 : Real) ∈ uniformAmplitude.support := by
  apply Measure.interior_inter_support
  constructor
  · norm_num [interior_Icc]
  · rw [Measure.support_eq_univ]
    trivial

theorem uniform_drift_zero_velocity_is_supported (base : Event) :
    (0 : Space) ∈ (baseVelocityDistribution uniformDrift base).support := by
  rw [Measure.support_eq_forall_isOpen]
  intro region zeroInside regionOpen
  change 0 < uniformAmplitude.map (fun sample : Real => sample • axis 0) region
  rw [Measure.map_apply (by fun_prop) regionOpen.measurableSet]
  apply (Measure.mem_support_iff_forall (0 : Real)).mp
    zero_amplitude_is_in_the_continuous_distribution_support
  apply (regionOpen.preimage (by fun_prop : Continuous (fun sample : Real => sample • axis 0))).mem_nhds
  simpa using zeroInside

theorem uniform_drift_every_velocity_has_zero_probability (base : Event) (velocity : Space) :
    baseVelocityDistribution uniformDrift base {velocity} = 0 := by
  change uniformAmplitude.map (fun sample : Real => sample • axis 0) {velocity} = 0
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have preimage : (fun sample : Real => sample • axis 0) ⁻¹' {velocity} ⊆ {velocity 0} := by
    intro sample equality
    have coordinate := congrArg (fun value : Space => value 0) equality
    simpa [axis, EuclideanSpace.single_apply] using coordinate
  apply measure_mono_null preimage
  change (volume.restrict (Set.Icc (-1 / 2 : Real) (1 / 2))) {velocity 0} = 0
  rw [Measure.restrict_apply (measurableSet_singleton _)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton _)

theorem uniform_drift_zero_velocity_has_zero_probability (base : Event) :
    baseVelocityDistribution uniformDrift base {0} = 0 :=
  uniform_drift_every_velocity_has_zero_probability base 0

theorem uniform_drift_zero_kernel_reconstructs_its_actual_joint_law
    {count : Nat} (base : Event) (relative : Fin count → Event) :
    ConditionalFinitePointLawAt uniformDrift
      (constantDriftConditional count base relative) base relative := by
  refine ⟨uniformAmplitude_isProbabilityMeasure, ?_, ?_, ?_, ?_⟩
  · change Measurable (fun sample : Real => sample • axis 0)
    fun_prop
  · rw [show uniformDrift.movingIncrementFamily base relative =
      (fun _ : Real => (0 : Fin count → Space)) from
        funext (uniform_drift_has_zero_actual_increments base relative)]
    exact measurable_const
  · change IsMarkovKernel (Kernel.const Space (Measure.dirac (0 : Fin count → Space)))
    infer_instance
  · change uniformAmplitude.map (fun sample : Real =>
        (sample • axis 0, uniformDrift.movingIncrementFamily base relative sample)) =
      (uniformAmplitude.map (fun sample : Real => sample • axis 0)).compProd
        (Kernel.const Space (Measure.dirac (0 : Fin count → Space)))
    simp only [uniform_drift_has_zero_actual_increments]
    rw [Measure.compProd_const, Measure.prod_dirac,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl

theorem every_shear_finite_point_law_is_normalized {count : Nat} (relative : Fin count → Event) :
    IsProbabilityMeasure (shearVelocity.finitePointLaw relative) := by
  change IsProbabilityMeasure (signLaw.map
    (fun sample : Real => fun index => (sample * (relative index).1 0) • axis 1))
  exact Measure.isProbabilityMeasure_map (by fun_prop)

/-- The null-value modification itself uses the joint laws of a regular
incompressible shear, so its finite-point values retain one coherent field. -/
noncomputable def nullModifiedDriftConditional : FiniteConditionalKernels := by
  classical
  exact fun count base relative =>
    Kernel.piecewise (measurableSet_singleton (0 : Space))
      (Kernel.const Space (shearVelocity.finitePointLaw relative))
      (constantDriftConditional count base relative)

theorem null_modified_drift_kernel_is_markov
    {count : Nat} (base : Event) (relative : Fin count → Event) :
    IsMarkovKernel (nullModifiedDriftConditional count base relative) := by
  letI : IsProbabilityMeasure (shearVelocity.finitePointLaw relative) :=
    every_shear_finite_point_law_is_normalized relative
  change IsMarkovKernel (Kernel.piecewise (measurableSet_singleton (0 : Space))
    (Kernel.const Space (shearVelocity.finitePointLaw relative))
    (Kernel.const Space (Measure.dirac (0 : Fin count → Space))))
  infer_instance

theorem null_modified_drift_kernel_agrees_almost_everywhere
    {count : Nat} (base : Event) (relative : Fin count → Event) :
    nullModifiedDriftConditional count base relative
      =ᵐ[baseVelocityDistribution uniformDrift base] constantDriftConditional count base relative := by
  have nonzero : ∀ᵐ velocity ∂baseVelocityDistribution uniformDrift base, velocity ≠ 0 := by
    simpa only [ae_iff, not_not, Set.setOf_eq_eq_singleton] using
      uniform_drift_zero_velocity_has_zero_probability base
  filter_upwards [nonzero] with velocity different
  simp [nullModifiedDriftConditional, Kernel.piecewise_apply, different]

theorem null_modified_drift_kernel_reconstructs_the_same_actual_joint_law
    {count : Nat} (base : Event) (relative : Fin count → Event) :
    ConditionalFinitePointLawAt uniformDrift
      (nullModifiedDriftConditional count base relative) base relative := by
  have original := uniform_drift_zero_kernel_reconstructs_its_actual_joint_law base relative
  letI := null_modified_drift_kernel_is_markov base relative
  letI : IsMarkovKernel (constantDriftConditional count base relative) := original.2.2.2.1
  refine ⟨original.1, original.2.1, original.2.2.1,
    null_modified_drift_kernel_is_markov base relative, ?_⟩
  exact original.2.2.2.2.trans
    (Measure.compProd_congr (null_modified_drift_kernel_agrees_almost_everywhere base relative)).symm

theorem the_shear_probe_joint_law_has_unit_second_moment :
    (∫ values : Fin 1 → Space, ((values 0 1) ^ 2 : Real)
      ∂shearVelocity.finitePointLaw shearProbe) = 1 := by
  have actual : (∫ values : Fin 1 → Space, ((values 0 1) ^ 2 : Real)
      ∂shearVelocity.finitePointLaw shearProbe) = shearVelocity.meanSquare (axis 0, 0) 1 := by
    have squared : Measurable (fun values : Fin 1 → Space => ((values 0 1) ^ 2 : Real)) := by
      fun_prop
    have joint : Measurable (fun sample : Real => fun index : Fin 1 =>
        shearVelocity.value sample (shearProbe index)) := by
      change Measurable (fun sample : Real => fun index : Fin 1 =>
        (sample * (shearProbe index).1 0) • axis 1)
      fun_prop
    exact integral_map joint.aemeasurable squared.aestronglyMeasurable
  rw [actual, shear_velocity_second_moments_are_computed]
  simp [axis, EuclideanSpace.single_apply]

theorem the_two_drift_versions_have_different_selected_second_moments :
    (∫ values : Fin 1 → Space, ((values 0 1) ^ 2 : Real)
      ∂constantDriftConditional 1 (0, 0) shearProbe 0) = 0 ∧
    (∫ values : Fin 1 → Space, ((values 0 1) ^ 2 : Real)
      ∂nullModifiedDriftConditional 1 (0, 0) shearProbe 0) = 1 := by
  constructor
  · simp [constantDriftConditional]
  · simpa [nullModifiedDriftConditional, Kernel.piecewise_apply] using
      the_shear_probe_joint_law_has_unit_second_moment

theorem the_two_drift_versions_disagree_at_supported_zero :
    constantDriftConditional 1 (0, 0) shearProbe 0 ≠
      nullModifiedDriftConditional 1 (0, 0) shearProbe 0 := by
  intro equality
  have impossible : (0 : Real) = 1 := by
    calc
      (0 : Real) = ∫ values : Fin 1 → Space, ((values 0 1) ^ 2 : Real)
          ∂constantDriftConditional 1 (0, 0) shearProbe 0 :=
        the_two_drift_versions_have_different_selected_second_moments.1.symm
      _ = ∫ values : Fin 1 → Space, ((values 0 1) ^ 2 : Real)
          ∂nullModifiedDriftConditional 1 (0, 0) shearProbe 0 := by rw [equality]
      _ = 1 := the_two_drift_versions_have_different_selected_second_moments.2
  exact zero_ne_one impossible

theorem a_supported_null_velocity_does_not_fix_its_pointwise_conditional_law :
    uniformDrift.RegularOn Set.univ ∧ uniformDrift.IncompressibleOn Set.univ ∧
      (∀ count base (relative : Fin count → Event),
        ConditionalFinitePointLawAt uniformDrift
          (constantDriftConditional count base relative) base relative ∧
        ConditionalFinitePointLawAt uniformDrift
          (nullModifiedDriftConditional count base relative) base relative) ∧
      (0 : Space) ∈ (baseVelocityDistribution uniformDrift (0, 0)).support ∧
      baseVelocityDistribution uniformDrift (0, 0) {0} = 0 ∧
      ¬constantDriftConditional 1 (0, 0) shearProbe 0 =
        nullModifiedDriftConditional 1 (0, 0) shearProbe 0 :=
  ⟨uniform_drift_is_regular_and_incompressible.1,
    uniform_drift_is_regular_and_incompressible.2,
    fun _count base relative =>
      ⟨uniform_drift_zero_kernel_reconstructs_its_actual_joint_law base relative,
        null_modified_drift_kernel_reconstructs_the_same_actual_joint_law base relative⟩,
    uniform_drift_zero_velocity_is_supported (0, 0),
    uniform_drift_zero_velocity_has_zero_probability (0, 0),
    the_two_drift_versions_disagree_at_supported_zero⟩

theorem the_zero_increment_version_is_weakly_continuous
    {count : Nat} (base : Event) (relative : Fin count → Event) (velocity : Space) :
    WeaklyContinuousAt (constantDriftConditional count base relative) velocity := by
  intro readout
  exact continuousAt_const

theorem the_null_modified_version_cannot_be_weakly_continuous_at_zero :
    ¬WeaklyContinuousAt (nullModifiedDriftConditional 1 (0, 0) shearProbe) 0 := by
  intro continuous
  exact the_two_drift_versions_disagree_at_supported_zero
    (weakly_continuous_versions_agree_at_a_supported_velocity uniformDrift
      (0, 0) shearProbe _ _
      (uniform_drift_zero_kernel_reconstructs_its_actual_joint_law (0, 0) shearProbe)
      (null_modified_drift_kernel_reconstructs_the_same_actual_joint_law (0, 0) shearProbe)
      0 (uniform_drift_zero_velocity_is_supported (0, 0))
      (the_zero_increment_version_is_weakly_continuous (0, 0) shearProbe 0) continuous)

theorem law_class_homogeneity_does_not_give_pointwise_homogeneity :
    uniformDrift.RegularOn Set.univ ∧ uniformDrift.IncompressibleOn Set.univ ∧
      LawClassLocallyHomogeneous uniformDrift nullModifiedDriftConditional Set.univ ∧
      ¬LocallyHomogeneous (actualDescription nullModifiedDriftConditional) Set.univ := by
  refine ⟨uniform_drift_is_regular_and_incompressible.1,
    uniform_drift_is_regular_and_incompressible.2, ?_, ?_⟩
  · apply law_class_local_homogeneity_is_invariant_under_version_changes
      uniformDrift constantDriftConditional nullModifiedDriftConditional Set.univ
    · intro count base _ relative
      exact uniform_drift_zero_kernel_reconstructs_its_actual_joint_law base relative
    · intro count base _ relative
      exact null_modified_drift_kernel_reconstructs_the_same_actual_joint_law base relative
    · exact pointwise_local_homogeneity_implies_law_class_homogeneity uniformDrift
        constantDriftConditional Set.univ constant_drift_has_locally_isotropic_actual_increment_laws.1
  · intro homogeneous
    have quarterNonzero : (1 / 4 : Real) • axis 0 ≠ 0 := by
      intro equality
      have coordinate := congrArg (fun value : Space => value 0) equality
      norm_num [axis, EuclideanSpace.single_apply] at coordinate
    have agreement := homogeneous 1 shearProbe (0, 0) 0 (0, 0) ((1 / 4 : Real) • axis 0)
      (by simp [Admissible]) (by simp [Admissible])
    have quarterValue : nullModifiedDriftConditional 1 (0, 0) shearProbe ((1 / 4 : Real) • axis 0) =
        constantDriftConditional 1 (0, 0) shearProbe 0 := by
      simp only [nullModifiedDriftConditional, Kernel.piecewise_apply, Set.mem_singleton_iff,
        if_neg quarterNonzero]
      rfl
    change nullModifiedDriftConditional 1 (0, 0) shearProbe 0 =
      nullModifiedDriftConditional 1 (0, 0) shearProbe ((1 / 4 : Real) • axis 0) at agreement
    rw [quarterValue] at agreement
    exact the_two_drift_versions_disagree_at_supported_zero agreement.symm

noncomputable def smoothOffSupportConditional : FiniteConditionalKernels :=
  fun _count _base relative =>
    Kernel.deterministic
      (fun velocity => fun index => ((velocity 0 - 1) * (relative index).1 0) • axis 1)
      (by fun_prop)

theorem fixed_drift_base_velocity_distribution (base : Event) :
    baseVelocityDistribution constantDrift base = Measure.dirac (axis 0) := by
  change (Measure.dirac (0 : Real)).map (fun _ : Real => axis 0) = _
  exact Measure.map_dirac measurable_const 0

theorem smooth_off_support_kernel_reconstructs_the_actual_fixed_drift_law
    {count : Nat} (base : Event) (relative : Fin count → Event) :
    ConditionalFinitePointLawAt constantDrift
      (smoothOffSupportConditional count base relative) base relative := by
  have original := constant_drift_conditional_laws_reconstruct_its_actual_joint_laws base relative
  letI : IsMarkovKernel (smoothOffSupportConditional count base relative) := by
    unfold smoothOffSupportConditional
    infer_instance
  letI : IsMarkovKernel (constantDriftConditional count base relative) := original.2.2.2.1
  have agreement : smoothOffSupportConditional count base relative
      =ᵐ[baseVelocityDistribution constantDrift base] constantDriftConditional count base relative := by
    rw [fixed_drift_base_velocity_distribution, ae_dirac_eq]
    change smoothOffSupportConditional count base relative (axis 0) =
      constantDriftConditional count base relative (axis 0)
    simp [smoothOffSupportConditional, constantDriftConditional, Kernel.deterministic_apply,
      axis, EuclideanSpace.single_apply]
    rfl
  refine ⟨original.1, original.2.1, original.2.2.1, inferInstance, ?_⟩
  exact original.2.2.2.2.trans (Measure.compProd_congr agreement).symm

theorem smooth_off_support_versions_are_weakly_continuous
    {count : Nat} (base : Event) (relative : Fin count → Event) (velocity : Space) :
    WeaklyContinuousAt (smoothOffSupportConditional count base relative) velocity := by
  intro readout
  have continuous : Continuous (fun value : Space => fun index : Fin count =>
      ((value 0 - 1) * (relative index).1 0) • axis 1) := by fun_prop
  simpa only [smoothOffSupportConditional, Kernel.deterministic_apply, integral_dirac] using
    (readout.continuous.comp continuous).continuousAt

theorem zero_velocity_is_outside_the_fixed_drift_support :
    (0 : Space) ∉ (baseVelocityDistribution constantDrift (0, 0)).support := by
  apply Measure.notMem_support_iff_exists.mpr
  let region : Set Space := {velocity | velocity 0 < 1 / 2}
  have regionOpen : IsOpen region := isOpen_lt (by fun_prop) continuous_const
  have zeroInside : (0 : Space) ∈ region := by norm_num [region]
  refine ⟨region, regionOpen.mem_nhds zeroInside, ?_⟩
  rw [fixed_drift_base_velocity_distribution, Measure.dirac_apply' _ regionOpen.measurableSet]
  norm_num [region, axis, EuclideanSpace.single_apply, Set.indicator]

theorem smooth_off_support_versions_disagree_at_zero :
    constantDriftConditional 1 (0, 0) shearProbe 0 ≠
      smoothOffSupportConditional 1 (0, 0) shearProbe 0 := by
  intro equality
  change Measure.dirac (0 : Fin 1 → Space) =
    Measure.dirac (fun index : Fin 1 =>
      (((0 : Space) 0 - 1) * (shearProbe index).1 0) • axis 1) at equality
  have coordinate := congrArg (fun values : Fin 1 → Space => values 0 1)
    (injective_dirac equality)
  norm_num [shearProbe, axis, EuclideanSpace.single_apply] at coordinate

theorem weak_continuity_without_velocity_support_does_not_fix_the_conditional_law :
    constantDrift.RegularOn Set.univ ∧ constantDrift.IncompressibleOn Set.univ ∧
      ConditionalFinitePointLawAt constantDrift
        (constantDriftConditional 1 (0, 0) shearProbe) (0, 0) shearProbe ∧
      ConditionalFinitePointLawAt constantDrift
        (smoothOffSupportConditional 1 (0, 0) shearProbe) (0, 0) shearProbe ∧
      WeaklyContinuousAt (constantDriftConditional 1 (0, 0) shearProbe) 0 ∧
      WeaklyContinuousAt (smoothOffSupportConditional 1 (0, 0) shearProbe) 0 ∧
      (0 : Space) ∉ (baseVelocityDistribution constantDrift (0, 0)).support ∧
      ¬constantDriftConditional 1 (0, 0) shearProbe 0 =
        smoothOffSupportConditional 1 (0, 0) shearProbe 0 :=
  ⟨constant_drift_is_regular_and_incompressible.1, constant_drift_is_regular_and_incompressible.2,
    constant_drift_conditional_laws_reconstruct_its_actual_joint_laws (0, 0) shearProbe,
    smooth_off_support_kernel_reconstructs_the_actual_fixed_drift_law (0, 0) shearProbe,
    the_zero_increment_version_is_weakly_continuous (0, 0) shearProbe 0,
    smooth_off_support_versions_are_weakly_continuous (0, 0) shearProbe 0,
    zero_velocity_is_outside_the_fixed_drift_support, smooth_off_support_versions_disagree_at_zero⟩

theorem the_unconditional_shear_probe_has_half_positive_probability (base : Event) :
    shearVelocity.unconditionalMovingLaw base shearProbe positiveShearIncrement = (1 / 2 : ENNReal) := by
  change signLaw.map (shearVelocity.movingIncrementFamily base shearProbe) positiveShearIncrement = _
  rw [shear_probe_is_the_same_actual_random_increment_at_every_base]
  have pushed := congrArg (fun law : Measure (Fin 1 → Space) => law positiveShearIncrement)
    (signLaw_map selectedShearIncrement selected_shear_increment_is_measurable)
  have negative : selectedShearIncrement (-1) ∉ positiveShearIncrement := by
    change ¬((-1 : Real) • axis 1) 1 = 1
    norm_num [axis, EuclideanSpace.single_apply]
  calc
    _ = ((1 / 2 : ENNReal) • Measure.dirac (selectedShearIncrement (-1)) +
        (1 / 2 : ENNReal) • Measure.dirac (selectedShearIncrement 1)) positiveShearIncrement := pushed
    _ = (1 / 2 : ENNReal) := by
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.dirac_apply' _ positive_shear_increment_is_measurable,
        Measure.dirac_apply' _ positive_shear_increment_is_measurable,
        Set.indicator_of_notMem negative,
        Set.indicator_of_mem the_positive_shear_sample_is_in_the_selected_event]
      simp

theorem a_finite_resolution_cell_does_not_equal_even_a_unique_atomic_point_law :
    shearVelocity.RegularOn Set.univ ∧ shearVelocity.IncompressibleOn Set.univ ∧
      ConditionalFinitePointLawAt shearVelocity
        (shearConditional 1 (axis 0, 0) shearProbe) (axis 0, 0) shearProbe ∧
      0 < baseVelocityDistribution shearVelocity (axis 0, 0) {axis 1} ∧
      FiniteMassConditioningCell (baseVelocityDistribution shearVelocity (axis 0, 0)) Set.univ ∧
      ∃ law, actualCellDistribution shearVelocity (axis 0, 0) shearProbe Set.univ = some law ∧
        IsProbabilityMeasure law ∧ ¬law = shearConditional 1 (axis 0, 0) shearProbe (axis 1) := by
  have version := shear_conditional_laws_reconstruct_actual_joint_laws (axis 0, 0) shearProbe
  letI : IsProbabilityMeasure shearVelocity.law := version.1
  letI : IsProbabilityMeasure (baseVelocityDistribution shearVelocity (axis 0, 0)) :=
    Measure.isProbabilityMeasure_map version.2.1.aemeasurable
  refine ⟨shear_is_regular_and_incompressible.1, shear_is_regular_and_incompressible.2,
    version, ?_, ?_, shearVelocity.unconditionalMovingLaw (axis 0, 0) shearProbe, ?_, ?_, ?_⟩
  · change 0 < signLaw.map (fun sample : Real => shearVelocity.value sample (axis 0, 0)) {axis 1}
    rw [shear_base_conditioning_events_have_positive_mass.2]
    norm_num
  · simp [FiniteMassConditioningCell]
  · exact conditioning_on_all_velocities_recovers_the_actual_unconditional_law
      shearVelocity (axis 0, 0) shearProbe _ version
  · exact Measure.isProbabilityMeasure_map version.2.2.1.aemeasurable
  · intro equality
    have impossible : (1 / 2 : ENNReal) = 1 := by
      calc
        (1 / 2 : ENNReal) =
            shearVelocity.unconditionalMovingLaw (axis 0, 0) shearProbe positiveShearIncrement :=
          (the_unconditional_shear_probe_has_half_positive_probability (axis 0, 0)).symm
        _ = shearConditional 1 (axis 0, 0) shearProbe (axis 1) positiveShearIncrement :=
          congrArg (fun law : Measure (Fin 1 → Space) => law positiveShearIncrement) equality
        _ = 1 := the_same_shear_increment_has_different_conditioned_probabilities.2
    norm_num at impossible

theorem a_supported_weak_conditional_value_does_not_give_a_positive_singleton_cell :
    uniformDrift.RegularOn Set.univ ∧ uniformDrift.IncompressibleOn Set.univ ∧
      ConditionalFinitePointLawAt uniformDrift
        (constantDriftConditional 1 (0, 0) shearProbe) (0, 0) shearProbe ∧
      (0 : Space) ∈ (baseVelocityDistribution uniformDrift (0, 0)).support ∧
      WeaklyContinuousAt (constantDriftConditional 1 (0, 0) shearProbe) 0 ∧
      IsProbabilityMeasure (constantDriftConditional 1 (0, 0) shearProbe 0) ∧
      ¬FiniteMassConditioningCell (baseVelocityDistribution uniformDrift (0, 0)) {0} ∧
      actualCellDistribution uniformDrift (0, 0) shearProbe {0} = none := by
  have version := uniform_drift_zero_kernel_reconstructs_its_actual_joint_law (0, 0) shearProbe
  letI : IsMarkovKernel (constantDriftConditional 1 (0, 0) shearProbe) := version.2.2.2.1
  refine ⟨uniform_drift_is_regular_and_incompressible.1,
    uniform_drift_is_regular_and_incompressible.2,
    uniform_drift_zero_kernel_reconstructs_its_actual_joint_law (0, 0) shearProbe,
    uniform_drift_zero_velocity_is_supported (0, 0),
    the_zero_increment_version_is_weakly_continuous (0, 0) shearProbe 0,
    inferInstance, ?_, ?_⟩
  · simp [FiniteMassConditioningCell, uniform_drift_zero_velocity_has_zero_probability]
  · exact a_null_velocity_cell_does_not_define_a_conditioned_distribution
      uniformDrift (0, 0) shearProbe {0}
      (uniform_drift_zero_velocity_has_zero_probability (0, 0))

noncomputable def uniformZeroIncrements : RandomField where
  Sample := Real
  sampleMeasurable := inferInstance
  law := uniformAmplitude
  value := fun _sample _point => 0

def localCellRegion : Set Event := {point | point.1 0 < 1 / 4}

def timeProbe : Fin 1 → Event := fun _ => (0, 1)

noncomputable def localCellData : SourceData 1 where
  actualVelocity := uniformDrift
  conditionalIncrements := constantDriftConditional
  retainedIncrements := uniformZeroIncrements
  region := localCellRegion
  base := (0, 0)
  baseVelocity := 0
  relative := timeProbe
  lawTolerance := 0
  momentTolerance := 0

theorem uniform_drift_is_regular_in_every_region (region : Set Event) :
    uniformDrift.RegularOn region := by
  have regular := uniform_drift_is_regular_and_incompressible.1
  refine ⟨regular.1, regular.2.1, ?_, ?_, ?_⟩
  · intro point _ component direction
    exact regular.2.2.1 point (Set.mem_univ _) component direction
  · intro point _ component
    exact regular.2.2.2.1 point (Set.mem_univ _) component
  · intro subregion _ bounded
    exact regular.2.2.2.2 subregion (Set.subset_univ _) bounded

theorem the_local_cell_control_has_actual_field_and_geometry :
    localCellData.ActualSetup := by
  refine ⟨uniform_drift_is_regular_in_every_region localCellRegion, ?_, ?_, ?_⟩
  · intro count base _ relative
    exact uniform_drift_zero_kernel_reconstructs_its_actual_joint_law base relative
  · exact isOpen_lt (by fun_prop) continuous_const
  · norm_num [localCellData, Admissible, localCellRegion, timeProbe, eventFromRelative]

theorem a_positive_fraction_of_actual_velocities_leave_the_selected_region :
    uniformAmplitude (Set.Icc (1 / 4) (1 / 2)) = ENNReal.ofReal (1 / 4) := by
  rw [uniformAmplitude, Measure.restrict_apply measurableSet_Icc]
  have inclusion : Set.Icc (1 / 4 : Real) (1 / 2) ⊆ Set.Icc (-1 / 2) (1 / 2) := by
    intro sample interval
    exact ⟨by linarith [interval.1], interval.2⟩
  rw [Set.inter_eq_left.mpr inclusion, Real.volume_Icc]
  congr 1
  ring

theorem the_whole_velocity_cell_is_not_locally_admissible :
    ¬localCellData.PhysicallyAdmissibleConditioningCell Set.univ := by
  intro physical
  have admissible := physical.2
  rw [Measure.restrict_univ] at admissible
  have sampled := ae_of_ae_map
    (show Measurable (fun sample : Real => sample • axis 0) from by fun_prop).aemeasurable admissible
  have belowBoundary : ∀ᵐ sample ∂uniformAmplitude, sample < 1 / 4 := by
    filter_upwards [sampled] with sample inside
    have pointInside := inside.2 (0 : Fin 1)
    simpa [localCellData, Admissible, localCellRegion, timeProbe, eventFromRelative,
      uniformDrift, axis, EuclideanSpace.single_apply] using pointInside
  have null : uniformAmplitude (Set.Icc (1 / 4) (1 / 2)) = 0 :=
    measure_mono_null (by
      intro sample interval
      exact not_lt_of_ge interval.1) (ae_iff.mp belowBoundary)
  rw [a_positive_fraction_of_actual_velocities_leave_the_selected_region] at null
  norm_num at null

theorem an_admissible_center_does_not_admit_the_whole_positive_velocity_cell :
    localCellData.ActualSetup ∧
      (0 : Space) ∈ (baseVelocityDistribution uniformDrift (0, 0)).support ∧
      FiniteMassConditioningCell (baseVelocityDistribution uniformDrift (0, 0)) Set.univ ∧
      (∃ radius : Real, 0 < radius ∧
        localCellData.PhysicallyAdmissibleConditioningCell (Metric.ball 0 radius)) ∧
      ¬localCellData.PhysicallyAdmissibleConditioningCell Set.univ := by
  letI : IsProbabilityMeasure uniformDrift.law := uniformAmplitude_isProbabilityMeasure
  letI : IsProbabilityMeasure (baseVelocityDistribution uniformDrift (0, 0)) :=
    Measure.isProbabilityMeasure_map
      (show Measurable (fun sample : Real => sample • axis 0) from by fun_prop).aemeasurable
  refine ⟨the_local_cell_control_has_actual_field_and_geometry,
    uniform_drift_zero_velocity_is_supported (0, 0), ?_, ?_,
    the_whole_velocity_cell_is_not_locally_admissible⟩
  · simp [FiniteMassConditioningCell]
  · exact localCellData.supported_admissible_velocity_has_a_positive_local_resolution_cell
      the_local_cell_control_has_actual_field_and_geometry
      (uniform_drift_zero_velocity_is_supported (0, 0))

noncomputable def radiusProbe (radius : Real) : Fin 1 → Event :=
  fun _ => (radius • axis 0, 0)

/-- Each one-point probe gets a legitimate conditional version. Compatibility
or continuity across the uncountable probe family is not supplied. -/
noncomputable def radiusSelectedConditional (radius : Real) : Kernel Space (Fin 1 → Space) := by
  classical
  exact Kernel.piecewise (measurableSet_singleton (radius • axis 0))
    (Kernel.const Space (shearVelocity.finitePointLaw (radiusProbe radius)))
    (constantDriftConditional 1 (0, 0) (radiusProbe radius))

theorem radius_selected_kernel_is_markov (radius : Real) :
    IsMarkovKernel (radiusSelectedConditional radius) := by
  letI : IsProbabilityMeasure (shearVelocity.finitePointLaw (radiusProbe radius)) :=
    every_shear_finite_point_law_is_normalized (radiusProbe radius)
  change IsMarkovKernel (Kernel.piecewise (measurableSet_singleton (radius • axis 0))
    (Kernel.const Space (shearVelocity.finitePointLaw (radiusProbe radius)))
    (Kernel.const Space (Measure.dirac (0 : Fin 1 → Space))))
  infer_instance

theorem every_radius_version_agrees_almost_everywhere (radius : Real) :
    radiusSelectedConditional radius =ᵐ[baseVelocityDistribution uniformDrift (0, 0)]
      constantDriftConditional 1 (0, 0) (radiusProbe radius) := by
  have different : ∀ᵐ velocity ∂baseVelocityDistribution uniformDrift (0, 0),
      velocity ≠ radius • axis 0 := by
    simpa only [ae_iff, not_not, Set.setOf_eq_eq_singleton] using
      uniform_drift_every_velocity_has_zero_probability (0, 0) (radius • axis 0)
  filter_upwards [different] with velocity distinct
  simp [radiusSelectedConditional, Kernel.piecewise_apply, distinct]

theorem every_radius_version_reconstructs_its_actual_joint_law (radius : Real) :
    ConditionalFinitePointLawAt uniformDrift (radiusSelectedConditional radius)
      (0, 0) (radiusProbe radius) := by
  have original :=
    uniform_drift_zero_kernel_reconstructs_its_actual_joint_law (0, 0) (radiusProbe radius)
  letI := radius_selected_kernel_is_markov radius
  letI : IsMarkovKernel (constantDriftConditional 1 (0, 0) (radiusProbe radius)) :=
    original.2.2.2.1
  refine ⟨original.1, original.2.1, original.2.2.1, radius_selected_kernel_is_markov radius, ?_⟩
  exact original.2.2.2.2.trans
    (Measure.compProd_congr (every_radius_version_agrees_almost_everywhere radius)).symm

theorem the_radius_shear_probe_has_the_actual_squared_radius_moment (radius : Real) :
    (∫ values : Fin 1 → Space, ((values 0 1) ^ 2 : Real)
      ∂shearVelocity.finitePointLaw (radiusProbe radius)) = radius ^ 2 := by
  have actual : (∫ values : Fin 1 → Space, ((values 0 1) ^ 2 : Real)
      ∂shearVelocity.finitePointLaw (radiusProbe radius)) =
      shearVelocity.meanSquare (radius • axis 0, 0) 1 := by
    have squared : Measurable (fun values : Fin 1 → Space => ((values 0 1) ^ 2 : Real)) := by
      fun_prop
    have joint : Measurable (fun sample : Real => fun index : Fin 1 =>
        shearVelocity.value sample (radiusProbe radius index)) := by
      change Measurable (fun sample : Real => fun index : Fin 1 =>
        (sample * (radiusProbe radius index).1 0) • axis 1)
      fun_prop
    exact integral_map joint.aemeasurable squared.aestronglyMeasurable
  rw [actual, shear_velocity_second_moments_are_computed]
  simp [axis, EuclideanSpace.single_apply]

theorem a_nonzero_realized_velocity_selects_a_disagreeing_radius
    (sample : Real) (nonzero : sample ≠ 0) :
    radiusSelectedConditional sample (sample • axis 0) ≠
      constantDriftConditional 1 (0, 0) (radiusProbe sample) (sample • axis 0) := by
  intro agreement
  have moment := congrArg
    (fun law : Measure (Fin 1 → Space) =>
      ∫ values : Fin 1 → Space, ((values 0 1) ^ 2 : Real) ∂law) agreement
  have vanishing : sample ^ 2 = 0 := by
    simpa [radiusSelectedConditional, Kernel.piecewise_apply, constantDriftConditional,
      the_radius_shear_probe_has_the_actual_squared_radius_moment] using moment
  exact nonzero (sq_eq_zero_iff.mp vanishing)

theorem individual_probe_agreement_does_not_give_simultaneous_uncountable_agreement :
    uniformDrift.RegularOn Set.univ ∧ uniformDrift.IncompressibleOn Set.univ ∧
      (∀ radius : Real,
        ConditionalFinitePointLawAt uniformDrift (radiusSelectedConditional radius)
          (0, 0) (radiusProbe radius) ∧
        ∀ᵐ sample ∂uniformAmplitude,
          radiusSelectedConditional radius (sample • axis 0) =
            constantDriftConditional 1 (0, 0) (radiusProbe radius) (sample • axis 0)) ∧
      ¬(∀ᵐ sample ∂uniformAmplitude, ∀ radius : Real,
        radiusSelectedConditional radius (sample • axis 0) =
          constantDriftConditional 1 (0, 0) (radiusProbe radius) (sample • axis 0)) := by
  refine ⟨uniform_drift_is_regular_and_incompressible.1,
    uniform_drift_is_regular_and_incompressible.2, ?_, ?_⟩
  · intro radius
    refine ⟨every_radius_version_reconstructs_its_actual_joint_law radius, ?_⟩
    exact ae_of_ae_map
      (show Measurable (fun sample : Real => sample • axis 0) from by fun_prop).aemeasurable
      (every_radius_version_agrees_almost_everywhere radius)
  · intro simultaneous
    have nonzero : ∀ᵐ sample ∂uniformAmplitude, sample ≠ 0 := by
      rw [ae_iff]
      simp only [not_not, Set.setOf_eq_eq_singleton]
      change (volume.restrict (Set.Icc (-1 / 2 : Real) (1 / 2))) {0} = 0
      rw [Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton _)
    have impossible : ∀ᵐ sample ∂uniformAmplitude, False := by
      filter_upwards [simultaneous, nonzero] with sample agreement distinct
      exact a_nonzero_realized_velocity_selects_a_disagreeing_radius sample distinct
        (agreement sample)
    simpa using ae_iff.mp impossible

end ConditionalAccess

end Countermodels

namespace SourceScaleAudit

/-- Source equations (14), (16), and (17), with the two readings of the
typographically ambiguous time formula (18) kept separate. No missing
equality sign or compatible unit normalization is silently supplied. -/
structure ScaleParameters where
  viscosity : Real
  dissipation : Real
  gradientRms : Real
  lengthScale : Real
  timeScale : Real

def GradientDissipation (parameters : ScaleParameters) : Prop :=
  0 < parameters.viscosity ∧ 0 < parameters.dissipation ∧ 0 < parameters.gradientRms ∧
    parameters.dissipation =
      15 * parameters.viscosity * parameters.gradientRms ^ 2

/-- The inverse-gradient fragment of a possible equality-chain reading,
not the complete literal printed time expression. -/
def InverseGradientScaleFragment (parameters : ScaleParameters) : Prop :=
  parameters.lengthScale = Real.sqrt (parameters.viscosity / parameters.gradientRms) ∧
    parameters.timeScale = 1 / parameters.gradientRms

/-- There is no visible equality sign between 1/a and the root in the
archived Russian equation (18). This retains the juxtaposition as a product. -/
def LiteralProductScaleReading (parameters : ScaleParameters) : Prop :=
  parameters.lengthScale = Real.sqrt (parameters.viscosity / parameters.gradientRms) ∧
    parameters.timeScale =
      (1 / parameters.gradientRms) * Real.sqrt (parameters.viscosity / parameters.dissipation)

/-- A possible missing-equality reading is a different conjunction, not a
proven transcription of the archived typography. -/
def EqualityChainTimeReading (parameters : ScaleParameters) : Prop :=
  parameters.timeScale = 1 / parameters.gradientRms ∧
    parameters.timeScale = Real.sqrt (parameters.viscosity / parameters.dissipation)

noncomputable def transformedViscosity (parameters : ScaleParameters) : Real :=
  parameters.viscosity * parameters.timeScale / parameters.lengthScale ^ 2

noncomputable def transformedDissipation (parameters : ScaleParameters) : Real :=
  parameters.dissipation * parameters.timeScale ^ 3 / parameters.lengthScale ^ 2

def UnitNormalization (parameters : ScaleParameters) : Prop :=
  transformedViscosity parameters = 1 ∧ transformedDissipation parameters = 1

theorem unit_normalization_determines_the_positive_time_scale
    (parameters : ScaleParameters)
    (positive : 0 < parameters.viscosity ∧ 0 < parameters.dissipation ∧
      0 < parameters.lengthScale ∧ 0 < parameters.timeScale)
    (normalized : UnitNormalization parameters) :
    parameters.timeScale = Real.sqrt (parameters.viscosity / parameters.dissipation) := by
  have lengthSquaredNonzero : parameters.lengthScale ^ 2 ≠ 0 :=
    pow_ne_zero 2 positive.2.2.1.ne'
  have viscosityEquality :
      parameters.viscosity * parameters.timeScale = parameters.lengthScale ^ 2 := by
    have equality := (div_eq_iff lengthSquaredNonzero).mp normalized.1
    simpa only [one_mul] using equality
  have dissipationEquality :
      parameters.dissipation * parameters.timeScale ^ 3 = parameters.lengthScale ^ 2 := by
    have equality := (div_eq_iff lengthSquaredNonzero).mp normalized.2
    simpa only [one_mul] using equality
  have cancelled : parameters.dissipation * parameters.timeScale ^ 2 = parameters.viscosity :=
    mul_right_cancel₀ positive.2.2.2.ne' (by
      calc
        _ = parameters.dissipation * parameters.timeScale ^ 3 := by ring
        _ = parameters.lengthScale ^ 2 := dissipationEquality
        _ = parameters.viscosity * parameters.timeScale := viscosityEquality.symm)
  have timeSquared : parameters.timeScale ^ 2 = parameters.viscosity / parameters.dissipation :=
    (eq_div_iff positive.2.1.ne').2 (by simpa only [mul_comm] using cancelled)
  calc
    _ = Real.sqrt (parameters.timeScale ^ 2) := (Real.sqrt_sq positive.2.2.2.le).symm
    _ = _ := congrArg Real.sqrt timeSquared

def inverseGradientControl : ScaleParameters where
  viscosity := 1
  dissipation := 15
  gradientRms := 1
  lengthScale := 1
  timeScale := 1

theorem inverse_gradient_fragment_with_equation_fourteen_does_not_give_unit_dissipation :
    GradientDissipation inverseGradientControl ∧
      InverseGradientScaleFragment inverseGradientControl ∧
        transformedViscosity inverseGradientControl = 1 ∧
          transformedDissipation inverseGradientControl = 15 ∧
            ¬UnitNormalization inverseGradientControl := by
  norm_num [GradientDissipation, InverseGradientScaleFragment, UnitNormalization,
    transformedViscosity, transformedDissipation, inverseGradientControl]

noncomputable def literalProductControl : ScaleParameters where
  viscosity := 1
  dissipation := 15
  gradientRms := 1
  lengthScale := 1
  timeScale := Real.sqrt (1 / 15)

theorem the_literal_product_reading_does_not_give_unit_normalization :
    GradientDissipation literalProductControl ∧
      LiteralProductScaleReading literalProductControl ∧
        transformedViscosity literalProductControl = Real.sqrt (1 / 15) ∧
          transformedDissipation literalProductControl = Real.sqrt (1 / 15) ∧
            ¬UnitNormalization literalProductControl := by
  have squared : (Real.sqrt (1 / 15 : Real)) ^ 2 = 1 / 15 :=
    Real.sq_sqrt (by norm_num)
  have notOne : Real.sqrt (1 / 15 : Real) ≠ 1 := by
    intro equality
    rw [equality] at squared
    norm_num at squared
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [GradientDissipation, literalProductControl]
  · norm_num [LiteralProductScaleReading, literalProductControl]
  · norm_num [transformedViscosity, literalProductControl]
  · change 15 * (Real.sqrt (1 / 15 : Real)) ^ 3 / 1 ^ 2 = Real.sqrt (1 / 15 : Real)
    calc
      _ = 15 * Real.sqrt (1 / 15 : Real) * (Real.sqrt (1 / 15 : Real)) ^ 2 := by ring
      _ = _ := by rw [squared]; ring
  · intro normalized
    apply notOne
    simpa [transformedViscosity, literalProductControl] using normalized.1

theorem dissipation_based_time_rejects_the_inverse_gradient_time_reading
    (viscosity dissipation gradientSquared timeScale : Real)
    (viscosityPositive : 0 < viscosity) (dissipationPositive : 0 < dissipation)
    (gradientFormula : dissipation = 15 * viscosity * gradientSquared)
    (timeFormula : timeScale = Real.sqrt (viscosity / dissipation)) :
    timeScale ≠ 1 / Real.sqrt gradientSquared := by
  have gradientPositive : 0 < gradientSquared := by
    by_contra notPositive
    have nonpositive := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 15 * viscosity by positivity) (le_of_not_gt notPositive)
    linarith [gradientFormula]
  have gradientRootNonzero : Real.sqrt gradientSquared ≠ 0 :=
    (Real.sqrt_pos.2 gradientPositive).ne'
  have timeSquared : timeScale ^ 2 = viscosity / dissipation := by
    rw [timeFormula, Real.sq_sqrt (le_of_lt (div_pos viscosityPositive dissipationPositive))]
  intro inverseIdentity
  have product : timeScale * Real.sqrt gradientSquared = 1 := by
    rw [inverseIdentity, one_div_mul_cancel gradientRootNonzero]
  have squared := congrArg (fun value : Real => value ^ 2) product
  dsimp only at squared
  rw [mul_pow, timeSquared, Real.sq_sqrt gradientPositive.le, one_pow] at squared
  have incompatible : viscosity * gradientSquared = dissipation := by
    have equality : viscosity * gradientSquared = 1 * dissipation :=
      (div_eq_iff dissipationPositive.ne').mp
        (by simpa only [div_mul_eq_mul_div] using squared)
    simpa only [one_mul] using equality
  nlinarith [gradientFormula]

theorem gradient_dissipation_rejects_the_equality_chain_time_reading
    (parameters : ScaleParameters) (gradient : GradientDissipation parameters) :
    ¬EqualityChainTimeReading parameters := by
  intro reading
  have incompatible := dissipation_based_time_rejects_the_inverse_gradient_time_reading
    parameters.viscosity parameters.dissipation (parameters.gradientRms ^ 2)
    parameters.timeScale gradient.1 gradient.2.1 gradient.2.2.2 reading.2
  rw [Real.sqrt_sq gradient.2.2.1.le] at incompatible
  exact incompatible reading.1

/-- The p. 478 text prints U/L. A crossing time is L/U. Their transformation
under a time-unit rescaling is checked separately, without correcting the
printed expression inside an asserted source hypothesis. -/
noncomputable def printedOuterRatio (length velocity : Real) : Real := velocity / length

noncomputable def crossingTime (length velocity : Real) : Real := length / velocity

def TransformsAsTimeInTheSelectedUnitChange (quantity : Real → Real → Real) : Prop :=
  quantity 4 (2 / 2) = 2 * quantity 4 2

theorem the_printed_outer_ratio_is_not_the_crossing_time :
    TransformsAsTimeInTheSelectedUnitChange crossingTime ∧
      crossingTime 4 2 = 2 ∧ 2 * crossingTime 4 2 = 4 ∧
        ¬TransformsAsTimeInTheSelectedUnitChange printedOuterRatio := by
  norm_num [TransformsAsTimeInTheSelectedUnitChange, crossingTime, printedOuterRatio]
  change (4 : Real) = 2 * 2 ∧ (2 : Real) = 2 ∧ (2 : Real) * 2 = 4 ∧ (1 : Real) / 4 ≠ 1
  norm_num

end SourceScaleAudit

namespace ScaleRegimes

open Filter

/-- The source's whole-flow scales, not independently assigned Reynolds data. -/
structure OuterScales where
  length : Real
  speed : Real
  viscosity : Real

namespace OuterScales

def Positive (scales : OuterScales) : Prop :=
  0 < scales.length ∧ 0 < scales.speed ∧ 0 < scales.viscosity

noncomputable def reynolds (scales : OuterScales) : Real :=
  scales.length * scales.speed / scales.viscosity

end OuterScales

/-- The archived U/L expression and a stated crossing-time correction are
different readings. Selecting the second is not a literal transcription. -/
inductive OuterTimeReading where
  | literalPrintedRatio
  | explicitCrossingTimeCorrection
deriving DecidableEq, Repr

noncomputable def comparisonTime (reading : OuterTimeReading) (scales : OuterScales) : Real :=
  match reading with
  | .literalPrintedRatio => SourceScaleAudit.printedOuterRatio scales.length scales.speed
  | .explicitCrossingTimeCorrection => SourceScaleAudit.crossingTime scales.length scales.speed

/-- Quantitative choices used to instantiate "sufficiently large", "small",
and "away". The paper predicts none of these numerical tolerances. -/
structure LocalityControls where
  reynoldsCutoff : Real
  spatialFraction : Real
  temporalFraction : Real
  spatialMargin : Real
  temporalMargin : Real

def SpatiallySmall (fraction length : Real) (region : Set Event) : Prop :=
  0 < length ∧ 0 < fraction ∧ fraction < 1 ∧
    ∀ first ∈ region, ∀ second ∈ region,
      dist first.1 second.1 ≤ fraction * length

def TemporallySmall (fraction duration : Real) (region : Set Event) : Prop :=
  0 < duration ∧ 0 < fraction ∧ fraction < 1 ∧
    ∀ first ∈ region, ∀ second ∈ region,
      |first.2 - second.2| ≤ fraction * duration

/-- Spatial and temporal margins are separate, so the geometry does not
silently add distances with different physical dimensions. -/
def spacetimeTube (spatialMargin temporalMargin : Real) (region : Set Event) : Set Event :=
  {point | ∃ center ∈ region, dist point.1 center.1 < spatialMargin ∧
    |point.2 - center.2| < temporalMargin}

/-- Local regularity means the actual derivatives and locally bounded
second moments retained in section 1, not a global Navier-Stokes theorem. -/
def RegularAt (field : RandomField) (point : Event) : Prop :=
  ∃ neighborhood : Set Event, IsOpen neighborhood ∧ point ∈ neighborhood ∧
    field.RegularOn neighborhood

theorem a_positive_tube_contains_the_region
    (region : Set Event) (spatialMargin temporalMargin : Real)
    (spatial : 0 < spatialMargin) (temporal : 0 < temporalMargin) :
    region ⊆ spacetimeTube spatialMargin temporalMargin region := by
  intro point belongs
  exact ⟨point, belongs, by simpa using spatial, by simpa using temporal⟩

theorem a_regular_open_neighborhood_is_pointwise_regular
    (field : RandomField) (region : Set Event)
    (openRegion : IsOpen region) (regular : field.RegularOn region) :
    region ⊆ {point | RegularAt field point} := by
  intro point belongs
  exact ⟨region, openRegion, belongs, regular⟩

noncomputable def viscousLength (viscosity dissipation : Real) : Real :=
  Real.rpow viscosity (3 / 4 : Real) / Real.rpow dissipation (1 / 4 : Real)

theorem viscous_length_is_positive (viscosity dissipation : Real)
    (nuPositive : 0 < viscosity) (epsPositive : 0 < dissipation) :
    0 < viscousLength viscosity dissipation :=
  div_pos (Real.rpow_pos_of_pos nuPositive _) (Real.rpow_pos_of_pos epsPositive _)

theorem physical_two_thirds_normalization_factorizes
    (viscosity dissipation separation : Real)
    (nuPositive : 0 < viscosity) (epsPositive : 0 < dissipation)
    (separationPositive : 0 < separation) :
    Real.sqrt (viscosity * dissipation) *
        Real.rpow (separation / viscousLength viscosity dissipation) (2 / 3 : Real) =
      Real.rpow dissipation (2 / 3 : Real) * Real.rpow separation (2 / 3 : Real) := by
  have lengthPower :
      Real.rpow (viscousLength viscosity dissipation) (2 / 3 : Real) =
        Real.rpow viscosity (1 / 2 : Real) / Real.rpow dissipation (1 / 6 : Real) := by
    simp only [viscousLength, Real.rpow_eq_pow]
    rw [Real.div_rpow
      (Real.rpow_nonneg nuPositive.le _) (Real.rpow_nonneg epsPositive.le _),
      ← Real.rpow_mul nuPositive.le, ← Real.rpow_mul epsPositive.le]
    norm_num
  have dissipationPower :
      Real.rpow dissipation (1 / 2 : Real) * Real.rpow dissipation (1 / 6 : Real) =
        Real.rpow dissipation (2 / 3 : Real) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_add epsPositive]
    norm_num
  simp only [Real.rpow_eq_pow] at lengthPower dissipationPower ⊢
  rw [Real.sqrt_eq_rpow, Real.mul_rpow nuPositive.le epsPositive.le,
    Real.div_rpow separationPositive.le
      (viscous_length_is_positive _ _ nuPositive epsPositive).le, lengthPower]
  calc
    _ = (Real.rpow dissipation (1 / 2 : Real) *
          Real.rpow dissipation (1 / 6 : Real)) *
        Real.rpow separation (2 / 3 : Real) := by
      simp only [Real.rpow_eq_pow]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos nuPositive (1 / 2 : Real)),
        ne_of_gt (Real.rpow_pos_of_pos epsPositive (1 / 6 : Real))]
    _ = _ := by simp only [Real.rpow_eq_pow, dissipationPower]

/-- A selected family of retained increment ensembles. Its moments are
integrals of the actual fields; neither a moment table nor a claimed limit
is a field. The family itself is an explicit formalization choice. -/
structure InertialPath where
  incrementsAt : Nat -> RandomField.{u}
  localOffsetsAt : Nat -> Set Space
  viscosityAt : Nat -> Real
  dissipationAt : Nat -> Real
  outerLengthAt : Nat -> Real
  outerSpeedAt : Nat -> Real
  separationAt : Nat -> Real

namespace InertialPath

noncomputable def viscousLengthAt (path : InertialPath) (index : Nat) : Real :=
  viscousLength (path.viscosityAt index) (path.dissipationAt index)

noncomputable def reynoldsAt (path : InertialPath) (index : Nat) : Real :=
  path.outerLengthAt index * path.outerSpeedAt index / path.viscosityAt index

noncomputable def relativeSeparationAt (path : InertialPath) (index : Nat) : Real :=
  path.separationAt index / path.viscousLengthAt index

noncomputable def longitudinalAt (path : InertialPath) (index : Nat) : Real :=
  (path.incrementsAt index).longitudinalMoment (path.separationAt index)

noncomputable def transverseAt (path : InertialPath) (index : Nat) : Real :=
  (path.incrementsAt index).transverseMoment (path.separationAt index)

noncomputable def physicalNormalizerAt (path : InertialPath) (index : Nat) : Real :=
  Real.rpow (path.dissipationAt index) (2 / 3 : Real) *
    Real.rpow (path.separationAt index) (2 / 3 : Real)

def PositiveScalesAt (path : InertialPath) (index : Nat) : Prop :=
  0 < path.viscosityAt index ∧ 0 < path.dissipationAt index ∧
    0 < path.outerLengthAt index ∧ 0 < path.outerSpeedAt index ∧ 0 < path.separationAt index

def AdmissibleMemberAt (path : InertialPath) (index : Nat) : Prop :=
  path.PositiveScalesAt index ∧
    IsProbabilityMeasure (path.incrementsAt index).law ∧
    (path.incrementsAt index).JointlyMeasurable ∧
      MemLp (fun sample => (path.incrementsAt index).value sample
        (path.separationAt index • axis 0, 0) 0) 2 (path.incrementsAt index).law ∧
      MemLp (fun sample => (path.incrementsAt index).value sample
        (path.separationAt index • axis 0, 0) 1) 2 (path.incrementsAt index).law ∧
      (∀ᵐ sample ∂(path.incrementsAt index).law,
        (path.incrementsAt index).value sample (0, 0) = 0) ∧
      (path.incrementsAt index).firstMoment (path.separationAt index • axis 0, 0) 0 = 0 ∧
      (path.incrementsAt index).firstMoment (path.separationAt index • axis 0, 0) 1 = 0 ∧
      (∀ component direction : Fin 3,
        (∀ᵐ sample ∂(path.incrementsAt index).law,
          DifferentiableAt Real (fun displacement : Real =>
            (path.incrementsAt index).value sample (displacement • axis direction, 0)
              component) 0) ∧
        MemLp (fun sample => (path.incrementsAt index).gradientComponent sample
          (0, 0) component direction) 2 (path.incrementsAt index).law) ∧
      path.dissipationAt index =
        (path.incrementsAt index).strainDissipation (path.viscosityAt index) ∧
      (∀ offset ∈ path.localOffsetsAt index, ‖offset‖ < path.outerLengthAt index) ∧
      path.separationAt index • axis 0 ∈ path.localOffsetsAt index

/-- Both inertial scale separations hold along one family of actual
observations. Large Reynolds number is retained separately, not used to
invent a dissipation/outer-scale relation. -/
def PhysicalWindow (path : InertialPath) : Prop :=
  (∀ index, path.AdmissibleMemberAt index) ∧
    Tendsto path.reynoldsAt atTop atTop ∧
      Tendsto path.relativeSeparationAt atTop atTop ∧
        Tendsto (fun index => path.separationAt index / path.outerLengthAt index)
          atTop (nhds 0)

def NormalizedMomentAt (path : InertialPath) (beta : Real -> Real) (index : Nat) : Prop :=
  path.longitudinalAt index =
    Real.sqrt (path.viscosityAt index * path.dissipationAt index) *
      beta (path.relativeSeparationAt index)

def PositiveTwoThirdsLimit (path : InertialPath) (coefficient : Real) : Prop :=
  0 < coefficient ∧
    Tendsto (fun index => path.longitudinalAt index / path.physicalNormalizerAt index)
      atTop (nhds coefficient)

theorem a_zero_coefficient_is_not_a_nontrivial_leading_law (path : InertialPath) :
    ¬path.PositiveTwoThirdsLimit 0 := by
  intro leading
  exact (lt_irrefl (0 : Real)) leading.1

def RadialCalculationAlong (path : InertialPath) : Prop :=
  ∀ index, DifferentiableAt Real (path.incrementsAt index).longitudinalMoment
      (path.separationAt index) ∧
    path.separationAt index *
        deriv (path.incrementsAt index).longitudinalMoment (path.separationAt index) =
      2 * (path.transverseAt index - path.longitudinalAt index)

/-- This differentiated asymptotic is a separate calculation/regularity
obligation. Value asymptotics alone do not imply it. -/
def DifferentiatedTwoThirdsLimit (path : InertialPath) : Prop :=
  Tendsto (fun index =>
    path.separationAt index *
      deriv (path.incrementsAt index).longitudinalMoment (path.separationAt index) /
        path.longitudinalAt index) atTop (nhds (2 / 3 : Real))

theorem physical_normalizer_is_positive (path : InertialPath) (index : Nat)
    (scales : path.PositiveScalesAt index) : 0 < path.physicalNormalizerAt index :=
  mul_pos (Real.rpow_pos_of_pos scales.2.1 _) (Real.rpow_pos_of_pos scales.2.2.2.2 _)

theorem normalized_actual_moment_has_the_dimensionless_quotient
    (path : InertialPath) (beta : Real -> Real) (index : Nat)
    (scales : path.PositiveScalesAt index)
    (normalization : path.NormalizedMomentAt beta index) :
    path.longitudinalAt index / path.physicalNormalizerAt index =
      beta (path.relativeSeparationAt index) /
        Real.rpow (path.relativeSeparationAt index) (2 / 3 : Real) := by
  have factorization := physical_two_thirds_normalization_factorizes
    (path.viscosityAt index) (path.dissipationAt index) (path.separationAt index)
      scales.1 scales.2.1 scales.2.2.2.2
  change Real.sqrt (path.viscosityAt index * path.dissipationAt index) *
      Real.rpow (path.relativeSeparationAt index) (2 / 3 : Real) =
        path.physicalNormalizerAt index at factorization
  rw [normalization, ← factorization]
  exact mul_div_mul_left _ _
    (ne_of_gt (Real.sqrt_pos.2 (mul_pos scales.1 scales.2.1)))

theorem dimensionless_limit_transfers_along_the_physical_window
    (path : InertialPath) (beta : Real -> Real) (coefficient : Real)
    (window : path.PhysicalWindow)
    (normalization : ∀ index, path.NormalizedMomentAt beta index)
    (leading : 0 < coefficient ∧
      Tendsto (fun separation => beta separation / Real.rpow separation (2 / 3 : Real))
        atTop (nhds coefficient)) : path.PositiveTwoThirdsLimit coefficient := by
  refine ⟨leading.1, ?_⟩
  have quotients : (fun index => path.longitudinalAt index / path.physicalNormalizerAt index) =
      (fun index => beta (path.relativeSeparationAt index) /
        Real.rpow (path.relativeSeparationAt index) (2 / 3 : Real)) := by
    funext index
    exact path.normalized_actual_moment_has_the_dimensionless_quotient beta index
      (window.1 index).1 (normalization index)
  rw [quotients]
  exact leading.2.comp window.2.2.1

theorem a_positive_leading_limit_has_eventually_positive_actual_variance
    (path : InertialPath) (coefficient : Real)
    (window : path.PhysicalWindow) (leading : path.PositiveTwoThirdsLimit coefficient) :
    ∀ᶠ index in atTop, 0 < path.longitudinalAt index := by
  have quotientsPositive := leading.2.eventually (eventually_gt_nhds leading.1)
  filter_upwards [quotientsPositive] with index positive
  have normalizerPositive := path.physical_normalizer_is_positive index (window.1 index).1
  have productPositive := mul_pos positive normalizerPositive
  simpa only [div_mul_cancel₀ _ (ne_of_gt normalizerPositive)] using productPositive

theorem differentiated_scaling_and_radial_identity_give_the_transverse_ratio
    (path : InertialPath) (coefficient : Real)
    (window : path.PhysicalWindow) (leading : path.PositiveTwoThirdsLimit coefficient)
    (radial : path.RadialCalculationAlong) (differentiated : path.DifferentiatedTwoThirdsLimit) :
    Tendsto (fun index => path.transverseAt index / path.longitudinalAt index)
      atTop (nhds (4 / 3 : Real)) := by
  have derived : Tendsto (fun index => 1 +
      (path.separationAt index *
        deriv (path.incrementsAt index).longitudinalMoment (path.separationAt index) /
          path.longitudinalAt index) / 2) atTop (nhds (4 / 3 : Real)) := by
    convert (tendsto_const_nhds.add (differentiated.div_const 2)) using 1
    norm_num
  apply derived.congr'
  filter_upwards [path.a_positive_leading_limit_has_eventually_positive_actual_variance
    coefficient window leading] with index positive
  field_simp [ne_of_gt positive]
  nlinarith [(radial index).2]

theorem fixed_outer_scale_cannot_accommodate_unbounded_inertial_separation
    (separation : Nat -> Real) (outerLength : Real) (positive : 0 < outerLength)
    (unbounded : Tendsto separation atTop atTop) :
    ¬Tendsto (fun index => separation index / outerLength) atTop (nhds 0) :=
  not_tendsto_nhds_of_tendsto_atTop (unbounded.atTop_div_const positive) 0

end InertialPath

namespace Countermodels

open VelocityIncrements.Countermodels

/-- A smooth solenoidal finite-ensemble control, not a locally isotropic
turbulent solution. The polynomial fixes its value and slope at r=1 while
allowing the actual strain and the Reynolds number to vary. -/
noncomputable def cubicProfile (slope radius : Real) : Real :=
  slope * radius + (3 - 2 * slope) * radius ^ 2 + (slope - 2) * radius ^ 3

noncomputable def cubicSlope (slope radius : Real) : Real :=
  slope + 2 * (3 - 2 * slope) * radius + 3 * (slope - 2) * radius ^ 2

theorem cubic_profile_has_its_actual_derivative (slope radius : Real) :
    HasDerivAt (cubicProfile slope) (cubicSlope slope radius) radius := by
  convert (((hasDerivAt_id radius).const_mul slope).add
    (((hasDerivAt_id radius).pow 2).const_mul (3 - 2 * slope))).add
      (((hasDerivAt_id radius).pow 3).const_mul (slope - 2)) using 1
  dsimp [cubicSlope]
  ring

theorem cubic_profile_has_fixed_value_and_zero_selected_slope (slope : Real) :
    cubicProfile slope 0 = 0 ∧ cubicSlope slope 0 = slope ∧
      cubicProfile slope 1 = 1 ∧ cubicSlope slope 1 = 0 := by
  dsimp [cubicProfile, cubicSlope]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

noncomputable def polynomialIncrement (slope : Real) : RandomField where
  Sample := Real
  sampleMeasurable := inferInstance
  law := signLaw
  value := fun sample point =>
    (sample * cubicProfile slope (point.1 0 + point.1 1)) • (axis 0 - axis 1)

theorem polynomial_increment_is_jointly_measurable (slope : Real) :
    (polynomialIncrement slope).JointlyMeasurable := by
  change Measurable (fun pair : Real × Event =>
    (pair.1 * cubicProfile slope (pair.2.1 0 + pair.2.1 1)) • (axis 0 - axis 1))
  unfold cubicProfile
  fun_prop

theorem polynomial_increment_has_actual_partials (slope sample : Real) (point : Event)
    (component direction : Fin 3) :
    HasDerivAt (fun displacement : Real => (polynomialIncrement slope).value sample
      (point.1 + displacement • axis direction, point.2) component)
      (sample * cubicSlope slope (point.1 0 + point.1 1) *
        (axis direction 0 + axis direction 1) * (axis 0 component - axis 1 component)) 0 := by
  have firstCoordinate := ((hasDerivAt_id (0 : Real)).mul_const
    (axis direction 0)).const_add (point.1 0)
  have secondCoordinate := ((hasDerivAt_id (0 : Real)).mul_const
    (axis direction 1)).const_add (point.1 1)
  have coordinates := firstCoordinate.add secondCoordinate
  have profile := (cubic_profile_has_its_actual_derivative slope
    ((point.1 0 + 0 * axis direction 0) + (point.1 1 + 0 * axis direction 1))).comp
      (0 : Real) coordinates
  change HasDerivAt (fun displacement : Real =>
    (sample * cubicProfile slope ((point.1 0 + displacement * axis direction 0) +
      (point.1 1 + displacement * axis direction 1))) *
        (axis 0 component - axis 1 component)) _ 0
  simpa only [Function.comp_def, Pi.add_apply, id_eq, zero_mul, add_zero, one_mul, mul_assoc]
    using (profile.const_mul sample).mul_const (axis 0 component - axis 1 component)

theorem polynomial_increment_gradients_are_computed (slope sample : Real) (point : Event)
    (component direction : Fin 3) :
    (polynomialIncrement slope).gradientComponent sample point component direction =
      sample * cubicSlope slope (point.1 0 + point.1 1) *
        (axis direction 0 + axis direction 1) * (axis 0 component - axis 1 component) :=
  (polynomial_increment_has_actual_partials slope sample point component direction).deriv

theorem polynomial_increment_is_incompressible (slope : Real) :
    (polynomialIncrement slope).IncompressibleOn Set.univ := by
  intro point _
  filter_upwards [] with sample
  simp only [polynomial_increment_gradients_are_computed, Fin.sum_univ_three]
  norm_num [axis, EuclideanSpace.single_apply,
    show (0 : Fin 3) ≠ 2 from by decide, show (1 : Fin 3) ≠ 2 from by decide,
    show (2 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 1 from by decide]

theorem polynomial_increment_is_centered (slope : Real) (point : Event) (component : Fin 3) :
    (polynomialIncrement slope).firstMoment point component = 0 := by
  change (∫ sample : Real,
    (sample * cubicProfile slope (point.1 0 + point.1 1)) *
      (axis 0 component - axis 1 component) ∂signLaw) = 0
  rw [signLaw_integral]
  ring

theorem polynomial_increment_joint_moment_is_computed (slope : Real)
    (first second : Event) (firstComponent secondComponent : Fin 3) :
    (polynomialIncrement slope).secondMoment first second firstComponent secondComponent =
      cubicProfile slope (first.1 0 + first.1 1) *
        cubicProfile slope (second.1 0 + second.1 1) *
        (axis 0 firstComponent - axis 1 firstComponent) *
        (axis 0 secondComponent - axis 1 secondComponent) := by
  change (∫ sample : Real,
    (sample * cubicProfile slope (first.1 0 + first.1 1)) *
      (axis 0 firstComponent - axis 1 firstComponent) *
    ((sample * cubicProfile slope (second.1 0 + second.1 1)) *
      (axis 0 secondComponent - axis 1 secondComponent)) ∂signLaw) = _
  rw [signLaw_integral]
  ring

theorem polynomial_increment_moments_are_computed (slope radius : Real) :
    (polynomialIncrement slope).longitudinalMoment radius = (cubicProfile slope radius) ^ 2 ∧
      (polynomialIncrement slope).transverseMoment radius = (cubicProfile slope radius) ^ 2 := by
  constructor <;>
    simp only [RandomField.longitudinalMoment, RandomField.transverseMoment,
      polynomial_increment_joint_moment_is_computed, PiLp.smul_apply, smul_eq_mul] <;>
    norm_num [axis, EuclideanSpace.single_apply] <;> ring

theorem polynomial_increment_has_an_actual_radial_derivative (slope radius : Real) :
    HasDerivAt (polynomialIncrement slope).longitudinalMoment
      (2 * cubicProfile slope radius * cubicSlope slope radius) radius := by
  have profiles : (polynomialIncrement slope).longitudinalMoment =
      fun separation => (cubicProfile slope separation) ^ 2 := by
    funext separation
    exact (polynomial_increment_moments_are_computed slope separation).1
  rw [profiles]
  simpa using (cubic_profile_has_its_actual_derivative slope radius).pow 2

theorem polynomial_increment_strain_is_computed (slope viscosity : Real) :
    (polynomialIncrement slope).strainDissipation viscosity = 4 * viscosity * slope ^ 2 := by
  have strainIntegral (first second : Fin 3) :
      (∫ sample, ((polynomialIncrement slope).gradientComponent sample (0, 0) first second +
        (polynomialIncrement slope).gradientComponent sample (0, 0) second first) ^ 2
          ∂(polynomialIncrement slope).law) =
        (slope * ((axis second 0 + axis second 1) * (axis 0 first - axis 1 first) +
          (axis first 0 + axis first 1) * (axis 0 second - axis 1 second))) ^ 2 := by
    simp only [polynomial_increment_gradients_are_computed, PiLp.zero_apply, zero_add]
    change (∫ sample : Real,
      (sample * cubicSlope slope 0 * (axis second 0 + axis second 1) *
          (axis 0 first - axis 1 first) +
        sample * cubicSlope slope 0 * (axis first 0 + axis first 1) *
          (axis 0 second - axis 1 second)) ^ 2 ∂signLaw) = _
    rw [signLaw_integral]
    simp only [cubicSlope, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    ring
  simp only [RandomField.strainDissipation, strainIntegral, Fin.sum_univ_three]
  simp [axis, EuclideanSpace.single_apply,
    show (0 : Fin 3) ≠ 2 from by decide, show (1 : Fin 3) ≠ 2 from by decide,
    show (2 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 1 from by decide]
  ring

noncomputable def growingSlope (index : Nat) : Real := (index : Real) + 4

theorem growing_slope_is_positive (index : Nat) : 0 < growingSlope index := by
  unfold growingSlope
  positivity

theorem growing_slope_tends_to_infinity : Tendsto growingSlope atTop atTop := by
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

noncomputable def polynomialPath : InertialPath where
  incrementsAt := fun index => polynomialIncrement (growingSlope index)
  localOffsetsAt := fun _ => Metric.ball 0 2
  viscosityAt := fun index => 1 / (4 * growingSlope index ^ 2)
  dissipationAt := fun _ => 1
  outerLengthAt := growingSlope
  outerSpeedAt := fun _ => 1
  separationAt := fun _ => 1

theorem polynomial_path_has_positive_physical_scales (index : Nat) :
    polynomialPath.PositiveScalesAt index := by
  have positive := growing_slope_is_positive index
  refine ⟨?_, by norm_num [polynomialPath], positive,
    by norm_num [polynomialPath], by norm_num [polynomialPath]⟩
  change 0 < 1 / (4 * growingSlope index ^ 2)
  positivity

theorem polynomial_path_has_admissible_members (index : Nat) :
    polynomialPath.AdmissibleMemberAt index := by
  refine ⟨polynomial_path_has_positive_physical_scales index,
    signLaw_isProbabilityMeasure, polynomial_increment_is_jointly_measurable _,
    signLaw_memLp_two _, signLaw_memLp_two _, ?_,
    polynomial_increment_is_centered _ _ _, polynomial_increment_is_centered _ _ _, ?_, ?_, ?_, ?_⟩
  · filter_upwards [] with sample
    simp [polynomialPath, polynomialIncrement, cubicProfile]
  · intro component direction
    constructor
    · filter_upwards [] with sample
      simpa using (polynomial_increment_has_actual_partials (growingSlope index)
        sample (0, 0) component direction).differentiableAt
    · exact signLaw_memLp_two _
  · change 1 = (polynomialIncrement (growingSlope index)).strainDissipation
      (1 / (4 * growingSlope index ^ 2))
    rw [polynomial_increment_strain_is_computed]
    field_simp [ne_of_gt (growing_slope_is_positive index)]
  · intro offset belongs
    have small : ‖offset‖ < 2 := by simpa [polynomialPath, Metric.mem_ball, dist_zero_right] using belongs
    change ‖offset‖ < growingSlope index
    have indexNonnegative : 0 ≤ (index : Real) := Nat.cast_nonneg index
    dsimp [growingSlope]
    linarith
  · simp [polynomialPath, Metric.mem_ball, dist_zero_right, axis, EuclideanSpace.norm_single]

theorem polynomial_path_reynolds_is_computed (index : Nat) :
    polynomialPath.reynoldsAt index = 4 * growingSlope index ^ 3 := by
  change growingSlope index * 1 / (1 / (4 * growingSlope index ^ 2)) = 4 * growingSlope index ^ 3
  field_simp [ne_of_gt (growing_slope_is_positive index)]

theorem polynomial_path_relative_separation_is_computed (index : Nat) :
    polynomialPath.relativeSeparationAt index =
      Real.rpow (4 * growingSlope index ^ 2) (3 / 4 : Real) := by
  simp only [InertialPath.relativeSeparationAt, InertialPath.viscousLengthAt,
    polynomialPath, viscousLength, Real.rpow_eq_pow, Real.one_rpow, div_one, one_div]
  rw [Real.inv_rpow (by positivity), inv_inv]

theorem polynomial_path_retains_both_inertial_scale_separations :
    polynomialPath.PhysicalWindow := by
  refine ⟨polynomial_path_has_admissible_members, ?_, ?_, ?_⟩
  · have reynolds : polynomialPath.reynoldsAt = fun index => 4 * growingSlope index ^ 3 :=
      funext polynomial_path_reynolds_is_computed
    rw [reynolds]
    exact ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
      growing_slope_tends_to_infinity).const_mul_atTop (by norm_num)
  · have relative : polynomialPath.relativeSeparationAt =
        fun index => Real.rpow (4 * growingSlope index ^ 2) (3 / 4 : Real) :=
      funext polynomial_path_relative_separation_is_computed
    rw [relative]
    exact (tendsto_rpow_atTop (by norm_num : (0 : Real) < 3 / 4)).comp
      (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        growing_slope_tends_to_infinity).const_mul_atTop (by norm_num))
  · simpa [polynomialPath, one_div] using growing_slope_tends_to_infinity.inv_tendsto_atTop

theorem polynomial_path_selected_moments_and_derivative (index : Nat) :
    polynomialPath.longitudinalAt index = 1 ∧ polynomialPath.transverseAt index = 1 ∧
      deriv (polynomialPath.incrementsAt index).longitudinalMoment
        (polynomialPath.separationAt index) = 0 := by
  have fixed := cubic_profile_has_fixed_value_and_zero_selected_slope (growingSlope index)
  change (polynomialIncrement (growingSlope index)).longitudinalMoment 1 = 1 ∧
    (polynomialIncrement (growingSlope index)).transverseMoment 1 = 1 ∧
    deriv (polynomialIncrement (growingSlope index)).longitudinalMoment 1 = 0
  refine ⟨?_, ?_, ?_⟩
  · rw [(polynomial_increment_moments_are_computed _ _).1, fixed.2.2.1]
    norm_num
  · rw [(polynomial_increment_moments_are_computed _ _).2, fixed.2.2.1]
    norm_num
  · simpa only [fixed.2.2.1, fixed.2.2.2, mul_zero] using
      (polynomial_increment_has_an_actual_radial_derivative (growingSlope index) 1).deriv

theorem the_pure_dimensionless_power_has_positive_leading_limit :
    0 < (1 : Real) ∧ Tendsto
      (fun separation : Real => Real.rpow separation (2 / 3 : Real) /
        Real.rpow separation (2 / 3 : Real)) atTop (nhds 1) := by
  refine ⟨by norm_num, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with separation positive
  exact (div_self (ne_of_gt (Real.rpow_pos_of_pos positive (2 / 3 : Real)))).symm

theorem polynomial_path_obeys_selected_moment_normalization (index : Nat) :
    polynomialPath.NormalizedMomentAt (fun separation => Real.rpow separation (2 / 3 : Real))
      index := by
  have scales := polynomial_path_has_positive_physical_scales index
  have normalization := physical_two_thirds_normalization_factorizes
    (polynomialPath.viscosityAt index) (polynomialPath.dissipationAt index)
    (polynomialPath.separationAt index) scales.1 scales.2.1 scales.2.2.2.2
  change Real.sqrt (polynomialPath.viscosityAt index * polynomialPath.dissipationAt index) *
    Real.rpow (polynomialPath.relativeSeparationAt index) (2 / 3 : Real) =
      polynomialPath.physicalNormalizerAt index at normalization
  have normalizer : polynomialPath.physicalNormalizerAt index = 1 := by
    simp [InertialPath.physicalNormalizerAt, polynomialPath, Real.rpow_eq_pow]
  change polynomialPath.longitudinalAt index = _
  rw [(polynomial_path_selected_moments_and_derivative index).1]
  exact normalizer.symm.trans normalization.symm

theorem polynomial_path_has_a_positive_two_thirds_limit :
    polynomialPath.PositiveTwoThirdsLimit 1 :=
  polynomialPath.dimensionless_limit_transfers_along_the_physical_window
    (fun separation => Real.rpow separation (2 / 3 : Real)) 1
    polynomial_path_retains_both_inertial_scale_separations
    polynomial_path_obeys_selected_moment_normalization
    the_pure_dimensionless_power_has_positive_leading_limit

theorem polynomial_path_has_the_selected_radial_identity : polynomialPath.RadialCalculationAlong := by
  intro index
  refine ⟨(polynomial_increment_has_an_actual_radial_derivative (growingSlope index) 1).differentiableAt,
    ?_⟩
  obtain ⟨longitudinal, transverse, derivative⟩ := polynomial_path_selected_moments_and_derivative index
  rw [longitudinal, transverse, derivative]
  ring

theorem a_physical_value_asymptotic_does_not_supply_its_derivative_asymptotic :
    polynomialPath.PhysicalWindow ∧ polynomialPath.PositiveTwoThirdsLimit 1 ∧
      polynomialPath.RadialCalculationAlong ∧ ¬polynomialPath.DifferentiatedTwoThirdsLimit := by
  refine ⟨polynomial_path_retains_both_inertial_scale_separations,
    polynomial_path_has_a_positive_two_thirds_limit, polynomial_path_has_the_selected_radial_identity, ?_⟩
  have actualLimit : Tendsto (fun index => polynomialPath.separationAt index *
      deriv (polynomialPath.incrementsAt index).longitudinalMoment (polynomialPath.separationAt index) /
        polynomialPath.longitudinalAt index) atTop (nhds (0 : Real)) := by
    convert (tendsto_const_nhds : Tendsto (fun _ : Nat => (0 : Real)) atTop (nhds 0)) using 1
    funext index
    rw [(polynomial_path_selected_moments_and_derivative index).2.2]
    simp
  intro claimed
  have incompatible := tendsto_nhds_unique actualLimit claimed
  norm_num at incompatible

theorem the_value_limit_and_selected_radial_identity_do_not_supply_the_four_thirds_ratio :
    polynomialPath.PhysicalWindow ∧ polynomialPath.PositiveTwoThirdsLimit 1 ∧
      polynomialPath.RadialCalculationAlong ∧
      ¬Tendsto (fun index => polynomialPath.transverseAt index / polynomialPath.longitudinalAt index)
        atTop (nhds (4 / 3 : Real)) := by
  refine ⟨polynomial_path_retains_both_inertial_scale_separations,
    polynomial_path_has_a_positive_two_thirds_limit, polynomial_path_has_the_selected_radial_identity, ?_⟩
  have actualLimit : Tendsto (fun index => polynomialPath.transverseAt index /
      polynomialPath.longitudinalAt index) atTop (nhds (1 : Real)) := by
    convert (tendsto_const_nhds : Tendsto (fun _ : Nat => (1 : Real)) atTop (nhds 1)) using 1
    funext index
    obtain ⟨longitudinal, transverse, _⟩ := polynomial_path_selected_moments_and_derivative index
    rw [longitudinal, transverse]
    norm_num
  intro claimed
  have incompatible := tendsto_nhds_unique actualLimit claimed
  norm_num at incompatible

theorem polynomial_increment_is_not_an_isotropic_covariance (slope : Real) :
    ¬(polynomialIncrement slope).IsotropicTensorOn (Metric.ball 0 2) := by
  intro isotropic
  have axisNorm : ‖axis 0‖ = 1 := by simp [axis, EuclideanSpace.norm_single]
  have axisNonzero : axis 0 ≠ 0 := by
    intro zero
    rw [zero, norm_zero] at axisNorm
    norm_num at axisNorm
  have cross := isotropic (axis 0)
    (by simp [Metric.mem_ball, dist_zero_right, axisNorm]) axisNonzero 0 1
  rw [polynomial_increment_joint_moment_is_computed] at cross
  norm_num [axis, EuclideanSpace.single_apply, EuclideanSpace.norm_single,
    (cubic_profile_has_fixed_value_and_zero_selected_slope slope).2.2.1] at cross

theorem arbitrarily_large_reynolds_and_actual_incompressibility_do_not_supply_isotropy :
    polynomialPath.PhysicalWindow ∧
      (∀ index, (polynomialPath.incrementsAt index).IncompressibleOn Set.univ) ∧
      ¬(∀ index, (polynomialPath.incrementsAt index).IsotropicTensorOn
        (polynomialPath.localOffsetsAt index)) := by
  refine ⟨polynomial_path_retains_both_inertial_scale_separations,
    fun index => polynomial_increment_is_incompressible (growingSlope index), ?_⟩
  intro isotropic
  exact polynomial_increment_is_not_an_isotropic_covariance (growingSlope 0) (isotropic 0)

theorem fixed_outer_length_rejects_the_unbounded_physical_separation_reading :
    Tendsto growingSlope atTop atTop ∧
      ¬Tendsto (fun index => growingSlope index / 4) atTop (nhds (0 : Real)) :=
  ⟨growing_slope_tends_to_infinity,
    InertialPath.fixed_outer_scale_cannot_accommodate_unbounded_inertial_separation
      growingSlope 4 (by norm_num) growing_slope_tends_to_infinity⟩

noncomputable def nearBoundaryCenter : Space := (15 / 8 : Real) • axis 0

def nearBoundaryPatch : Set Event :=
  {point | dist point.1 nearBoundaryCenter < 1 / 32 ∧ |point.2| < 1 / 32}

def finiteSpatialFlow : Set Event := {point | ‖point.1‖ < 2}

theorem the_open_near_boundary_patch_is_spatially_and_temporally_small :
    nearBoundaryPatch.Nonempty ∧ SpatiallySmall (1 / 8) 4 nearBoundaryPatch ∧
      TemporallySmall (1 / 8) 1 nearBoundaryPatch := by
  refine ⟨⟨(nearBoundaryCenter, 0), by norm_num [nearBoundaryPatch]⟩,
    ⟨by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · intro first firstIn second secondIn
    have triangle := dist_triangle first.1 nearBoundaryCenter second.1
    rw [dist_comm nearBoundaryCenter] at triangle
    dsimp [nearBoundaryPatch] at firstIn secondIn
    linarith [firstIn.1, secondIn.1]
  · intro first firstIn second secondIn
    have triangle := abs_sub first.2 second.2
    dsimp [nearBoundaryPatch] at firstIn secondIn
    linarith [firstIn.2, secondIn.2]

theorem the_open_near_boundary_patch_is_in_the_flow_interior :
    nearBoundaryPatch ⊆ interior finiteSpatialFlow := by
  have flowOpen : IsOpen finiteSpatialFlow := isOpen_lt continuous_fst.norm continuous_const
  rw [flowOpen.interior_eq]
  intro point belongs
  have centerNorm : ‖nearBoundaryCenter‖ = (15 / 8 : Real) := by
    norm_num [nearBoundaryCenter, norm_smul, axis, EuclideanSpace.norm_single]
  have triangle : ‖point.1‖ ≤ dist point.1 nearBoundaryCenter + ‖nearBoundaryCenter‖ := by
    calc
      ‖point.1‖ = ‖(point.1 - nearBoundaryCenter) + nearBoundaryCenter‖ := by rw [sub_add_cancel]
      _ ≤ ‖point.1 - nearBoundaryCenter‖ + ‖nearBoundaryCenter‖ := norm_add_le _ _
      _ = _ := by rw [dist_eq_norm]
  rw [centerNorm] at triangle
  change ‖point.1‖ < 2
  have small := belongs.1
  linarith

theorem a_small_interior_patch_can_fail_the_positive_boundary_buffer :
    nearBoundaryPatch.Nonempty ∧ SpatiallySmall (1 / 8) 4 nearBoundaryPatch ∧
      TemporallySmall (1 / 8) 1 nearBoundaryPatch ∧
      nearBoundaryPatch ⊆ interior finiteSpatialFlow ∧
      ¬spacetimeTube (1 / 4) (1 / 4) nearBoundaryPatch ⊆ finiteSpatialFlow := by
  obtain ⟨inhabited, spatial, temporal⟩ :=
    the_open_near_boundary_patch_is_spatially_and_temporally_small
  refine ⟨inhabited, spatial, temporal, the_open_near_boundary_patch_is_in_the_flow_interior, ?_⟩
  intro buffered
  have bufferPoint : ((2 : Real) • axis 0, 0) ∈
      spacetimeTube (1 / 4) (1 / 4) nearBoundaryPatch := by
    refine ⟨(nearBoundaryCenter, 0), by norm_num [nearBoundaryPatch], ?_, by norm_num⟩
    rw [dist_eq_norm, nearBoundaryCenter, ← sub_smul]
    norm_num [norm_smul, axis, EuclideanSpace.norm_single]
  have inside := buffered bufferPoint
  norm_num [finiteSpatialFlow, norm_smul, axis, EuclideanSpace.norm_single] at inside

def clockProbe : Set Event := {point | point.1 = 0 ∧ 0 ≤ point.2 ∧ point.2 ≤ 1 / 4}

def clockScales : OuterScales := ⟨4, 2, 1⟩

theorem changing_the_printed_outer_time_changes_the_admissible_window :
    SpatiallySmall (1 / 4) 4 clockProbe ∧
      TemporallySmall (1 / 4) (comparisonTime .explicitCrossingTimeCorrection clockScales) clockProbe ∧
      ¬TemporallySmall (1 / 4) (comparisonTime .literalPrintedRatio clockScales) clockProbe := by
  have duration : comparisonTime .explicitCrossingTimeCorrection clockScales = (2 : Real) := by
    change (4 : Real) / 2 = 2
    norm_num
  have allowance : (1 / 4 : Real) *
      comparisonTime .explicitCrossingTimeCorrection clockScales = (1 / 2 : Real) := by
    rw [duration]
    norm_num
  refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨by rw [duration]; norm_num,
      by norm_num, by norm_num, ?_⟩, ?_⟩
  · intro first firstIn second secondIn
    rw [firstIn.1, secondIn.1, dist_self]
    norm_num
  · intro first firstIn second secondIn
    rw [allowance]
    apply abs_le.mpr
    have firstBounds : (0 : Real) ≤ first.2 ∧ first.2 ≤ (1 / 4 : Real) := firstIn.2
    have secondBounds : (0 : Real) ≤ second.2 ∧ second.2 ≤ (1 / 4 : Real) := secondIn.2
    constructor <;> linarith [firstBounds.1, firstBounds.2, secondBounds.1, secondBounds.2]
  · intro small
    have incompatible := small.2.2.2 (0, 0) (by norm_num [clockProbe])
      (0, 1 / 4) (by norm_num [clockProbe])
    norm_num [comparisonTime, clockScales, SourceScaleAudit.printedOuterRatio] at incompatible

end Countermodels

end ScaleRegimes

namespace SimilarityLaws

/-- Original equations (15)-(16): a change of length and time units also
changes velocity values, viscosity, and dissipation. -/
structure Units where
  length : Real
  time : Real

namespace Units

def Positive (units : Units) : Prop := 0 < units.length ∧ 0 < units.time

noncomputable def physicalEvent (units : Units) (point : Event) : Event :=
  (units.length • point.1, units.time * point.2)

noncomputable def coordinateEvent (units : Units) (point : Event) : Event :=
  (units.length⁻¹ • point.1, point.2 / units.time)

noncomputable def velocityFactor (units : Units) : Real := units.time / units.length

noncomputable def velocityMap (units : Units) {count : Nat}
    (values : Fin count → Space) : Fin count → Space :=
  fun index => units.velocityFactor • values index

noncomputable def viscosity (units : Units) (value : Real) : Real :=
  value * units.time / units.length ^ 2

noncomputable def dissipation (units : Units) (value : Real) : Real :=
  value * units.time ^ 3 / units.length ^ 2

theorem coordinate_and_physical_events_are_inverse
    (units : Units) (positive : units.Positive) (point : Event) :
    units.coordinateEvent (units.physicalEvent point) = point ∧
      units.physicalEvent (units.coordinateEvent point) = point := by
  constructor <;> apply Prod.ext <;>
    simp [coordinateEvent, physicalEvent, smul_smul, positive.1.ne', positive.2.ne']
  field_simp [positive.2.ne']

theorem physical_event_is_measurable (units : Units) : Measurable units.physicalEvent := by
  unfold physicalEvent
  fun_prop

theorem velocity_map_is_measurable (units : Units) {count : Nat} :
    Measurable (units.velocityMap (count := count)) := by
  unfold velocityMap
  fun_prop

def identity : Units := ⟨1, 1⟩

noncomputable def compose (first second : Units) : Units :=
  ⟨first.length * second.length, first.time * second.time⟩

theorem composition_is_positive (first second : Units)
    (firstPositive : first.Positive) (secondPositive : second.Positive) :
    (first.compose second).Positive :=
  ⟨mul_pos firstPositive.1 secondPositive.1, mul_pos firstPositive.2 secondPositive.2⟩

theorem composition_transforms_the_same_physical_parameters
    (first second : Units) (viscosityValue dissipationValue : Real) :
    (first.compose second).viscosity viscosityValue =
        second.viscosity (first.viscosity viscosityValue) ∧
      (first.compose second).dissipation dissipationValue =
        second.dissipation (first.dissipation dissipationValue) := by
  constructor <;>
    simp [compose, viscosity, dissipation, mul_pow, div_eq_mul_inv,
      mul_assoc, mul_left_comm, mul_comm]

/-- Original equation (21), with a positive rather than zero scale factor. -/
noncomputable def inertial (factor : Real) : Units := ⟨factor ^ 3, factor ^ 2⟩

theorem inertial_rescaling_preserves_dissipation_but_changes_viscosity
    (factor viscosityValue dissipationValue : Real) (positive : 0 < factor) :
    (inertial factor).Positive ∧
      (inertial factor).velocityFactor = 1 / factor ∧
      (inertial factor).viscosity viscosityValue = viscosityValue / factor ^ 4 ∧
      (inertial factor).dissipation dissipationValue = dissipationValue := by
  refine ⟨⟨pow_pos positive _, pow_pos positive _⟩, ?_, ?_, ?_⟩
  all_goals dsimp [inertial, velocityFactor, viscosity, dissipation]
  all_goals field_simp [positive.ne']

end Units

noncomputable def rescaleField (field : RandomField.{u}) (units : Units) : RandomField.{u} where
  Sample := field.Sample
  sampleMeasurable := field.sampleMeasurable
  law := field.law
  value := fun sample point => units.velocityFactor • field.value sample (units.physicalEvent point)

theorem finite_point_values_are_measurable (field : RandomField)
    (measurable : field.JointlyMeasurable) {count : Nat} (points : Fin count → Event) :
    Measurable (fun sample index => field.value sample (points index)) := by
  exact measurable_pi_iff.mpr (fun _ =>
    measurable.comp (measurable_id.prodMk measurable_const))

theorem rescaling_preserves_joint_measurability
    (field : RandomField) (units : Units) (measurable : field.JointlyMeasurable) :
    (rescaleField field units).JointlyMeasurable := by
  change Measurable (fun pair : field.Sample × Event =>
    units.velocityFactor • field.value pair.1 (units.physicalEvent pair.2))
  exact (measurable.comp
    (measurable_fst.prodMk (units.physical_event_is_measurable.comp measurable_snd))).const_smul
      units.velocityFactor

theorem rescaled_joint_law_is_the_velocity_pushforward
    (field : RandomField) (units : Units) (measurable : field.JointlyMeasurable)
    {count : Nat} (points : Fin count → Event) :
    (rescaleField field units).finitePointLaw points =
      (field.finitePointLaw (units.physicalEvent ∘ points)).map units.velocityMap := by
  rw [RandomField.finitePointLaw, RandomField.finitePointLaw,
    Measure.map_map units.velocity_map_is_measurable
      (finite_point_values_are_measurable field measurable _)]
  rfl

theorem rescaled_joint_law_is_a_probability_law
    (field : RandomField) (units : Units) (normalized : IsProbabilityMeasure field.law)
    (measurable : field.JointlyMeasurable) {count : Nat} (points : Fin count → Event) :
    IsProbabilityMeasure ((rescaleField field units).finitePointLaw points) := by
  letI : IsProbabilityMeasure (rescaleField field units).law := normalized
  exact Measure.isProbabilityMeasure_map
    (finite_point_values_are_measurable _
      (rescaling_preserves_joint_measurability field units measurable) points).aemeasurable

theorem rescaled_longitudinal_moment_has_the_squared_velocity_factor
    (field : RandomField) (units : Units) (radius : Real) :
    (rescaleField field units).longitudinalMoment radius =
      units.velocityFactor ^ 2 * field.longitudinalMoment (units.length * radius) := by
  simp only [RandomField.longitudinalMoment, RandomField.secondMoment,
    rescaleField, Units.physicalEvent, mul_zero, smul_smul, PiLp.smul_apply,
    smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with sample using by ring

theorem composed_rescaling_acts_on_the_same_random_field
    (field : RandomField) (first second : Units) (sample : field.Sample) (point : Event) :
    (rescaleField (rescaleField field first) second).value sample point =
      (rescaleField field (first.compose second)).value sample point := by
  simp [rescaleField, Units.compose, Units.physicalEvent, Units.velocityFactor,
    smul_smul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem longitudinal_moment_is_a_statistic_of_the_joint_law
    (field : RandomField) (measurable : field.JointlyMeasurable) (radius : Real) :
    (∫ values : Fin 1 → Space, (values 0 0) ^ 2
      ∂field.finitePointLaw (fun _ => (radius • axis 0, 0))) =
      field.longitudinalMoment radius := by
  rw [RandomField.longitudinal_moment_is_its_actual_squared_increment]
  have squaredMeasurable : Measurable (fun values : Fin 1 → Space => (values 0 0) ^ 2) := by
    fun_prop
  exact integral_map (finite_point_values_are_measurable field measurable _).aemeasurable
    squaredMeasurable.aestronglyMeasurable

theorem the_actual_gradient_rescales_with_the_time_unit
    (field : RandomField) (units : Units) (positive : units.Positive)
    (sample : field.Sample) (component direction : Fin 3)
    (regular : DifferentiableAt Real (fun displacement : Real =>
      field.value sample (displacement • axis direction, 0) component) 0) :
    (rescaleField field units).gradientComponent sample (0, 0) component direction =
      units.time * field.gradientComponent sample (0, 0) component direction := by
  have inner : HasDerivAt (fun displacement : Real => units.length * displacement)
      units.length 0 := by
    simpa using (hasDerivAt_id (0 : Real)).const_mul units.length
  have outer : HasDerivAt (fun displacement : Real =>
      field.value sample (displacement • axis direction, 0) component)
      (field.gradientComponent sample (0, 0) component direction) (units.length * 0) := by
    simpa [RandomField.gradientComponent] using regular.hasDerivAt
  have derivative := outer.comp 0 inner
  have scaled := derivative.const_mul units.velocityFactor
  have gradient : (rescaleField field units).gradientComponent sample (0, 0) component direction =
      units.velocityFactor * (field.gradientComponent sample (0, 0) component direction *
        units.length) := by
    simpa only [RandomField.gradientComponent, rescaleField, Units.physicalEvent,
      smul_smul, PiLp.smul_apply, zero_add, mul_zero, smul_eq_mul,
      Function.comp_apply] using scaled.deriv
  rw [gradient]
  dsimp [Units.velocityFactor]
  field_simp [positive.1.ne']

theorem the_actual_strain_dissipation_obeys_equation_sixteen
    (field : RandomField) (units : Units) (positive : units.Positive) (viscosity : Real)
    (regular : ∀ component direction, ∀ᵐ sample ∂field.law,
      DifferentiableAt Real (fun displacement : Real =>
        field.value sample (displacement • axis direction, 0) component) 0) :
    (rescaleField field units).strainDissipation (units.viscosity viscosity) =
      units.dissipation (field.strainDissipation viscosity) := by
  have componentIntegral (first second : Fin 3) :
      (∫ sample, ((rescaleField field units).gradientComponent sample (0, 0) first second +
        (rescaleField field units).gradientComponent sample (0, 0) second first) ^ 2
        ∂field.law) = units.time ^ 2 *
      ∫ sample, (field.gradientComponent sample (0, 0) first second +
        field.gradientComponent sample (0, 0) second first) ^ 2 ∂field.law := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [regular first second, regular second first] with sample firstRegular secondRegular
    rw [the_actual_gradient_rescales_with_the_time_unit field units positive _ _ _ firstRegular,
      the_actual_gradient_rescales_with_the_time_unit field units positive _ _ _ secondRegular]
    ring
  change (units.viscosity viscosity / 2) * (∑ first : Fin 3, ∑ second : Fin 3,
    ∫ sample : field.Sample,
      ((rescaleField field units).gradientComponent sample (0, 0) first second +
        (rescaleField field units).gradientComponent sample (0, 0) second first) ^ 2 ∂field.law) =
    units.dissipation ((viscosity / 2) * (∑ first : Fin 3, ∑ second : Fin 3,
      ∫ sample : field.Sample, (field.gradientComponent sample (0, 0) first second +
        field.gradientComponent sample (0, 0) second first) ^ 2 ∂field.law))
  simp only [componentIntegral, ← Finset.mul_sum]
  dsimp [Units.viscosity, Units.dissipation]
  ring

/-- These are retained local increment ensembles. Correspondence with an
actual absolute-velocity field remains the separate SourceData obligation. -/
structure LocalEnsemble where
  increments : RandomField.{u}
  domain : Set Event
  viscosity : Real

namespace LocalEnsemble

noncomputable def dissipation (ensemble : LocalEnsemble) : Real :=
  ensemble.increments.strainDissipation ensemble.viscosity

noncomputable def viscousLength (ensemble : LocalEnsemble) : Real :=
  ScaleRegimes.viscousLength ensemble.viscosity ensemble.dissipation

def Physical (ensemble : LocalEnsemble) : Prop :=
  ensemble.increments.RegularOn ensemble.domain ∧ 0 < ensemble.viscosity ∧
    0 < ensemble.dissipation ∧ IsOpen ensemble.domain ∧ (0, 0) ∈ ensemble.domain ∧
    (∀ᵐ sample ∂ensemble.increments.law, ensemble.increments.value sample (0, 0) = 0) ∧
    ensemble.increments.IncompressibleOn ensemble.domain

theorem positive_unit_rescaling_has_computed_dissipation
    (ensemble : LocalEnsemble) (physical : ensemble.Physical)
    (units : Units) (positive : units.Positive) :
    (rescaleField ensemble.increments units).strainDissipation
        (units.viscosity ensemble.viscosity) = units.dissipation ensemble.dissipation := by
  apply the_actual_strain_dissipation_obeys_equation_sixteen _ _ positive
  intro component direction
  simpa using physical.1.2.2.1 (0, 0) physical.2.2.2.2.1 component direction

def AdmissibleConfiguration (ensemble : LocalEnsemble) (units : Units)
    {count : Nat} (points : Fin count → Event) : Prop :=
  ∀ index, units.physicalEvent (points index) ∈ ensemble.domain

noncomputable def jointLaw (ensemble : LocalEnsemble) (units : Units)
    {count : Nat} (points : Fin count → Event) : Measure (Fin count → Space) :=
  (rescaleField ensemble.increments units).finitePointLaw points

/-- The second hypothesis on original p. 480 requires every offset AND every
distinct pairwise separation to exceed the selected viscous-scale margin. -/
def InertialConfiguration (ensemble : LocalEnsemble) (units : Units) (margin : Real)
    {count : Nat} (points : Fin count → Event) : Prop :=
  1 < margin ∧ ensemble.AdmissibleConfiguration units points ∧
    (∀ index, margin * ensemble.viscousLength <
      ‖(units.physicalEvent (points index)).1‖) ∧
    ∀ first second, first ≠ second → margin * ensemble.viscousLength <
      ‖(units.physicalEvent (points first)).1 - (units.physicalEvent (points second)).1‖

end LocalEnsemble

def JointLawAgreement (first second : LocalEnsemble) (firstUnits secondUnits : Units) : Prop :=
  ∀ count (points : Fin count → Event),
    first.AdmissibleConfiguration firstUnits points →
      second.AdmissibleConfiguration secondUnits points →
        first.jointLaw firstUnits points = second.jointLaw secondUnits points

/-- Equality of physical parameters fixes the complete finite-dimensional
law at the same relative coordinates, including after a change of units. -/
def FirstParameterLaw {Flow : Type u} (ensemble : Flow → LocalEnsemble.{u})
    (scope : Flow → Prop) : Prop :=
  ∀ first second, scope first → scope second → ∀ firstUnits secondUnits,
    firstUnits.Positive → secondUnits.Positive →
      firstUnits.viscosity (ensemble first).viscosity =
        secondUnits.viscosity (ensemble second).viscosity →
      firstUnits.dissipation (ensemble first).dissipation =
        secondUnits.dissipation (ensemble second).dissipation →
      JointLawAgreement (ensemble first) (ensemble second) firstUnits secondUnits

def UnitNormalized {Flow : Type u} (ensemble : Flow → LocalEnsemble.{u})
    (scope : Flow → Prop) (units : Flow → Units) : Prop :=
  ∀ flow, scope flow → (units flow).Positive ∧
    (units flow).viscosity (ensemble flow).viscosity = 1 ∧
    (units flow).dissipation (ensemble flow).dissipation = 1

theorem first_parameter_law_and_unit_normalization_force_joint_agreement
    {Flow : Type u} (ensemble : Flow → LocalEnsemble.{u})
    (scope : Flow → Prop) (units : Flow → Units)
    (determination : FirstParameterLaw ensemble scope)
    (normalized : UnitNormalized ensemble scope units)
    (first second : Flow) (firstInScope : scope first) (secondInScope : scope second) :
    JointLawAgreement (ensemble first) (ensemble second) (units first) (units second) := by
  have firstUnits := normalized first firstInScope
  have secondUnits := normalized second secondInScope
  exact determination first second firstInScope secondInScope _ _ firstUnits.1 secondUnits.1
    (firstUnits.2.1.trans secondUnits.2.1.symm)
    (firstUnits.2.2.trans secondUnits.2.2.symm)

def SupportedConfiguration {Flow : Type u} (ensemble : Flow → LocalEnsemble.{u})
    (scope : Flow → Prop) (units : Flow → Units) {count : Nat}
    (points : Fin count → Event) : Prop :=
  ∃ flow, scope flow ∧ (ensemble flow).AdmissibleConfiguration (units flow) points

/-- A universal law is defined only on the union of the class's local
configuration domains. It is absent, not a physical zero law, elsewhere. -/
noncomputable def universalJointLaw {Flow : Type u} (ensemble : Flow → LocalEnsemble.{u})
    (scope : Flow → Prop) (units : Flow → Units) {count : Nat}
    (points : Fin count → Event) : Option (Measure (Fin count → Space)) := by
  classical
  exact if support : SupportedConfiguration ensemble scope units points then
    some ((ensemble (Classical.choose support)).jointLaw (units (Classical.choose support)) points)
  else none

theorem universal_joint_law_is_independent_of_the_chosen_representative
    {Flow : Type u} (ensemble : Flow → LocalEnsemble.{u}) (scope : Flow → Prop)
    (units : Flow → Units)
    (agreement : ∀ first second, scope first → scope second →
      JointLawAgreement (ensemble first) (ensemble second) (units first) (units second))
    (flow : Flow) (inScope : scope flow) {count : Nat} (points : Fin count → Event)
    (admissible : (ensemble flow).AdmissibleConfiguration (units flow) points) :
    universalJointLaw ensemble scope units points = some ((ensemble flow).jointLaw (units flow) points) := by
  classical
  have support : SupportedConfiguration ensemble scope units points := ⟨flow, inScope, admissible⟩
  rw [universalJointLaw, dif_pos support]
  congr 1
  exact agreement (Classical.choose support) flow (Classical.choose_spec support).1 inScope
    count points (Classical.choose_spec support).2 admissible

theorem a_configuration_outside_the_class_has_no_universal_law
    {Flow : Type u} (ensemble : Flow → LocalEnsemble.{u}) (scope : Flow → Prop)
    (units : Flow → Units) {count : Nat} (points : Fin count → Event)
    (unsupported : ¬SupportedConfiguration ensemble scope units points) :
    universalJointLaw ensemble scope units points = none := by
  classical
  simp only [universalJointLaw, dif_neg unsupported]

/-- The real-valued profile is totalized by zero outside its represented
domain. Every physical use requires support; a positive value forces support. -/
noncomputable def universalLongitudinalProfile {Flow : Type u}
    (ensemble : Flow → LocalEnsemble.{u}) (scope : Flow → Prop) (units : Flow → Units)
    (radius : Real) : Real :=
  match universalJointLaw ensemble scope units (fun _ : Fin 1 => (radius • axis 0, 0)) with
  | none => 0
  | some law => ∫ values, (values 0 0) ^ 2 ∂law

theorem universal_profile_is_the_actual_moment_of_every_representing_flow
    {Flow : Type u} (ensemble : Flow → LocalEnsemble.{u}) (scope : Flow → Prop)
    (units : Flow → Units)
    (agreement : ∀ first second, scope first → scope second →
      JointLawAgreement (ensemble first) (ensemble second) (units first) (units second))
    (flow : Flow) (inScope : scope flow) (measurable : (ensemble flow).increments.JointlyMeasurable)
    (radius : Real) (admissible : (ensemble flow).AdmissibleConfiguration (units flow)
      (fun _ : Fin 1 => (radius • axis 0, 0))) :
    universalLongitudinalProfile ensemble scope units radius =
      (rescaleField (ensemble flow).increments (units flow)).longitudinalMoment radius := by
  rw [universalLongitudinalProfile,
    universal_joint_law_is_independent_of_the_chosen_representative
      ensemble scope units agreement flow inScope _ admissible]
  exact longitudinal_moment_is_a_statistic_of_the_joint_law _
    (rescaling_preserves_joint_measurability _ _ measurable) radius

theorem a_nonzero_universal_profile_requires_a_representing_flow
    {Flow : Type u} (ensemble : Flow → LocalEnsemble.{u}) (scope : Flow → Prop)
    (units : Flow → Units) (radius : Real)
    (nonzero : universalLongitudinalProfile ensemble scope units radius ≠ 0) :
    SupportedConfiguration ensemble scope units (fun _ : Fin 1 => (radius • axis 0, 0)) := by
  classical
  by_contra unsupported
  rw [universalLongitudinalProfile,
    a_configuration_outside_the_class_has_no_universal_law ensemble scope units _ unsupported] at nonzero
  exact nonzero rfl

theorem universal_joint_laws_have_consistent_marginals_on_supported_configurations
    {Flow : Type u} (ensemble : Flow → LocalEnsemble.{u}) (scope : Flow → Prop)
    (units : Flow → Units)
    (agreement : ∀ first second, scope first → scope second →
      JointLawAgreement (ensemble first) (ensemble second) (units first) (units second))
    (measurable : ∀ flow, scope flow → (ensemble flow).increments.JointlyMeasurable)
    {count subcount : Nat} (points : Fin count → Event) (selection : Fin subcount → Fin count)
    (support : SupportedConfiguration ensemble scope units points) :
    (universalJointLaw ensemble scope units points).map
        (fun law => law.map (fun values index => values (selection index))) =
      universalJointLaw ensemble scope units (points ∘ selection) := by
  rcases support with ⟨flow, inScope, admissible⟩
  have subAdmissible : (ensemble flow).AdmissibleConfiguration (units flow) (points ∘ selection) :=
    fun index => admissible (selection index)
  rw [universal_joint_law_is_independent_of_the_chosen_representative
      ensemble scope units agreement flow inScope points admissible,
    universal_joint_law_is_independent_of_the_chosen_representative
      ensemble scope units agreement flow inScope (points ∘ selection) subAdmissible]
  simp only [Option.map_some, Option.some.injEq]
  unfold LocalEnsemble.jointLaw RandomField.finitePointLaw
  rw [Measure.map_map (by fun_prop)
    (finite_point_values_are_measurable _
      (rescaling_preserves_joint_measurability _ _ (measurable flow inScope)) points)]
  rfl

/-- Exact agreement belongs to the retained similarity description. Finite-
Reynolds correspondence and the later physical asymptotics are separate. -/
def SecondParameterLaw {Flow : Type u} (ensemble : Flow → LocalEnsemble.{u})
    (scope : Flow → Prop) (margin : Real) : Prop :=
  ∀ first second, scope first → scope second → ∀ firstUnits secondUnits,
    firstUnits.Positive → secondUnits.Positive →
      firstUnits.dissipation (ensemble first).dissipation =
        secondUnits.dissipation (ensemble second).dissipation →
      ∀ count (points : Fin count → Event),
        (ensemble first).InertialConfiguration firstUnits margin points →
        (ensemble second).InertialConfiguration secondUnits margin points →
        (ensemble first).jointLaw firstUnits points = (ensemble second).jointLaw secondUnits points

theorem second_parameter_law_controls_inertial_rescaling_of_joint_laws
    {Flow : Type u} (ensemble : Flow → LocalEnsemble.{u}) (scope : Flow → Prop)
    (margin : Real) (determination : SecondParameterLaw ensemble scope margin)
    (flow : Flow) (inScope : scope flow) (units : Units) (positiveUnits : units.Positive)
    (factor : Real) (positiveFactor : 0 < factor) {count : Nat} (points : Fin count → Event)
    (firstWindow : (ensemble flow).InertialConfiguration
      (units.compose (Units.inertial factor)) margin points)
    (secondWindow : (ensemble flow).InertialConfiguration units margin points) :
    (ensemble flow).jointLaw (units.compose (Units.inertial factor)) points =
      (ensemble flow).jointLaw units points := by
  have scaling := Units.inertial_rescaling_preserves_dissipation_but_changes_viscosity
    factor (units.viscosity (ensemble flow).viscosity)
      (units.dissipation (ensemble flow).dissipation) positiveFactor
  apply determination flow flow inScope inScope _ _
    (Units.composition_is_positive _ _ positiveUnits scaling.1) positiveUnits
  · rw [(Units.composition_transforms_the_same_physical_parameters units (Units.inertial factor)
      (ensemble flow).viscosity (ensemble flow).dissipation).2]
    exact scaling.2.2.2
  · exact firstWindow
  · exact secondWindow

theorem joint_law_agreement_implies_longitudinal_moment_agreement
    (first second : LocalEnsemble) (firstUnits secondUnits : Units)
    (firstMeasurable : first.increments.JointlyMeasurable)
    (secondMeasurable : second.increments.JointlyMeasurable)
    (agreement : JointLawAgreement first second firstUnits secondUnits)
    (radius : Real)
    (firstAdmissible : first.AdmissibleConfiguration firstUnits
      (fun _ : Fin 1 => (radius • axis 0, 0)))
    (secondAdmissible : second.AdmissibleConfiguration secondUnits
      (fun _ : Fin 1 => (radius • axis 0, 0))) :
    (rescaleField first.increments firstUnits).longitudinalMoment radius =
      (rescaleField second.increments secondUnits).longitudinalMoment radius := by
  rw [← longitudinal_moment_is_a_statistic_of_the_joint_law _
    (rescaling_preserves_joint_measurability _ _ firstMeasurable),
    ← longitudinal_moment_is_a_statistic_of_the_joint_law _
      (rescaling_preserves_joint_measurability _ _ secondMeasurable)]
  change (∫ values : Fin 1 → Space, (values 0 0) ^ 2
    ∂first.jointLaw firstUnits (fun _ => (radius • axis 0, 0))) =
      ∫ values : Fin 1 → Space, (values 0 0) ^ 2
        ∂second.jointLaw secondUnits (fun _ => (radius • axis 0, 0))
  rw [agreement 1 _ firstAdmissible secondAdmissible]

theorem joint_law_agreement_preserves_any_measurable_readout
    {count : Nat} (first second : LocalEnsemble) (firstUnits secondUnits : Units)
    (agreement : JointLawAgreement first second firstUnits secondUnits)
    (points : Fin count → Event)
    (firstAdmissible : first.AdmissibleConfiguration firstUnits points)
    (secondAdmissible : second.AdmissibleConfiguration secondUnits points)
    {Value : Type*} [MeasurableSpace Value]
    (readout : (Fin count → Space) → Value) (_measurable : Measurable readout) :
    (first.jointLaw firstUnits points).map readout =
      (second.jointLaw secondUnits points).map readout := by
  rw [agreement count points firstAdmissible secondAdmissible]

theorem joint_law_agreement_transfers_integrable_statistics
    {count : Nat} (first second : LocalEnsemble) (firstUnits secondUnits : Units)
    (agreement : JointLawAgreement first second firstUnits secondUnits)
    (points : Fin count → Event)
    (firstAdmissible : first.AdmissibleConfiguration firstUnits points)
    (secondAdmissible : second.AdmissibleConfiguration secondUnits points)
    (statistic : (Fin count → Space) → Real)
    (integrable : Integrable statistic (first.jointLaw firstUnits points)) :
    Integrable statistic (second.jointLaw secondUnits points) ∧
      (∫ values, statistic values ∂first.jointLaw firstUnits points) =
        ∫ values, statistic values ∂second.jointLaw secondUnits points := by
  rw [← agreement count points firstAdmissible secondAdmissible]
  exact ⟨integrable, rfl⟩

namespace Countermodels

open PhysicsLogic.Papers.KolmogorovLocalStructure1941.VelocityIncrements.Countermodels

/-- Two smooth solenoidal ensembles can share all first and second moments
and the same actual dissipation without sharing their probability laws.
These anisotropic controls do not satisfy the full K41 hypothesis package. -/
noncomputable def rareAmplitudeLaw : Measure Real :=
  ENNReal.ofReal (3 / 4) • Measure.dirac 0 +
    ENNReal.ofReal (1 / 8) • Measure.dirac (-2) + ENNReal.ofReal (1 / 8) • Measure.dirac 2

instance rareAmplitudeLaw_isProbabilityMeasure : IsProbabilityMeasure rareAmplitudeLaw where
  measure_univ := by
    simp only [rareAmplitudeLaw, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
    rfl

theorem rare_amplitude_integrable (value : Real → Real) : Integrable value rareAmplitudeLaw := by
  apply integrable_add_measure.mpr
  refine ⟨integrable_add_measure.mpr ⟨?_, ?_⟩, ?_⟩
  all_goals exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem rare_amplitude_integral (value : Real → Real) :
    (∫ sample, value sample ∂rareAmplitudeLaw) =
      (3 / 4 : Real) * value 0 + (value (-2) + value 2) / 8 := by
  have zero : Integrable value (ENNReal.ofReal (3 / 4) • Measure.dirac 0) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have minus : Integrable value (ENNReal.ofReal (1 / 8) • Measure.dirac (-2)) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have plus : Integrable value (ENNReal.ofReal (1 / 8) • Measure.dirac 2) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [rareAmplitudeLaw, integral_add_measure (integrable_add_measure.mpr ⟨zero, minus⟩) plus,
    integral_add_measure zero minus]
  norm_num [integral_smul_measure, integral_dirac]
  ring

theorem rare_amplitude_has_finite_second_moments (value : Real → Real) :
    MemLp value 2 rareAmplitudeLaw := by
  exact (memLp_two_iff_integrable_sq (rare_amplitude_integrable value).aestronglyMeasurable).2
    (rare_amplitude_integrable (fun sample => value sample ^ 2))

noncomputable def shearWithLaw (law : Measure Real) : RandomField where
  Sample := Real
  sampleMeasurable := inferInstance
  law := law
  value := fun sample point => (sample * point.1 0) • axis 1

noncomputable def rareShear : RandomField := shearWithLaw rareAmplitudeLaw

theorem rare_shear_has_the_same_actual_partial_formula
    (sample : Real) (point : Event) (component direction : Fin 3) :
    rareShear.gradientComponent sample point component direction =
      sample * axis direction 0 * axis 1 component :=
  shear_partial_gradients_are_computed sample point component direction

theorem rare_shear_velocity_second_moments_are_computed (point : Event) (component : Fin 3) :
    rareShear.meanSquare point component = (point.1 0 * axis 1 component) ^ 2 := by
  change (∫ sample : Real, ((sample * point.1 0) * axis 1 component) ^ 2 ∂rareAmplitudeLaw) = _
  rw [rare_amplitude_integral]
  ring

theorem rare_shear_gradient_second_moments_are_computed
    (point : Event) (component direction : Fin 3) :
    rareShear.gradientMeanSquare point component direction = (axis direction 0 * axis 1 component) ^ 2 := by
  simp only [RandomField.gradientMeanSquare, rare_shear_has_the_same_actual_partial_formula]
  change (∫ sample : Real, (sample * axis direction 0 * axis 1 component) ^ 2 ∂rareAmplitudeLaw) = _
  rw [rare_amplitude_integral]
  ring

theorem rare_shear_is_regular_and_incompressible :
    rareShear.RegularOn Set.univ ∧ rareShear.IncompressibleOn Set.univ := by
  constructor
  · refine ⟨rareAmplitudeLaw_isProbabilityMeasure, shear_is_regular_and_incompressible.1.2.1,
      ?_, ?_, ?_⟩
    · intro point _ component direction
      filter_upwards [] with sample
      exact (shear_has_actual_linear_partials sample point component direction).differentiableAt
    · intro point _ component
      refine ⟨rare_amplitude_has_finite_second_moments _, ?_⟩
      intro direction
      exact rare_amplitude_has_finite_second_moments _
    · intro subregion subset bounded
      obtain ⟨bound, positive, boundedMoments⟩ :=
        shear_is_regular_and_incompressible.1.2.2.2.2 subregion subset bounded
      refine ⟨bound, positive, ?_⟩
      intro point inRegion component
      constructor
      · simpa only [rare_shear_velocity_second_moments_are_computed,
          shear_velocity_second_moments_are_computed] using (boundedMoments point inRegion component).1
      · intro direction
        simpa only [rare_shear_gradient_second_moments_are_computed,
          shear_gradient_second_moments_are_computed] using
          (boundedMoments point inRegion component).2 direction
  · intro point _
    filter_upwards [] with sample
    apply Finset.sum_eq_zero
    intro component _
    rw [rare_shear_has_the_same_actual_partial_formula]
    by_cases zero : component = 0
    · subst component
      simp [axis, EuclideanSpace.single_apply, show (0 : Fin 3) ≠ 1 from by decide]
    · simp [axis, EuclideanSpace.single_apply, Ne.symm zero]

theorem both_shear_ensembles_have_the_same_strain_dissipation (viscosity : Real) :
    shearVelocity.strainDissipation viscosity = viscosity ∧
      rareShear.strainDissipation viscosity = viscosity := by
  constructor
  · simp only [RandomField.strainDissipation, shear_partial_gradients_are_computed]
    change (viscosity / 2) * (∑ first : Fin 3, ∑ second : Fin 3,
      ∫ sample : Real, (sample * axis second 0 * axis 1 first +
        sample * axis first 0 * axis 1 second) ^ 2 ∂signLaw) = viscosity
    simp [signLaw_integral, Fin.sum_univ_three, axis, EuclideanSpace.single_apply]
    ring
  · simp only [RandomField.strainDissipation, rare_shear_has_the_same_actual_partial_formula]
    change (viscosity / 2) * (∑ first : Fin 3, ∑ second : Fin 3,
      ∫ sample : Real, (sample * axis second 0 * axis 1 first +
        sample * axis first 0 * axis 1 second) ^ 2 ∂rareAmplitudeLaw) = viscosity
    simp [rare_amplitude_integral, Fin.sum_univ_three, axis, EuclideanSpace.single_apply]
    ring

theorem both_shear_ensembles_have_equal_means_and_every_joint_covariance :
    (∀ point component, shearVelocity.firstMoment point component = rareShear.firstMoment point component) ∧
      ∀ first second firstComponent secondComponent,
        shearVelocity.secondMoment first second firstComponent secondComponent =
          rareShear.secondMoment first second firstComponent secondComponent := by
  constructor
  · intro point component
    change (∫ sample : Real, (sample * point.1 0) * axis 1 component ∂signLaw) =
      ∫ sample : Real, (sample * point.1 0) * axis 1 component ∂rareAmplitudeLaw
    rw [signLaw_integral, rare_amplitude_integral]
    ring
  · intro first second firstComponent secondComponent
    change (∫ sample : Real, ((sample * first.1 0) * axis 1 firstComponent) *
      ((sample * second.1 0) * axis 1 secondComponent) ∂signLaw) =
      ∫ sample : Real, ((sample * first.1 0) * axis 1 firstComponent) *
        ((sample * second.1 0) * axis 1 secondComponent) ∂rareAmplitudeLaw
    rw [signLaw_integral, rare_amplitude_integral]
    ring

noncomputable def ordinaryEnsemble : LocalEnsemble := ⟨shearVelocity, Set.univ, 1⟩
noncomputable def rareEnsemble : LocalEnsemble := ⟨rareShear, Set.univ, 1⟩

theorem both_shear_ensembles_are_physical : ordinaryEnsemble.Physical ∧ rareEnsemble.Physical := by
  constructor
  · refine ⟨shear_is_regular_and_incompressible.1, by norm_num [ordinaryEnsemble], ?_,
      isOpen_univ, Set.mem_univ _, ?_, shear_is_regular_and_incompressible.2⟩
    · change 0 < shearVelocity.strainDissipation 1
      rw [(both_shear_ensembles_have_the_same_strain_dissipation 1).1]
      norm_num
    · filter_upwards [] with sample
      simp [ordinaryEnsemble, shearVelocity]
  · refine ⟨rare_shear_is_regular_and_incompressible.1, by norm_num [rareEnsemble], ?_,
      isOpen_univ, Set.mem_univ _, ?_, rare_shear_is_regular_and_incompressible.2⟩
    · change 0 < rareShear.strainDissipation 1
      rw [(both_shear_ensembles_have_the_same_strain_dissipation 1).2]
      norm_num
    · filter_upwards [] with sample
      simp [rareEnsemble, rareShear, shearWithLaw]

noncomputable def unitProbe : Fin 1 → Event := fun _ => (axis 0, 0)

theorem shear_joint_power_statistic_is_its_actual_amplitude_moment
    (law : Measure Real) (power : Nat) :
    (∫ values : Fin 1 → Space, (values 0 1) ^ power
      ∂(shearWithLaw law).finitePointLaw unitProbe) = ∫ sample : Real, sample ^ power ∂law := by
  have readout : Measurable (fun values : Fin 1 → Space => (values 0 1) ^ power) := by fun_prop
  have samples : Measurable (fun sample : Real => fun _ : Fin 1 => sample • axis 1) := by fun_prop
  change (∫ values : Fin 1 → Space, (values 0 1) ^ power
    ∂law.map (fun sample : Real => fun _ : Fin 1 => (sample * axis 0 0) • axis 1)) = _
  have unitCoordinate : axis 0 0 = 1 := by simp [axis, EuclideanSpace.single_apply]
  simp only [unitCoordinate, mul_one]
  rw [integral_map samples.aemeasurable readout.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with sample
  simp [axis, EuclideanSpace.single_apply]

theorem identical_first_and_second_moments_do_not_determine_the_joint_law :
    ordinaryEnsemble.Physical ∧ rareEnsemble.Physical ∧
      ordinaryEnsemble.viscosity = rareEnsemble.viscosity ∧
      ordinaryEnsemble.dissipation = rareEnsemble.dissipation ∧
      (∀ point component, shearVelocity.firstMoment point component = rareShear.firstMoment point component) ∧
      (∀ first second firstComponent secondComponent,
        shearVelocity.secondMoment first second firstComponent secondComponent =
          rareShear.secondMoment first second firstComponent secondComponent) ∧
      ¬JointLawAgreement ordinaryEnsemble rareEnsemble Units.identity Units.identity := by
  refine ⟨both_shear_ensembles_are_physical.1, both_shear_ensembles_are_physical.2, rfl, ?_,
    both_shear_ensembles_have_equal_means_and_every_joint_covariance.1,
    both_shear_ensembles_have_equal_means_and_every_joint_covariance.2, ?_⟩
  · exact (both_shear_ensembles_have_the_same_strain_dissipation 1).1.trans
      (both_shear_ensembles_have_the_same_strain_dissipation 1).2.symm
  · intro agreement
    have equality := agreement 1 unitProbe (by intro _; trivial) (by intro _; trivial)
    have identityLaw (field : RandomField) :
        (rescaleField field Units.identity).finitePointLaw unitProbe = field.finitePointLaw unitProbe := by
      simp [RandomField.finitePointLaw, rescaleField, Units.identity, Units.physicalEvent, Units.velocityFactor]
      rfl
    change (rescaleField shearVelocity Units.identity).finitePointLaw unitProbe =
      (rescaleField rareShear Units.identity).finitePointLaw unitProbe at equality
    rw [identityLaw, identityLaw] at equality
    have moments := congrArg (fun law : Measure (Fin 1 → Space) =>
      ∫ values, (values 0 1) ^ 4 ∂law) equality
    change (∫ values : Fin 1 → Space, (values 0 1) ^ 4
      ∂(shearWithLaw signLaw).finitePointLaw unitProbe) =
      ∫ values : Fin 1 → Space, (values 0 1) ^ 4
        ∂(shearWithLaw rareAmplitudeLaw).finitePointLaw unitProbe at moments
    rw [shear_joint_power_statistic_is_its_actual_amplitude_moment,
      shear_joint_power_statistic_is_its_actual_amplitude_moment,
      signLaw_integral, rare_amplitude_integral] at moments
    have impossible : (1 : Real) = 4 := by
      calc
        (1 : Real) = (((-1 : Real) ^ 4 + 1 ^ 4) / 2) := by ring
        _ = (3 / 4 : Real) * 0 ^ 4 + ((-2 : Real) ^ 4 + 2 ^ 4) / 8 := moments
        _ = 4 := by ring
    exact (by norm_num : (1 : Real) ≠ 4) impossible

theorem ordinary_ensemble_has_unit_dissipation_and_viscous_length :
    ordinaryEnsemble.dissipation = 1 ∧ ordinaryEnsemble.viscousLength = 1 := by
  have dissipation := (both_shear_ensembles_have_the_same_strain_dissipation 1).1
  refine ⟨dissipation, ?_⟩
  change ScaleRegimes.viscousLength 1 (shearVelocity.strainDissipation 1) = 1
  rw [dissipation]
  simp [ScaleRegimes.viscousLength]

noncomputable def closeOffsetPair : Fin 2 → Event :=
  fun index => ((if index = 0 then (100 : Real) else 101) • axis 0, 0)

theorem large_offsets_do_not_supply_large_pairwise_separation :
    ordinaryEnsemble.Physical ∧
      ordinaryEnsemble.AdmissibleConfiguration Units.identity closeOffsetPair ∧
      (∀ index, 10 * ordinaryEnsemble.viscousLength <
        ‖(Units.identity.physicalEvent (closeOffsetPair index)).1‖) ∧
      ¬ordinaryEnsemble.InertialConfiguration Units.identity 10 closeOffsetPair := by
  refine ⟨both_shear_ensembles_are_physical.1, (by intro _; trivial), ?_, ?_⟩
  · intro index
    rw [ordinary_ensemble_has_unit_dissipation_and_viscous_length.2]
    fin_cases index <;>
      norm_num [closeOffsetPair, Units.identity, Units.physicalEvent, norm_smul,
        axis, EuclideanSpace.norm_single]
  · intro window
    have pair := window.2.2.2 0 1 (by decide)
    have distance : ‖(Units.identity.physicalEvent (closeOffsetPair 0)).1 -
        (Units.identity.physicalEvent (closeOffsetPair 1)).1‖ = 1 := by
      norm_num [closeOffsetPair, Units.identity, Units.physicalEvent,
        ← sub_smul, norm_smul, axis, EuclideanSpace.norm_single]
    rw [ordinary_ensemble_has_unit_dissipation_and_viscous_length.2, distance] at pair
    norm_num at pair

def wrongInertialClock : Units := ⟨2 ^ 3, 2 ^ 3⟩

theorem spatial_dilation_alone_does_not_preserve_actual_dissipation :
    ordinaryEnsemble.Physical ∧ wrongInertialClock.Positive ∧
      wrongInertialClock.length = (Units.inertial 2).length ∧
      ¬wrongInertialClock.dissipation ordinaryEnsemble.dissipation = ordinaryEnsemble.dissipation := by
  refine ⟨both_shear_ensembles_are_physical.1,
    (by norm_num [wrongInertialClock, Units.Positive]), rfl, ?_⟩
  rw [ordinary_ensemble_has_unit_dissipation_and_viscous_length.1]
  have computed : wrongInertialClock.dissipation 1 = (8 : Real) := by
    dsimp [wrongInertialClock, Units.dissipation]
    ring
  rw [computed]
  norm_num

noncomputable def boundedEnsemble : LocalEnsemble where
  increments := shearVelocity
  domain := {point | ‖point.1‖ < 1 ∧ |point.2| < 1}
  viscosity := 1

theorem bounded_ensemble_is_a_regular_incompressible_local_realization : boundedEnsemble.Physical := by
  have global := shear_is_regular_and_incompressible
  refine ⟨?_, (by norm_num [boundedEnsemble]), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨global.1.1, global.1.2.1, ?_, ?_, ?_⟩
    · intro point _ component direction
      exact global.1.2.2.1 point (Set.mem_univ _) component direction
    · intro point _ component
      exact global.1.2.2.2.1 point (Set.mem_univ _) component
    · intro region _ bounded
      exact global.1.2.2.2.2 region (Set.subset_univ _) bounded
  · change 0 < shearVelocity.strainDissipation 1
    rw [(both_shear_ensembles_have_the_same_strain_dissipation 1).1]
    norm_num
  · exact (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  · norm_num [boundedEnsemble]
  · filter_upwards [] with sample
    simp [boundedEnsemble, shearVelocity]
  · intro point _
    exact global.2 point (Set.mem_univ _)

noncomputable def insidePoint : Event := ((1 / 2 : Real) • axis 0, 0)
noncomputable def outsidePoint : Event := ((2 : Real) • axis 0, 0)

noncomputable def boundedClassJointLaw (point : Event) : Option (Measure (Fin 1 → Space)) :=
  universalJointLaw (fun _ : Unit => boundedEnsemble) (fun flow => flow = ())
    (fun _ => Units.identity) (fun _ => point)

def HasBoundedUniversalLaw (point : Event) : Prop :=
  ∃ law, boundedClassJointLaw point = some law

theorem bounded_local_realization_does_not_supply_an_unsupported_universal_law :
    boundedEnsemble.Physical ∧ HasBoundedUniversalLaw insidePoint ∧
      ¬HasBoundedUniversalLaw outsidePoint := by
  refine ⟨bounded_ensemble_is_a_regular_incompressible_local_realization, ?_, ?_⟩
  · have admissible : boundedEnsemble.AdmissibleConfiguration Units.identity
        (fun _ : Fin 1 => insidePoint) := by
      intro index
      norm_num [boundedEnsemble, insidePoint, Units.identity, Units.physicalEvent,
        norm_smul, axis, EuclideanSpace.norm_single]
    refine ⟨boundedEnsemble.jointLaw Units.identity (fun _ => insidePoint), ?_⟩
    exact universal_joint_law_is_independent_of_the_chosen_representative
      (fun _ : Unit => boundedEnsemble) (fun flow => flow = ()) (fun _ => Units.identity)
      (fun _ _ _ _ _ _ _ _ => rfl) () rfl (fun _ => insidePoint) admissible
  · have unsupported : ¬SupportedConfiguration (fun _ : Unit => boundedEnsemble)
        (fun flow => flow = ()) (fun _ => Units.identity) (fun _ : Fin 1 => outsidePoint) := by
      rintro ⟨flow, _inScope, admissible⟩
      have outside := admissible 0
      norm_num [boundedEnsemble, outsidePoint, Units.identity, Units.physicalEvent,
        norm_smul, axis, EuclideanSpace.norm_single] at outside
    have absent : boundedClassJointLaw outsidePoint = none :=
      a_configuration_outside_the_class_has_no_universal_law
        (fun _ : Unit => boundedEnsemble) (fun flow => flow = ()) (fun _ => Units.identity)
        (fun _ => outsidePoint) unsupported
    rintro ⟨law, represented⟩
    rw [absent] at represented
    cases represented

noncomputable def polynomialProfile (value : Real) : Real := value + value ^ 2 - value ^ 3

noncomputable def polynomialShear : RandomField where
  Sample := Real
  sampleMeasurable := inferInstance
  law := signLaw
  value := fun sample point => (sample * polynomialProfile (point.1 0)) • axis 1

theorem polynomial_shear_is_jointly_measurable : polynomialShear.JointlyMeasurable := by
  change Measurable (fun pair : Real × Event =>
    (pair.1 * polynomialProfile (pair.2.1 0)) • axis 1)
  unfold polynomialProfile
  fun_prop

theorem polynomial_shear_is_actually_incompressible : polynomialShear.IncompressibleOn Set.univ := by
  intro point _
  filter_upwards [] with sample
  apply Finset.sum_eq_zero
  intro component _
  fin_cases component <;>
    simp [RandomField.gradientComponent, polynomialShear, polynomialProfile,
      axis, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

noncomputable def pairedProbe : Fin 2 → Event :=
  fun index => ((if index = 0 then (1 : Real) else -1) • axis 0, 0)

theorem polynomial_and_linear_shear_have_the_same_selected_one_point_laws :
    ∀ index : Fin 2,
      shearVelocity.finitePointLaw (fun _ : Fin 1 => pairedProbe index) =
        polynomialShear.finitePointLaw (fun _ : Fin 1 => pairedProbe index) := by
  intro index
  change signLaw.map (fun sample : Real => fun _ : Fin 1 =>
    (sample * (pairedProbe index).1 0) • axis 1) =
    signLaw.map (fun sample : Real => fun _ : Fin 1 =>
      (sample * polynomialProfile ((pairedProbe index).1 0)) • axis 1)
  have firstCoordinate : (pairedProbe 0).1 0 = 1 := by
    simp [pairedProbe, axis, EuclideanSpace.single_apply]
  have secondCoordinate : (pairedProbe 1).1 0 = -1 := by
    simp [pairedProbe, axis, EuclideanSpace.single_apply]
  have positiveProfile : polynomialProfile 1 = 1 := by dsimp [polynomialProfile]; ring
  have negativeProfile : polynomialProfile (-1) = 1 := by dsimp [polynomialProfile]; ring
  by_cases first : index = 0
  · rw [first, firstCoordinate, positiveProfile]
  · have second : index = 1 := by omega
    rw [second, secondCoordinate, negativeProfile,
      signLaw_map _ (by fun_prop), signLaw_map _ (by fun_prop)]
    simp [add_comm]

theorem paired_joint_covariance_is_an_actual_two_point_statistic
    (field : RandomField) (measurable : field.JointlyMeasurable) :
    (∫ values : Fin 2 → Space, values 0 1 * values 1 1 ∂field.finitePointLaw pairedProbe) =
      field.secondMoment (pairedProbe 0) (pairedProbe 1) 1 1 := by
  have product : Measurable (fun values : Fin 2 → Space => values 0 1 * values 1 1) := by fun_prop
  exact integral_map (finite_point_values_are_measurable field measurable pairedProbe).aemeasurable
    product.aestronglyMeasurable

theorem the_two_shear_joint_covariances_are_opposite :
    shearVelocity.secondMoment (pairedProbe 0) (pairedProbe 1) 1 1 = -1 ∧
      polynomialShear.secondMoment (pairedProbe 0) (pairedProbe 1) 1 1 = 1 := by
  have axisValue : axis 1 1 = 1 := by simp [axis, EuclideanSpace.single_apply]
  have firstCoordinate : (pairedProbe 0).1 0 = 1 := by
    simp [pairedProbe, axis, EuclideanSpace.single_apply]
  have secondCoordinate : (pairedProbe 1).1 0 = -1 := by
    simp [pairedProbe, axis, EuclideanSpace.single_apply]
  constructor
  · change (∫ sample : Real, ((sample * (pairedProbe 0).1 0) * axis 1 1) *
      ((sample * (pairedProbe 1).1 0) * axis 1 1) ∂signLaw) = (-1 : Real)
    rw [signLaw_integral, firstCoordinate, secondCoordinate, axisValue]
    ring
  · change (∫ sample : Real, ((sample * polynomialProfile ((pairedProbe 0).1 0)) * axis 1 1) *
      ((sample * polynomialProfile ((pairedProbe 1).1 0)) * axis 1 1) ∂signLaw) = (1 : Real)
    rw [signLaw_integral, firstCoordinate, secondCoordinate, axisValue]
    dsimp [polynomialProfile]
    ring

theorem agreement_of_each_one_point_law_does_not_determine_the_joint_law :
    IsProbabilityMeasure shearVelocity.law ∧ IsProbabilityMeasure polynomialShear.law ∧
      shearVelocity.JointlyMeasurable ∧ polynomialShear.JointlyMeasurable ∧
      shearVelocity.IncompressibleOn Set.univ ∧ polynomialShear.IncompressibleOn Set.univ ∧
      (∀ index : Fin 2, shearVelocity.finitePointLaw (fun _ : Fin 1 => pairedProbe index) =
        polynomialShear.finitePointLaw (fun _ : Fin 1 => pairedProbe index)) ∧
      ¬shearVelocity.finitePointLaw pairedProbe = polynomialShear.finitePointLaw pairedProbe := by
  refine ⟨signLaw_isProbabilityMeasure, signLaw_isProbabilityMeasure,
    shear_is_regular_and_incompressible.1.2.1, polynomial_shear_is_jointly_measurable,
    shear_is_regular_and_incompressible.2, polynomial_shear_is_actually_incompressible,
    polynomial_and_linear_shear_have_the_same_selected_one_point_laws, ?_⟩
  intro equality
  have covariance : shearVelocity.secondMoment (pairedProbe 0) (pairedProbe 1) 1 1 =
      polynomialShear.secondMoment (pairedProbe 0) (pairedProbe 1) 1 1 := by
    calc
      _ = ∫ values : Fin 2 → Space, values 0 1 * values 1 1
          ∂shearVelocity.finitePointLaw pairedProbe :=
        (paired_joint_covariance_is_an_actual_two_point_statistic _
          shear_is_regular_and_incompressible.1.2.1).symm
      _ = ∫ values : Fin 2 → Space, values 0 1 * values 1 1
          ∂polynomialShear.finitePointLaw pairedProbe := by rw [equality]
      _ = _ := paired_joint_covariance_is_an_actual_two_point_statistic _
        polynomial_shear_is_jointly_measurable
  rw [the_two_shear_joint_covariances_are_opposite.1,
    the_two_shear_joint_covariances_are_opposite.2] at covariance
  exact (by norm_num : (-1 : Real) ≠ 1) covariance

def lengthOnlyUnits : Units := ⟨2, 1⟩

theorem the_complete_length_unit_change_preserves_this_linear_shear
    (sample : Real) (point : Event) :
    (rescaleField shearVelocity lengthOnlyUnits).value sample point = shearVelocity.value sample point := by
  change (1 / 2 : Real) • ((sample * ((2 : Real) • point.1) 0) • axis 1) =
    (sample * point.1 0) • axis 1
  simp only [smul_smul, PiLp.smul_apply, smul_eq_mul]
  congr 1
  ring

theorem one_point_law_second_moment_is_its_actual_field_second_moment
    (field : RandomField) (measurable : field.JointlyMeasurable) (point : Event) (component : Fin 3) :
    (∫ values : Fin 1 → Space, ((values 0 component) ^ 2 : Real)
      ∂field.finitePointLaw (fun _ => point)) = field.meanSquare point component := by
  have squared : Measurable (fun values : Fin 1 → Space => ((values 0 component) ^ 2 : Real)) := by fun_prop
  exact integral_map (finite_point_values_are_measurable field measurable _).aemeasurable
    squared.aestronglyMeasurable

theorem coordinate_rescaling_alone_does_not_rescale_the_joint_velocity_law :
    ordinaryEnsemble.Physical ∧ lengthOnlyUnits.Positive ∧
      IsProbabilityMeasure ((rescaleField shearVelocity lengthOnlyUnits).finitePointLaw unitProbe) ∧
      ¬(rescaleField shearVelocity lengthOnlyUnits).finitePointLaw unitProbe =
        shearVelocity.finitePointLaw (lengthOnlyUnits.physicalEvent ∘ unitProbe) := by
  refine ⟨both_shear_ensembles_are_physical.1, (by norm_num [lengthOnlyUnits, Units.Positive]),
    rescaled_joint_law_is_a_probability_law _ _ signLaw_isProbabilityMeasure
      shear_is_regular_and_incompressible.1.2.1 unitProbe, ?_⟩
  intro equality
  have scaledLaw : (rescaleField shearVelocity lengthOnlyUnits).finitePointLaw unitProbe =
      shearVelocity.finitePointLaw unitProbe := by
    change signLaw.map (fun sample : Real => fun index : Fin 1 =>
      (rescaleField shearVelocity lengthOnlyUnits).value sample (unitProbe index)) =
      signLaw.map (fun sample : Real => fun index : Fin 1 => shearVelocity.value sample (unitProbe index))
    congr 1
    funext sample index
    exact the_complete_length_unit_change_preserves_this_linear_shear sample (unitProbe index)
  have coordinates : lengthOnlyUnits.physicalEvent ∘ unitProbe =
      (fun _ : Fin 1 => ((2 : Real) • axis 0, 0)) := by
    funext index
    simp [lengthOnlyUnits, Units.physicalEvent, unitProbe]
  rw [scaledLaw, coordinates] at equality
  have variances : shearVelocity.meanSquare (axis 0, 0) 1 =
      shearVelocity.meanSquare ((2 : Real) • axis 0, 0) 1 := by
    calc
      _ = ∫ values : Fin 1 → Space, ((values 0 1) ^ 2 : Real)
          ∂shearVelocity.finitePointLaw unitProbe :=
        (one_point_law_second_moment_is_its_actual_field_second_moment _
          shear_is_regular_and_incompressible.1.2.1 (axis 0, 0) 1).symm
      _ = ∫ values : Fin 1 → Space, ((values 0 1) ^ 2 : Real)
          ∂shearVelocity.finitePointLaw (fun _ => ((2 : Real) • axis 0, 0)) := by rw [equality]
      _ = _ := one_point_law_second_moment_is_its_actual_field_second_moment _
        shear_is_regular_and_incompressible.1.2.1 ((2 : Real) • axis 0, 0) 1
  have firstVariance : shearVelocity.meanSquare (axis 0, 0) 1 = (1 : Real) := by
    rw [shear_velocity_second_moments_are_computed]
    simp [axis, EuclideanSpace.single_apply]
  have secondVariance : shearVelocity.meanSquare ((2 : Real) • axis 0, 0) 1 = (4 : Real) := by
    rw [shear_velocity_second_moments_are_computed]
    norm_num [axis, EuclideanSpace.single_apply]
  rw [firstVariance, secondVariance] at variances
  exact (by norm_num : (1 : Real) ≠ 4) variances

end Countermodels

end SimilarityLaws

end VelocityIncrements

structure Kolmogorov1941Types where
  Flow : Type u
  Fluid : Type u
  Region : Type u
  Event : Type u
  RelativeCoordinate : Type u
  VelocityField : Type u
  VelocityIncrement : Type u
  DistributionLaw : Type u
  FirstMoment : Type u
  SecondMoment : Type u
  MomentTensor : Type u
  ReynoldsNumber : Type u
  LengthScale : Type u
  TimeScale : Type u
  VelocityScale : Type u
  Viscosity : Type u
  DissipationRate : Type u
  DimensionlessCoordinate : Type u
  UniversalFunction : Type u
  Constant : Type u
  Regime : Type u

inductive SimilarityHypothesisClaim where
  | localIsotropy
  | firstSimilarity
  | secondSimilarity
deriving DecidableEq, Repr

inductive K41Theory where
  | localSimilarityTheory
deriving DecidableEq, Repr

inductive K41Model where
  | selectedLocallyIsotropicFlow
deriving DecidableEq, Repr

inductive K41World where
  | representedHighReInteriorFlow
deriving DecidableEq, Repr

inductive KolmogorovIncompressibleCorrelationDerivation where
  | localIsotropicIncrementTensorAndRadialEquationTwelve
deriving DecidableEq, Repr

inductive K41ModelClaim where
  | randomIncrementSemantics
  | localIsotropyApplicability
  | localMomentStructure
  | firstSimilarityScaling
  | inertialRangeScaling
  | longitudinalTransverseRelations
  | tentativeExperimentalScope
deriving DecidableEq, Repr

/-!
Paper-local physical data and proposition-valued relations. No relation field
supplies a proof of a hypothesis, calculation, scaling law, or grounding
claim.
-/
structure LocalTurbulenceFramework (T : Kolmogorov1941Types) where
  selectedFlow : T.Flow
  selectedFluid : T.Fluid
  selectedRegion : T.Region
  wholeFlowRegion : T.Region
  baseEvent : T.Event
  selectedSampleCount : Nat
  sampledEvents : Fin selectedSampleCount → T.Event
  relativeCoordinates : Fin selectedSampleCount → T.RelativeCoordinate
  selectedIncrementFamily :
    Fin selectedSampleCount → T.VelocityIncrement
  selectedIncrementIndex : Fin selectedSampleCount
  velocitySemantics : VelocityIncrements.SourceData.{u} selectedSampleCount
  eventValueAt : T.Event → VelocityIncrements.Event
  relativeCoordinateValueAt : T.RelativeCoordinate → VelocityIncrements.Event
  regionValueAt : T.Region → Set VelocityIncrements.Event
  velocityFieldValueAt : T.VelocityField → VelocityIncrements.RandomField.{u}
  actualIncrementValueAt :
    T.VelocityIncrement → velocitySemantics.actualVelocity.Sample → VelocityIncrements.Space
  conditionalLawValueAt : T.DistributionLaw →
    MeasureTheory.Measure (Fin selectedSampleCount → VelocityIncrements.Space)
  selectedVelocityField : T.VelocityField
  selectedIncrement : T.VelocityIncrement
  selectedIncrementLaw : T.DistributionLaw
  selectedNormalizedLaw : T.DistributionLaw
  selectedFirstMoment : T.FirstMoment
  longitudinalSecondMoment : T.SecondMoment
  transverseSecondMoment : T.SecondMoment
  selectedMomentTensor : T.MomentTensor
  selectedReynoldsNumber : T.ReynoldsNumber
  externalLengthScale : T.LengthScale
  externalTimeScale : T.TimeScale
  externalVelocityScale : T.VelocityScale
  selectedSeparation : T.LengthScale
  viscousSeparation : T.LengthScale
  inertialSeparation : T.LengthScale
  viscousLengthScale : T.LengthScale
  viscousTimeScale : T.TimeScale
  viscousVelocityScale : T.VelocityScale
  selectedViscosity : T.Viscosity
  selectedDissipationRate : T.DissipationRate
  selectedDimensionlessCoordinate : T.DimensionlessCoordinate
  universalLongitudinalFunction : T.UniversalFunction
  universalConstant : T.Constant

  viscosityValueAt : T.Viscosity → ℝ
  dissipationRateValueAt : T.DissipationRate → ℝ
  lengthScaleValueAt : T.LengthScale → ℝ
  timeScaleValueAt : T.TimeScale → ℝ
  velocityScaleValueAt : T.VelocityScale → ℝ
  dimensionlessCoordinateValueAt : T.DimensionlessCoordinate → ℝ
  secondMomentProfileValueAt : T.SecondMoment → ℝ → ℝ
  universalFunctionValueAt : T.UniversalFunction → ℝ → ℝ
  constantValueAt : T.Constant → ℝ

  outerTimeReading : VelocityIncrements.ScaleRegimes.OuterTimeReading
  localityControls : VelocityIncrements.ScaleRegimes.LocalityControls
  flowDomainAt : T.Flow → Set VelocityIncrements.Event
  scaleSeparationFactorAt : T.Regime → Real
  inertialPath : VelocityIncrements.ScaleRegimes.InertialPath.{u}
  inertialFlowAt : Nat → T.Flow
  similarityEnsembleAt : T.Flow → VelocityIncrements.SimilarityLaws.LocalEnsemble.{u}
  similarityUnitsAt : T.Flow → VelocityIncrements.SimilarityLaws.Units

  randomFieldRegime : T.Regime
  localIsotropyRegime : T.Regime
  firstSimilarityRegime : T.Regime
  inertialRangeRegime : T.Regime
  viscousRangeRegime : T.Regime
  wholeFlowRegime : T.Regime
  experimentalTestRegime : T.Regime

  incompressibleViscousFluidAt : T.Fluid → T.Regime → Prop
  turbulentFlowOfAt : T.Flow → T.Fluid → T.Regime → Prop
  velocityFieldDefinedOnAt :
    T.VelocityField → T.Flow → T.Region → T.Regime → Prop
  velocityComponentsTreatedAsRandomVariablesAt :
    T.VelocityField → T.Region → T.Regime → Prop
  selectedMomentsFiniteAndLocallyBoundedAt :
    T.VelocityField → T.Region → T.Regime → Prop
  eventLiesInRegionAt : T.Event → T.Region → T.Regime → Prop
  allSampledEventsLieInRegionAt :
    {n : Nat} → (Fin n → T.Event) → T.Region → T.Regime → Prop
  relativeCoordinateFamilyDefinedFromBaseEventAt :
    {n : Nat} → (Fin n → T.RelativeCoordinate) → T.Event →
      (Fin n → T.Event) → T.Region → T.Regime → Prop
  velocityIncrementFamilyDefinedRelativeToBaseAt :
    {n : Nat} → (Fin n → T.VelocityIncrement) → T.VelocityField →
      T.Event → (Fin n → T.Event) → T.Regime → Prop
  selectedIncrementIsFamilyComponentAt :
    {n : Nat} → T.VelocityIncrement → (Fin n → T.VelocityIncrement) →
      Fin n → T.Regime → Prop
  conditionalFinitePointIncrementLawDefinedAt :
    {n : Nat} → T.DistributionLaw → (Fin n → T.VelocityIncrement) →
      T.Region → T.Regime → Prop

  locallyHomogeneousAt : T.Flow → T.Region → T.Regime → Prop
  locallyIsotropicAt : T.Flow → T.Region → T.Regime → Prop
  localIsotropyDistinguishedFromWholeFlowIsotropyAt :
    T.Flow → T.Region → T.Region → T.Regime → Prop

  localIsotropyApproximatelyApplicableAt :
    T.Flow → T.Region → T.Regime → Prop

  nestedRippleHierarchySketchedAt : T.Flow → T.Regime → Prop
  energyTransferredFromMeanToSuccessivelySmallerRipplesAt :
    T.Flow → T.Regime → Prop
  smallestRippleEnergyDissipatedByViscosityAt :
    T.Flow → T.Viscosity → T.Regime → Prop
  rippleSketchHeuristicallySupportsLocalIsotropyAt :
    T.Flow → T.Region → T.Regime → Prop
  cascadeMechanismRigorouslyEstablishedAt : T.Flow → T.Regime → Prop


  flowInFirstSimilarityScopeAt : T.Flow → T.Regime → Prop
  viscousLengthScaleCalculatedFromAt :
    T.LengthScale → T.Viscosity → T.DissipationRate → T.Regime → Prop
  viscousTimeScaleCalculatedFromAt :
    T.TimeScale → T.Viscosity → T.DissipationRate → T.Regime → Prop
  viscousVelocityScaleCalculatedFromAt :
    T.VelocityScale → T.Viscosity → T.DissipationRate → T.Regime → Prop
  dimensionlessCoordinateConstructedAt :
    T.DimensionlessCoordinate → T.LengthScale → T.LengthScale →
      T.Regime → Prop
  normalizedLongitudinalMomentRepresentedByAt :
    T.SecondMoment → T.UniversalFunction → T.DimensionlessCoordinate →
      T.VelocityScale → T.Regime → Prop
  constantIsAbsoluteAcrossSelectedFlowsAt :
    T.Constant → T.Regime → Prop
  constantNumericallyDeterminedByDimensionalArgumentAt :
    T.Constant → T.Regime → Prop

  hypothesisAdvancedAt :
    SimilarityHypothesisClaim → T.Regime → Prop
  localIsotropyHypothesisCalledPlausibleAt :
    T.Flow → T.Region → T.Regime → Prop
  hypothesisRigorouslyEstablishedAt :
    SimilarityHypothesisClaim → T.Regime → Prop
  calculatedConsequencesOfferedForExperimentalTestAt :
    T.Flow → T.Regime → Prop
  exactGlobalValidityClaimedAt : T.Flow → T.Regime → Prop

  modelOfTheory : K41Model → K41Theory → Prop
  modelRepresentsWorldAt : K41Model → K41World → T.Regime → Prop
  modelEntailsClaimAt : K41Model → K41ModelClaim → T.Regime → Prop
  theoryEntailsClaimAt : K41Theory → K41ModelClaim → T.Regime → Prop
  claimTrueInWorldAt : K41World → K41ModelClaim → T.Regime → Prop

namespace LocalTurbulenceFramework

variable {T : Kolmogorov1941Types}

noncomputable def selectedOuterScales (framework : LocalTurbulenceFramework T) :
    VelocityIncrements.ScaleRegimes.OuterScales where
  length := framework.lengthScaleValueAt framework.externalLengthScale
  speed := framework.velocityScaleValueAt framework.externalVelocityScale
  viscosity := framework.viscosityValueAt framework.selectedViscosity

noncomputable def selectedReynoldsValue (framework : LocalTurbulenceFramework T) : Real :=
  framework.selectedOuterScales.reynolds

def reynoldsNumberBuiltFromWholeFlowScalesAt (framework : LocalTurbulenceFramework T)
    (number : T.ReynoldsNumber) (flow : T.Flow) (length : T.LengthScale)
    (speed : T.VelocityScale) (viscosity : T.Viscosity) (regime : T.Regime) : Prop :=
  number = framework.selectedReynoldsNumber ∧ flow = framework.selectedFlow ∧
    length = framework.externalLengthScale ∧ speed = framework.externalVelocityScale ∧
    viscosity = framework.selectedViscosity ∧ regime = framework.localIsotropyRegime ∧
    framework.selectedOuterScales.Positive

/-- The temporal convention is data: the literal printed U/L and an explicit
L/U correction cannot silently replace one another. -/
def externalTimeScaleBuiltFromAt (framework : LocalTurbulenceFramework T)
    (time : T.TimeScale) (length : T.LengthScale) (speed : T.VelocityScale)
    (regime : T.Regime) : Prop :=
  time = framework.externalTimeScale ∧ length = framework.externalLengthScale ∧
    speed = framework.externalVelocityScale ∧ regime = framework.localIsotropyRegime ∧
    framework.selectedOuterScales.Positive ∧
    framework.timeScaleValueAt time = VelocityIncrements.ScaleRegimes.comparisonTime
      framework.outerTimeReading framework.selectedOuterScales

def reynoldsNumberVeryLargeAt (framework : LocalTurbulenceFramework T)
    (number : T.ReynoldsNumber) (regime : T.Regime) : Prop :=
  number = framework.selectedReynoldsNumber ∧ regime = framework.localIsotropyRegime ∧
    1 < framework.localityControls.reynoldsCutoff ∧
    framework.localityControls.reynoldsCutoff < framework.selectedReynoldsValue

def regionSpatiallySmallComparedWithAt (framework : LocalTurbulenceFramework T)
    (region : T.Region) (length : T.LengthScale) (regime : T.Regime) : Prop :=
  region = framework.selectedRegion ∧ length = framework.externalLengthScale ∧
    regime = framework.localIsotropyRegime ∧
    VelocityIncrements.ScaleRegimes.SpatiallySmall framework.localityControls.spatialFraction
      (framework.lengthScaleValueAt length) (framework.regionValueAt region)

def regionTemporallyShortComparedWithAt (framework : LocalTurbulenceFramework T)
    (region : T.Region) (time : T.TimeScale) (regime : T.Regime) : Prop :=
  region = framework.selectedRegion ∧ time = framework.externalTimeScale ∧
    regime = framework.localIsotropyRegime ∧
    VelocityIncrements.ScaleRegimes.TemporallySmall framework.localityControls.temporalFraction
      (framework.timeScaleValueAt time) (framework.regionValueAt region)

def regionInteriorToFlowAt (framework : LocalTurbulenceFramework T)
    (region : T.Region) (flow : T.Flow) (regime : T.Regime) : Prop :=
  region = framework.selectedRegion ∧ flow = framework.selectedFlow ∧
    regime = framework.localIsotropyRegime ∧ (framework.regionValueAt region).Nonempty ∧
    framework.regionValueAt region ⊆ interior (framework.flowDomainAt flow)

def regionAwayFromBoundariesAt (framework : LocalTurbulenceFramework T)
    (region : T.Region) (flow : T.Flow) (regime : T.Regime) : Prop :=
  region = framework.selectedRegion ∧ flow = framework.selectedFlow ∧
    regime = framework.localIsotropyRegime ∧
    0 < framework.localityControls.spatialMargin ∧ 0 < framework.localityControls.temporalMargin ∧
    VelocityIncrements.ScaleRegimes.spacetimeTube framework.localityControls.spatialMargin
      framework.localityControls.temporalMargin (framework.regionValueAt region) ⊆
        framework.flowDomainAt flow

def regionAwayFromFlowSingularitiesAt (framework : LocalTurbulenceFramework T)
    (region : T.Region) (flow : T.Flow) (regime : T.Regime) : Prop :=
  region = framework.selectedRegion ∧ flow = framework.selectedFlow ∧
    regime = framework.localIsotropyRegime ∧
    0 < framework.localityControls.spatialMargin ∧ 0 < framework.localityControls.temporalMargin ∧
    VelocityIncrements.ScaleRegimes.spacetimeTube framework.localityControls.spatialMargin
      framework.localityControls.temporalMargin (framework.regionValueAt region) ⊆
        {point | VelocityIncrements.ScaleRegimes.RegularAt
          framework.velocitySemantics.actualVelocity point}

/-- Chosen multiplicative separation factors instantiate the paper's
qualitative inequalities; they are not predictions of a universal cutoff. -/
def separationLargeComparedWithAt (framework : LocalTurbulenceFramework T)
    (separation scale : T.LengthScale) (regime : T.Regime) : Prop :=
  1 < framework.scaleSeparationFactorAt regime ∧
    0 < framework.lengthScaleValueAt scale ∧
    framework.scaleSeparationFactorAt regime * framework.lengthScaleValueAt scale <
      framework.lengthScaleValueAt separation

def separationSmallComparedWithAt (framework : LocalTurbulenceFramework T)
    (separation scale : T.LengthScale) (regime : T.Regime) : Prop :=
  1 < framework.scaleSeparationFactorAt regime ∧
    0 < framework.lengthScaleValueAt separation ∧
    framework.scaleSeparationFactorAt regime * framework.lengthScaleValueAt separation <
      framework.lengthScaleValueAt scale

/-- Bind the source's selected roles to actual spacetime events, velocity
differences, and the selected conditional probability measure. -/
def ActualIncrementRepresentationAt (framework : LocalTurbulenceFramework T) : Prop :=
  framework.velocitySemantics.actualVelocity =
      framework.velocityFieldValueAt framework.selectedVelocityField ∧
    framework.velocitySemantics.base = framework.eventValueAt framework.baseEvent ∧
      framework.velocitySemantics.region = framework.regionValueAt framework.selectedRegion ∧
        (∀ index, framework.velocitySemantics.relative index =
          framework.relativeCoordinateValueAt (framework.relativeCoordinates index)) ∧
        (∀ index, framework.eventValueAt (framework.sampledEvents index) =
          VelocityIncrements.eventFromRelative framework.velocitySemantics.base
            framework.velocitySemantics.baseVelocity (framework.velocitySemantics.relative index)) ∧
        (∀ index sample,
          framework.actualIncrementValueAt (framework.selectedIncrementFamily index) sample =
            framework.velocitySemantics.actualVelocity.movingIncrementFamily
              framework.velocitySemantics.base
              framework.velocitySemantics.relative sample index) ∧
        framework.selectedIncrement =
          framework.selectedIncrementFamily framework.selectedIncrementIndex ∧
        framework.conditionalLawValueAt framework.selectedIncrementLaw =
          framework.velocitySemantics.selectedActualLaw

/-- A derivative is computed from the profile; it is not independently
assignable. Differentiability is required by the radial source formula. -/
noncomputable def longitudinalSecondMomentDerivativeValueAt
    (framework : LocalTurbulenceFramework T) (moment : T.SecondMoment) (radius : Real) : Real :=
  deriv (framework.secondMomentProfileValueAt moment) radius

def firstIncrementMomentIsZeroAt (framework : LocalTurbulenceFramework T)
    (moment : T.FirstMoment) (increment : T.VelocityIncrement) (regime : T.Regime) : Prop :=
  moment = framework.selectedFirstMoment ∧ increment = framework.selectedIncrement ∧
    regime = framework.localIsotropyRegime ∧
      framework.velocitySemantics.retainedIncrements.CenteredOn
        framework.velocitySemantics.spatialOffsets

def secondMomentTensorHasIsotropicFormAt (framework : LocalTurbulenceFramework T)
    (tensor : T.MomentTensor) (increment : T.VelocityIncrement) (regime : T.Regime) : Prop :=
  tensor = framework.selectedMomentTensor ∧ increment = framework.selectedIncrement ∧
    regime = framework.localIsotropyRegime ∧
      framework.velocitySemantics.retainedIncrements.TwoPointReductionOn
        framework.velocitySemantics.spatialOffsets ∧
      framework.velocitySemantics.retainedIncrements.IsotropicTensorOn
        framework.velocitySemantics.spatialOffsets ∧
      framework.velocitySemantics.retainedIncrements.OriginMomentCalculations

def longitudinalMomentExtractedFromTensorAt (framework : LocalTurbulenceFramework T)
    (moment : T.SecondMoment) (tensor : T.MomentTensor)
    (separation : T.LengthScale) (regime : T.Regime) : Prop :=
  moment = framework.longitudinalSecondMoment ∧ tensor = framework.selectedMomentTensor ∧
    separation = framework.selectedSeparation ∧ regime = framework.localIsotropyRegime ∧
      ∀ radius, framework.secondMomentProfileValueAt moment radius =
        framework.velocitySemantics.retainedIncrements.longitudinalMoment radius

def transverseMomentExtractedFromTensorAt (framework : LocalTurbulenceFramework T)
    (moment : T.SecondMoment) (tensor : T.MomentTensor)
    (separation : T.LengthScale) (regime : T.Regime) : Prop :=
  moment = framework.transverseSecondMoment ∧ tensor = framework.selectedMomentTensor ∧
    separation = framework.selectedSeparation ∧ regime = framework.localIsotropyRegime ∧
      ∀ radius, framework.secondMomentProfileValueAt moment radius =
        framework.velocitySemantics.retainedIncrements.transverseMoment radius

def localMomentSeparationAdmissibleAt (framework : LocalTurbulenceFramework T)
    (radius : Real) (region : T.Region) (regime : T.Regime) : Prop :=
  region = framework.selectedRegion ∧ regime = framework.localIsotropyRegime ∧
    framework.velocitySemantics.base ∈ framework.velocitySemantics.region ∧
      ∀ direction : VelocityIncrements.Space, ‖direction‖ = 1 →
        radius • direction ∈ framework.velocitySemantics.spatialOffsets

def incompressibilityRelatesLongitudinalAndTransverseMomentsAt
    (framework : LocalTurbulenceFramework T) (longitudinal transverse : T.SecondMoment)
    (separation : T.LengthScale) (regime : T.Regime) : Prop :=
  longitudinal = framework.longitudinalSecondMoment ∧
    transverse = framework.transverseSecondMoment ∧
      separation = framework.selectedSeparation ∧ regime = framework.localIsotropyRegime ∧
        ∀ radius, 0 < radius →
          framework.localMomentSeparationAdmissibleAt radius framework.selectedRegion regime →
            DifferentiableAt Real (framework.secondMomentProfileValueAt longitudinal) radius ∧
              radius * framework.longitudinalSecondMomentDerivativeValueAt longitudinal radius =
                2 * (framework.secondMomentProfileValueAt transverse radius -
                  framework.secondMomentProfileValueAt longitudinal radius)

def dissipationCalculatedFromVelocityGradientsAt (framework : LocalTurbulenceFramework T)
    (dissipation : T.DissipationRate) (velocity : T.VelocityField)
    (viscosity : T.Viscosity) (regime : T.Regime) : Prop :=
  dissipation = framework.selectedDissipationRate ∧ velocity = framework.selectedVelocityField ∧
    viscosity = framework.selectedViscosity ∧ regime = framework.localIsotropyRegime ∧
      framework.dissipationRateValueAt dissipation =
        framework.velocitySemantics.retainedIncrements.strainDissipation
          (framework.viscosityValueAt viscosity) ∧
      framework.dissipationRateValueAt dissipation =
        15 * framework.viscosityValueAt viscosity *
          framework.velocitySemantics.retainedIncrements.gradientMeanSquare (0, 0) 0 0

def RandomIncrementSetup
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.incompressibleViscousFluidAt
      framework.selectedFluid framework.randomFieldRegime ∧
    framework.turbulentFlowOfAt
        framework.selectedFlow framework.selectedFluid
          framework.randomFieldRegime ∧
      framework.velocityFieldDefinedOnAt
          framework.selectedVelocityField framework.selectedFlow
            framework.selectedRegion framework.randomFieldRegime ∧
        framework.velocityComponentsTreatedAsRandomVariablesAt
            framework.selectedVelocityField framework.selectedRegion
              framework.randomFieldRegime ∧
          framework.selectedMomentsFiniteAndLocallyBoundedAt
              framework.selectedVelocityField framework.selectedRegion
                framework.randomFieldRegime ∧
            framework.eventLiesInRegionAt
                framework.baseEvent framework.selectedRegion
                  framework.randomFieldRegime ∧
              framework.allSampledEventsLieInRegionAt
                  framework.sampledEvents framework.selectedRegion
                    framework.randomFieldRegime ∧
                framework.relativeCoordinateFamilyDefinedFromBaseEventAt
                    framework.relativeCoordinates framework.baseEvent
                      framework.sampledEvents framework.selectedRegion
                        framework.randomFieldRegime ∧
                  framework.velocityIncrementFamilyDefinedRelativeToBaseAt
                      framework.selectedIncrementFamily
                        framework.selectedVelocityField framework.baseEvent
                          framework.sampledEvents framework.randomFieldRegime ∧
                    framework.selectedIncrementIsFamilyComponentAt
                        framework.selectedIncrement
                          framework.selectedIncrementFamily
                            framework.selectedIncrementIndex
                              framework.randomFieldRegime ∧
                      framework.conditionalFinitePointIncrementLawDefinedAt
                        framework.selectedIncrementLaw
                          framework.selectedIncrementFamily
                            framework.selectedRegion framework.randomFieldRegime ∧
                        framework.ActualIncrementRepresentationAt ∧
                          framework.velocitySemantics.ActualSetup ∧
                            framework.velocitySemantics.actualVelocity.IncompressibleOn
                              framework.velocitySemantics.region

theorem random_increment_setup_determines_conditional_version_scope
    (framework : LocalTurbulenceFramework T) (setup : framework.RandomIncrementSetup) :
    framework.velocitySemantics.ConditionalVersionScope := by
  rcases setup with
    ⟨_fluid, _flow, _field, _random, _moments, _base, _events,
      _relative, _increments, _component, _conditional, _representation, actual, _incompressible⟩
  exact framework.velocitySemantics.actual_setup_exposes_the_conditional_version_scope actual

def LocalHomogeneityDefinition
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.locallyHomogeneousAt
      framework.selectedFlow framework.selectedRegion
        framework.localIsotropyRegime ↔
    VelocityIncrements.LocallyHomogeneous
      (VelocityIncrements.actualDescription framework.velocitySemantics.conditionalIncrements)
      framework.velocitySemantics.region

def LocalIsotropyDefinition
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.locallyIsotropicAt
      framework.selectedFlow framework.selectedRegion
        framework.localIsotropyRegime ↔
    VelocityIncrements.LocallyIsotropic
      (VelocityIncrements.actualDescription framework.velocitySemantics.conditionalIncrements)
      framework.velocitySemantics.region

def LocalDefinitionsResult
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.RandomIncrementSetup ∧
    framework.LocalHomogeneityDefinition ∧
      framework.LocalIsotropyDefinition ∧
        framework.localIsotropyDistinguishedFromWholeFlowIsotropyAt
          framework.selectedFlow framework.selectedRegion
            framework.wholeFlowRegion framework.localIsotropyRegime ∧
          framework.velocitySemantics.ConditionalVersionScope

theorem relative_increment_laws_define_local_homogeneity_and_isotropy
    (framework : LocalTurbulenceFramework T)
    (setup : framework.RandomIncrementSetup)
    (versionScope : framework.velocitySemantics.ConditionalVersionScope)
    (homogeneityDefinition : framework.LocalHomogeneityDefinition)
    (isotropyDefinition : framework.LocalIsotropyDefinition)
    (distinction :
      framework.localIsotropyDistinguishedFromWholeFlowIsotropyAt
        framework.selectedFlow framework.selectedRegion
          framework.wholeFlowRegion framework.localIsotropyRegime) :
    framework.LocalDefinitionsResult :=
  ⟨setup, homogeneityDefinition, isotropyDefinition, distinction, versionScope⟩

theorem local_definitions_retain_actual_conditional_increment_semantics
    (framework : LocalTurbulenceFramework T)
    (definitions : framework.LocalDefinitionsResult) :
    framework.ActualIncrementRepresentationAt ∧
      framework.velocitySemantics.ActualSetup ∧
      framework.velocitySemantics.actualVelocity.IncompressibleOn
        framework.velocitySemantics.region ∧
      MeasureTheory.IsProbabilityMeasure
        (framework.conditionalLawValueAt framework.selectedIncrementLaw) := by
  rcases definitions.1 with
    ⟨_fluid, _flow, _field, _random, _moments, _base, _events,
      _relative, _increments, _component, _conditional,
      representation, setup, incompressible⟩
  refine ⟨representation, setup, incompressible, ?_⟩
  rcases representation with
    ⟨_fieldRole, _baseRole, _regionRole, _relativeRole, _eventRole,
      _incrementRole, _componentRole, lawRole⟩
  rw [lawRole]
  exact framework.velocitySemantics.actual_setup_normalizes_the_selected_conditional_law setup

theorem the_selected_increment_is_an_actual_velocity_difference
    (framework : LocalTurbulenceFramework T)
    (definitions : framework.LocalDefinitionsResult) :
    ∀ sample,
      framework.actualIncrementValueAt framework.selectedIncrement sample =
        framework.velocitySemantics.actualVelocity.value sample
            (VelocityIncrements.eventFromRelative framework.velocitySemantics.base
              (framework.velocitySemantics.actualVelocity.value sample framework.velocitySemantics.base)
              (framework.velocitySemantics.relative framework.selectedIncrementIndex)) -
          framework.velocitySemantics.actualVelocity.value sample framework.velocitySemantics.base := by
  have representation :=
    (framework.local_definitions_retain_actual_conditional_increment_semantics definitions).1
  rcases representation with
    ⟨_fieldRole, _baseRole, _regionRole, _relativeRole, _eventRole,
      incrementRole, componentRole, _lawRole⟩
  intro sample
  rw [componentRole]
  exact incrementRole framework.selectedIncrementIndex sample

theorem the_conditioned_increment_uses_the_specified_source_point
    (framework : LocalTurbulenceFramework T) (definitions : framework.LocalDefinitionsResult)
    (sample : framework.velocitySemantics.actualVelocity.Sample)
    (conditioned : framework.velocitySemantics.actualVelocity.value sample
      framework.velocitySemantics.base = framework.velocitySemantics.baseVelocity) :
    framework.actualIncrementValueAt framework.selectedIncrement sample =
      framework.velocitySemantics.actualVelocity.value sample
          (framework.eventValueAt (framework.sampledEvents framework.selectedIncrementIndex)) -
        framework.velocitySemantics.actualVelocity.value sample framework.velocitySemantics.base := by
  have representation :=
    (framework.local_definitions_retain_actual_conditional_increment_semantics definitions).1
  rcases representation with
    ⟨_fieldRole, _baseRole, _regionRole, _relativeRole, eventRole,
      _incrementRole, _componentRole, _lawRole⟩
  rw [framework.the_selected_increment_is_an_actual_velocity_difference definitions sample,
    conditioned, ← eventRole framework.selectedIncrementIndex]

theorem the_named_increment_joint_law_reconstructs_its_actual_conditional_kernel
    (framework : LocalTurbulenceFramework T) (definitions : framework.LocalDefinitionsResult) :
    framework.velocitySemantics.actualVelocity.law.map
        (fun sample =>
          (framework.velocitySemantics.actualVelocity.value sample framework.velocitySemantics.base,
            fun index => framework.actualIncrementValueAt
              (framework.selectedIncrementFamily index) sample)) =
      (framework.velocitySemantics.actualVelocity.law.map
        (fun sample => framework.velocitySemantics.actualVelocity.value sample
          framework.velocitySemantics.base)).compProd
        (framework.velocitySemantics.conditionalIncrements framework.selectedSampleCount
          framework.velocitySemantics.base framework.velocitySemantics.relative) := by
  have semantics :=
    framework.local_definitions_retain_actual_conditional_increment_semantics definitions
  have setup := semantics.2.1
  have conditional := setup.2.1 framework.selectedSampleCount
    framework.velocitySemantics.base setup.2.2.2.1 framework.velocitySemantics.relative
  rcases semantics.1 with
    ⟨_fieldRole, _baseRole, _regionRole, _relativeRole, _eventRole,
      incrementRole, _componentRole, _lawRole⟩
  calc
    _ = framework.velocitySemantics.actualVelocity.law.map
        (fun sample =>
          (framework.velocitySemantics.actualVelocity.value sample framework.velocitySemantics.base,
            framework.velocitySemantics.actualVelocity.movingIncrementFamily
              framework.velocitySemantics.base framework.velocitySemantics.relative sample)) := by
      congr 1
      funext sample
      apply Prod.ext
      · rfl
      · funext index
        exact incrementRole index sample
    _ = _ := conditional.2.2.2.2

def HighReInteriorSetup
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.reynoldsNumberBuiltFromWholeFlowScalesAt
      framework.selectedReynoldsNumber framework.selectedFlow
        framework.externalLengthScale framework.externalVelocityScale
          framework.selectedViscosity framework.localIsotropyRegime ∧
    framework.externalTimeScaleBuiltFromAt
        framework.externalTimeScale framework.externalLengthScale
          framework.externalVelocityScale framework.localIsotropyRegime ∧
      framework.reynoldsNumberVeryLargeAt
          framework.selectedReynoldsNumber framework.localIsotropyRegime ∧
        framework.regionSpatiallySmallComparedWithAt
            framework.selectedRegion framework.externalLengthScale
              framework.localIsotropyRegime ∧
          framework.regionTemporallyShortComparedWithAt
              framework.selectedRegion framework.externalTimeScale
                framework.localIsotropyRegime ∧
            framework.regionInteriorToFlowAt
                framework.selectedRegion framework.selectedFlow
                  framework.localIsotropyRegime ∧
              framework.regionAwayFromBoundariesAt
                  framework.selectedRegion framework.selectedFlow
                    framework.localIsotropyRegime ∧
                framework.regionAwayFromFlowSingularitiesAt
                  framework.selectedRegion framework.selectedFlow
                    framework.localIsotropyRegime

theorem high_reynolds_setup_requires_a_genuinely_large_computed_ratio
    (framework : LocalTurbulenceFramework T) (setup : framework.HighReInteriorSetup) :
    1 < framework.lengthScaleValueAt framework.externalLengthScale *
      framework.velocityScaleValueAt framework.externalVelocityScale /
        framework.viscosityValueAt framework.selectedViscosity := by
  have high := setup.2.2.1
  exact lt_trans high.2.2.1 high.2.2.2

theorem high_reynolds_setup_bounds_actual_spatial_and_temporal_extents
    (framework : LocalTurbulenceFramework T) (setup : framework.HighReInteriorSetup)
    (first second : VelocityIncrements.Event)
    (firstIn : first ∈ framework.regionValueAt framework.selectedRegion)
    (secondIn : second ∈ framework.regionValueAt framework.selectedRegion) :
    dist first.1 second.1 < framework.lengthScaleValueAt framework.externalLengthScale ∧
      |first.2 - second.2| < framework.timeScaleValueAt framework.externalTimeScale := by
  have spatial := setup.2.2.2.1.2.2.2
  have temporal := setup.2.2.2.2.1.2.2.2
  constructor
  · have bound := spatial.2.2.2 first firstIn second secondIn
    have fraction := spatial.2.2.1
    have positive := spatial.1
    nlinarith
  · have bound := temporal.2.2.2 first firstIn second secondIn
    have fraction := temporal.2.2.1
    have positive := temporal.1
    nlinarith

theorem high_reynolds_setup_has_an_inhabited_interior_region
    (framework : LocalTurbulenceFramework T) (setup : framework.HighReInteriorSetup) :
    (framework.regionValueAt framework.selectedRegion).Nonempty ∧
      framework.regionValueAt framework.selectedRegion ⊆
        interior (framework.flowDomainAt framework.selectedFlow) :=
  setup.2.2.2.2.2.1.2.2.2

def LocalIsotropyApplicabilityHypothesis
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.LocalDefinitionsResult →
    framework.HighReInteriorSetup →
      framework.velocitySemantics.RetainedSetup ∧
        framework.velocitySemantics.RetainedLocalIsotropy ∧
            framework.localIsotropyApproximatelyApplicableAt
                framework.selectedFlow framework.selectedRegion
                  framework.localIsotropyRegime ∧
              framework.hypothesisAdvancedAt
                  .localIsotropy framework.localIsotropyRegime ∧
                framework.localIsotropyHypothesisCalledPlausibleAt
                    framework.selectedFlow framework.selectedRegion
                      framework.localIsotropyRegime ∧
                  ¬framework.hypothesisRigorouslyEstablishedAt
                    .localIsotropy framework.localIsotropyRegime

def CascadeHeuristicAssessment
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.nestedRippleHierarchySketchedAt
      framework.selectedFlow framework.localIsotropyRegime ∧
    framework.energyTransferredFromMeanToSuccessivelySmallerRipplesAt
        framework.selectedFlow framework.localIsotropyRegime ∧
      framework.smallestRippleEnergyDissipatedByViscosityAt
          framework.selectedFlow framework.selectedViscosity
            framework.localIsotropyRegime ∧
        framework.rippleSketchHeuristicallySupportsLocalIsotropyAt
            framework.selectedFlow framework.selectedRegion
              framework.localIsotropyRegime ∧
          ¬framework.cascadeMechanismRigorouslyEstablishedAt
            framework.selectedFlow framework.localIsotropyRegime

def LocalIsotropyApplicabilityResult
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.LocalDefinitionsResult ∧
    framework.HighReInteriorSetup ∧
      (framework.velocitySemantics.RetainedSetup ∧
        framework.velocitySemantics.RetainedLocalIsotropy) ∧
        framework.velocitySemantics.SelectedLawCorrespondence ∧
        framework.localIsotropyApproximatelyApplicableAt
            framework.selectedFlow framework.selectedRegion
              framework.localIsotropyRegime ∧
          framework.hypothesisAdvancedAt
              .localIsotropy framework.localIsotropyRegime ∧
            framework.localIsotropyHypothesisCalledPlausibleAt
                framework.selectedFlow framework.selectedRegion
                  framework.localIsotropyRegime ∧
              ¬framework.hypothesisRigorouslyEstablishedAt
                  .localIsotropy framework.localIsotropyRegime ∧
                framework.CascadeHeuristicAssessment

theorem high_reynolds_interior_scope_supports_tentative_local_isotropy
    (framework : LocalTurbulenceFramework T)
    (definitions : framework.LocalDefinitionsResult)
    (setup : framework.HighReInteriorSetup)
    (hypothesis : framework.LocalIsotropyApplicabilityHypothesis)
    (correspondence : framework.velocitySemantics.SelectedLawCorrespondence)
    (heuristic : framework.CascadeHeuristicAssessment) :
    framework.LocalIsotropyApplicabilityResult := by
  rcases hypothesis definitions setup with
    ⟨retainedSetup, retainedIsotropy, approximatelyApplicable,
      advanced, plausible, notEstablished⟩
  exact
    ⟨definitions, setup, ⟨retainedSetup, retainedIsotropy⟩, correspondence,
      approximatelyApplicable, advanced,
      plausible, notEstablished, heuristic⟩

def IsotropicMomentSetup
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.velocitySemantics.RetainedSetup ∧
    framework.velocitySemantics.RetainedLocalIsotropy

theorem local_isotropy_result_supplies_isotropic_moment_setup
    (framework : LocalTurbulenceFramework T)
    (applicability : framework.LocalIsotropyApplicabilityResult) :
    framework.IsotropicMomentSetup :=
  applicability.2.2.1

theorem local_applicability_retains_an_explicit_probability_error_bound
    (framework : LocalTurbulenceFramework T)
    (applicability : framework.LocalIsotropyApplicabilityResult)
    (event : Set (Fin framework.selectedSampleCount → VelocityIncrements.Space))
    (eventMeasurable : MeasurableSet event) :
    |(framework.velocitySemantics.selectedActualLaw event).toReal -
      (framework.velocitySemantics.selectedRetainedLaw event).toReal| ≤
        framework.velocitySemantics.lawTolerance :=
  applicability.2.2.2.1.2.2.2.2 event eventMeasurable

def IsotropicMomentCalculation
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.IsotropicMomentSetup →
    framework.firstIncrementMomentIsZeroAt
        framework.selectedFirstMoment framework.selectedIncrement
          framework.localIsotropyRegime ∧
      framework.secondMomentTensorHasIsotropicFormAt
          framework.selectedMomentTensor framework.selectedIncrement
            framework.localIsotropyRegime ∧
        framework.longitudinalMomentExtractedFromTensorAt
            framework.longitudinalSecondMoment framework.selectedMomentTensor
              framework.selectedSeparation framework.localIsotropyRegime ∧
          framework.transverseMomentExtractedFromTensorAt
            framework.transverseSecondMoment framework.selectedMomentTensor
              framework.selectedSeparation framework.localIsotropyRegime

def IsotropicMomentResult
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.IsotropicMomentSetup ∧
    framework.firstIncrementMomentIsZeroAt
        framework.selectedFirstMoment framework.selectedIncrement
          framework.localIsotropyRegime ∧
      framework.secondMomentTensorHasIsotropicFormAt
          framework.selectedMomentTensor framework.selectedIncrement
            framework.localIsotropyRegime ∧
        framework.longitudinalMomentExtractedFromTensorAt
            framework.longitudinalSecondMoment framework.selectedMomentTensor
              framework.selectedSeparation framework.localIsotropyRegime ∧
          framework.transverseMomentExtractedFromTensorAt
            framework.transverseSecondMoment framework.selectedMomentTensor
              framework.selectedSeparation framework.localIsotropyRegime

theorem local_isotropy_determines_selected_moment_structure_without_incompressibility
    (framework : LocalTurbulenceFramework T)
    (isotropy : framework.IsotropicMomentSetup)
    (calculation : framework.IsotropicMomentCalculation) :
    framework.IsotropicMomentResult :=
  ⟨isotropy, calculation isotropy⟩

theorem retained_moment_profiles_are_computed_squared_increments
    (framework : LocalTurbulenceFramework T)
    (moments : framework.IsotropicMomentResult) :
    (∀ radius, framework.secondMomentProfileValueAt framework.longitudinalSecondMoment radius =
      framework.velocitySemantics.retainedIncrements.longitudinalMoment radius) ∧
    (∀ radius, framework.secondMomentProfileValueAt framework.transverseSecondMoment radius =
      framework.velocitySemantics.retainedIncrements.transverseMoment radius) :=
  ⟨moments.2.2.2.1.2.2.2.2, moments.2.2.2.2.2.2.2.2⟩

def IncompressibleMomentSetup
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.incompressibleViscousFluidAt
      framework.selectedFluid framework.localIsotropyRegime ∧
    framework.turbulentFlowOfAt
      framework.selectedFlow framework.selectedFluid
        framework.localIsotropyRegime ∧
      framework.velocitySemantics.retainedIncrements.IncompressibleOn
        {point | point.2 = 0 ∧ point.1 ∈ framework.velocitySemantics.spatialOffsets}

/-- Russian original p. 479, equation (12): incompressibility relates the
radial derivative of the longitudinal increment moment to the difference
between its transverse and longitudinal moments. The local positive-radius
domain and a nonzero selected moment prevent a vacuous tensor constraint. -/
def EquationTwelveIncompressibleMomentFormulaAt
    (framework : LocalTurbulenceFramework T) : Prop :=
  0 < framework.lengthScaleValueAt framework.selectedSeparation /\
    framework.localMomentSeparationAdmissibleAt
        (framework.lengthScaleValueAt framework.selectedSeparation)
          framework.selectedRegion framework.localIsotropyRegime /\
      framework.secondMomentProfileValueAt
          framework.longitudinalSecondMoment
            (framework.lengthScaleValueAt framework.selectedSeparation) ≠ 0 /\
        ∀ separation,
          0 < separation ->
            framework.localMomentSeparationAdmissibleAt
                separation framework.selectedRegion
                  framework.localIsotropyRegime ->
              DifferentiableAt Real
                  (framework.secondMomentProfileValueAt framework.longitudinalSecondMoment)
                  separation ∧
                separation *
                  framework.longitudinalSecondMomentDerivativeValueAt
                    framework.longitudinalSecondMoment separation =
                2 *
                  (framework.secondMomentProfileValueAt
                      framework.transverseSecondMoment separation -
                    framework.secondMomentProfileValueAt
                      framework.longitudinalSecondMoment separation)

def IncompressibilityMomentCalculation
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.IsotropicMomentResult →
    framework.IncompressibleMomentSetup →
      framework.incompressibilityRelatesLongitudinalAndTransverseMomentsAt
          framework.longitudinalSecondMoment
            framework.transverseSecondMoment framework.selectedSeparation
              framework.localIsotropyRegime ∧
        framework.dissipationCalculatedFromVelocityGradientsAt
          framework.selectedDissipationRate framework.selectedVelocityField
            framework.selectedViscosity framework.localIsotropyRegime ∧
          framework.EquationTwelveIncompressibleMomentFormulaAt

def LocalMomentResult
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.IsotropicMomentResult ∧
    framework.IncompressibleMomentSetup ∧
      framework.incompressibilityRelatesLongitudinalAndTransverseMomentsAt
          framework.longitudinalSecondMoment
            framework.transverseSecondMoment framework.selectedSeparation
              framework.localIsotropyRegime ∧
        framework.dissipationCalculatedFromVelocityGradientsAt
          framework.selectedDissipationRate framework.selectedVelocityField
            framework.selectedViscosity framework.localIsotropyRegime ∧
          framework.EquationTwelveIncompressibleMomentFormulaAt

theorem incompressibility_adds_moment_relation_and_dissipation
    (framework : LocalTurbulenceFramework T)
    (isotropicMoments : framework.IsotropicMomentResult)
    (setup : framework.IncompressibleMomentSetup)
    (calculation : framework.IncompressibilityMomentCalculation) :
    framework.LocalMomentResult :=
  ⟨isotropicMoments, setup, calculation isotropicMoments setup⟩

theorem local_moment_result_retains_printed_incompressibility_equation_twelve
    (framework : LocalTurbulenceFramework T)
    (result : framework.LocalMomentResult) :
    framework.EquationTwelveIncompressibleMomentFormulaAt :=
  result.2.2.2.2

theorem local_moment_result_has_an_actual_radial_derivative
    (framework : LocalTurbulenceFramework T)
    (result : framework.LocalMomentResult) (radius : Real)
    (positive : 0 < radius)
    (admissible : framework.localMomentSeparationAdmissibleAt radius
      framework.selectedRegion framework.localIsotropyRegime) :
    HasDerivAt framework.velocitySemantics.retainedIncrements.longitudinalMoment
      (2 * (framework.velocitySemantics.retainedIncrements.transverseMoment radius -
        framework.velocitySemantics.retainedIncrements.longitudinalMoment radius) / radius)
      radius := by
  obtain ⟨longitudinal, transverse⟩ :=
    framework.retained_moment_profiles_are_computed_squared_increments result.1
  have formula :=
    framework.local_moment_result_retains_printed_incompressibility_equation_twelve result
  obtain ⟨differentiable, radial⟩ :=
    formula.2.2.2 radius positive admissible
  simp only [longitudinalSecondMomentDerivativeValueAt] at radial
  rw [funext longitudinal] at differentiable radial
  rw [funext transverse] at radial
  apply differentiable.hasDerivAt.congr_deriv
  exact (eq_div_iff positive.ne').mpr (by simpa [mul_comm] using radial)

theorem local_moment_result_has_positive_probability_of_a_nonzero_increment
    (framework : LocalTurbulenceFramework T)
    (result : framework.LocalMomentResult) :
    0 < framework.velocitySemantics.retainedIncrements.law
      {sample | framework.velocitySemantics.retainedIncrements.value sample
        (framework.lengthScaleValueAt framework.selectedSeparation • VelocityIncrements.axis 0, 0)
        0 ≠ 0} := by
  obtain ⟨longitudinal, _transverse⟩ :=
    framework.retained_moment_profiles_are_computed_squared_increments result.1
  have nonzero := result.2.2.2.2.2.2.1
  rw [longitudinal] at nonzero
  have positive :=
    lt_of_le_of_ne
      (framework.velocitySemantics.retainedIncrements.longitudinal_moment_is_nonnegative
        (framework.lengthScaleValueAt framework.selectedSeparation)) (Ne.symm nonzero)
  rw [VelocityIncrements.RandomField.longitudinal_moment_is_its_actual_squared_increment] at positive
  have integrable :=
    (result.1.1.1.2.2.1
      (framework.lengthScaleValueAt framework.selectedSeparation • VelocityIncrements.axis 0, 0)
      0).integrable_sq
  have supportPositive := (MeasureTheory.integral_pos_iff_support_of_nonneg
    (fun sample => sq_nonneg _) integrable).mp positive
  simpa only [Function.support, ne_eq, pow_eq_zero_iff (by decide : (2 : Nat) ≠ 0)] using
    supportPositive

theorem local_moment_result_retains_actual_gradient_dissipation
    (framework : LocalTurbulenceFramework T)
    (result : framework.LocalMomentResult) :
    framework.dissipationRateValueAt framework.selectedDissipationRate =
        framework.velocitySemantics.retainedIncrements.strainDissipation
          (framework.viscosityValueAt framework.selectedViscosity) ∧
      framework.dissipationRateValueAt framework.selectedDissipationRate =
        15 * framework.viscosityValueAt framework.selectedViscosity *
          framework.velocitySemantics.retainedIncrements.gradientMeanSquare (0, 0) 0 0 :=
  result.2.2.2.1.2.2.2.2

/-- The extra moment correspondence is not inferred from the source's
approximate probability law. The selected point must be the same longitudinal
sample whose squared readout occurs in the actual conditional measure. -/
theorem local_moment_result_bounds_the_selected_actual_longitudinal_moment
    (framework : LocalTurbulenceFramework T) (result : framework.LocalMomentResult)
    (correspondence : framework.velocitySemantics.SelectedMomentCorrespondence)
    (index : Fin framework.selectedSampleCount) (radius : Real)
    (selected : framework.velocitySemantics.relative index =
      (radius • VelocityIncrements.axis 0, 0)) :
    framework.secondMomentProfileValueAt framework.longitudinalSecondMoment radius -
        framework.velocitySemantics.momentTolerance ≤
      framework.velocitySemantics.actualSelectedSecondMoment index 0 ∧
        framework.velocitySemantics.actualSelectedSecondMoment index 0 ≤
          framework.secondMomentProfileValueAt framework.longitudinalSecondMoment radius +
            framework.velocitySemantics.momentTolerance := by
  have interval :=
    framework.velocitySemantics.selected_longitudinal_moment_accuracy_gives_an_actual_prediction_interval
      result.1.1.1 correspondence index radius selected
  have profiles := framework.retained_moment_profiles_are_computed_squared_increments result.1
  simpa only [profiles.1 radius] using interval

/-- The common fluid constraint retains the paper's actual local radial
representation; it does not reinterpret increments as an infrared Fourier
projector or supply an inertial-range similarity exponent. -/
noncomputable def toIncompressibleVelocityCorrelationContext
    (framework : LocalTurbulenceFramework T) :
    IncompressibleVelocityCorrelationContext
      (T.Flow × T.Fluid × T.Region)
      (T.SecondMoment × T.SecondMoment) T.LengthScale T.Regime where
  selectedSystem :=
    (framework.selectedFlow, framework.selectedFluid, framework.selectedRegion)
  selectedCorrelation :=
    (framework.longitudinalSecondMoment, framework.transverseSecondMoment)
  selectedDirection := framework.selectedSeparation
  selectedRegime := framework.localIsotropyRegime
  realization := .radial framework.lengthScaleValueAt
    (fun _correlation => framework.velocitySemantics.retainedIncrements.longitudinalMoment)
    (fun _correlation => framework.velocitySemantics.retainedIncrements.transverseMoment)
  validity.validAt := fun system regime =>
    system =
        (framework.selectedFlow, framework.selectedFluid,
          framework.selectedRegion) /\
      regime = framework.localIsotropyRegime /\
        framework.velocitySemantics.RetainedLocalIsotropy
  incompressibilityHoldsAt := fun system regime =>
    system =
        (framework.selectedFlow, framework.selectedFluid,
          framework.selectedRegion) /\
      regime = framework.localIsotropyRegime /\
        framework.incompressibleViscousFluidAt system.2.1 regime /\
          framework.turbulentFlowOfAt system.1 system.2.1 regime ∧
            framework.velocitySemantics.retainedIncrements.IncompressibleOn
              {point | point.2 = 0 ∧ point.1 ∈ framework.velocitySemantics.spatialOffsets}
  correlationSelectedAt := fun correlation system regime =>
    correlation =
        (framework.longitudinalSecondMoment,
          framework.transverseSecondMoment) /\
      system =
          (framework.selectedFlow, framework.selectedFluid,
            framework.selectedRegion) /\
        regime = framework.localIsotropyRegime /\
          framework.velocitySemantics.RetainedSetup /\
          framework.secondMomentTensorHasIsotropicFormAt
              framework.selectedMomentTensor framework.selectedIncrement
                regime /\
            framework.longitudinalMomentExtractedFromTensorAt
                correlation.1 framework.selectedMomentTensor
                  framework.selectedSeparation regime /\
              framework.transverseMomentExtractedFromTensorAt
                correlation.2 framework.selectedMomentTensor
                  framework.selectedSeparation regime
  directionAdmissibleAt := fun direction system regime =>
    direction = framework.selectedSeparation /\
      system =
          (framework.selectedFlow, framework.selectedFluid,
            framework.selectedRegion) /\
        regime = framework.localIsotropyRegime /\
          0 < framework.lengthScaleValueAt direction /\
            framework.localMomentSeparationAdmissibleAt
              (framework.lengthScaleValueAt direction) system.2.2 regime
  sourceRepresentationAppliesAt :=
    fun branch correlation direction system regime =>
      branch = .localRadialIncrementDifferential /\
        correlation =
            (framework.longitudinalSecondMoment,
              framework.transverseSecondMoment) /\
          direction = framework.selectedSeparation /\
            system =
                (framework.selectedFlow, framework.selectedFluid,
                  framework.selectedRegion) /\
              regime = framework.localIsotropyRegime /\
                framework.velocitySemantics.RetainedLocalIsotropy /\
                  framework.incompressibilityRelatesLongitudinalAndTransverseMomentsAt
                    correlation.1 correlation.2 direction regime
  sourceTransverseCalculationCompletedAt :=
    fun branch correlation direction system regime =>
      branch = .localRadialIncrementDifferential /\
        correlation =
            (framework.longitudinalSecondMoment,
              framework.transverseSecondMoment) /\
          direction = framework.selectedSeparation /\
            system =
                (framework.selectedFlow, framework.selectedFluid,
                  framework.selectedRegion) /\
              regime = framework.localIsotropyRegime /\
                framework.EquationTwelveIncompressibleMomentFormulaAt

/-- The shared radial matrix cannot be substituted for an unrelated tensor:
equations (7)-(9) identify every entry with the retained ensemble's integral. -/
theorem shared_radial_tensor_is_the_actual_second_moment
    (framework : LocalTurbulenceFramework T)
    (result : framework.LocalMomentResult) :
    framework.toIncompressibleVelocityCorrelationContext.correlationComponentValueAt
      (framework.longitudinalSecondMoment, framework.transverseSecondMoment) =
      fun first second =>
        let point : VelocityIncrements.Event :=
          (framework.lengthScaleValueAt framework.selectedSeparation • VelocityIncrements.axis 0, 0)
        framework.velocitySemantics.retainedIncrements.secondMoment point point first second := by
  have formula :=
    framework.local_moment_result_retains_printed_incompressibility_equation_twelve result
  exact (framework.velocitySemantics.retainedIncrements.isotropic_axial_tensor_uses_actual_moments
    framework.velocitySemantics.spatialOffsets result.1.2.2.1.2.2.2.2.1
    (framework.lengthScaleValueAt framework.selectedSeparation) formula.1
    (formula.2.1.2.2.2 (VelocityIncrements.axis 0)
      (by simp [VelocityIncrements.axis, EuclideanSpace.norm_single]))).symm

theorem
    local_moment_calculation_realizes_nonvacuous_incompressible_velocity_correlation
    (framework : LocalTurbulenceFramework T)
    (result : framework.LocalMomentResult) :
    framework.toIncompressibleVelocityCorrelationContext
      |>.NonvacuousIncompressibleVelocityCorrelationAt := by
  have sourceResult := result
  obtain ⟨isotropic, incompressible, relation, _dissipation, formula⟩ := result
  obtain ⟨positive, admissible, nonzero, radialEquation⟩ := formula
  obtain ⟨longitudinal, transverse⟩ :=
    framework.retained_moment_profiles_are_computed_squared_increments isotropic
  have actualRadial :=
    framework.local_moment_result_has_an_actual_radial_derivative sourceResult
      (framework.lengthScaleValueAt framework.selectedSeparation) positive admissible
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, isotropic.1.2⟩
    · exact ⟨rfl, rfl, incompressible.1, incompressible.2⟩
    · exact
        ⟨rfl, rfl, rfl, isotropic.1.1, isotropic.2.2.1, isotropic.2.2.2.1,
          isotropic.2.2.2.2⟩
    · exact ⟨rfl, rfl, rfl, positive, admissible⟩
    · exact ⟨rfl, ⟨positive, actualRadial.differentiableAt,
        framework.velocitySemantics.retainedIncrements.longitudinal_moment_is_nonnegative _,
        framework.velocitySemantics.retainedIncrements.transverse_moment_is_nonnegative _⟩,
        rfl, rfl, rfl, rfl, rfl, isotropic.1.2, relation⟩
    · exact sq_pos_of_pos positive
    · refine ⟨(0 : Fin 3), (0 : Fin 3), ?_⟩
      change framework.toIncompressibleVelocityCorrelationContext.correlationComponentValueAt
        (framework.longitudinalSecondMoment, framework.transverseSecondMoment)
          (0 : Fin 3) (0 : Fin 3) ≠ 0
      rw [framework.shared_radial_tensor_is_the_actual_second_moment sourceResult]
      rw [longitudinal] at nonzero
      exact nonzero
  · change ∀ component : Fin 3, (if component = 0 then
      framework.lengthScaleValueAt framework.selectedSeparation *
        deriv framework.velocitySemantics.retainedIncrements.longitudinalMoment
          (framework.lengthScaleValueAt framework.selectedSeparation) -
        2 * (framework.velocitySemantics.retainedIncrements.transverseMoment
          (framework.lengthScaleValueAt framework.selectedSeparation) -
          framework.velocitySemantics.retainedIncrements.longitudinalMoment
            (framework.lengthScaleValueAt framework.selectedSeparation)) else 0) = 0
    intro component
    by_cases zero : component = 0
    · subst component
      rw [if_pos rfl, actualRadial.deriv,
        mul_comm (framework.lengthScaleValueAt framework.selectedSeparation),
        div_mul_cancel₀ _ positive.ne', sub_self]
    · simp only [if_neg zero]
  · exact ⟨rfl, rfl, rfl, rfl, rfl, positive, admissible, nonzero,
      radialEquation⟩

def kolmogorovIncompressibleCorrelationDerivationObtains
    (framework : LocalTurbulenceFramework T) :
    KolmogorovIncompressibleCorrelationDerivation -> Prop
  | .localIsotropicIncrementTensorAndRadialEquationTwelve =>
      framework.IsotropicMomentResult /\
        framework.IncompressibleMomentSetup /\
          framework.IncompressibilityMomentCalculation /\
            framework.EquationTwelveIncompressibleMomentFormulaAt

theorem local_isotropic_incompressibility_inputs_realize_source_velocity_explanation
    (framework : LocalTurbulenceFramework T)
    (isotropic : framework.IsotropicMomentResult)
    (setup : framework.IncompressibleMomentSetup)
    (calculation : framework.IncompressibilityMomentCalculation) :
    framework.toIncompressibleVelocityCorrelationContext
      |>.SourceStructuralIncompressibleVelocityExplanationAt
        .localIsotropicIncrementTensorAndRadialEquationTwelve
          framework.kolmogorovIncompressibleCorrelationDerivationObtains := by
  have result :=
    framework.incompressibility_adds_moment_relation_and_dissipation
      isotropic setup calculation
  have formula :=
    framework.local_moment_result_retains_printed_incompressibility_equation_twelve
      result
  exact
    framework.toIncompressibleVelocityCorrelationContext
      |>.source_derivation_and_nonvacuous_incompressible_velocity_realize_source_explanation
        .localIsotropicIncrementTensorAndRadialEquationTwelve
          framework.kolmogorovIncompressibleCorrelationDerivationObtains
            ⟨isotropic, setup, calculation, formula⟩
              (framework
                |>.local_moment_calculation_realizes_nonvacuous_incompressible_velocity_correlation
                  result)

theorem shared_source_kolmogorov_incompressibility_retains_equation_twelve
    (framework : LocalTurbulenceFramework T)
    (explanation :
      framework.toIncompressibleVelocityCorrelationContext
        |>.SourceStructuralIncompressibleVelocityExplanationAt
          .localIsotropicIncrementTensorAndRadialEquationTwelve
            framework.kolmogorovIncompressibleCorrelationDerivationObtains) :
    framework.IsotropicMomentResult /\
      framework.IncompressibleMomentSetup /\
        framework.IncompressibilityMomentCalculation /\
          framework.EquationTwelveIncompressibleMomentFormulaAt :=
  framework.toIncompressibleVelocityCorrelationContext
    |>.source_structural_incompressible_velocity_explanation_exposes_derivation
      (Derivation := KolmogorovIncompressibleCorrelationDerivation)
      (sourceDerivation :=
        .localIsotropicIncrementTensorAndRadialEquationTwelve)
      (derivationObtains :=
        framework.kolmogorovIncompressibleCorrelationDerivationObtains)
      explanation

open VelocityIncrements.SimilarityLaws

def firstSimilarityScope (framework : LocalTurbulenceFramework T) : T.Flow → Prop :=
  fun flow => framework.flowInFirstSimilarityScopeAt flow framework.firstSimilarityRegime

def SelectedSimilarityEnsembleRealization (framework : LocalTurbulenceFramework T) : Prop :=
  (framework.similarityEnsembleAt framework.selectedFlow).increments =
      framework.velocitySemantics.retainedIncrements ∧
    (framework.similarityEnsembleAt framework.selectedFlow).viscosity =
      framework.viscosityValueAt framework.selectedViscosity ∧
    (framework.similarityEnsembleAt framework.selectedFlow).dissipation =
      framework.dissipationRateValueAt framework.selectedDissipationRate ∧
    (framework.similarityEnsembleAt framework.selectedFlow).domain =
      {point | VelocityIncrements.eventFromRelative framework.velocitySemantics.base
        framework.velocitySemantics.baseVelocity point ∈ framework.velocitySemantics.region} ∧
    (framework.similarityUnitsAt framework.selectedFlow).length =
      framework.lengthScaleValueAt framework.viscousLengthScale ∧
    (framework.similarityUnitsAt framework.selectedFlow).time =
      framework.timeScaleValueAt framework.viscousTimeScale ∧
    framework.conditionalLawValueAt framework.selectedNormalizedLaw =
      (framework.similarityEnsembleAt framework.selectedFlow).jointLaw
        (framework.similarityUnitsAt framework.selectedFlow)
        ((framework.similarityUnitsAt framework.selectedFlow).coordinateEvent ∘
          framework.velocitySemantics.relative)

/-- Equation (19) names the normalized moment chosen across the union of
supported configurations. Independence of the representative is derived. -/
def SelectedNormalizedProfileReference (framework : LocalTurbulenceFramework T) : Prop :=
  ∀ radius, 0 ≤ radius →
    framework.universalFunctionValueAt framework.universalLongitudinalFunction radius =
      universalLongitudinalProfile framework.similarityEnsembleAt framework.firstSimilarityScope
        framework.similarityUnitsAt radius

/-- Explicit realization choices for the class quantified over in section 4.
Neither membership nor the selected law is allowed to float free of its field. -/
def FinitePointSimilaritySetup (framework : LocalTurbulenceFramework T) : Prop :=
  framework.firstSimilarityScope framework.selectedFlow ∧
    (∀ flow, framework.firstSimilarityScope flow →
      (framework.similarityEnsembleAt flow).Physical ∧
        VelocityIncrements.LocallyIsotropic
          (VelocityIncrements.retainedDescription (framework.similarityEnsembleAt flow).increments)
          (framework.similarityEnsembleAt flow).domain) ∧
    framework.SelectedSimilarityEnsembleRealization ∧
    framework.SelectedNormalizedProfileReference

def FirstSimilarityNormalizationLaw (framework : LocalTurbulenceFramework T) : Prop :=
  UnitNormalized framework.similarityEnsembleAt framework.firstSimilarityScope framework.similarityUnitsAt

def normalizedIncrementLawsAgreeAt (framework : LocalTurbulenceFramework T)
    (first second : T.Flow) (law : T.DistributionLaw) (regime : T.Regime) : Prop :=
  law = framework.selectedNormalizedLaw ∧ regime = framework.firstSimilarityRegime ∧
    JointLawAgreement (framework.similarityEnsembleAt first) (framework.similarityEnsembleAt second)
      (framework.similarityUnitsAt first) (framework.similarityUnitsAt second)

def localIncrementLawDeterminedByViscosityAndDissipationAt
    (framework : LocalTurbulenceFramework T) (law : T.DistributionLaw)
    (viscosity : T.Viscosity) (dissipation : T.DissipationRate) (regime : T.Regime) : Prop :=
  law = framework.selectedIncrementLaw ∧ viscosity = framework.selectedViscosity ∧
    dissipation = framework.selectedDissipationRate ∧ regime = framework.firstSimilarityRegime ∧
    FirstParameterLaw framework.similarityEnsembleAt framework.firstSimilarityScope

def universalFunctionSameForAllFirstSimilarityFlowsAt
    (framework : LocalTurbulenceFramework T) (profile : T.UniversalFunction)
    (law : T.DistributionLaw) (regime : T.Regime) : Prop :=
  profile = framework.universalLongitudinalFunction ∧ law = framework.selectedNormalizedLaw ∧
    regime = framework.firstSimilarityRegime ∧
    ∀ flow, framework.firstSimilarityScope flow → ∀ radius, 0 ≤ radius →
      (framework.similarityEnsembleAt flow).AdmissibleConfiguration (framework.similarityUnitsAt flow)
        (fun _ : Fin 1 => (radius • VelocityIncrements.axis 0, 0)) →
      framework.universalFunctionValueAt profile radius =
        (rescaleField (framework.similarityEnsembleAt flow).increments
          (framework.similarityUnitsAt flow)).longitudinalMoment radius

def toFirstSimilarityAgreementContext
    (framework : LocalTurbulenceFramework T) :
    CrossRealizerAgreementContext T.Flow T.DistributionLaw T.Regime where
  inScopeAt := framework.flowInFirstSimilarityScopeAt
  agreesOnAt := framework.normalizedIncrementLawsAgreeAt

def FirstSimilarityAgreementLaw
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.toFirstSimilarityAgreementContext.AgreementLawAt
    framework.selectedNormalizedLaw framework.firstSimilarityRegime

theorem first_parameter_determination_and_normalization_derive_joint_law_agreement
    (framework : LocalTurbulenceFramework T)
    (determined : framework.localIncrementLawDeterminedByViscosityAndDissipationAt
      framework.selectedIncrementLaw framework.selectedViscosity
        framework.selectedDissipationRate framework.firstSimilarityRegime)
    (normalized : framework.FirstSimilarityNormalizationLaw) :
    framework.FirstSimilarityAgreementLaw := by
  intro first second firstInScope secondInScope
  refine ⟨rfl, rfl, ?_⟩
  exact first_parameter_law_and_unit_normalization_force_joint_agreement
    framework.similarityEnsembleAt framework.firstSimilarityScope framework.similarityUnitsAt
    determined.2.2.2.2 normalized first second firstInScope secondInScope

theorem actual_joint_law_agreement_transfers_the_selected_universal_profile
    (framework : LocalTurbulenceFramework T) (setup : framework.FinitePointSimilaritySetup)
    (agreement : framework.FirstSimilarityAgreementLaw) :
    framework.universalFunctionSameForAllFirstSimilarityFlowsAt
      framework.universalLongitudinalFunction framework.selectedNormalizedLaw
        framework.firstSimilarityRegime := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro flow inScope radius nonnegative flowAdmissible
  have flowMeasurable := (setup.2.1 flow inScope).1.1.2.1
  rw [setup.2.2.2 radius nonnegative]
  exact universal_profile_is_the_actual_moment_of_every_representing_flow
    framework.similarityEnsembleAt framework.firstSimilarityScope framework.similarityUnitsAt
    (fun first second firstInScope secondInScope =>
      (agreement first second firstInScope secondInScope).2.2)
    flow inScope flowMeasurable radius flowAdmissible

def FirstSimilarityHypothesis
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.LocalMomentResult →
    framework.localIncrementLawDeterminedByViscosityAndDissipationAt
        framework.selectedIncrementLaw framework.selectedViscosity
          framework.selectedDissipationRate
            framework.firstSimilarityRegime ∧
      framework.hypothesisAdvancedAt
            .firstSimilarity framework.firstSimilarityRegime ∧
          ¬framework.hypothesisRigorouslyEstablishedAt
            .firstSimilarity framework.firstSimilarityRegime

/--
Russian reprint p. 479 / translation p. 735, equation (17): the selected
viscous length is Kolmogorov's `lambda = nu^(3/4) / epsilon^(1/4)`.
The positivity hypotheses make the real fractional powers the intended
physical branch.
-/
def EquationSeventeenViscousLengthFormulaAt
    (framework : LocalTurbulenceFramework T) : Prop :=
  0 < framework.viscosityValueAt framework.selectedViscosity ∧
    0 < framework.dissipationRateValueAt framework.selectedDissipationRate ∧
      0 < framework.lengthScaleValueAt framework.viscousLengthScale ∧
        framework.lengthScaleValueAt framework.viscousLengthScale =
          Real.rpow
              (framework.viscosityValueAt framework.selectedViscosity)
              (3 / 4 : ℝ) /
            Real.rpow
              (framework.dissipationRateValueAt
                framework.selectedDissipationRate)
              (1 / 4 : ℝ)

/--
The positive time scale forced by equation (16) and the stated unit
normalization is `sigma = sqrt (nu / epsilon)`. The missing visible
equality sign in Russian p. 480 equation (18) does not justify silently
asserting its inverse-gradient fragment, literal product, or equality-chain
reading here. Those readings are separate propositions in SourceScaleAudit.
-/
def EquationEighteenViscousTimeFormulaAt
    (framework : LocalTurbulenceFramework T) : Prop :=
  0 < framework.timeScaleValueAt framework.viscousTimeScale ∧
    framework.timeScaleValueAt framework.viscousTimeScale =
      Real.sqrt
        (framework.viscosityValueAt framework.selectedViscosity /
          framework.dissipationRateValueAt framework.selectedDissipationRate)

/--
Equations (15)-(18) normalize velocity by `lambda / sigma`; written through
the selected readouts this is the usual `(nu epsilon)^(1/4)` viscous velocity
scale. It remains an explicit paper calculation, not a theorem of the
framework.
-/
def ViscousVelocityScaleFormulaAt
    (framework : LocalTurbulenceFramework T) : Prop :=
  0 < framework.velocityScaleValueAt framework.viscousVelocityScale ∧
    framework.velocityScaleValueAt framework.viscousVelocityScale =
        framework.lengthScaleValueAt framework.viscousLengthScale /
          framework.timeScaleValueAt framework.viscousTimeScale ∧
      framework.velocityScaleValueAt framework.viscousVelocityScale =
        Real.rpow
          (framework.viscosityValueAt framework.selectedViscosity *
            framework.dissipationRateValueAt
              framework.selectedDissipationRate)
          (1 / 4 : ℝ)

/--
Russian reprint p. 480 / translation p. 735, equation (20):
`B_dd(r) = sqrt (nu epsilon) beta_dd(r / lambda)`.
The profile is restricted to admissible local separations. It is not a
global law for arbitrarily large physical distances in one fixed flow.
-/
def EquationTwentyUniversalLongitudinalMomentFormulaAt
    (framework : LocalTurbulenceFramework T) : Prop :=
  ∀ separation : ℝ,
    0 ≤ separation →
      framework.localMomentSeparationAdmissibleAt separation
        framework.selectedRegion framework.localIsotropyRegime →
      framework.secondMomentProfileValueAt
          framework.longitudinalSecondMoment separation =
        Real.sqrt
            (framework.viscosityValueAt framework.selectedViscosity *
              framework.dissipationRateValueAt
                framework.selectedDissipationRate) *
          framework.universalFunctionValueAt
            framework.universalLongitudinalFunction
              (separation /
                framework.lengthScaleValueAt framework.viscousLengthScale)

/-- The same normalization calculation, applied to in-scope members of the
chosen family. Membership and physical admissibility are explicit premises. -/
def InertialFamilyNormalizationLawAt (framework : LocalTurbulenceFramework T) : Prop :=
  ∀ index, framework.flowInFirstSimilarityScopeAt
      (framework.inertialFlowAt index) framework.firstSimilarityRegime →
    framework.inertialPath.AdmissibleMemberAt index →
    framework.inertialPath.NormalizedMomentAt
      (framework.universalFunctionValueAt framework.universalLongitudinalFunction) index

/--
Equations (17)-(20) as value-level propositions. The named scale and
representation predicates remain useful paper-local route labels, but they do
not substitute for these printed formulas.
-/
def FirstSimilarityFormulaPackageAt
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.EquationSeventeenViscousLengthFormulaAt ∧
    framework.EquationEighteenViscousTimeFormulaAt ∧
      framework.ViscousVelocityScaleFormulaAt ∧
        0 ≤ framework.lengthScaleValueAt framework.selectedSeparation ∧
          framework.localMomentSeparationAdmissibleAt
            (framework.lengthScaleValueAt framework.selectedSeparation)
            framework.selectedRegion framework.localIsotropyRegime ∧
          framework.dimensionlessCoordinateValueAt
              framework.selectedDimensionlessCoordinate =
            framework.lengthScaleValueAt framework.selectedSeparation /
              framework.lengthScaleValueAt framework.viscousLengthScale ∧
            framework.EquationTwentyUniversalLongitudinalMomentFormulaAt ∧
              framework.InertialFamilyNormalizationLawAt

/--
The retained coordinate formula turns equation (20) into the selected
normalized-moment statement. This is checked substitution over the printed
readouts; it does not perform Kolmogorov's dimensional calculation.
-/
theorem first_similarity_formula_package_identifies_selected_normalized_moment
    (framework : LocalTurbulenceFramework T)
    (formulas : framework.FirstSimilarityFormulaPackageAt) :
    framework.secondMomentProfileValueAt framework.longitudinalSecondMoment
        (framework.lengthScaleValueAt framework.selectedSeparation) =
      Real.sqrt
          (framework.viscosityValueAt framework.selectedViscosity *
            framework.dissipationRateValueAt
              framework.selectedDissipationRate) *
        framework.universalFunctionValueAt
          framework.universalLongitudinalFunction
            (framework.dimensionlessCoordinateValueAt
              framework.selectedDimensionlessCoordinate) := by
  rcases formulas with
    ⟨_lengthFormula, _timeFormula, _velocityFormula,
      selectedSeparationNonnegative, selectedAdmissible, coordinateFormula,
      equationTwenty, _familyNormalization⟩
  rw [coordinateFormula]
  exact equationTwenty _ selectedSeparationNonnegative selectedAdmissible

def DimensionalNormalizationCalculation
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.LocalMomentResult →
    framework.localIncrementLawDeterminedByViscosityAndDissipationAt
        framework.selectedIncrementLaw framework.selectedViscosity
          framework.selectedDissipationRate
            framework.firstSimilarityRegime →
      framework.viscousLengthScaleCalculatedFromAt
          framework.viscousLengthScale framework.selectedViscosity
            framework.selectedDissipationRate
              framework.firstSimilarityRegime ∧
        framework.viscousTimeScaleCalculatedFromAt
            framework.viscousTimeScale framework.selectedViscosity
              framework.selectedDissipationRate
                framework.firstSimilarityRegime ∧
          framework.viscousVelocityScaleCalculatedFromAt
              framework.viscousVelocityScale framework.selectedViscosity
                framework.selectedDissipationRate
                  framework.firstSimilarityRegime ∧
            framework.dimensionlessCoordinateConstructedAt
                framework.selectedDimensionlessCoordinate
                  framework.selectedSeparation framework.viscousLengthScale
                    framework.firstSimilarityRegime ∧
              framework.normalizedLongitudinalMomentRepresentedByAt
                  framework.longitudinalSecondMoment
                    framework.universalLongitudinalFunction
                      framework.selectedDimensionlessCoordinate
                        framework.viscousVelocityScale
                          framework.firstSimilarityRegime ∧
                framework.FirstSimilarityFormulaPackageAt ∧
                  framework.FirstSimilarityNormalizationLaw

def FirstSimilarityResult
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.LocalMomentResult ∧
    framework.localIncrementLawDeterminedByViscosityAndDissipationAt
        framework.selectedIncrementLaw framework.selectedViscosity
          framework.selectedDissipationRate
            framework.firstSimilarityRegime ∧
      framework.FirstSimilarityAgreementLaw ∧
        framework.hypothesisAdvancedAt
            .firstSimilarity framework.firstSimilarityRegime ∧
          ¬framework.hypothesisRigorouslyEstablishedAt
              .firstSimilarity framework.firstSimilarityRegime ∧
            framework.viscousLengthScaleCalculatedFromAt
                framework.viscousLengthScale framework.selectedViscosity
                  framework.selectedDissipationRate
                    framework.firstSimilarityRegime ∧
              framework.viscousTimeScaleCalculatedFromAt
                  framework.viscousTimeScale framework.selectedViscosity
                    framework.selectedDissipationRate
                      framework.firstSimilarityRegime ∧
                framework.viscousVelocityScaleCalculatedFromAt
                    framework.viscousVelocityScale framework.selectedViscosity
                      framework.selectedDissipationRate
                        framework.firstSimilarityRegime ∧
                  framework.dimensionlessCoordinateConstructedAt
                      framework.selectedDimensionlessCoordinate
                        framework.selectedSeparation framework.viscousLengthScale
                          framework.firstSimilarityRegime ∧
                    framework.normalizedLongitudinalMomentRepresentedByAt
                        framework.longitudinalSecondMoment
                          framework.universalLongitudinalFunction
                            framework.selectedDimensionlessCoordinate
                              framework.viscousVelocityScale
                                framework.firstSimilarityRegime ∧
                      framework.FirstSimilarityFormulaPackageAt ∧
                        framework.universalFunctionSameForAllFirstSimilarityFlowsAt
                          framework.universalLongitudinalFunction
                            framework.selectedNormalizedLaw
                              framework.firstSimilarityRegime ∧
                        framework.FinitePointSimilaritySetup ∧
                        framework.FirstSimilarityNormalizationLaw

theorem first_similarity_and_dimensional_rescaling_yield_universal_viscous_form
    (framework : LocalTurbulenceFramework T)
    (moments : framework.LocalMomentResult)
    (setup : framework.FinitePointSimilaritySetup)
    (hypothesis : framework.FirstSimilarityHypothesis)
    (calculation : framework.DimensionalNormalizationCalculation) :
    framework.FirstSimilarityResult := by
  rcases hypothesis moments with
    ⟨determined, plausible, notEstablished⟩
  rcases calculation moments determined with
    ⟨lengthScale, timeScale, velocityScale, coordinate, universalForm,
      formulas, normalized⟩
  have universalAgreement :=
    framework.first_parameter_determination_and_normalization_derive_joint_law_agreement
      determined normalized
  have sameFunction := framework.actual_joint_law_agreement_transfers_the_selected_universal_profile
    setup universalAgreement
  exact
    ⟨moments, determined, universalAgreement, plausible, notEstablished,
      lengthScale, timeScale, velocityScale, coordinate, universalForm,
      formulas, sameFunction, setup, normalized⟩

theorem first_similarity_result_retains_actual_finite_point_realizations
    (framework : LocalTurbulenceFramework T) (result : framework.FirstSimilarityResult) :
    framework.FinitePointSimilaritySetup ∧ framework.FirstSimilarityNormalizationLaw := by
  rcases result with
    ⟨_moments, _determined, _agreement, _advanced, _notEstablished,
      _lengthScale, _timeScale, _velocityScale, _coordinate, _universalForm,
      _formulas, _sameFunction, setup, normalized⟩
  exact ⟨setup, normalized⟩

theorem first_similarity_result_compares_every_admissible_joint_law
    (framework : LocalTurbulenceFramework T) (result : framework.FirstSimilarityResult)
    (first second : T.Flow)
    (firstInScope : framework.firstSimilarityScope first)
    (secondInScope : framework.firstSimilarityScope second)
    {count : Nat} (points : Fin count → VelocityIncrements.Event)
    (firstAdmissible : (framework.similarityEnsembleAt first).AdmissibleConfiguration
      (framework.similarityUnitsAt first) points)
    (secondAdmissible : (framework.similarityEnsembleAt second).AdmissibleConfiguration
      (framework.similarityUnitsAt second) points) :
    (framework.similarityEnsembleAt first).jointLaw (framework.similarityUnitsAt first) points =
      (framework.similarityEnsembleAt second).jointLaw (framework.similarityUnitsAt second) points :=
  (result.2.2.1 first second firstInScope secondInScope).2.2 count points
    firstAdmissible secondAdmissible

theorem first_similarity_normalization_has_unit_actual_strain_dissipation
    (framework : LocalTurbulenceFramework T) (result : framework.FirstSimilarityResult)
    (flow : T.Flow) (inScope : framework.firstSimilarityScope flow) :
    (rescaleField (framework.similarityEnsembleAt flow).increments
      (framework.similarityUnitsAt flow)).strainDissipation ((framework.similarityUnitsAt flow).viscosity
        (framework.similarityEnsembleAt flow).viscosity) = 1 := by
  have setup := framework.first_similarity_result_retains_actual_finite_point_realizations result
  have normalized := setup.2 flow inScope
  exact ((framework.similarityEnsembleAt flow).positive_unit_rescaling_has_computed_dissipation
    (setup.1.2.1 flow inScope).1 (framework.similarityUnitsAt flow) normalized.1).trans normalized.2.2

theorem first_similarity_result_identifies_the_supported_universal_joint_law
    (framework : LocalTurbulenceFramework T) (result : framework.FirstSimilarityResult)
    (flow : T.Flow) (inScope : framework.firstSimilarityScope flow)
    {count : Nat} (points : Fin count → VelocityIncrements.Event)
    (admissible : (framework.similarityEnsembleAt flow).AdmissibleConfiguration
      (framework.similarityUnitsAt flow) points) :
    universalJointLaw framework.similarityEnsembleAt framework.firstSimilarityScope
        framework.similarityUnitsAt points =
      some ((framework.similarityEnsembleAt flow).jointLaw (framework.similarityUnitsAt flow) points) :=
  universal_joint_law_is_independent_of_the_chosen_representative
    framework.similarityEnsembleAt framework.firstSimilarityScope framework.similarityUnitsAt
    (fun first second firstScope secondScope => (result.2.2.1 first second firstScope secondScope).2.2)
    flow inScope points admissible

theorem first_similarity_result_retains_consistent_joint_law_marginals
    (framework : LocalTurbulenceFramework T) (result : framework.FirstSimilarityResult)
    {count subcount : Nat} (points : Fin count → VelocityIncrements.Event)
    (selection : Fin subcount → Fin count)
    (support : SupportedConfiguration framework.similarityEnsembleAt framework.firstSimilarityScope
      framework.similarityUnitsAt points) :
    (universalJointLaw framework.similarityEnsembleAt framework.firstSimilarityScope
      framework.similarityUnitsAt points).map
        (fun law => law.map (fun values index => values (selection index))) =
      universalJointLaw framework.similarityEnsembleAt framework.firstSimilarityScope
        framework.similarityUnitsAt (points ∘ selection) := by
  have setup := (framework.first_similarity_result_retains_actual_finite_point_realizations result).1
  exact universal_joint_laws_have_consistent_marginals_on_supported_configurations
    framework.similarityEnsembleAt framework.firstSimilarityScope framework.similarityUnitsAt
    (fun first second firstScope secondScope => (result.2.2.1 first second firstScope secondScope).2.2)
    (fun flow inScope => (setup.2.1 flow inScope).1.1.2.1) points selection support

theorem a_nonzero_universal_moment_requires_an_in_scope_physical_representative
    (framework : LocalTurbulenceFramework T) (result : framework.FirstSimilarityResult)
    (radius : Real) (nonnegative : 0 ≤ radius)
    (nonzero : framework.universalFunctionValueAt framework.universalLongitudinalFunction radius ≠ 0) :
    SupportedConfiguration framework.similarityEnsembleAt framework.firstSimilarityScope
      framework.similarityUnitsAt (fun _ : Fin 1 => (radius • VelocityIncrements.axis 0, 0)) := by
  have setup := (framework.first_similarity_result_retains_actual_finite_point_realizations result).1
  rw [setup.2.2.2 radius nonnegative] at nonzero
  exact a_nonzero_universal_profile_requires_a_representing_flow _ _ _ radius nonzero

theorem first_similarity_result_retains_printed_normalization_formulas
    (framework : LocalTurbulenceFramework T)
    (result : framework.FirstSimilarityResult) :
    framework.FirstSimilarityFormulaPackageAt := by
  rcases result with
    ⟨_moments, _determined, _agreement, _advanced, _notEstablished,
      _lengthScale, _timeScale, _velocityScale, _coordinate, _universalForm,
      formulas, _sameFunction⟩
  exact formulas

theorem first_similarity_normalization_rejects_the_inverse_gradient_time_reading
    (framework : LocalTurbulenceFramework T) (result : framework.FirstSimilarityResult) :
    framework.timeScaleValueAt framework.viscousTimeScale ≠
      1 / Real.sqrt
        (framework.velocitySemantics.retainedIncrements.gradientMeanSquare (0, 0) 0 0) := by
  have formulas := first_similarity_result_retains_printed_normalization_formulas framework result
  have dissipation := local_moment_result_retains_actual_gradient_dissipation framework result.1
  exact VelocityIncrements.SourceScaleAudit.dissipation_based_time_rejects_the_inverse_gradient_time_reading
    _ _ _ _ formulas.1.1 formulas.1.2.1 dissipation.2 formulas.2.1.2

theorem first_similarity_result_identifies_selected_normalized_moment
    (framework : LocalTurbulenceFramework T)
    (result : framework.FirstSimilarityResult) :
    framework.secondMomentProfileValueAt framework.longitudinalSecondMoment
        (framework.lengthScaleValueAt framework.selectedSeparation) =
      Real.sqrt
          (framework.viscosityValueAt framework.selectedViscosity *
            framework.dissipationRateValueAt
              framework.selectedDissipationRate) *
        framework.universalFunctionValueAt
          framework.universalLongitudinalFunction
            (framework.dimensionlessCoordinateValueAt
              framework.selectedDimensionlessCoordinate) :=
  framework.first_similarity_formula_package_identifies_selected_normalized_moment
    (framework.first_similarity_result_retains_printed_normalization_formulas
      result)

theorem first_similarity_realizes_selected_statistic_agreement_law
    (framework : LocalTurbulenceFramework T)
    (result : framework.FirstSimilarityResult) :
    framework.toFirstSimilarityAgreementContext.AgreementLawAt
      framework.selectedNormalizedLaw framework.firstSimilarityRegime :=
  result.2.2.1

def InertialRangeSetup
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.separationLargeComparedWithAt
      framework.inertialSeparation framework.viscousLengthScale
        framework.inertialRangeRegime ∧
    framework.separationSmallComparedWithAt
      framework.inertialSeparation framework.externalLengthScale
        framework.inertialRangeRegime

/-- Every named family member refers to the same actual ensemble used by
the similarity hypotheses, not to a separately assigned law or moment table. -/
def InertialEnsembleRealization (framework : LocalTurbulenceFramework T) : Prop :=
  ∀ index,
    (framework.similarityEnsembleAt (framework.inertialFlowAt index)).increments =
      framework.inertialPath.incrementsAt index ∧
    (framework.similarityEnsembleAt (framework.inertialFlowAt index)).viscosity =
      framework.inertialPath.viscosityAt index ∧
    ∀ offset ∈ framework.inertialPath.localOffsetsAt index,
      (offset, 0) ∈ (framework.similarityEnsembleAt (framework.inertialFlowAt index)).domain

/-- An explicit interpretation of the intermediate-range asymptotics by a
family, not a claim that the paper constructs such a family. The selected
flow is its zeroth member; all moment and dissipation values are actual
field readouts. A fixed outer scale with r tending to infinity is excluded. -/
def InertialLimitPathSetup (framework : LocalTurbulenceFramework T) : Prop :=
  framework.inertialPath.PhysicalWindow ∧
    (∀ index, framework.flowInFirstSimilarityScopeAt
      (framework.inertialFlowAt index) framework.firstSimilarityRegime) ∧
    framework.inertialFlowAt 0 = framework.selectedFlow ∧
    framework.inertialPath.incrementsAt 0 = framework.velocitySemantics.retainedIncrements ∧
    framework.inertialPath.localOffsetsAt 0 = framework.velocitySemantics.spatialOffsets ∧
    framework.inertialPath.viscosityAt 0 =
      framework.viscosityValueAt framework.selectedViscosity ∧
    framework.inertialPath.dissipationAt 0 =
      framework.dissipationRateValueAt framework.selectedDissipationRate ∧
    framework.inertialPath.outerLengthAt 0 =
      framework.lengthScaleValueAt framework.externalLengthScale ∧
    framework.inertialPath.outerSpeedAt 0 =
      framework.velocityScaleValueAt framework.externalVelocityScale ∧
    framework.inertialPath.separationAt 0 =
      framework.lengthScaleValueAt framework.inertialSeparation ∧
    framework.localMomentSeparationAdmissibleAt
      (framework.lengthScaleValueAt framework.inertialSeparation)
      framework.selectedRegion framework.localIsotropyRegime ∧
    framework.InertialEnsembleRealization

theorem every_inertial_member_uses_its_similarity_ensemble_dissipation
    (framework : LocalTurbulenceFramework T) (setup : framework.InertialLimitPathSetup) (index : Nat) :
    (framework.similarityEnsembleAt (framework.inertialFlowAt index)).dissipation =
      framework.inertialPath.dissipationAt index := by
  rcases setup with ⟨window, _scopes, _flow, _field, _offsets, _viscosity, _dissipation,
    _length, _speed, _separation, _local, realized⟩
  rcases window.1 index with ⟨_positive, _normalized, _measurable, _longitudinal,
    _transverse, _zero, _firstMean, _secondMean, _regular, dissipation, _bounded, _admissible⟩
  unfold LocalEnsemble.dissipation
  rw [(realized index).1, (realized index).2.1]
  exact dissipation.symm

def incrementLawDeterminedByDissipationAndSeparationAt
    (framework : LocalTurbulenceFramework T) (law : T.DistributionLaw)
    (dissipation : T.DissipationRate) (separation : T.LengthScale) (regime : T.Regime) : Prop :=
  law = framework.selectedIncrementLaw ∧ dissipation = framework.selectedDissipationRate ∧
    separation = framework.inertialSeparation ∧ regime = framework.inertialRangeRegime ∧
    SecondParameterLaw framework.similarityEnsembleAt framework.firstSimilarityScope
      (framework.scaleSeparationFactorAt framework.inertialRangeRegime)

def incrementLawIndependentOfViscosityAt
    (framework : LocalTurbulenceFramework T) (law : T.DistributionLaw)
    (viscosity : T.Viscosity) (regime : T.Regime) : Prop :=
  law = framework.selectedIncrementLaw ∧ viscosity = framework.selectedViscosity ∧
    regime = framework.inertialRangeRegime ∧
    ∀ first second, framework.firstSimilarityScope first → framework.firstSimilarityScope second →
      ∀ firstUnits secondUnits : Units, firstUnits.Positive → secondUnits.Positive →
      firstUnits.viscosity (framework.similarityEnsembleAt first).viscosity ≠
        secondUnits.viscosity (framework.similarityEnsembleAt second).viscosity →
      firstUnits.dissipation (framework.similarityEnsembleAt first).dissipation =
        secondUnits.dissipation (framework.similarityEnsembleAt second).dissipation →
      ∀ count (points : Fin count → VelocityIncrements.Event),
        (framework.similarityEnsembleAt first).InertialConfiguration firstUnits
          (framework.scaleSeparationFactorAt framework.inertialRangeRegime) points →
        (framework.similarityEnsembleAt second).InertialConfiguration secondUnits
          (framework.scaleSeparationFactorAt framework.inertialRangeRegime) points →
        (framework.similarityEnsembleAt first).jointLaw firstUnits points =
          (framework.similarityEnsembleAt second).jointLaw secondUnits points

theorem dissipation_only_determination_implies_viscosity_independent_joint_laws
    (framework : LocalTurbulenceFramework T)
    (determined : framework.incrementLawDeterminedByDissipationAndSeparationAt
      framework.selectedIncrementLaw framework.selectedDissipationRate framework.inertialSeparation
        framework.inertialRangeRegime) :
    framework.incrementLawIndependentOfViscosityAt framework.selectedIncrementLaw
      framework.selectedViscosity framework.inertialRangeRegime := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro first second firstScope secondScope firstUnits secondUnits
    firstPositive secondPositive _differentViscosities equalDissipation count points firstWindow secondWindow
  exact determined.2.2.2.2 first second firstScope secondScope firstUnits secondUnits
    firstPositive secondPositive equalDissipation count points firstWindow secondWindow

/-- Equation (21) acts on every admissible joint law, with both source and
rescaled configurations inside their local inertial windows. -/
def similarityRescalingCalculatedAt
    (framework : LocalTurbulenceFramework T) (law : T.DistributionLaw)
    (dissipation : T.DissipationRate) (separation : T.LengthScale) (regime : T.Regime) : Prop :=
  law = framework.selectedIncrementLaw ∧ dissipation = framework.selectedDissipationRate ∧
    separation = framework.inertialSeparation ∧ regime = framework.inertialRangeRegime ∧
    ∀ flow, framework.firstSimilarityScope flow → ∀ factor, 0 < factor →
      ∀ count (points : Fin count → VelocityIncrements.Event),
        (framework.similarityEnsembleAt flow).InertialConfiguration
          ((framework.similarityUnitsAt flow).compose (Units.inertial factor))
          (framework.scaleSeparationFactorAt framework.inertialRangeRegime) points →
        (framework.similarityEnsembleAt flow).InertialConfiguration (framework.similarityUnitsAt flow)
          (framework.scaleSeparationFactorAt framework.inertialRangeRegime) points →
        (framework.similarityEnsembleAt flow).jointLaw
          ((framework.similarityUnitsAt flow).compose (Units.inertial factor)) points =
          (framework.similarityEnsembleAt flow).jointLaw (framework.similarityUnitsAt flow) points ∧
        ((framework.similarityUnitsAt flow).compose (Units.inertial factor)).viscosity
          (framework.similarityEnsembleAt flow).viscosity = 1 / factor ^ 4 ∧
        ((framework.similarityUnitsAt flow).compose (Units.inertial factor)).dissipation
          (framework.similarityEnsembleAt flow).dissipation = 1

theorem second_similarity_supplies_the_full_finite_point_rescaling
    (framework : LocalTurbulenceFramework T) (first : framework.FirstSimilarityResult)
    (determined : framework.incrementLawDeterminedByDissipationAndSeparationAt
      framework.selectedIncrementLaw framework.selectedDissipationRate framework.inertialSeparation
        framework.inertialRangeRegime) :
    framework.similarityRescalingCalculatedAt framework.selectedIncrementLaw
      framework.selectedDissipationRate framework.inertialSeparation framework.inertialRangeRegime := by
  have normalized := (framework.first_similarity_result_retains_actual_finite_point_realizations first).2
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro flow inScope factor positive count points firstWindow secondWindow
  have units := normalized flow inScope
  have scaling := Units.inertial_rescaling_preserves_dissipation_but_changes_viscosity
    factor 1 1 positive
  refine ⟨second_parameter_law_controls_inertial_rescaling_of_joint_laws
    framework.similarityEnsembleAt framework.firstSimilarityScope _ determined.2.2.2.2
    flow inScope _ units.1 factor positive points firstWindow secondWindow, ?_, ?_⟩
  · rw [(Units.composition_transforms_the_same_physical_parameters _ _
      (framework.similarityEnsembleAt flow).viscosity
      (framework.similarityEnsembleAt flow).dissipation).1, units.2.1]
    exact scaling.2.2.1
  · rw [(Units.composition_transforms_the_same_physical_parameters _ _
      (framework.similarityEnsembleAt flow).viscosity
      (framework.similarityEnsembleAt flow).dissipation).2, units.2.2]
    exact scaling.2.2.2

def SecondSimilarityHypothesis
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.FirstSimilarityResult →
    framework.InertialRangeSetup →
      framework.incrementLawDeterminedByDissipationAndSeparationAt
          framework.selectedIncrementLaw framework.selectedDissipationRate
            framework.inertialSeparation framework.inertialRangeRegime ∧
        framework.hypothesisAdvancedAt
              .secondSimilarity framework.inertialRangeRegime ∧
            ¬framework.hypothesisRigorouslyEstablishedAt
              .secondSimilarity framework.inertialRangeRegime

/--
Russian reprint p. 480 / translation p. 736, equation (22):
`beta_dd(r') ~ C (r')^(2/3)` for large normalized separation.
The nontrivial leading coefficient is positive. A zero limit of this
quotient would allow subleading profiles and is not the printed tilde law.
-/
def EquationTwentyTwoUniversalTwoThirdsAsymptoticAt
    (framework : LocalTurbulenceFramework T) : Prop :=
  0 < framework.constantValueAt framework.universalConstant ∧
    Filter.Tendsto
    (fun dimensionlessSeparation : ℝ =>
      framework.universalFunctionValueAt
          framework.universalLongitudinalFunction dimensionlessSeparation /
        Real.rpow dimensionlessSeparation (2 / 3 : ℝ))
    Filter.atTop
    (nhds (framework.constantValueAt framework.universalConstant))

/--
Russian reprint p. 481 / translation p. 736, equation (23):
`B_dd(r) ~ C epsilon^(2/3) r^(2/3)` for separations large
compared with `lambda` but small compared with the outer scale. The
physical limit follows the chosen scale-separated family, not r tending
to infinity at fixed outer length and viscosity.
-/
def EquationTwentyThreeInertialMomentAsymptoticAt
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.InertialLimitPathSetup ∧
    framework.inertialPath.PositiveTwoThirdsLimit
      (framework.constantValueAt framework.universalConstant)

def universalFunctionHasTwoThirdHomogeneityAt (framework : LocalTurbulenceFramework T)
    (profile : T.UniversalFunction) (regime : T.Regime) : Prop :=
  profile = framework.universalLongitudinalFunction ∧ regime = framework.inertialRangeRegime ∧
    framework.EquationTwentyTwoUniversalTwoThirdsAsymptoticAt

def longitudinalMomentObeysTwoThirdLawAt (framework : LocalTurbulenceFramework T)
    (moment : T.SecondMoment) (coefficient : T.Constant) (dissipation : T.DissipationRate)
    (separation : T.LengthScale) (regime : T.Regime) : Prop :=
  moment = framework.longitudinalSecondMoment ∧ coefficient = framework.universalConstant ∧
    dissipation = framework.selectedDissipationRate ∧ separation = framework.inertialSeparation ∧
    regime = framework.inertialRangeRegime ∧
    framework.EquationTwentyThreeInertialMomentAsymptoticAt

theorem first_similarity_and_dimensionless_asymptotics_yield_physical_inertial_limit
    (framework : LocalTurbulenceFramework T) (first : framework.FirstSimilarityResult)
    (pathSetup : framework.InertialLimitPathSetup)
    (dimensionless : framework.EquationTwentyTwoUniversalTwoThirdsAsymptoticAt) :
    framework.EquationTwentyThreeInertialMomentAsymptoticAt := by
  rcases framework.first_similarity_result_retains_printed_normalization_formulas first with
    ⟨_length, _time, _velocity, _nonnegative, _admissible, _coordinate, _localLaw, familyLaw⟩
  refine ⟨pathSetup, ?_⟩
  exact framework.inertialPath.dimensionless_limit_transfers_along_the_physical_window
    (framework.universalFunctionValueAt framework.universalLongitudinalFunction)
    (framework.constantValueAt framework.universalConstant) pathSetup.1
    (fun index => familyLaw index (pathSetup.2.1 index) (pathSetup.1.1 index)) dimensionless

/--
Equations (22)-(23) as value-level asymptotic propositions. The named
homogeneity and two-thirds-law relations do not by themselves retain the
displayed powers or the paper's asymptotic qualifier.
-/
def InertialFormulaPackageAt
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.EquationTwentyTwoUniversalTwoThirdsAsymptoticAt ∧
    framework.EquationTwentyThreeInertialMomentAsymptoticAt

def InertialScalingCalculation
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.FirstSimilarityResult →
    framework.InertialRangeSetup →
      framework.incrementLawDeterminedByDissipationAndSeparationAt
          framework.selectedIncrementLaw framework.selectedDissipationRate
            framework.inertialSeparation framework.inertialRangeRegime →
        framework.incrementLawIndependentOfViscosityAt
            framework.selectedIncrementLaw framework.selectedViscosity
              framework.inertialRangeRegime →
          framework.EquationTwentyTwoUniversalTwoThirdsAsymptoticAt ∧
                  framework.constantIsAbsoluteAcrossSelectedFlowsAt
                      framework.universalConstant framework.inertialRangeRegime ∧
                    ¬framework.constantNumericallyDeterminedByDimensionalArgumentAt
                      framework.universalConstant framework.inertialRangeRegime

def InertialRangeResult
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.FirstSimilarityResult ∧
    framework.InertialRangeSetup ∧
      framework.incrementLawDeterminedByDissipationAndSeparationAt
          framework.selectedIncrementLaw framework.selectedDissipationRate
            framework.inertialSeparation framework.inertialRangeRegime ∧
        framework.incrementLawIndependentOfViscosityAt
            framework.selectedIncrementLaw framework.selectedViscosity
              framework.inertialRangeRegime ∧
          framework.hypothesisAdvancedAt
              .secondSimilarity framework.inertialRangeRegime ∧
            ¬framework.hypothesisRigorouslyEstablishedAt
                .secondSimilarity framework.inertialRangeRegime ∧
              framework.similarityRescalingCalculatedAt
                  framework.selectedIncrementLaw
                    framework.selectedDissipationRate
                      framework.inertialSeparation
                        framework.inertialRangeRegime ∧
                framework.universalFunctionHasTwoThirdHomogeneityAt
                    framework.universalLongitudinalFunction
                      framework.inertialRangeRegime ∧
                  framework.longitudinalMomentObeysTwoThirdLawAt
                      framework.longitudinalSecondMoment
                        framework.universalConstant
                          framework.selectedDissipationRate
                            framework.inertialSeparation
                              framework.inertialRangeRegime ∧
                    framework.InertialFormulaPackageAt ∧
                      framework.constantIsAbsoluteAcrossSelectedFlowsAt
                          framework.universalConstant
                            framework.inertialRangeRegime ∧
                        ¬framework.constantNumericallyDeterminedByDimensionalArgumentAt
                          framework.universalConstant framework.inertialRangeRegime

theorem second_similarity_yields_viscosity_independent_two_thirds_law
    (framework : LocalTurbulenceFramework T)
    (firstSimilarity : framework.FirstSimilarityResult)
    (setup : framework.InertialRangeSetup)
    (pathSetup : framework.InertialLimitPathSetup)
    (hypothesis : framework.SecondSimilarityHypothesis)
    (calculation : framework.InertialScalingCalculation) :
    framework.InertialRangeResult := by
  rcases hypothesis firstSimilarity setup with
    ⟨determined, plausible, notEstablished⟩
  have viscosityIndependent :=
    framework.dissipation_only_determination_implies_viscosity_independent_joint_laws determined
  have rescaling := framework.second_similarity_supplies_the_full_finite_point_rescaling
    firstSimilarity determined
  rcases calculation firstSimilarity setup determined viscosityIndependent with
    ⟨dimensionless, absoluteConstant, constantNotDetermined⟩
  have physical :=
    framework.first_similarity_and_dimensionless_asymptotics_yield_physical_inertial_limit
      firstSimilarity pathSetup dimensionless
  exact
    ⟨firstSimilarity, setup, determined, viscosityIndependent, plausible,
      notEstablished, rescaling, ⟨rfl, rfl, dimensionless⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, physical⟩, ⟨dimensionless, physical⟩,
      absoluteConstant, constantNotDetermined⟩

theorem inertial_range_result_retains_printed_two_thirds_formulas
    (framework : LocalTurbulenceFramework T)
    (result : framework.InertialRangeResult) :
    framework.InertialFormulaPackageAt := by
  rcases result with
    ⟨_firstSimilarity, _setup, _determined, _viscosityIndependent,
      _advanced, _notEstablished, _rescaling, _homogeneity, _twoThirds,
      formulas, _absoluteConstant, _constantNotDetermined⟩
  exact formulas

inductive InertialDimensionalForm where
  | twoThirdsSecondMoment
deriving DecidableEq, Repr

inductive InertialDimensionalInput where
  | dissipationRate
  | separation
deriving DecidableEq, Repr

inductive InertialDimensionalConstraint where
  | intermediateScale
  | viscosityIndependence
deriving DecidableEq, Repr

def selectedInertialDimensionalInputs
    (_ : InertialDimensionalInput) : Prop :=
  True

def selectedInertialDimensionalConstraints
    (_ : InertialDimensionalConstraint) : Prop :=
  True

/--
Kolmogorov's second similarity hypothesis selects dissipation and separation
as the relevant inputs. The paper's rescaling fixes the two-thirds form while
leaving its absolute constant numerically undetermined.
-/
def toInertialDimensionalFormContext
    (framework : LocalTurbulenceFramework T) :
    DimensionalFormContext
      T.SecondMoment InertialDimensionalForm InertialDimensionalInput
        InertialDimensionalConstraint T.Constant T.Regime where
  formInDeclaredFamilyAt := fun form moment regime =>
    form = .twoThirdsSecondMoment ∧
      moment = framework.longitudinalSecondMoment ∧
        regime = framework.inertialRangeRegime
  inputRelevantAt := fun _input moment regime =>
    moment = framework.longitudinalSecondMoment ∧
      regime = framework.inertialRangeRegime
  selectedInputsSufficientAt := fun selected moment regime =>
    moment = framework.longitudinalSecondMoment ∧
      regime = framework.inertialRangeRegime ∧
        selected .dissipationRate ∧
          selected .separation ∧
            framework.incrementLawDeterminedByDissipationAndSeparationAt
                framework.selectedIncrementLaw
                  framework.selectedDissipationRate
                    framework.inertialSeparation regime
  formDimensionallyAdmissibleAt := fun form selected moment regime =>
    form = .twoThirdsSecondMoment ∧
      moment = framework.longitudinalSecondMoment ∧
        regime = framework.inertialRangeRegime ∧
          selected .dissipationRate ∧
            selected .separation ∧
              framework.similarityRescalingCalculatedAt
                  framework.selectedIncrementLaw
                    framework.selectedDissipationRate
                      framework.inertialSeparation regime ∧
                framework.universalFunctionHasTwoThirdHomogeneityAt
                    framework.universalLongitudinalFunction regime ∧
                  framework.longitudinalMomentObeysTwoThirdLawAt
                    moment framework.universalConstant
                      framework.selectedDissipationRate
                        framework.inertialSeparation regime ∧
                    framework.InertialFormulaPackageAt
  constraintRelevantAt := fun _constraint moment regime =>
    moment = framework.longitudinalSecondMoment ∧
      regime = framework.inertialRangeRegime
  constraintSupportsFormAt := fun constraint form moment regime =>
    form = .twoThirdsSecondMoment ∧
      moment = framework.longitudinalSecondMoment ∧
        regime = framework.inertialRangeRegime ∧
          match constraint with
          | .intermediateScale => framework.InertialRangeSetup
          | .viscosityIndependence =>
              framework.incrementLawIndependentOfViscosityAt
                framework.selectedIncrementLaw framework.selectedViscosity
                  regime
  coefficientAdmissibleAt := fun coefficient form moment regime =>
    framework.constantIsAbsoluteAcrossSelectedFlowsAt coefficient regime ∧
      coefficient = framework.universalConstant ∧
        form = .twoThirdsSecondMoment ∧
          moment = framework.longitudinalSecondMoment ∧
            regime = framework.inertialRangeRegime
  coefficientUnderdeterminedByDimensionalRouteAt :=
      fun coefficient form moment regime =>
    (¬framework.constantNumericallyDeterminedByDimensionalArgumentAt
        coefficient regime) ∧
      coefficient = framework.universalConstant ∧
        form = .twoThirdsSecondMoment ∧
          moment = framework.longitudinalSecondMoment ∧
            regime = framework.inertialRangeRegime
  normalizedFormPhysicallyEstablishedAt :=
      fun coefficient form moment regime =>
    framework.hypothesisRigorouslyEstablishedAt
        .secondSimilarity regime ∧
      framework.constantNumericallyDeterminedByDimensionalArgumentAt
          coefficient regime ∧
        coefficient = framework.universalConstant ∧
          form = .twoThirdsSecondMoment ∧
            moment = framework.longitudinalSecondMoment ∧
              regime = framework.inertialRangeRegime

theorem inertial_range_result_realizes_scoped_dimensional_form
    (framework : LocalTurbulenceFramework T)
    (result : framework.InertialRangeResult) :
    framework.toInertialDimensionalFormContext.ScopedDimensionalFormAt
      .twoThirdsSecondMoment selectedInertialDimensionalInputs
        selectedInertialDimensionalConstraints
          framework.longitudinalSecondMoment
            framework.inertialRangeRegime := by
  rcases result with
    ⟨_firstSimilarity, setup, determined, viscosityIndependent,
      _hypothesisAdvanced, _notEstablished, rescaling, homogeneity,
      twoThirds, formulas, _absoluteConstant, _constantNotDetermined⟩
  refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨.dissipationRate, trivial⟩, by intro _input _selected; exact ⟨rfl, rfl⟩⟩
  · exact
      ⟨rfl, rfl, trivial, trivial, determined⟩
  · exact
      ⟨rfl, rfl, rfl, trivial, trivial, rescaling, homogeneity, twoThirds,
        formulas⟩
  · constructor
    · exact
        ⟨⟨.intermediateScale, trivial⟩,
          by intro _constraint _selected; exact ⟨rfl, rfl⟩⟩
    · intro constraint _selected
      cases constraint with
      | intermediateScale => exact ⟨rfl, rfl, rfl, setup⟩
      | viscosityIndependence =>
          exact ⟨rfl, rfl, rfl, viscosityIndependent⟩

theorem inertial_range_result_realizes_open_coefficient_dimensional_form
    (framework : LocalTurbulenceFramework T)
    (result : framework.InertialRangeResult) :
    framework.toInertialDimensionalFormContext.OpenCoefficientDimensionalFormAt
      .twoThirdsSecondMoment framework.universalConstant
        selectedInertialDimensionalInputs
          selectedInertialDimensionalConstraints
            framework.longitudinalSecondMoment
              framework.inertialRangeRegime := by
  have selectedForm :=
    framework.inertial_range_result_realizes_scoped_dimensional_form result
  rcases result with
    ⟨_firstSimilarity, _setup, _determined, _viscosityIndependent,
      _hypothesisAdvanced, _notEstablished, _rescaling, _homogeneity,
      _twoThirds, _formulas, absoluteConstant, constantNotDetermined⟩
  exact
    ⟨selectedForm,
      ⟨absoluteConstant, rfl, rfl, rfl, rfl⟩,
      ⟨constantNotDetermined, rfl, rfl, rfl, rfl⟩⟩

theorem inertial_dimensional_form_retains_unestablished_physical_law
    (framework : LocalTurbulenceFramework T)
    (result : framework.InertialRangeResult) :
    framework.toInertialDimensionalFormContext.ScopedDimensionalFormAt
        .twoThirdsSecondMoment selectedInertialDimensionalInputs
          selectedInertialDimensionalConstraints
            framework.longitudinalSecondMoment
              framework.inertialRangeRegime ∧
      Not (framework.toInertialDimensionalFormContext
        |>.PhysicallyEstablishedDimensionalFormAt
          .twoThirdsSecondMoment framework.universalConstant
            selectedInertialDimensionalInputs
              selectedInertialDimensionalConstraints
                framework.longitudinalSecondMoment
                  framework.inertialRangeRegime) := by
  have selectedForm :=
    framework.inertial_range_result_realizes_scoped_dimensional_form result
  rcases result with
    ⟨_firstSimilarity, _setup, _determined, _viscosityIndependent,
      _hypothesisAdvanced, notEstablished, _rescaling, _homogeneity,
      _twoThirds, _formulas, _absoluteConstant, _constantNotDetermined⟩
  refine ⟨selectedForm, ?_⟩
  intro established
  exact notEstablished established.2.2.1

def ViscousRangeSetup
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.separationSmallComparedWithAt
    framework.viscousSeparation framework.viscousLengthScale
      framework.viscousRangeRegime

/--
Russian reprint p. 481 / translation p. 736, equation (24):
`B_nn(r) ~ (4/3) B_dd(r)` in the large-`r/lambda`
range. This is a limit along the same physically admissible family used
in equation (23), not an all-scale identity or a fixed-flow r-infinity limit.
-/
def EquationTwentyFourInertialTransverseRatioAsymptoticAt
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.InertialLimitPathSetup ∧
    Filter.Tendsto
      (fun index => framework.inertialPath.transverseAt index /
        framework.inertialPath.longitudinalAt index)
      Filter.atTop (nhds (4 / 3 : ℝ))

/--
Russian reprint p. 481 / translation p. 736, equation (25):
`B_nn(r) ~ 2 B_dd(r)` for positive separations small compared
with `lambda`. The one-sided neighborhood keeps the physical
separation nonnegative.
-/
def EquationTwentyFiveViscousTransverseRatioAsymptoticAt
    (framework : LocalTurbulenceFramework T) : Prop :=
  Filter.Tendsto
    (fun separation : ℝ =>
      framework.secondMomentProfileValueAt
          framework.transverseSecondMoment separation /
        framework.secondMomentProfileValueAt
          framework.longitudinalSecondMoment separation)
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds (2 : ℝ))

def transverseMomentIsFourThirdsLongitudinalAt (framework : LocalTurbulenceFramework T)
    (transverse longitudinal : T.SecondMoment) (separation : T.LengthScale)
    (regime : T.Regime) : Prop :=
  transverse = framework.transverseSecondMoment ∧ longitudinal = framework.longitudinalSecondMoment ∧
    separation = framework.inertialSeparation ∧ regime = framework.inertialRangeRegime ∧
    framework.EquationTwentyFourInertialTransverseRatioAsymptoticAt

def transverseMomentIsTwiceLongitudinalAt (framework : LocalTurbulenceFramework T)
    (transverse longitudinal : T.SecondMoment) (separation : T.LengthScale)
    (regime : T.Regime) : Prop :=
  transverse = framework.transverseSecondMoment ∧ longitudinal = framework.longitudinalSecondMoment ∧
    separation = framework.viscousSeparation ∧ regime = framework.viscousRangeRegime ∧
    framework.EquationTwentyFiveViscousTransverseRatioAsymptoticAt

/--
Equations (24)-(25) are separate asymptotic formulas on opposite sides of the
viscous scale. Named transverse/longitudinal predicates do not erase that
distinction.
-/
def LongitudinalTransverseFormulaPackageAt
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.EquationTwentyFourInertialTransverseRatioAsymptoticAt ∧
    framework.EquationTwentyFiveViscousTransverseRatioAsymptoticAt

def LongitudinalTransverseCalculation
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.LocalMomentResult →
    framework.InertialRangeResult →
      framework.ViscousRangeSetup →
        framework.inertialPath.RadialCalculationAlong ∧
          framework.inertialPath.DifferentiatedTwoThirdsLimit ∧
            framework.EquationTwentyFiveViscousTransverseRatioAsymptoticAt

def LongitudinalTransverseResult
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.LocalMomentResult ∧
    framework.InertialRangeResult ∧
      framework.ViscousRangeSetup ∧
        framework.transverseMomentIsFourThirdsLongitudinalAt
            framework.transverseSecondMoment
              framework.longitudinalSecondMoment
                framework.inertialSeparation framework.inertialRangeRegime ∧
          framework.transverseMomentIsTwiceLongitudinalAt
            framework.transverseSecondMoment framework.longitudinalSecondMoment
              framework.viscousSeparation framework.viscousRangeRegime ∧
            framework.LongitudinalTransverseFormulaPackageAt

theorem incompressibility_relates_transverse_and_longitudinal_ranges
    (framework : LocalTurbulenceFramework T)
    (moments : framework.LocalMomentResult)
    (inertial : framework.InertialRangeResult)
    (viscous : framework.ViscousRangeSetup)
    (calculation : framework.LongitudinalTransverseCalculation) :
    framework.LongitudinalTransverseResult := by
  obtain ⟨radial, differentiated, viscousLimit⟩ := calculation moments inertial viscous
  have physical :=
    (framework.inertial_range_result_retains_printed_two_thirds_formulas inertial).2
  have ratio : framework.EquationTwentyFourInertialTransverseRatioAsymptoticAt := by
    refine ⟨physical.1, ?_⟩
    exact framework.inertialPath.differentiated_scaling_and_radial_identity_give_the_transverse_ratio
      (framework.constantValueAt framework.universalConstant) physical.1.1 physical.2
      radial differentiated
  exact ⟨moments, inertial, viscous, ⟨rfl, rfl, rfl, rfl, ratio⟩,
    ⟨rfl, rfl, rfl, rfl, viscousLimit⟩, ratio, viscousLimit⟩

theorem longitudinal_transverse_result_retains_printed_ratio_formulas
    (framework : LocalTurbulenceFramework T)
    (result : framework.LongitudinalTransverseResult) :
    framework.LongitudinalTransverseFormulaPackageAt := by
  rcases result with
    ⟨_moments, _inertial, _viscous, _fourThirds, _twice, formulas⟩
  exact formulas

def hypothesisRegime
    (framework : LocalTurbulenceFramework T) :
    SimilarityHypothesisClaim → T.Regime
  | .localIsotropy => framework.localIsotropyRegime
  | .firstSimilarity => framework.firstSimilarityRegime
  | .secondSimilarity => framework.inertialRangeRegime

def toHypothesisPossibilityContext
    (framework : LocalTurbulenceFramework T) :
    PossibilityStatusContext SimilarityHypothesisClaim T.Regime where
  consideredPossibleAt := framework.hypothesisAdvancedAt

def toHypothesisEstablishmentContext
    (framework : LocalTurbulenceFramework T) :
    EstablishmentStatusContext SimilarityHypothesisClaim T.Regime where
  establishedAt := framework.hypothesisRigorouslyEstablishedAt

def AllSimilarityHypothesesTentative
    (framework : LocalTurbulenceFramework T) : Prop :=
  ∀ claim,
    framework.toHypothesisPossibilityContext.TentativeAt
      framework.toHypothesisEstablishmentContext claim
        (framework.hypothesisRegime claim)

def ExperimentalScopeAssessment
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.calculatedConsequencesOfferedForExperimentalTestAt
      framework.selectedFlow framework.experimentalTestRegime ∧
    ¬framework.exactGlobalValidityClaimedAt
      framework.selectedFlow framework.wholeFlowRegime

def CompleteKolmogorov1941Result
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.LocalDefinitionsResult ∧
    framework.LocalIsotropyApplicabilityResult ∧
      framework.LocalMomentResult ∧
        framework.FirstSimilarityResult ∧
          framework.InertialRangeResult ∧
            framework.LongitudinalTransverseResult ∧
              framework.AllSimilarityHypothesesTentative ∧
                framework.ExperimentalScopeAssessment

theorem
    incompressible_velocity_realization_preserves_kolmogorov_local_and_tentative_scope
    (framework : LocalTurbulenceFramework T)
    (result : framework.CompleteKolmogorov1941Result) :
    (framework.toIncompressibleVelocityCorrelationContext
        |>.NonvacuousIncompressibleVelocityCorrelationAt) /\
      framework.EquationTwelveIncompressibleMomentFormulaAt /\
        Not (framework.hypothesisRigorouslyEstablishedAt
            .secondSimilarity framework.inertialRangeRegime) /\
          Not (framework.exactGlobalValidityClaimedAt
            framework.selectedFlow framework.wholeFlowRegime) := by
  have moments := result.2.2.1
  have tentative := result.2.2.2.2.2.2.1 .secondSimilarity
  have scope := result.2.2.2.2.2.2.2
  exact
    ⟨framework
        |>.local_moment_calculation_realizes_nonvacuous_incompressible_velocity_correlation
          moments,
      framework
        |>.local_moment_result_retains_printed_incompressibility_equation_twelve
          moments,
      tentative.2, scope.2⟩

theorem paper_routes_retain_hypotheses_calculations_and_experimental_scope
    (framework : LocalTurbulenceFramework T)
    (definitions : framework.LocalDefinitionsResult)
    (applicability : framework.LocalIsotropyApplicabilityResult)
    (moments : framework.LocalMomentResult)
    (firstSimilarity : framework.FirstSimilarityResult)
    (inertial : framework.InertialRangeResult)
    (ratios : framework.LongitudinalTransverseResult)
    (testable :
      framework.calculatedConsequencesOfferedForExperimentalTestAt
        framework.selectedFlow framework.experimentalTestRegime)
    (notGlobal :
      ¬framework.exactGlobalValidityClaimedAt
        framework.selectedFlow framework.wholeFlowRegime) :
    framework.CompleteKolmogorov1941Result := by
  have tentative : framework.AllSimilarityHypothesesTentative := by
    rcases applicability with
      ⟨_localDefinitions, _highReSetup, _isotropic, _correspondence,
        _approximatelyApplicable, localAdvanced, _calledPlausible,
        localNotEstablished, _heuristic⟩
    rcases firstSimilarity with
      ⟨_momentResult, _determined, _universalAgreement, firstAdvanced,
        firstNotEstablished, _viscousLength, _viscousTime, _viscousVelocity,
        _dimensionlessCoordinate, _universalForm, _formulas, _sameFunction⟩
    rcases inertial with
      ⟨_firstResult, _inertialSetup, _dissipationDetermination,
        _viscosityIndependence, secondAdvanced, secondNotEstablished,
        _rescaling, _homogeneity, _twoThirds, _formulas, _absoluteConstant,
        _constantNotDetermined⟩
    intro claim
    cases claim with
    | localIsotropy =>
        exact ⟨localAdvanced, localNotEstablished⟩
    | firstSimilarity =>
        exact ⟨firstAdvanced, firstNotEstablished⟩
    | secondSimilarity =>
        exact ⟨secondAdvanced, secondNotEstablished⟩
  exact
    ⟨definitions, applicability, moments, firstSimilarity, inertial, ratios,
      tentative, testable, notGlobal⟩

theorem complete_result_retains_unproved_similarity_status
    (framework : LocalTurbulenceFramework T)
    (result : framework.CompleteKolmogorov1941Result) :
    framework.AllSimilarityHypothesesTentative := by
  rcases result with
    ⟨_definitions, _applicability, _moments, _firstSimilarity, _inertial,
      _ratios, tentative, _scope⟩
  exact tentative

theorem complete_result_retains_each_tentative_hypothesis
    (framework : LocalTurbulenceFramework T)
    (result : framework.CompleteKolmogorov1941Result) :
    ∀ claim,
      framework.toHypothesisPossibilityContext.TentativeAt
        framework.toHypothesisEstablishmentContext claim
          (framework.hypothesisRegime claim) :=
  framework.complete_result_retains_unproved_similarity_status result

theorem complete_result_does_not_claim_exact_global_validity
    (framework : LocalTurbulenceFramework T)
    (result : framework.CompleteKolmogorov1941Result) :
    ¬framework.exactGlobalValidityClaimedAt
      framework.selectedFlow framework.wholeFlowRegime := by
  rcases result with
    ⟨_definitions, _applicability, _moments, _firstSimilarity, _inertial,
      _ratios, _tentative, _testable, notGlobal⟩
  exact notGlobal

def toLocalIsotropyValidityContext
    (framework : LocalTurbulenceFramework T) :
    ValidityContext T.Flow T.Regime where
  validAt := fun flow regime =>
    framework.localIsotropyApproximatelyApplicableAt
      flow framework.selectedRegion regime

theorem scoped_result_realizes_local_regime_validity
    (framework : LocalTurbulenceFramework T)
    (result : framework.CompleteKolmogorov1941Result) :
    framework.toLocalIsotropyValidityContext.validAt
      framework.selectedFlow framework.localIsotropyRegime := by
  rcases result with
    ⟨_definitions, applicability, _moments, _firstSimilarity, _inertial,
      _ratios, _tentative, _scope⟩
  rcases applicability with
    ⟨_localDefinitions, _highReSetup, _isotropic, _correspondence,
      approximatelyApplicable, _advanced, _calledPlausible,
      _notEstablished, _heuristic⟩
  exact approximatelyApplicable

def claimRegime
    (framework : LocalTurbulenceFramework T) : K41ModelClaim → T.Regime
  | .randomIncrementSemantics => framework.randomFieldRegime
  | .localIsotropyApplicability => framework.localIsotropyRegime
  | .localMomentStructure => framework.localIsotropyRegime
  | .firstSimilarityScaling => framework.firstSimilarityRegime
  | .inertialRangeScaling => framework.inertialRangeRegime
  | .longitudinalTransverseRelations => framework.inertialRangeRegime
  | .tentativeExperimentalScope => framework.experimentalTestRegime

def toTheoryModelContext
    (framework : LocalTurbulenceFramework T) :
    TheoryModelContext K41World K41Theory K41Model K41ModelClaim T.Regime where
  modelOf := framework.modelOfTheory
  represents := framework.modelRepresentsWorldAt
  modelEntails := framework.modelEntailsClaimAt
  theoryEntails := framework.theoryEntailsClaimAt
  trueIn := framework.claimTrueInWorldAt

def ModelClaimBridges
    (framework : LocalTurbulenceFramework T) : Prop :=
  (framework.LocalDefinitionsResult →
      framework.modelEntailsClaimAt .selectedLocallyIsotropicFlow
        .randomIncrementSemantics framework.randomFieldRegime) ∧
    (framework.LocalIsotropyApplicabilityResult →
      framework.modelEntailsClaimAt .selectedLocallyIsotropicFlow
        .localIsotropyApplicability framework.localIsotropyRegime) ∧
      (framework.LocalMomentResult →
        framework.modelEntailsClaimAt .selectedLocallyIsotropicFlow
          .localMomentStructure framework.localIsotropyRegime) ∧
        (framework.FirstSimilarityResult →
          framework.modelEntailsClaimAt .selectedLocallyIsotropicFlow
            .firstSimilarityScaling framework.firstSimilarityRegime) ∧
          (framework.InertialRangeResult →
            framework.modelEntailsClaimAt .selectedLocallyIsotropicFlow
              .inertialRangeScaling framework.inertialRangeRegime) ∧
            (framework.LongitudinalTransverseResult →
              framework.modelEntailsClaimAt .selectedLocallyIsotropicFlow
                .longitudinalTransverseRelations
                  framework.inertialRangeRegime) ∧
              (framework.AllSimilarityHypothesesTentative →
                framework.ExperimentalScopeAssessment →
                  framework.modelEntailsClaimAt .selectedLocallyIsotropicFlow
                    .tentativeExperimentalScope
                      framework.experimentalTestRegime)

def AllModelClaims
    (framework : LocalTurbulenceFramework T) : Prop :=
  ∀ claim,
    framework.modelEntailsClaimAt .selectedLocallyIsotropicFlow claim
      (framework.claimRegime claim)

theorem complete_result_realizes_every_model_claim
    (framework : LocalTurbulenceFramework T)
    (result : framework.CompleteKolmogorov1941Result)
    (bridges : framework.ModelClaimBridges) :
    framework.AllModelClaims := by
  rcases result with
    ⟨definitions, applicability, moments, firstSimilarity, inertial, ratios,
      tentative, experimentalScope⟩
  rcases bridges with
    ⟨definitionsBridge, applicabilityBridge, momentsBridge,
      firstBridge, inertialBridge, ratioBridge, scopeBridge⟩
  intro claim
  cases claim with
  | randomIncrementSemantics => exact definitionsBridge definitions
  | localIsotropyApplicability => exact applicabilityBridge applicability
  | localMomentStructure => exact momentsBridge moments
  | firstSimilarityScaling => exact firstBridge firstSimilarity
  | inertialRangeScaling => exact inertialBridge inertial
  | longitudinalTransverseRelations => exact ratioBridge ratios
  | tentativeExperimentalScope => exact scopeBridge tentative experimentalScope

def TheoryModelGrounding
    (framework : LocalTurbulenceFramework T) : Prop :=
  ∀ claim,
    framework.toTheoryModelContext.ModelConclusionsTransferToTheory
        .selectedLocallyIsotropicFlow .localSimilarityTheory
          (framework.claimRegime claim) ∧
      framework.toTheoryModelContext.ModelConclusionsAreWorldSound
        .selectedLocallyIsotropicFlow .representedHighReInteriorFlow
          (framework.claimRegime claim)

def GroundedCompleteKolmogorov1941Result
    (framework : LocalTurbulenceFramework T) : Prop :=
  framework.CompleteKolmogorov1941Result ∧
    framework.AllModelClaims ∧
      framework.TheoryModelGrounding

theorem complete_result_and_grounding_establish_grounded_assessment
    (framework : LocalTurbulenceFramework T)
    (result : framework.CompleteKolmogorov1941Result)
    (bridges : framework.ModelClaimBridges)
    (grounding : framework.TheoryModelGrounding) :
    framework.GroundedCompleteKolmogorov1941Result :=
  ⟨result, framework.complete_result_realizes_every_model_claim result bridges,
    grounding⟩

theorem grounded_assessment_transfers_every_claim_to_theory_and_world
    (framework : LocalTurbulenceFramework T)
    (grounded : framework.GroundedCompleteKolmogorov1941Result) :
    ∀ claim,
      framework.theoryEntailsClaimAt .localSimilarityTheory claim
          (framework.claimRegime claim) ∧
        framework.claimTrueInWorldAt .representedHighReInteriorFlow claim
          (framework.claimRegime claim) := by
  intro claim
  have modelClaim := grounded.2.1 claim
  have claimGrounding := grounded.2.2 claim
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        framework.toTheoryModelContext .selectedLocallyIsotropicFlow
          .localSimilarityTheory claim (framework.claimRegime claim)
            modelClaim claimGrounding.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        framework.toTheoryModelContext .selectedLocallyIsotropicFlow
          .representedHighReInteriorFlow claim (framework.claimRegime claim)
            modelClaim claimGrounding.2⟩

namespace Countermodels

/-!
These finite witnesses retain the velocity-increment, scale, dissipation,
moment, and experimental values that make Kolmogorov's logical cautions
physical. In particular, named similarity or applicability relations cannot
replace the printed fractional powers, range inequalities, or conditional-law
invariances.
-/

structure NormalizationReadout where
  viscosityValue : Real
  dissipationRateValue : Real
  viscousLengthValue : Real
  viscousTimeValue : Real
  viscousVelocityValue : Real
  selectedSeparationValue : Real
  dimensionlessSeparationValue : Real
  longitudinalMomentValue : Real
  universalProfileValue : Real
  namedNormalizationResidualValue : Real

namespace NormalizationReadout

def HasNamedNormalizationRelations
    (readout : NormalizationReadout) : Prop :=
  0 < readout.viscosityValue ∧
    0 < readout.dissipationRateValue ∧
      readout.namedNormalizationResidualValue = 0

def RetainsPrintedNormalizationEquations
    (readout : NormalizationReadout) : Prop :=
  readout.viscousLengthValue =
      Real.rpow readout.viscosityValue (3 / 4 : Real) /
        Real.rpow readout.dissipationRateValue (1 / 4 : Real) ∧
    readout.viscousTimeValue =
        Real.sqrt (readout.viscosityValue / readout.dissipationRateValue) ∧
      readout.viscousVelocityValue =
          readout.viscousLengthValue / readout.viscousTimeValue ∧
        readout.viscousVelocityValue =
            Real.rpow
              (readout.viscosityValue * readout.dissipationRateValue)
              (1 / 4 : Real) ∧
          readout.dimensionlessSeparationValue =
              readout.selectedSeparationValue / readout.viscousLengthValue ∧
            readout.longitudinalMomentValue =
              Real.sqrt
                  (readout.viscosityValue * readout.dissipationRateValue) *
                readout.universalProfileValue

end NormalizationReadout

def namedNormalizationWithoutPrintedEquations : NormalizationReadout where
  viscosityValue := 1
  dissipationRateValue := 1
  viscousLengthValue := 2
  viscousTimeValue := 1
  viscousVelocityValue := 1
  selectedSeparationValue := 1
  dimensionlessSeparationValue := 1
  longitudinalMomentValue := 0
  universalProfileValue := 1
  namedNormalizationResidualValue := 0

theorem named_normalization_relations_do_not_supply_printed_equations :
    NormalizationReadout.HasNamedNormalizationRelations
        namedNormalizationWithoutPrintedEquations ∧
      namedNormalizationWithoutPrintedEquations.viscousLengthValue = 2 ∧
        ¬NormalizationReadout.RetainsPrintedNormalizationEquations
          namedNormalizationWithoutPrintedEquations := by
  norm_num [NormalizationReadout.HasNamedNormalizationRelations,
    NormalizationReadout.RetainsPrintedNormalizationEquations,
    namedNormalizationWithoutPrintedEquations]

structure InertialRatioReadout where
  dissipationRateValue : Real
  separationValue : Real
  dimensionlessSeparationValue : Real
  absoluteConstantValue : Real
  universalProfileValue : Real
  longitudinalMomentValue : Real
  inertialTransverseRatioValue : Real
  viscousTransverseRatioValue : Real
  namedInertialResidualValue : Real

namespace InertialRatioReadout

def HasNamedInertialAndRatioRelations
    (readout : InertialRatioReadout) : Prop :=
  0 < readout.dissipationRateValue ∧
    0 < readout.separationValue ∧
      0 < readout.dimensionlessSeparationValue ∧
        readout.namedInertialResidualValue = 0

def RetainsPrintedInertialAndRatioEquations
    (readout : InertialRatioReadout) : Prop :=
  readout.universalProfileValue =
      readout.absoluteConstantValue *
        Real.rpow readout.dimensionlessSeparationValue (2 / 3 : Real) ∧
    readout.longitudinalMomentValue =
        readout.absoluteConstantValue *
          Real.rpow readout.dissipationRateValue (2 / 3 : Real) *
            Real.rpow readout.separationValue (2 / 3 : Real) ∧
      readout.inertialTransverseRatioValue = (4 : Real) / 3 ∧
        readout.viscousTransverseRatioValue = 2

end InertialRatioReadout

def namedInertialAndRatiosWithoutPrintedEquations : InertialRatioReadout where
  dissipationRateValue := 1
  separationValue := 1
  dimensionlessSeparationValue := 1
  absoluteConstantValue := 1
  universalProfileValue := 0
  longitudinalMomentValue := 0
  inertialTransverseRatioValue := 1
  viscousTransverseRatioValue := 1
  namedInertialResidualValue := 0

theorem named_inertial_and_ratio_relations_do_not_supply_printed_equations :
    InertialRatioReadout.HasNamedInertialAndRatioRelations
        namedInertialAndRatiosWithoutPrintedEquations ∧
      ¬InertialRatioReadout.RetainsPrintedInertialAndRatioEquations
        namedInertialAndRatiosWithoutPrintedEquations := by
  norm_num [InertialRatioReadout.HasNamedInertialAndRatioRelations,
    InertialRatioReadout.RetainsPrintedInertialAndRatioEquations,
    namedInertialAndRatiosWithoutPrintedEquations]

open VelocityIncrements VelocityIncrements.Countermodels in
theorem local_homogeneity_does_not_supply_local_isotropy :
    LocallyHomogeneous (retainedDescription axialIncrement) Set.univ ∧
      ¬RotationallyCovariant (retainedDescription axialIncrement) Set.univ ∧
        ¬ReflectionCovariant (retainedDescription axialIncrement) Set.univ :=
  retained_base_independence_does_not_supply_rotations_or_reflections

open VelocityIncrements VelocityIncrements.Countermodels in
theorem local_isotropy_does_not_imply_whole_flow_taylor_isotropy :
    constantDrift.RegularOn Set.univ ∧
      constantDrift.IncompressibleOn Set.univ ∧
        (∀ count (base : Event) (relative : Fin count → Event),
          ConditionalFinitePointLawAt constantDrift
            (constantDriftConditional count base relative) base relative) ∧
        LocallyIsotropic (actualDescription constantDriftConditional) Set.univ ∧
          ¬WholeVelocityRotationallyCovariant constantDrift :=
  locally_isotropic_actual_increments_do_not_make_whole_velocities_isotropic

structure ApplicabilityReadout where
  reynoldsNumberValue : Real
  highReynoldsThresholdValue : Real
  regionLengthValue : Real
  externalLengthValue : Real
  regionTimeValue : Real
  externalTimeValue : Real
  boundaryDistanceValue : Real
  singularityDistanceValue : Real

namespace ApplicabilityReadout

def HasHighReynoldsNumber (readout : ApplicabilityReadout) : Prop :=
  0 < readout.highReynoldsThresholdValue ∧
    readout.highReynoldsThresholdValue < readout.reynoldsNumberValue

def IsSmallInteriorRegion (readout : ApplicabilityReadout) : Prop :=
  0 < readout.regionLengthValue ∧
    readout.regionLengthValue < readout.externalLengthValue ∧
      0 < readout.regionTimeValue ∧
        readout.regionTimeValue < readout.externalTimeValue ∧
          0 < readout.boundaryDistanceValue ∧
            0 < readout.singularityDistanceValue

def HasLocalApplicability (readout : ApplicabilityReadout) : Prop :=
  readout.HasHighReynoldsNumber ∧ readout.IsSmallInteriorRegion

end ApplicabilityReadout

def highReAtBoundary : ApplicabilityReadout where
  reynoldsNumberValue := 1000000
  highReynoldsThresholdValue := 10000
  regionLengthValue := 1
  externalLengthValue := 100
  regionTimeValue := 1
  externalTimeValue := 100
  boundaryDistanceValue := 0
  singularityDistanceValue := 10

theorem high_reynolds_number_alone_does_not_supply_local_applicability :
    ApplicabilityReadout.HasHighReynoldsNumber highReAtBoundary ∧
      highReAtBoundary.boundaryDistanceValue = 0 ∧
        ¬ApplicabilityReadout.HasLocalApplicability highReAtBoundary := by
  norm_num [ApplicabilityReadout.HasHighReynoldsNumber,
    ApplicabilityReadout.IsSmallInteriorRegion,
    ApplicabilityReadout.HasLocalApplicability, highReAtBoundary]

structure RippleCascadeReadout where
  firstRippleLengthValue : Real
  secondRippleLengthValue : Real
  smallestRippleLengthValue : Real
  firstRippleVelocityValue : Real
  secondRippleVelocityValue : Real
  viscosityValue : Real
  meanToRippleEnergyFluxValue : Real
  smallestRippleDissipationValue : Real
  energyBalanceResidualValue : Real
  cascadeConvergenceResidualValue : Real

namespace RippleCascadeReadout

def HasNestedRippleHeuristic (readout : RippleCascadeReadout) : Prop :=
  0 < readout.smallestRippleLengthValue ∧
    readout.smallestRippleLengthValue < readout.secondRippleLengthValue ∧
      readout.secondRippleLengthValue < readout.firstRippleLengthValue ∧
        0 < readout.secondRippleVelocityValue ∧
          readout.secondRippleVelocityValue < readout.firstRippleVelocityValue ∧
            0 < readout.viscosityValue ∧
              0 < readout.meanToRippleEnergyFluxValue ∧
                0 < readout.smallestRippleDissipationValue

def HasRigorousCascadeMechanism (readout : RippleCascadeReadout) : Prop :=
  readout.energyBalanceResidualValue = 0 ∧
    readout.cascadeConvergenceResidualValue = 0

end RippleCascadeReadout

def heuristicRippleCascade : RippleCascadeReadout where
  firstRippleLengthValue := 4
  secondRippleLengthValue := 2
  smallestRippleLengthValue := 1
  firstRippleVelocityValue := 2
  secondRippleVelocityValue := 1
  viscosityValue := 1
  meanToRippleEnergyFluxValue := 1
  smallestRippleDissipationValue := 1
  energyBalanceResidualValue := 1
  cascadeConvergenceResidualValue := 1

theorem nested_ripple_heuristic_does_not_prove_a_cascade_mechanism :
    RippleCascadeReadout.HasNestedRippleHeuristic heuristicRippleCascade ∧
      heuristicRippleCascade.energyBalanceResidualValue = 1 ∧
        ¬RippleCascadeReadout.HasRigorousCascadeMechanism
          heuristicRippleCascade := by
  norm_num [RippleCascadeReadout.HasNestedRippleHeuristic,
    RippleCascadeReadout.HasRigorousCascadeMechanism, heuristicRippleCascade]

structure SimilarityReadout where
  firstViscosityValue : Real
  secondViscosityValue : Real
  dissipationRateValue : Real
  viscousLengthValue : Real
  separationValue : Real
  firstIncrementLawValue : Real
  secondIncrementLawValue : Real
  firstSimilarityResidualValue : Real

namespace SimilarityReadout

def HasFirstSimilarity (readout : SimilarityReadout) : Prop :=
  0 < readout.firstViscosityValue ∧
    0 < readout.secondViscosityValue ∧
      readout.firstViscosityValue ≠ readout.secondViscosityValue ∧
        0 < readout.dissipationRateValue ∧
          readout.firstSimilarityResidualValue = 0

def HasSecondSimilarity (readout : SimilarityReadout) : Prop :=
  0 < readout.viscousLengthValue ∧
    readout.viscousLengthValue < readout.separationValue ∧
      readout.firstIncrementLawValue = readout.secondIncrementLawValue

end SimilarityReadout

def firstSimilarityOnly : SimilarityReadout where
  firstViscosityValue := 1
  secondViscosityValue := 2
  dissipationRateValue := 1
  viscousLengthValue := 1
  separationValue := 4
  firstIncrementLawValue := 1
  secondIncrementLawValue := 2
  firstSimilarityResidualValue := 0

theorem first_similarity_does_not_supply_second_similarity :
    SimilarityReadout.HasFirstSimilarity firstSimilarityOnly ∧
      firstSimilarityOnly.firstIncrementLawValue ≠
          firstSimilarityOnly.secondIncrementLawValue ∧
        ¬SimilarityReadout.HasSecondSimilarity firstSimilarityOnly := by
  norm_num [SimilarityReadout.HasFirstSimilarity,
    SimilarityReadout.HasSecondSimilarity, firstSimilarityOnly]

structure ScaleWindowReadout where
  viscousLengthValue : Real
  separationValue : Real
  externalLengthValue : Real

namespace ScaleWindowReadout

def IsAboveViscousScale (readout : ScaleWindowReadout) : Prop :=
  0 < readout.viscousLengthValue ∧
    readout.viscousLengthValue < readout.separationValue

def IsInertialRange (readout : ScaleWindowReadout) : Prop :=
  readout.IsAboveViscousScale ∧
    readout.separationValue < readout.externalLengthValue

end ScaleWindowReadout

def tooLargeForLocalRange : ScaleWindowReadout where
  viscousLengthValue := 1
  separationValue := 2
  externalLengthValue := 2

theorem separation_above_viscous_scale_alone_does_not_define_inertial_range :
    ScaleWindowReadout.IsAboveViscousScale tooLargeForLocalRange ∧
      tooLargeForLocalRange.separationValue =
          tooLargeForLocalRange.externalLengthValue ∧
        ¬ScaleWindowReadout.IsInertialRange tooLargeForLocalRange := by
  norm_num [ScaleWindowReadout.IsAboveViscousScale,
    ScaleWindowReadout.IsInertialRange, tooLargeForLocalRange]

structure FlowUniversalityReadout where
  firstFlowIndex : Nat
  secondFlowIndex : Nat
  firstNormalizedIncrementLawValue : Real
  secondNormalizedIncrementLawValue : Real
  firstMeanVelocityValue : Real
  secondMeanVelocityValue : Real
  firstTotalEnergyValue : Real
  secondTotalEnergyValue : Real

namespace FlowUniversalityReadout

def HasSelectedNormalizedLawAgreement
    (readout : FlowUniversalityReadout) : Prop :=
  readout.firstFlowIndex ≠ readout.secondFlowIndex ∧
    readout.firstNormalizedIncrementLawValue =
      readout.secondNormalizedIncrementLawValue

def HasCompleteFlowIdentity (readout : FlowUniversalityReadout) : Prop :=
  readout.firstMeanVelocityValue = readout.secondMeanVelocityValue ∧
    readout.firstTotalEnergyValue = readout.secondTotalEnergyValue

end FlowUniversalityReadout

def selectedLawUniversality : FlowUniversalityReadout where
  firstFlowIndex := 0
  secondFlowIndex := 1
  firstNormalizedIncrementLawValue := 1
  secondNormalizedIncrementLawValue := 1
  firstMeanVelocityValue := 0
  secondMeanVelocityValue := 1
  firstTotalEnergyValue := 2
  secondTotalEnergyValue := 3

theorem universal_selected_increment_law_does_not_identify_complete_flows :
    FlowUniversalityReadout.HasSelectedNormalizedLawAgreement
        selectedLawUniversality ∧
      selectedLawUniversality.firstMeanVelocityValue ≠
          selectedLawUniversality.secondMeanVelocityValue ∧
        ¬FlowUniversalityReadout.HasCompleteFlowIdentity
          selectedLawUniversality := by
  norm_num [FlowUniversalityReadout.HasSelectedNormalizedLawAgreement,
    FlowUniversalityReadout.HasCompleteFlowIdentity, selectedLawUniversality]

structure ScalingConsequenceReadout where
  dissipationRateValue : Real
  separationValue : Real
  waveNumberValue : Real
  absoluteConstantValue : Real
  longitudinalSecondMomentValue : Real
  energySpectrumValue : Real
  longitudinalThirdMomentValue : Real

namespace ScalingConsequenceReadout

def HasTwoThirdsSecondMomentLaw
    (readout : ScalingConsequenceReadout) : Prop :=
  0 < readout.dissipationRateValue ∧
    0 < readout.separationValue ∧
      0 < readout.absoluteConstantValue ∧
        readout.longitudinalSecondMomentValue =
          readout.absoluteConstantValue *
            Real.rpow readout.dissipationRateValue (2 / 3 : Real) *
              Real.rpow readout.separationValue (2 / 3 : Real)

def HasFiveThirdsEnergySpectrumLaw
    (readout : ScalingConsequenceReadout) : Prop :=
  0 < readout.waveNumberValue ∧
    readout.energySpectrumValue =
      readout.absoluteConstantValue *
        Real.rpow readout.dissipationRateValue (2 / 3 : Real) /
          Real.rpow readout.waveNumberValue (5 / 3 : Real)

def HasFourFifthsThirdMomentLaw
    (readout : ScalingConsequenceReadout) : Prop :=
  readout.longitudinalThirdMomentValue =
    -(4 / 5 : Real) * readout.dissipationRateValue *
      readout.separationValue

end ScalingConsequenceReadout

def sourceScopedScaling : ScalingConsequenceReadout where
  dissipationRateValue := 1
  separationValue := 1
  waveNumberValue := 1
  absoluteConstantValue := 1
  longitudinalSecondMomentValue := 1
  energySpectrumValue := 0
  longitudinalThirdMomentValue := 0

theorem two_thirds_second_moment_law_does_not_supply_later_spectrum_or_third_moment_laws :
    ScalingConsequenceReadout.HasTwoThirdsSecondMomentLaw sourceScopedScaling ∧
      ¬ScalingConsequenceReadout.HasFiveThirdsEnergySpectrumLaw
          sourceScopedScaling ∧
        ¬ScalingConsequenceReadout.HasFourFifthsThirdMomentLaw
          sourceScopedScaling := by
  norm_num [ScalingConsequenceReadout.HasTwoThirdsSecondMomentLaw,
    ScalingConsequenceReadout.HasFiveThirdsEnergySpectrumLaw,
    ScalingConsequenceReadout.HasFourFifthsThirdMomentLaw,
    sourceScopedScaling]

structure DimensionalConstantReadout where
  exponentValue : Real
  firstAdmissibleConstantValue : Real
  secondAdmissibleConstantValue : Real
  dimensionalResidualValue : Real

namespace DimensionalConstantReadout

def HasTwoThirdsDimensionalScaling
    (readout : DimensionalConstantReadout) : Prop :=
  readout.exponentValue = (2 : Real) / 3 ∧
    0 < readout.firstAdmissibleConstantValue ∧
      0 < readout.secondAdmissibleConstantValue ∧
        readout.dimensionalResidualValue = 0

def DeterminesUniversalConstant
    (readout : DimensionalConstantReadout) : Prop :=
  readout.firstAdmissibleConstantValue =
    readout.secondAdmissibleConstantValue

end DimensionalConstantReadout

noncomputable def dimensionalArgumentOutput : DimensionalConstantReadout where
  exponentValue := 2 / 3
  firstAdmissibleConstantValue := 1
  secondAdmissibleConstantValue := 2
  dimensionalResidualValue := 0

theorem dimensional_scaling_does_not_determine_the_universal_constant :
    DimensionalConstantReadout.HasTwoThirdsDimensionalScaling
        dimensionalArgumentOutput ∧
      dimensionalArgumentOutput.firstAdmissibleConstantValue ≠
          dimensionalArgumentOutput.secondAdmissibleConstantValue ∧
        ¬DimensionalConstantReadout.DeterminesUniversalConstant
          dimensionalArgumentOutput := by
  norm_num [DimensionalConstantReadout.HasTwoThirdsDimensionalScaling,
    DimensionalConstantReadout.DeterminesUniversalConstant,
    dimensionalArgumentOutput]

structure ExperimentalAssessmentReadout where
  sampleCount : Nat
  predictedExponentValue : Real
  measuredExponentValue : Real
  measurementUncertaintyValue : Real
  rigorousDerivationResidualValue : Real

namespace ExperimentalAssessmentReadout

def IsExperimentallyTestable
    (readout : ExperimentalAssessmentReadout) : Prop :=
  0 < readout.sampleCount ∧ 0 < readout.measurementUncertaintyValue

def IsEmpiricallyConfirmed
    (readout : ExperimentalAssessmentReadout) : Prop :=
  |readout.measuredExponentValue - readout.predictedExponentValue| ≤
    readout.measurementUncertaintyValue

def IsRigorouslyEstablished
    (readout : ExperimentalAssessmentReadout) : Prop :=
  readout.rigorousDerivationResidualValue = 0

end ExperimentalAssessmentReadout

noncomputable def testableOnly : ExperimentalAssessmentReadout where
  sampleCount := 100
  predictedExponentValue := 2 / 3
  measuredExponentValue := 0
  measurementUncertaintyValue := 1 / 10
  rigorousDerivationResidualValue := 1

theorem experimental_testability_does_not_supply_confirmation_or_proof :
    ExperimentalAssessmentReadout.IsExperimentallyTestable testableOnly ∧
      ¬ExperimentalAssessmentReadout.IsEmpiricallyConfirmed testableOnly ∧
        ¬ExperimentalAssessmentReadout.IsRigorouslyEstablished testableOnly := by
  norm_num [ExperimentalAssessmentReadout.IsExperimentallyTestable,
    ExperimentalAssessmentReadout.IsEmpiricallyConfirmed,
    ExperimentalAssessmentReadout.IsRigorouslyEstablished, testableOnly]

structure GroundingReadout where
  selectedFlowIndex : Nat
  incrementSampleCount : Nat
  technicalRouteResidualValue : Real
  representationResidualValue : Real
  worldEvidenceCount : Nat
  dimensionalCalculationResidualValue : Real

namespace GroundingReadout

def HasCompletedTechnicalRoutes (readout : GroundingReadout) : Prop :=
  0 < readout.incrementSampleCount ∧
    readout.technicalRouteResidualValue = 0

def HasTheoryWorldGrounding (readout : GroundingReadout) : Prop :=
  readout.representationResidualValue = 0 ∧
    0 < readout.worldEvidenceCount

def HasDimensionalCalculation (readout : GroundingReadout) : Prop :=
  readout.dimensionalCalculationResidualValue = 0

end GroundingReadout

def completedTechnicalRoutes : GroundingReadout where
  selectedFlowIndex := 0
  incrementSampleCount := 2
  technicalRouteResidualValue := 0
  representationResidualValue := 1
  worldEvidenceCount := 0
  dimensionalCalculationResidualValue := 0

theorem completed_technical_routes_do_not_supply_theory_world_grounding :
    GroundingReadout.HasCompletedTechnicalRoutes completedTechnicalRoutes ∧
      completedTechnicalRoutes.worldEvidenceCount = 0 ∧
        ¬GroundingReadout.HasTheoryWorldGrounding completedTechnicalRoutes := by
  norm_num [GroundingReadout.HasCompletedTechnicalRoutes,
    GroundingReadout.HasTheoryWorldGrounding, completedTechnicalRoutes]

def groundedSelectedFlow : GroundingReadout where
  selectedFlowIndex := 0
  incrementSampleCount := 2
  technicalRouteResidualValue := 1
  representationResidualValue := 0
  worldEvidenceCount := 1
  dimensionalCalculationResidualValue := 1

theorem theory_world_grounding_does_not_perform_dimensional_calculation :
    GroundingReadout.HasTheoryWorldGrounding groundedSelectedFlow ∧
      groundedSelectedFlow.dimensionalCalculationResidualValue = 1 ∧
        ¬GroundingReadout.HasDimensionalCalculation groundedSelectedFlow := by
  norm_num [GroundingReadout.HasTheoryWorldGrounding,
    GroundingReadout.HasDimensionalCalculation, groundedSelectedFlow]

end Countermodels

end LocalTurbulenceFramework

end PhysicsLogic.Papers.KolmogorovLocalStructure1941
