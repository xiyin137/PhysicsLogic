import PhysicsLogic.Paradigm.FluctuationsAndArrow
import PhysicsLogic.Framework.NonequilibriumWorkIdentity
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Crooks's 1999 Fluctuation Theorem

This file formalizes the original arXiv submission. The actual path measures,
weighted reversal, equilibrium substitutions, and exponential averages are
linked by checked deductions. Density-version choices, long-time approximation
transfer, and Gaussian calculations retain explicit mathematical domains and
exact outputs. Lean checks the routes from microscopic reversibility to the
finite-time fluctuation theorem, the nonequilibrium work relation,
steady-state symmetry, and the qualified long-time consequences.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.Crooks1999

open PhysicsLogic.Paradigm

universe uState uPath uProtocol uEnsemble

/-- The forward and reverse path-integration reference measures. The actual
joint path probabilities are supplied by the selected initial density and
conditional path weight, not by proof fields. -/
structure PathIntegralReference (Path : Type uPath) where
  measurableSpace : MeasurableSpace Path
  forwardReference : @MeasureTheory.Measure Path measurableSpace
  reverseReference : @MeasureTheory.Measure Path measurableSpace

namespace PathMeasure

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open PhysicsLogic.Framework

universe uTarget

theorem pushforward_weight_composition
    {Path : Type uPath} {Target : Type uTarget}
    [MeasurableSpace Path] [MeasurableSpace Target]
    (measure : Measure Path) (observable : Path → Target) (weight : Target → ENNReal)
    (observableMeasurable : Measurable observable) (weightMeasurable : Measurable weight) :
    (measure.withDensity (weight ∘ observable)).map observable =
      (measure.map observable).withDensity weight := by
  ext event measurableEvent
  rw [Measure.map_apply observableMeasurable measurableEvent,
    withDensity_apply _ (observableMeasurable measurableEvent),
    withDensity_apply _ measurableEvent]
  exact (setLIntegral_map measurableEvent weightMeasurable observableMeasurable).symm

theorem reversal_transports_reference_density
    {Path : Type uPath} [MeasurableSpace Path]
    (forwardReference reverseReference : Measure Path)
    (reversal : Path → Path) (reverseWeight : Path → ENNReal)
    (reversalMeasurable : Measurable reversal)
    (reversalInvolutive : Function.Involutive reversal)
    (weightMeasurable : Measurable reverseWeight)
    (referenceTransport : reverseReference.map reversal = forwardReference) :
    (reverseReference.withDensity reverseWeight).map reversal =
      forwardReference.withDensity (reverseWeight ∘ reversal) := by
  have transported := pushforward_weight_composition reverseReference reversal
    (reverseWeight ∘ reversal) reversalMeasurable (weightMeasurable.comp reversalMeasurable)
  have reversalTwice : ∀ path, reversal (reversal path) = path := reversalInvolutive
  simpa only [Function.comp_def, reversalTwice, referenceTransport] using transported

theorem path_weight_ratio_derives_weighted_reversal
    {Path : Type uPath} [MeasurableSpace Path]
    (forwardReference reverseReference : Measure Path)
    (reversal : Path → Path) (forwardWeight reverseWeight production : Path → Real)
    (reversalMeasurable : Measurable reversal)
    (reversalInvolutive : Function.Involutive reversal)
    (forwardMeasurable : Measurable forwardWeight)
    (reverseMeasurable : Measurable reverseWeight)
    (productionMeasurable : Measurable production)
    (referenceTransport : reverseReference.map reversal = forwardReference)
    (ratio : ∀ᵐ path ∂forwardReference,
      forwardWeight path = Real.exp (production path) * reverseWeight (reversal path)) :
    (forwardReference.withDensity (fun path => ENNReal.ofReal (forwardWeight path))).withDensity
        (fun path => ENNReal.ofReal (Real.exp (-production path))) =
      (reverseReference.withDensity (fun path => ENNReal.ofReal (reverseWeight path))).map
        reversal := by
  rw [← withDensity_mul forwardReference forwardMeasurable.ennreal_ofReal
    productionMeasurable.neg.exp.ennreal_ofReal]
  rw [reversal_transports_reference_density forwardReference reverseReference reversal
    (fun path => ENNReal.ofReal (reverseWeight path)) reversalMeasurable reversalInvolutive
    reverseMeasurable.ennreal_ofReal referenceTransport]
  apply withDensity_congr_ae
  filter_upwards [ratio] with path pathRatio
  change ENNReal.ofReal (forwardWeight path) * ENNReal.ofReal (Real.exp (-production path)) = _
  rw [← ENNReal.ofReal_mul' (Real.exp_nonneg _)]
  congr 1
  rw [pathRatio]
  calc
    Real.exp (production path) * reverseWeight (reversal path) *
        Real.exp (-production path) =
      reverseWeight (reversal path) *
        (Real.exp (production path) * Real.exp (-production path)) := by ring
    _ = reverseWeight (reversal path) := by rw [← Real.exp_add]; simp

theorem weighted_reversal_derives_entropy_pushforward
    {Path : Type uPath} [MeasurableSpace Path]
    (forward reverse : Measure Path) (reversal : Path → Path)
    (forwardProduction reverseProduction : Path → Real)
    (reversalMeasurable : Measurable reversal)
    (forwardMeasurable : Measurable forwardProduction)
    (weightedReversal :
      forward.withDensity (fun path => ENNReal.ofReal (Real.exp (-forwardProduction path))) =
        reverse.map reversal)
    (oddness : ∀ᵐ path ∂reverse,
      forwardProduction (reversal path) = -reverseProduction path) :
    (forward.map forwardProduction).withDensity
        (fun value => ENNReal.ofReal (Real.exp (-value))) =
      reverse.map (fun path => -reverseProduction path) := by
  rw [← pushforward_weight_composition forward forwardProduction
    (fun value : Real => ENNReal.ofReal (Real.exp (-value))) forwardMeasurable
    (measurable_id.neg.exp.ennreal_ofReal)]
  change (forward.withDensity
    (fun path => ENNReal.ofReal (Real.exp (-forwardProduction path)))).map forwardProduction = _
  rw [weightedReversal, Measure.map_map forwardMeasurable reversalMeasurable]
  exact Measure.map_congr oddness

theorem entropy_measure_identity_derives_exponential_average
    {Path : Type uPath} [MeasurableSpace Path]
    (forward reverse : Measure Path) (forwardProduction reverseProduction : Path → Real)
    (forwardMeasurable : Measurable forwardProduction)
    (reverseMeasurable : Measurable reverseProduction)
    (reverseNormalized : IsProbabilityMeasure reverse)
    (fluctuation :
      (forward.map forwardProduction).withDensity
          (fun value => ENNReal.ofReal (Real.exp (-value))) =
        reverse.map (fun path => -reverseProduction path)) :
    Integrable (fun path => Real.exp (-forwardProduction path)) forward ∧
      (∫ path, Real.exp (-forwardProduction path) ∂forward) = 1 := by
  letI := reverseNormalized
  have mass := congrArg (fun measure : Measure Real => measure univ) fluctuation
  dsimp only at mass
  rw [withDensity_apply _ MeasurableSet.univ,
    Measure.map_apply reverseMeasurable.neg MeasurableSet.univ] at mass
  simp only [Measure.restrict_univ, preimage_univ, measure_univ] at mass
  have weightMeasurable : Measurable (fun value : Real => ENNReal.ofReal (Real.exp (-value))) :=
    by fun_prop
  rw [lintegral_map weightMeasurable forwardMeasurable] at mass
  have actual : (∫ path, Real.exp (-forwardProduction path) ∂forward) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _))
      forwardMeasurable.neg.exp.aestronglyMeasurable, mass]
    simp
  exact ⟨Integrable.of_integral_ne_zero (by rw [actual]; norm_num), actual⟩

theorem entropy_work_substitution_extracts_free_energy
    {Path : Type uPath} [MeasurableSpace Path]
    (measure : Measure Path) (production work : Path → Real) (beta freeEnergy : Real)
    (entropyWork : ∀ᵐ path ∂measure,
      production path = -beta * freeEnergy + beta * work path)
    (entropyIdentity : (∫ path, Real.exp (-production path) ∂measure) = 1) :
    (∫ path, Real.exp (-beta * work path) ∂measure) = Real.exp (-beta * freeEnergy) := by
  have weights : (fun path => Real.exp (-beta * work path)) =ᵐ[measure]
      (fun path => Real.exp (-beta * freeEnergy) * Real.exp (-production path)) := by
    filter_upwards [entropyWork] with path relation
    rw [← Real.exp_add, relation]
    congr 1
    ring
  rw [integral_congr_ae weights, integral_const_mul, entropyIdentity, mul_one]


theorem affine_work_shift_transports_entropy_measure_relation
    (forward reverse : Measure Real) (offset : Real)
    (relation : forward.withDensity (fun value => ENNReal.ofReal (Real.exp (-value))) =
      reverse.map (fun value => -value)) :
    (forward.map (fun value => value + offset)).withDensity
        (fun value => ENNReal.ofReal (Real.exp (offset - value))) =
      (reverse.map (fun value => value - offset)).map (fun value => -value) := by
  have shifted := pushforward_weight_composition forward (fun value : Real => value + offset)
    (fun value => ENNReal.ofReal (Real.exp (offset - value)))
    (by fun_prop) (by fun_prop)
  have weightIdentity :
      (fun value => ENNReal.ofReal (Real.exp (offset - value))) ∘
        (fun value : Real => value + offset) =
      (fun value => ENNReal.ofReal (Real.exp (-value))) := by
    funext value
    simp
  rw [weightIdentity] at shifted
  rw [← shifted, relation, Measure.map_map (by fun_prop) measurable_neg,
    Measure.map_map measurable_neg (by fun_prop)]
  congr 1
  funext value
  dsimp only [Function.comp_def]
  ring

namespace Countermodels

open MeasureTheory Set PhysicsLogic.Framework

def twoPathReference : @Measure Bool ⊤ :=
  @Measure.dirac Bool ⊤ true + @Measure.dirac Bool ⊤ false

def twoPathWeight (path : Bool) : Real := if path then 2 / 3 else 1 / 3

def twoPathEntropy (path : Bool) : Real :=
  if path then Real.log 2 else -Real.log 2

def twoPathEnsemble : ClassicalWorkEnsemble Bool :=
  ClassicalWorkEnsemble.weightedPair true false (2 / 3) (1 / 3)

theorem two_path_measure_is_the_actual_joint_weight :
    twoPathEnsemble.measure = twoPathReference.withDensity
      (fun path => ENNReal.ofReal (twoPathWeight path)) := by
  letI : MeasurableSpace Bool := ⊤
  change (((2 / 3 : NNReal) : ENNReal) • Measure.dirac true +
    (((1 / 3 : NNReal) : ENNReal) • Measure.dirac false)) = _
  norm_num [twoPathEnsemble, ClassicalWorkEnsemble.weightedPair, twoPathReference,
    withDensity_add_measure, dirac_withDensity, twoPathWeight,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : Real) < 3)]

theorem two_path_reference_and_ratio_are_reversed :
    letI : MeasurableSpace Bool := ⊤
    twoPathReference.map Bool.not = twoPathReference ∧
      ∀ path, twoPathWeight path =
        Real.exp (twoPathEntropy path) * twoPathWeight (!path) := by
  letI : MeasurableSpace Bool := ⊤
  have measurableNot : Measurable Bool.not := measurable_from_top
  constructor
  · simp [twoPathReference, Measure.map_add _ _ measurableNot,
      Measure.map_dirac measurableNot, add_comm]
  · intro path
    cases path <;> norm_num [twoPathWeight, twoPathEntropy, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : Real) < 2)]

theorem normalized_two_path_measure_has_weighted_reversal :
    twoPathEnsemble.NormalizedAt ∧
      (letI := twoPathEnsemble.measurableSpace
       twoPathEnsemble.measure.withDensity
          (fun path => ENNReal.ofReal (Real.exp (-twoPathEntropy path))) =
        twoPathEnsemble.measure.map Bool.not) := by
  letI : MeasurableSpace Bool := ⊤
  have normalized : twoPathEnsemble.NormalizedAt :=
    ClassicalWorkEnsemble.weighted_pair_is_normalized _ _ _ _ (by norm_num)
  have data := two_path_reference_and_ratio_are_reversed
  have weighted := path_weight_ratio_derives_weighted_reversal
    twoPathReference twoPathReference Bool.not twoPathWeight twoPathWeight twoPathEntropy
    measurable_from_top (fun path => Bool.not_not path) measurable_from_top measurable_from_top
    measurable_from_top data.1 (Filter.Eventually.of_forall data.2)
  exact ⟨normalized, by simpa only [← two_path_measure_is_the_actual_joint_weight] using weighted⟩

theorem actual_two_path_fluctuation_allows_negative_production :
    twoPathEnsemble.NormalizedAt ∧
      (letI := twoPathEnsemble.measurableSpace
       (twoPathEnsemble.measure.map twoPathEntropy).withDensity
           (fun value => ENNReal.ofReal (Real.exp (-value))) =
         twoPathEnsemble.measure.map (fun path => -twoPathEntropy path)) ∧
      twoPathEnsemble.expectation (fun path => Real.exp (-twoPathEntropy path)) = 1 ∧
      twoPathEnsemble.measure {false} = (1 / 3 : ENNReal) ∧
      twoPathEntropy false < 0 := by
  letI : MeasurableSpace Bool := ⊤
  have weighted := normalized_two_path_measure_has_weighted_reversal
  have relation := weighted_reversal_derives_entropy_pushforward
    twoPathEnsemble.measure twoPathEnsemble.measure Bool.not twoPathEntropy twoPathEntropy
    measurable_from_top measurable_from_top weighted.2
    (Filter.Eventually.of_forall (fun path => by cases path <;> simp [twoPathEntropy]))
  have average := entropy_measure_identity_derives_exponential_average
    twoPathEnsemble.measure twoPathEnsemble.measure twoPathEntropy twoPathEntropy
    measurable_from_top measurable_from_top weighted.1 relation
  refine ⟨weighted.1, relation, average.2, ?_, ?_⟩
  · change (((2 / 3 : NNReal) : ENNReal) • Measure.dirac true +
      (((1 / 3 : NNReal) : ENNReal) • Measure.dirac false)) {false} = _
    norm_num [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply']
  · exact neg_neg_of_pos (Real.log_pos (by norm_num))

end Countermodels

end PathMeasure

section EntropyDistributionProofs

open MeasureTheory Set

set_option backward.isDefEq.respectTransparency false

/-- The source's two entropy distributions and their selected density
representatives relative to a common reversal-invariant measure. -/
structure EntropyDistributionReadout where
  reference : Measure Real
  forwardLaw : Measure Real
  reverseLaw : Measure Real
  forwardDensity : Real → Real
  reverseDensity : Real → Real

namespace EntropyDistributionReadout

def PresentationAt (data : EntropyDistributionReadout) : Prop :=
  Measurable data.forwardDensity ∧ Measurable data.reverseDensity ∧
    (∀ value, 0 ≤ data.forwardDensity value) ∧
      (∀ value, 0 ≤ data.reverseDensity value) ∧
        data.reference.map (fun value => -value) = data.reference ∧
          data.forwardLaw = data.reference.withDensity
            (fun value => ENNReal.ofReal (data.forwardDensity value)) ∧
          data.reverseLaw = data.reference.withDensity
            (fun value => ENNReal.ofReal (data.reverseDensity value))

def MeasureRelationAt (data : EntropyDistributionReadout) : Prop :=
  data.forwardLaw.withDensity (fun value => ENNReal.ofReal (Real.exp (-value))) =
    data.reverseLaw.map (fun value => -value)

def PrintedRelationAt (data : EntropyDistributionReadout) : Prop :=
  ∀ value, data.forwardDensity value = Real.exp value * data.reverseDensity (-value)

def DensityRelationAE (data : EntropyDistributionReadout) : Prop :=
  ∀ᵐ value ∂data.reference,
    data.forwardDensity value = Real.exp value * data.reverseDensity (-value)

def fluctuationRepresentative (data : EntropyDistributionReadout) (value : Real) : Real :=
  Real.exp value * data.reverseDensity (-value)

def withFluctuationRepresentative (data : EntropyDistributionReadout) :
    EntropyDistributionReadout :=
  { data with forwardDensity := data.fluctuationRepresentative }

theorem measure_relation_derives_density_relation_ae
    (data : EntropyDistributionReadout) (presentation : data.PresentationAt)
    (reverseNormalized : IsProbabilityMeasure data.reverseLaw)
    (relation : data.MeasureRelationAt) : data.DensityRelationAE := by
  rcases presentation with
    ⟨forwardMeasurable, reverseMeasurable, forwardNonnegative, reverseNonnegative,
      referenceSymmetry, forwardPresentation, reversePresentation⟩
  letI := reverseNormalized
  have exponentialMeasurable :
      Measurable (fun value : Real => ENNReal.ofReal (Real.exp (-value))) := by fun_prop
  have transported := PathMeasure.reversal_transports_reference_density
    data.reference data.reference (fun value : Real => -value)
    (fun value => ENNReal.ofReal (data.reverseDensity value)) measurable_neg
    neg_involutive reverseMeasurable.ennreal_ofReal referenceSymmetry
  have weighted :
      data.reference.withDensity
          ((fun value => ENNReal.ofReal (data.forwardDensity value)) *
            (fun value => ENNReal.ofReal (Real.exp (-value)))) =
        data.reverseLaw.map (fun value => -value) := by
    rw [withDensity_mul data.reference forwardMeasurable.ennreal_ofReal exponentialMeasurable]
    rw [← forwardPresentation]
    exact relation
  have mass := congrArg (fun measure : Measure Real => measure univ) weighted
  dsimp only at mass
  rw [withDensity_apply _ MeasurableSet.univ,
    Measure.map_apply measurable_neg MeasurableSet.univ] at mass
  simp only [Measure.restrict_univ, preimage_univ, measure_univ] at mass
  dsimp only [Pi.mul_apply] at mass
  have densityEquality :
      data.reference.withDensity
          ((fun value => ENNReal.ofReal (data.forwardDensity value)) *
            (fun value => ENNReal.ofReal (Real.exp (-value)))) =
        data.reference.withDensity
          (fun value => ENNReal.ofReal (data.reverseDensity (-value))) := by
    rw [weighted, reversePresentation]
    exact transported
  have aeEquality := (withDensity_eq_iff
    (forwardMeasurable.ennreal_ofReal.mul exponentialMeasurable).aemeasurable
    (reverseMeasurable.comp measurable_neg).ennreal_ofReal.aemeasurable
    (by rw [mass]; exact ENNReal.one_ne_top)).mp densityEquality
  filter_upwards [aeEquality] with value equality
  change ENNReal.ofReal (data.forwardDensity value) *
    ENNReal.ofReal (Real.exp (-value)) = ENNReal.ofReal (data.reverseDensity (-value)) at equality
  rw [← ENNReal.ofReal_mul (forwardNonnegative value)] at equality
  have realEquality := congrArg ENNReal.toReal equality
  rw [ENNReal.toReal_ofReal (mul_nonneg (forwardNonnegative value) (Real.exp_nonneg _)),
    ENNReal.toReal_ofReal (reverseNonnegative (-value))] at realEquality
  have cancel : Real.exp value * Real.exp (-value) = 1 := by rw [← Real.exp_add]; simp
  calc
    data.forwardDensity value = data.forwardDensity value *
        (Real.exp value * Real.exp (-value)) := by rw [cancel, mul_one]
    _ = Real.exp value * (data.forwardDensity value * Real.exp (-value)) := by ring
    _ = _ := by rw [realEquality]

theorem fluctuation_representative_is_an_actual_forward_density
    (data : EntropyDistributionReadout) (presentation : data.PresentationAt)
    (reverseNormalized : IsProbabilityMeasure data.reverseLaw)
    (relation : data.MeasureRelationAt) :
    data.forwardLaw = data.reference.withDensity
      (fun value => ENNReal.ofReal (data.fluctuationRepresentative value)) := by
  have equality := data.measure_relation_derives_density_relation_ae
    presentation reverseNormalized relation
  have equality' : data.forwardDensity =ᵐ[data.reference] data.fluctuationRepresentative := equality
  exact presentation.2.2.2.2.2.1.trans
    (withDensity_congr_ae (equality'.fun_comp ENNReal.ofReal))

theorem continuous_density_versions_recover_printed_relation
    (data : EntropyDistributionReadout) (presentation : data.PresentationAt)
    (reverseNormalized : IsProbabilityMeasure data.reverseLaw)
    (relation : data.MeasureRelationAt)
    (referencePositive : Measure.IsOpenPosMeasure data.reference)
    (forwardContinuous : Continuous data.forwardDensity)
    (reverseContinuous : Continuous data.reverseDensity) : data.PrintedRelationAt := by
  letI := referencePositive
  have equality := data.measure_relation_derives_density_relation_ae
    presentation reverseNormalized relation
  have functionsEqual := Measure.eq_of_ae_eq equality forwardContinuous
    (Real.continuous_exp.mul (reverseContinuous.comp continuous_neg))
  exact fun value => congrFun functionsEqual value

theorem measure_relation_supplies_valid_printed_density_representative
    (data : EntropyDistributionReadout) (presentation : data.PresentationAt)
    (reverseNormalized : IsProbabilityMeasure data.reverseLaw)
    (relation : data.MeasureRelationAt) :
    data.withFluctuationRepresentative.PresentationAt ∧
      data.withFluctuationRepresentative.MeasureRelationAt ∧
        data.withFluctuationRepresentative.PrintedRelationAt := by
  have actual := data.fluctuation_representative_is_an_actual_forward_density
    presentation reverseNormalized relation
  rcases presentation with ⟨forwardMeasurable, reverseMeasurable, forwardNonnegative,
    reverseNonnegative, referenceSymmetry, forwardPresentation, reversePresentation⟩
  refine ⟨⟨?_, reverseMeasurable, ?_, reverseNonnegative,
    referenceSymmetry, actual, reversePresentation⟩, relation, ?_⟩
  · exact measurable_id.exp.mul (reverseMeasurable.comp measurable_neg)
  · intro value
    exact mul_nonneg (Real.exp_nonneg _) (reverseNonnegative _)
  · intro value
    rfl

def nullSetChangedDensity : EntropyDistributionReadout where
  reference := Measure.dirac 0
  forwardLaw := Measure.dirac 0
  reverseLaw := Measure.dirac 0
  forwardDensity := fun value => if value = 1 then 0 else 1
  reverseDensity := fun _ => 1

theorem actual_measure_law_does_not_fix_arbitrary_density_versions :
    nullSetChangedDensity.PresentationAt ∧
      IsProbabilityMeasure nullSetChangedDensity.forwardLaw ∧
        IsProbabilityMeasure nullSetChangedDensity.reverseLaw ∧
          nullSetChangedDensity.MeasureRelationAt ∧
            ¬nullSetChangedDensity.PrintedRelationAt := by
  refine ⟨?_, by dsimp [nullSetChangedDensity]; infer_instance,
    by dsimp [nullSetChangedDensity]; infer_instance, ?_, ?_⟩
  · refine ⟨?_, measurable_const, ?_, fun _ => by norm_num [nullSetChangedDensity], ?_, ?_, ?_⟩
    · exact Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
    · intro value
      change 0 ≤ (if value = 1 then (0 : Real) else 1)
      split_ifs <;> norm_num
    · simp [nullSetChangedDensity, Measure.map_dirac measurable_neg]
    · simp [nullSetChangedDensity, dirac_withDensity]
    · simp [nullSetChangedDensity]
  · simp [MeasureRelationAt, nullSetChangedDensity, dirac_withDensity,
      Measure.map_dirac measurable_neg]
  · intro printed
    have atOne := printed 1
    norm_num [nullSetChangedDensity] at atOne
    exact (ne_of_gt (Real.exp_pos 1)) atOne.symm

end EntropyDistributionReadout

end EntropyDistributionProofs

structure WorkFluctuationCoefficientReadout where
  inverseTemperature : Real
  freeEnergyDifference : Real
  workValue : Real
  reverseDensityValue : Real

namespace WorkFluctuationCoefficientReadout

def PhysicalDomainAt (data : WorkFluctuationCoefficientReadout) : Prop :=
  0 < data.inverseTemperature ∧ 0 < data.reverseDensityValue

def derivedExponent (data : WorkFluctuationCoefficientReadout) : Real :=
  -data.inverseTemperature * data.freeEnergyDifference + data.inverseTemperature * data.workValue

def printedExponent (data : WorkFluctuationCoefficientReadout) : Real :=
  -data.freeEnergyDifference + data.inverseTemperature * data.workValue

def derivedForwardDensity (data : WorkFluctuationCoefficientReadout) : Real :=
  Real.exp data.derivedExponent * data.reverseDensityValue

def printedForwardDensity (data : WorkFluctuationCoefficientReadout) : Real :=
  Real.exp data.printedExponent * data.reverseDensityValue

theorem printed_and_derived_factors_agree_iff
    (data : WorkFluctuationCoefficientReadout) :
    Real.exp data.printedExponent = Real.exp data.derivedExponent ↔
      (data.inverseTemperature - 1) * data.freeEnergyDifference = 0 := by
  rw [Real.exp_injective.eq_iff]
  unfold printedExponent derivedExponent
  constructor <;> intro equality <;> nlinarith

theorem positive_reverse_density_exposes_printed_coefficient_discrepancy
    (data : WorkFluctuationCoefficientReadout) (physical : data.PhysicalDomainAt) :
    data.printedForwardDensity = data.derivedForwardDensity ↔
      (data.inverseTemperature - 1) * data.freeEnergyDifference = 0 := by
  unfold printedForwardDensity derivedForwardDensity
  rw [mul_left_inj' (ne_of_gt physical.2)]
  exact data.printed_and_derived_factors_agree_iff

def nonunitTemperatureControl : WorkFluctuationCoefficientReadout where
  inverseTemperature := 2
  freeEnergyDifference := 1
  workValue := 0
  reverseDensityValue := 1

theorem original_equation_nine_differs_from_entropy_work_substitution :
    nonunitTemperatureControl.PhysicalDomainAt ∧
      nonunitTemperatureControl.derivedForwardDensity = Real.exp (-2) ∧
        nonunitTemperatureControl.printedForwardDensity = Real.exp (-1) ∧
          nonunitTemperatureControl.printedForwardDensity ≠
            nonunitTemperatureControl.derivedForwardDensity := by
  have physical : nonunitTemperatureControl.PhysicalDomainAt := by
    norm_num [PhysicalDomainAt, nonunitTemperatureControl]
  refine ⟨physical, ?_, ?_, ?_⟩
  · norm_num [derivedForwardDensity, derivedExponent, nonunitTemperatureControl]
  · norm_num [printedForwardDensity, printedExponent, nonunitTemperatureControl]
  · intro equal
    have necessary :=
      (positive_reverse_density_exposes_printed_coefficient_discrepancy _ physical).mp equal
    norm_num [nonunitTemperatureControl] at necessary
    exact (by norm_num : (1 : Real) ≠ 0) necessary

end WorkFluctuationCoefficientReadout

/-- Typed name for Crooks's forward/reverse average-work derivation. -/
inductive CrooksForwardReverseAverageWorkDerivation where
  | forwardReversePathWeightEntropyWorkAndJensen
deriving DecidableEq, Repr

structure FluctuationFramework
    (State : Type uState)
    (Path : Type uPath)
    (Protocol : Type uProtocol)
    (Ensemble : Type uEnsemble) where
  beta : Real
  reverseState : State → State
  reversePath : Path → Path
  reverseProtocol : Protocol → Protocol
  initialEnsemble : Protocol → Ensemble
  finalEnsemble : Protocol → Ensemble
  initialState : Path → State
  finalState : Path → State
  initialDensity : Protocol → State → Real
  finalDensity : Protocol → State → Real
  pathProbability : Protocol → Path → Real
  pathIntegralReference : Protocol → PathIntegralReference Path
  pathEnsemble : Protocol → PhysicsLogic.Framework.ClassicalWorkEnsemble Path
  bathEntropyChange : Protocol → Path → Real
  heatIntoSystem : Protocol → Path → Real
  workOnSystem : Protocol → Path → Real
  initialEnergy : Protocol → State → Real
  finalEnergy : Protocol → State → Real
  energyChange : Protocol → Path → Real
  entropyProduction : Protocol → Path → Real
  freeEnergy : Ensemble → Real
  forwardEntropyDensity : Protocol → Real → Real
  reverseEntropyDensity : Protocol → Real → Real
  entropyReferenceMeasure : Protocol → MeasureTheory.Measure Real
  forwardWorkDensity : Protocol → Real → Real
  reverseWorkDensity : Protocol → Real → Real
  workReferenceMeasure : Protocol → MeasureTheory.Measure Real
  exponentialEntropyAverage : Protocol → Real
  exponentialWorkAverage : Protocol → Real
  meanEntropyProduction : Protocol → Real
  meanWork : Protocol → Real
  entropyVariance : Protocol → Real
  heatFluctuationLogRatio : Protocol → Real → Real

  pathAdmissible : Protocol → Path → Prop
  finiteClassicalSystem : Protocol → Prop
  coupledToConstantIntensiveBaths : Protocol → Prop
  stochasticDynamics : Protocol → Prop
  markovianDynamics : Protocol → Prop
  ergodicDynamics : Protocol → Prop
  initiallyEquilibrated : Protocol → Prop
  finallyRelaxedToEquilibrium : Protocol → Prop
  periodicallyDriven : Protocol → Prop
  timeSymmetricDriving : Protocol → Prop
  timeReversalInvariantSteadyState : Protocol → Prop
  measuredOverIntegerCycles : Protocol → Prop
  measuredLongComparedWithRelaxation : Protocol → Prop
  weaklyCorrelatedEntropyIncrements : Protocol → Prop
  gaussianEntropyProduction : Protocol → Prop
  finiteSamplingReliable : Protocol → Prop

namespace FluctuationFramework

open MeasureTheory Set

variable
  {State : Type uState}
  {Path : Type uPath}
  {Protocol : Type uProtocol}
  {Ensemble : Type uEnsemble}

def pathAverage
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) (observable : Path → Real) : Real :=
  (framework.pathEnsemble protocol).expectation observable

def jointPathWeight
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) (path : Path) : Real :=
  framework.initialDensity protocol (framework.initialState path) *
    framework.pathProbability protocol path

def selectedForwardPathEnsemble
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : PhysicsLogic.Framework.ClassicalWorkEnsemble Path :=
  let reference := framework.pathIntegralReference protocol
  letI := reference.measurableSpace
  { measurableSpace := reference.measurableSpace
    measure := reference.forwardReference.withDensity
      (fun path => ENNReal.ofReal (framework.jointPathWeight protocol path)) }

def selectedReversePathEnsemble
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : PhysicsLogic.Framework.ClassicalWorkEnsemble Path :=
  let reference := framework.pathIntegralReference protocol
  letI := reference.measurableSpace
  { measurableSpace := reference.measurableSpace
    measure := reference.reverseReference.withDensity
      (fun path => ENNReal.ofReal
        (framework.jointPathWeight (framework.reverseProtocol protocol) path)) }

/-- The two path ensembles are the source's initial-density-weighted path
measures, not independent assignments of averaged numbers. -/
def PathMeasureRepresentationAt
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.pathEnsemble protocol = framework.selectedForwardPathEnsemble protocol ∧
    framework.pathEnsemble (framework.reverseProtocol protocol) =
      framework.selectedReversePathEnsemble protocol

def ForwardEntropyLaw
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Measure Real :=
  letI := (framework.pathEnsemble protocol).measurableSpace
  (framework.pathEnsemble protocol).measure.map (framework.entropyProduction protocol)

def ReverseEntropyLaw
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Measure Real :=
  let reverse := framework.reverseProtocol protocol
  letI := (framework.pathEnsemble reverse).measurableSpace
  (framework.pathEnsemble reverse).measure.map (framework.entropyProduction reverse)

def ForwardScaledWorkLaw
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Measure Real :=
  letI := (framework.pathEnsemble protocol).measurableSpace
  (framework.pathEnsemble protocol).measure.map
    (fun path => framework.beta * framework.workOnSystem protocol path)

def ReverseScaledWorkLaw
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Measure Real :=
  let reverse := framework.reverseProtocol protocol
  letI := (framework.pathEnsemble reverse).measurableSpace
  (framework.pathEnsemble reverse).measure.map
    (fun path => framework.beta * framework.workOnSystem reverse path)

def reverseEntropyDensityIntegral
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Real :=
  (framework.ReverseEntropyLaw protocol univ).toReal

def selectedEntropyDistributionReadout
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : EntropyDistributionReadout where
  reference := framework.entropyReferenceMeasure protocol
  forwardLaw := framework.ForwardEntropyLaw protocol
  reverseLaw := framework.ReverseEntropyLaw protocol
  forwardDensity := framework.forwardEntropyDensity protocol
  reverseDensity := framework.reverseEntropyDensity protocol

def EntropyLawMeasurabilityAt
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  (letI := (framework.pathEnsemble protocol).measurableSpace
   Measurable (framework.entropyProduction protocol)) ∧
    (let reverse := framework.reverseProtocol protocol
     letI := (framework.pathEnsemble reverse).measurableSpace
     Measurable (framework.entropyProduction reverse))

/-- A reference measure permits both continuous densities and discrete path
distributions. The selected density versions represent the actual pushforwards. -/
def EntropyDistributionPresentationAt
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  (framework.selectedEntropyDistributionReadout protocol).PresentationAt

/-- The fluctuation theorem as an equality of actual entropy measures.
Unlike a Lebesgue-density formula, this also covers atomic distributions. -/
def MeasureFluctuationRelation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.EntropyLawMeasurabilityAt protocol ∧
    (framework.ForwardEntropyLaw protocol).withDensity
        (fun value => ENNReal.ofReal (Real.exp (-value))) =
      (framework.ReverseEntropyLaw protocol).map (fun value => -value)

def NormalizedExponentialEntropyEnsembleAt
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  (framework.pathEnsemble protocol).ExponentialWorkDomainAt 1
    (framework.entropyProduction protocol)

/-- The selected stochastic path distribution is normalized and has a finite
exponential work moment. This is separate from existence of the mean work. -/
def NormalizedExponentialWorkEnsembleAt
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  (framework.pathEnsemble protocol).ExponentialWorkDomainAt framework.beta
    (framework.workOnSystem protocol)

def FreeEnergyDifference
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Real :=
  framework.freeEnergy (framework.finalEnsemble protocol) -
    framework.freeEnergy (framework.initialEnsemble protocol)

/--
Equation (2): path-level microscopic reversibility. Writing the equation
without division keeps zero-probability paths outside the algebraic claim.
-/
def MicroscopicReversibilityEquation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ path,
    framework.pathAdmissible protocol path →
      framework.pathProbability protocol path =
        Real.exp (framework.bathEntropyChange protocol path) *
          framework.pathProbability
            (framework.reverseProtocol protocol)
            (framework.reversePath path)

/-- Equation (3), including the system-information and bath contributions. -/
def EntropyProductionEquation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ path,
    framework.pathAdmissible protocol path →
      framework.entropyProduction protocol path =
        Real.log
            (framework.initialDensity protocol
              (framework.initialState path)) -
          Real.log
            (framework.finalDensity protocol
              (framework.finalState path)) +
          framework.bathEntropyChange protocol path

def HeatIsOddUnderReversal
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ path,
    framework.pathAdmissible protocol path →
      framework.heatIntoSystem
          (framework.reverseProtocol protocol)
          (framework.reversePath path) =
        -framework.heatIntoSystem protocol path

/-- Reversal of a path reverses its endpoint states, including odd variables. -/
def PathEndpointReversalAt
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ path, framework.pathAdmissible protocol path →
    framework.initialState (framework.reversePath path) =
        framework.reverseState (framework.finalState path) ∧
      framework.finalState (framework.reversePath path) =
        framework.reverseState (framework.initialState path)

/-- The reversed preparation uses the time-reversed final density. -/
def EndpointDensityReversalAt
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  (∀ state, framework.initialDensity (framework.reverseProtocol protocol)
      (framework.reverseState state) = framework.finalDensity protocol state) ∧
    ∀ state, framework.finalDensity (framework.reverseProtocol protocol)
      (framework.reverseState state) = framework.initialDensity protocol state

/-- The endpoint-distribution condition stated after equation (3), retaining
the density transformation as well as the ensemble labels. -/
def ForwardReverseEndpointMatch
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.initialEnsemble (framework.reverseProtocol protocol) =
      framework.finalEnsemble protocol ∧
    framework.finalEnsemble (framework.reverseProtocol protocol) =
        framework.initialEnsemble protocol ∧
      framework.PathEndpointReversalAt protocol ∧
        framework.EndpointDensityReversalAt protocol

def EntropyProductionOddUnderReversal
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ path,
    framework.pathAdmissible protocol path →
      framework.entropyProduction
          (framework.reverseProtocol protocol)
          (framework.reversePath path) =
        -framework.entropyProduction protocol path

/-- The path-weight equation immediately before equation (6). -/
def PathWeightRatioEquation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ path,
    framework.pathAdmissible protocol path →
      framework.initialDensity protocol (framework.initialState path) *
          framework.pathProbability protocol path =
        Real.exp (framework.entropyProduction protocol path) *
          (framework.initialDensity (framework.reverseProtocol protocol)
              (framework.initialState (framework.reversePath path)) *
            framework.pathProbability
              (framework.reverseProtocol protocol)
              (framework.reversePath path))

/-- Equation (6) for the source's selected versions of the two densities. -/
def PrintedDensityFluctuationRelation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ production,
    framework.forwardEntropyDensity protocol production =
      Real.exp production *
        framework.reverseEntropyDensity protocol (-production)

/-- The printed formula is retained together with its actual measure law and
the density presentation, so scalar fields cannot impersonate distributions. -/
def FluctuationRelation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.MeasureFluctuationRelation protocol ∧
    framework.EntropyDistributionPresentationAt protocol ∧
      framework.PrintedDensityFluctuationRelation protocol

def ReverseEntropyDistributionNormalized
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  IsProbabilityMeasure (framework.ReverseEntropyLaw protocol)

/-- Equation (1): the integrated entropy-production identity. -/
def EntropyExponentialIdentity
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.exponentialEntropyAverage protocol = 1

def EntropyExponentialAverageDefinition
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.exponentialEntropyAverage protocol =
    framework.pathAverage protocol fun path =>
      Real.exp (-framework.entropyProduction protocol path)

def MeanEntropyDefinition
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  (framework.pathEnsemble protocol).IntegrableAt (framework.entropyProduction protocol) ∧
    framework.meanEntropyProduction protocol =
      framework.pathAverage protocol (framework.entropyProduction protocol)

def MeanEntropyNonnegative
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  0 ≤ framework.meanEntropyProduction protocol

def PathwiseEntropyNonnegative
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ path,
    framework.pathAdmissible protocol path →
      0 ≤ framework.entropyProduction protocol path

/--
The reversed trajectory in equations (2)-(6) belongs to the reversed
protocol and remains in the domain of the reverse path sum.
-/
def ReversePathAdmissibility
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ path,
    framework.pathAdmissible protocol path →
      framework.pathAdmissible
        (framework.reverseProtocol protocol) (framework.reversePath path)

/--
The change of path-integration variable in equation (6) uses time reversal
as an undoable operation on the selected protocol and path operation.
-/
def PathReversalInvolution
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.reverseProtocol (framework.reverseProtocol protocol) = protocol ∧
    ∀ path,
      framework.reversePath (framework.reversePath path) = path

/--
The transport needed to replace the forward path integral by the reversed
path integral: reversal preserves both path domains and can be undone.
-/
def ReversalTransport
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.ReversePathAdmissibility protocol ∧
    framework.ReversePathAdmissibility
      (framework.reverseProtocol protocol) ∧
      framework.PathReversalInvolution protocol

def PositiveDensityPathDomainAt
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ path, framework.pathAdmissible protocol path →
    0 < framework.initialDensity protocol (framework.initialState path) ∧
      0 < framework.finalDensity protocol (framework.finalState path) ∧
        0 ≤ framework.pathProbability protocol path

def PathReferenceMeasurabilityAt
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  letI := (framework.pathIntegralReference protocol).measurableSpace
  Measurable framework.reversePath ∧
    Measurable (framework.jointPathWeight protocol) ∧
      Measurable (framework.jointPathWeight (framework.reverseProtocol protocol)) ∧
        Measurable (framework.entropyProduction protocol) ∧
          Measurable (framework.entropyProduction (framework.reverseProtocol protocol))

def PathReferenceSupportAt
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  let reference := framework.pathIntegralReference protocol
  letI := reference.measurableSpace
  (∀ᵐ path ∂reference.forwardReference, framework.pathAdmissible protocol path) ∧
    ∀ᵐ path ∂reference.reverseReference,
      framework.pathAdmissible (framework.reverseProtocol protocol) path

def PathReferenceReversalAt
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  let reference := framework.pathIntegralReference protocol
  letI := reference.measurableSpace
  reference.reverseReference.map framework.reversePath = reference.forwardReference

/-- The actual path-integral domain of equation (6). No fluctuation identity
or distribution formula is a field or premise of this setup. -/
def PathIntegralRealizationAt
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.PathReferenceMeasurabilityAt protocol ∧
    framework.PathReferenceSupportAt protocol ∧
      framework.PathReferenceReversalAt protocol ∧
        framework.PathMeasureRepresentationAt protocol ∧
          (framework.pathEnsemble protocol).NormalizedAt ∧
            (framework.pathEnsemble (framework.reverseProtocol protocol)).NormalizedAt ∧
              framework.PositiveDensityPathDomainAt protocol ∧
                framework.PositiveDensityPathDomainAt (framework.reverseProtocol protocol) ∧
                  Function.Involutive framework.reverseState

def GeneralFluctuationSetup
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.finiteClassicalSystem protocol ∧
    framework.coupledToConstantIntensiveBaths protocol ∧
    framework.stochasticDynamics protocol ∧
    framework.markovianDynamics protocol ∧
    framework.ergodicDynamics protocol ∧
    framework.ReversalTransport protocol ∧
    framework.ForwardReverseEndpointMatch protocol ∧
    framework.PathIntegralRealizationAt protocol

theorem general_setup_retains_reversal_transport
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (setup : framework.GeneralFluctuationSetup protocol) :
    framework.ReversalTransport protocol :=
  setup.2.2.2.2.2.1

theorem general_setup_retains_actual_path_integral
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (setup : framework.GeneralFluctuationSetup protocol) :
    framework.ForwardReverseEndpointMatch protocol ∧
      framework.PathIntegralRealizationAt protocol :=
  setup.2.2.2.2.2.2

/--
The algebra from equations (2)-(3) to the path-weight ratio. The detailed
logarithmic calculation is imported explicitly.
-/
def PathWeightRatioCalculation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.MicroscopicReversibilityEquation protocol →
    framework.EntropyProductionEquation protocol →
      framework.EntropyProductionOddUnderReversal protocol →
        framework.PathWeightRatioEquation protocol

/--
The normalized path integral in equation (6), kept as an explicit calculation.
-/
def DistributionPushforwardCalculation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.ReversalTransport protocol →
    framework.PathWeightRatioEquation protocol →
      framework.EntropyProductionOddUnderReversal protocol →
        framework.FluctuationRelation protocol

/-- The integration from the fluctuation relation to equation (1). -/
def EntropyIntegralCalculation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.FluctuationRelation protocol →
    framework.ReverseEntropyDistributionNormalized protocol →
      framework.EntropyExponentialAverageDefinition protocol →
        framework.EntropyExponentialIdentity protocol

/-- Jensen's inequality applied to equation (1). -/
def EntropyJensenCalculation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.EntropyExponentialAverageDefinition protocol →
    framework.MeanEntropyDefinition protocol →
      framework.EntropyExponentialIdentity protocol →
        framework.MeanEntropyNonnegative protocol

section ActualPathMeasureProofs

set_option backward.isDefEq.respectTransparency false

theorem source_endpoint_densities_derive_path_weight_ratio
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (positive : framework.PositiveDensityPathDomainAt protocol)
    (endpoints : framework.ForwardReverseEndpointMatch protocol)
    (microscopic : framework.MicroscopicReversibilityEquation protocol)
    (entropy : framework.EntropyProductionEquation protocol) :
    framework.PathWeightRatioEquation protocol := by
  intro path admissible
  have initialPositive := (positive path admissible).1
  have finalPositive := (positive path admissible).2.1
  have reverseInitial :
      framework.initialDensity (framework.reverseProtocol protocol)
          (framework.initialState (framework.reversePath path)) =
        framework.finalDensity protocol (framework.finalState path) := by
    rw [(endpoints.2.2.1 path admissible).1]
    exact endpoints.2.2.2.1 _
  have entropyWeight :
      Real.exp (framework.entropyProduction protocol path) *
          framework.finalDensity protocol (framework.finalState path) =
        framework.initialDensity protocol (framework.initialState path) *
          Real.exp (framework.bathEntropyChange protocol path) := by
    rw [entropy path admissible, Real.exp_add, Real.exp_sub,
      Real.exp_log initialPositive, Real.exp_log finalPositive]
    field_simp
  rw [microscopic path admissible, reverseInitial]
  calc
    _ = (framework.initialDensity protocol (framework.initialState path) *
        Real.exp (framework.bathEntropyChange protocol path)) *
          framework.pathProbability (framework.reverseProtocol protocol)
            (framework.reversePath path) := by ring
    _ = _ := by rw [← entropyWeight]; ring

theorem source_endpoint_data_derives_path_weight_ratio_calculation
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (positive : framework.PositiveDensityPathDomainAt protocol)
    (endpoints : framework.ForwardReverseEndpointMatch protocol) :
    framework.PathWeightRatioCalculation protocol := by
  intro microscopic entropy _oddness
  exact framework.source_endpoint_densities_derive_path_weight_ratio
    protocol positive endpoints microscopic entropy

theorem source_path_integral_gives_entropy_measurability
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (domain : framework.PathIntegralRealizationAt protocol) :
    framework.EntropyLawMeasurabilityAt protocol := by
  rcases domain with ⟨measurableData, _support, _reference, represented, _rest⟩
  rcases measurableData with ⟨_reversal, _forward, _reverse, forwardEntropy, reverseEntropy⟩
  constructor
  · change @Measurable Path Real (framework.pathEnsemble protocol).measurableSpace
      Real.measurableSpace (framework.entropyProduction protocol)
    rw [represented.1]
    exact forwardEntropy
  · change @Measurable Path Real
      (framework.pathEnsemble (framework.reverseProtocol protocol)).measurableSpace
      Real.measurableSpace (framework.entropyProduction (framework.reverseProtocol protocol))
    rw [represented.2]
    exact reverseEntropy

theorem source_path_integral_supports_admissible_paths
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (domain : framework.PathIntegralRealizationAt protocol) :
    letI := (framework.pathEnsemble protocol).measurableSpace
    ∀ᵐ path ∂(framework.pathEnsemble protocol).measure,
      framework.pathAdmissible protocol path := by
  rcases domain with ⟨_measurableData, support, _reference, represented, _rest⟩
  let reference := framework.pathIntegralReference protocol
  letI := reference.measurableSpace
  have actual := (withDensity_absolutelyContinuous reference.forwardReference
    (fun path => ENNReal.ofReal (framework.jointPathWeight protocol path))).ae_le support.1
  rw [represented.1]
  exact actual

theorem source_path_integral_derives_measure_fluctuation
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (domain : framework.PathIntegralRealizationAt protocol)
    (reversal : framework.ReversalTransport protocol)
    (pathRatio : framework.PathWeightRatioEquation protocol)
    (oddness : framework.EntropyProductionOddUnderReversal protocol) :
    framework.MeasureFluctuationRelation protocol := by
  have actualMeasurable := framework.source_path_integral_gives_entropy_measurability protocol domain
  rcases domain with ⟨measurableData, support, referenceTransport, represented, _rest⟩
  let reference := framework.pathIntegralReference protocol
  letI := reference.measurableSpace
  rcases measurableData with
    ⟨reversalMeasurable, forwardMeasurable, reverseMeasurable,
      forwardEntropyMeasurable, reverseEntropyMeasurable⟩
  have ratio : ∀ᵐ path ∂reference.forwardReference,
      framework.jointPathWeight protocol path =
        Real.exp (framework.entropyProduction protocol path) *
          framework.jointPathWeight (framework.reverseProtocol protocol)
            (framework.reversePath path) :=
    support.1.mono (fun path admissible => pathRatio path admissible)
  have weighted := PathMeasure.path_weight_ratio_derives_weighted_reversal
    reference.forwardReference reference.reverseReference framework.reversePath
    (framework.jointPathWeight protocol)
    (framework.jointPathWeight (framework.reverseProtocol protocol))
    (framework.entropyProduction protocol) reversalMeasurable reversal.2.2.2
    forwardMeasurable reverseMeasurable forwardEntropyMeasurable referenceTransport ratio
  have reverseSupport := (withDensity_absolutelyContinuous reference.reverseReference
    (fun path => ENNReal.ofReal
      (framework.jointPathWeight (framework.reverseProtocol protocol) path))).ae_le support.2
  have reverseOdd : ∀ᵐ path ∂(framework.selectedReversePathEnsemble protocol).measure,
      framework.entropyProduction protocol (framework.reversePath path) =
        -framework.entropyProduction (framework.reverseProtocol protocol) path := by
    filter_upwards [reverseSupport] with path admissible
    have forwardAdmissible : framework.pathAdmissible protocol (framework.reversePath path) := by
      simpa only [reversal.2.2.1] using reversal.2.1 path admissible
    have reversed := oddness (framework.reversePath path) forwardAdmissible
    rw [reversal.2.2.2 path] at reversed
    linarith
  have distribution := PathMeasure.weighted_reversal_derives_entropy_pushforward
    (framework.selectedForwardPathEnsemble protocol).measure
    (framework.selectedReversePathEnsemble protocol).measure framework.reversePath
    (framework.entropyProduction protocol)
    (framework.entropyProduction (framework.reverseProtocol protocol))
    reversalMeasurable forwardEntropyMeasurable weighted reverseOdd
  refine ⟨actualMeasurable, ?_⟩
  unfold ForwardEntropyLaw ReverseEntropyLaw
  dsimp only
  rw [represented.1, represented.2]
  rw [Measure.map_map measurable_neg reverseEntropyMeasurable]
  exact distribution

theorem source_path_integral_normalizes_reverse_entropy_law
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (domain : framework.PathIntegralRealizationAt protocol) :
    framework.ReverseEntropyDistributionNormalized protocol := by
  have measurableData := framework.source_path_integral_gives_entropy_measurability protocol domain
  let reverse := framework.reverseProtocol protocol
  letI := (framework.pathEnsemble reverse).measurableSpace
  letI : IsProbabilityMeasure (framework.pathEnsemble reverse).measure := domain.2.2.2.2.2.1
  exact Measure.isProbabilityMeasure_map measurableData.2.aemeasurable

theorem actual_entropy_measure_relation_gives_exponential_average
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (relation : framework.MeasureFluctuationRelation protocol)
    (normalized : framework.ReverseEntropyDistributionNormalized protocol) :
    (framework.pathEnsemble protocol).IntegrableAt
        (fun path => Real.exp (-framework.entropyProduction protocol path)) ∧
      framework.pathAverage protocol
        (fun path => Real.exp (-framework.entropyProduction protocol path)) = 1 := by
  letI := (framework.pathEnsemble protocol).measurableSpace
  have entropyLaw := PathMeasure.entropy_measure_identity_derives_exponential_average
    (framework.ForwardEntropyLaw protocol) (framework.ReverseEntropyLaw protocol)
    id id measurable_id measurable_id normalized (by simpa only [Measure.map_id] using relation.2)
  have actual : (∫ path, Real.exp (-framework.entropyProduction protocol path)
      ∂(framework.pathEnsemble protocol).measure) = 1 := by
    rw [← integral_map_of_stronglyMeasurable relation.1.1
      (show StronglyMeasurable (fun value : Real => Real.exp (-value)) by fun_prop)]
    exact entropyLaw.2
  exact ⟨Integrable.of_integral_ne_zero (by rw [actual]; norm_num), actual⟩

theorem actual_measure_law_derives_entropy_integral_calculation
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol) :
    framework.EntropyIntegralCalculation protocol := by
  intro relation normalized averageDefinition
  exact averageDefinition.trans
    (framework.actual_entropy_measure_relation_gives_exponential_average
      protocol relation.1 normalized).2

theorem source_path_integral_and_measure_law_give_entropy_domain
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (domain : framework.PathIntegralRealizationAt protocol)
    (relation : framework.MeasureFluctuationRelation protocol) :
    framework.NormalizedExponentialEntropyEnsembleAt protocol := by
  have normalized := framework.source_path_integral_normalizes_reverse_entropy_law protocol domain
  have exponential := framework.actual_entropy_measure_relation_gives_exponential_average
    protocol relation normalized
  refine ⟨domain.2.2.2.2.1, ?_⟩
  simpa only [neg_mul, one_mul] using exponential.1

theorem normalized_path_ensemble_derives_entropy_jensen
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (domain : framework.NormalizedExponentialEntropyEnsembleAt protocol) :
    framework.EntropyJensenCalculation protocol := by
  intro averageDefinition meanDefinition identity
  apply (framework.pathEnsemble protocol).exponential_identity_implies_mean_work_bound
    1 0 (framework.meanEntropyProduction protocol)
    (framework.entropyProduction protocol) (by norm_num)
    ((framework.pathEnsemble protocol).exponential_domain_and_finite_mean_give_work_moment_domain
      _ _ domain meanDefinition.1) meanDefinition.2
  simpa only [neg_mul, one_mul, mul_zero, Real.exp_zero] using averageDefinition.symm.trans identity

end ActualPathMeasureProofs

theorem generalized_finite_time_fluctuation_relation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (setup : framework.GeneralFluctuationSetup protocol)
    (microscopicReversibility :
      framework.MicroscopicReversibilityEquation protocol)
    (entropyDefinition : framework.EntropyProductionEquation protocol)
    (oddness : framework.EntropyProductionOddUnderReversal protocol)
    (pathCalculation : framework.PathWeightRatioCalculation protocol)
    (distributionCalculation :
      framework.DistributionPushforwardCalculation protocol) :
    framework.PathWeightRatioEquation protocol ∧
      framework.FluctuationRelation protocol := by
  have reversalTransport :=
    framework.general_setup_retains_reversal_transport protocol setup
  have pathRatio :=
    pathCalculation microscopicReversibility entropyDefinition oddness
  exact
    ⟨pathRatio,
      distributionCalculation reversalTransport pathRatio oddness⟩

theorem fluctuation_relation_yields_exponential_entropy_identity
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (relation : framework.FluctuationRelation protocol)
    (normalized : framework.ReverseEntropyDistributionNormalized protocol)
    (averageDefinition :
      framework.EntropyExponentialAverageDefinition protocol)
    (calculation : framework.EntropyIntegralCalculation protocol) :
    framework.EntropyExponentialIdentity protocol :=
  calculation relation normalized averageDefinition

def selectedEntropyWorkContext
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) :
    FluctuationsAndArrow.NonequilibriumWorkContext Unit where
  exactExponentialIdentity := fun _ =>
    framework.EntropyExponentialIdentity protocol
  averageWorkBound := fun _ =>
    framework.MeanEntropyNonnegative protocol

theorem entropy_jensen_realizes_generic_convexity_transfer
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (averageDefinition :
      framework.EntropyExponentialAverageDefinition protocol)
    (meanDefinition : framework.MeanEntropyDefinition protocol)
    (calculation : framework.EntropyJensenCalculation protocol) :
    FluctuationsAndArrow.NonequilibriumWorkContext.ConvexityTransfersIdentityToAverageBound
      (framework.selectedEntropyWorkContext protocol) := by
  intro process identity
  cases process
  exact calculation averageDefinition meanDefinition identity

theorem entropy_identity_implies_nonnegative_mean_through_shared_convexity
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (identity : framework.EntropyExponentialIdentity protocol)
    (averageDefinition :
      framework.EntropyExponentialAverageDefinition protocol)
    (meanDefinition : framework.MeanEntropyDefinition protocol)
    (calculation : framework.EntropyJensenCalculation protocol) :
    framework.MeanEntropyNonnegative protocol :=
  FluctuationsAndArrow.exact_ensemble_identity_yields_average_bound_through_convexity
    (framework.selectedEntropyWorkContext protocol) () identity
      (framework.entropy_jensen_realizes_generic_convexity_transfer
        protocol averageDefinition meanDefinition calculation)

/-!
## Trajectory-production paradigm realization

A directed trajectory retains its protocol. This is necessary because the
Crooks reverse trajectory belongs to the reverse protocol; treating a path
alone as the trajectory would erase a source-level index from equations
(2)-(6).
-/

def ContainsNegativeEntropyProductionTrajectory
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∃ path,
    framework.pathAdmissible protocol path ∧
      framework.entropyProduction protocol path < 0

def selectedProductionFluctuationContext
    (framework : FluctuationFramework State Path Protocol Ensemble) :
    FluctuationsAndArrow.ProductionFluctuationContext
      (Protocol × Path) Real Protocol Protocol where
  reverseTrajectory := fun directedPath =>
    (framework.reverseProtocol directedPath.1,
      framework.reversePath directedPath.2)
  forwardAdmissible := fun protocol directedPath =>
    directedPath.1 = protocol ∧
      framework.pathAdmissible protocol directedPath.2
  reverseAdmissible := fun protocol directedPath =>
    directedPath.1 = framework.reverseProtocol protocol ∧
      framework.pathAdmissible
        (framework.reverseProtocol protocol) directedPath.2
  production := fun directedPath =>
    framework.entropyProduction directedPath.1 directedPath.2
  oppositeProduction := fun forward reverse => reverse = -forward
  nonnegativeProduction := fun production => 0 ≤ production
  negativeProduction := fun production => production < 0
  forwardReverseRelated := fun protocol forward reverse =>
    forward.1 = protocol ∧
      reverse =
        (framework.reverseProtocol protocol, framework.reversePath forward.2)
  forwardEnsemble := fun protocol => protocol
  member := fun directedPath protocol =>
    directedPath.1 = protocol ∧
      framework.pathAdmissible protocol directedPath.2
  ensembleProductionNonnegative := fun protocol =>
    framework.MeanEntropyNonnegative protocol

/--
The generic production projection deliberately forgets Crooks's path
probabilities. It therefore cannot be identified with equation (2), even
though reverse admissibility and production oddness can realize its directed
pairing relation.
-/
theorem selected_production_fluctuation_context_forgets_path_probability
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (replacement : Protocol → Path → Real) :
    selectedProductionFluctuationContext
        ({ framework with pathProbability := replacement } :
          FluctuationFramework State Path Protocol Ensemble) =
      framework.selectedProductionFluctuationContext :=
  rfl

theorem selected_production_fluctuation_context_retains_paper_semantics
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) :
    (framework.selectedProductionFluctuationContext.EnsembleSecondLaw
        protocol ↔
      framework.MeanEntropyNonnegative protocol) ∧
      (framework.selectedProductionFluctuationContext.PathwiseSecondLaw
          protocol ↔
        framework.PathwiseEntropyNonnegative protocol) := by
  constructor
  · rfl
  · constructor
    · intro pathwise path admissible
      exact pathwise (protocol, path) ⟨rfl, admissible⟩
    · intro pathwise directedPath member
      rcases directedPath with ⟨actualProtocol, path⟩
      rcases member with ⟨rfl, admissible⟩
      exact pathwise path admissible

theorem selected_production_signs_are_separated
    (framework : FluctuationFramework State Path Protocol Ensemble) :
    framework.selectedProductionFluctuationContext.ProductionSignsSeparated :=
    by
  intro production negative nonnegative
  change production < 0 at negative
  change 0 ≤ production at nonnegative
  exact (not_lt_of_ge nonnegative) negative

theorem crooks_reversal_oddness_realizes_forward_reverse_production_pairing
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (reverseAdmissibility : framework.ReversePathAdmissibility protocol)
    (oddness : framework.EntropyProductionOddUnderReversal protocol) :
    framework.selectedProductionFluctuationContext.ForwardReverseProductionPairing
      protocol := by
  intro directedPath admissible
  rcases directedPath with ⟨actualProtocol, path⟩
  rcases admissible with ⟨rfl, pathAdmissible⟩
  exact
    ⟨⟨rfl, reverseAdmissibility path pathAdmissible⟩,
      ⟨rfl, rfl⟩,
      oddness path pathAdmissible⟩

theorem negative_entropy_trajectory_realizes_generic_negative_fluctuation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (negative :
      framework.ContainsNegativeEntropyProductionTrajectory protocol) :
    framework.selectedProductionFluctuationContext.ContainsNegativeFluctuation
      protocol := by
  rcases negative with ⟨path, admissible, negativeProduction⟩
  exact ⟨(protocol, path), ⟨rfl, admissible⟩, negativeProduction⟩

theorem crooks_entropy_identity_and_negative_trajectory_separate_law_levels
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (identity : framework.EntropyExponentialIdentity protocol)
    (averageDefinition :
      framework.EntropyExponentialAverageDefinition protocol)
    (meanDefinition : framework.MeanEntropyDefinition protocol)
    (jensen : framework.EntropyJensenCalculation protocol)
    (negative :
      framework.ContainsNegativeEntropyProductionTrajectory protocol) :
    framework.selectedProductionFluctuationContext.EnsembleSecondLaw
        protocol ∧
      framework.selectedProductionFluctuationContext.ContainsNegativeFluctuation
        protocol ∧
        ¬framework.selectedProductionFluctuationContext.PathwiseSecondLaw
          protocol := by
  have meanNonnegative : framework.MeanEntropyNonnegative protocol :=
    framework.entropy_identity_implies_nonnegative_mean_through_shared_convexity
      protocol identity averageDefinition meanDefinition jensen
  have negativeFluctuation :=
    framework.negative_entropy_trajectory_realizes_generic_negative_fluctuation
      protocol negative
  exact
    framework.selectedProductionFluctuationContext
      |>.ensemble_second_law_with_negative_fluctuation_is_not_pathwise
        protocol framework.selected_production_signs_are_separated
          meanNonnegative negativeFluctuation

/-- Canonical endpoint densities, equation (7). -/
def CanonicalEndpointDensityEquations
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  (∀ path,
      framework.pathAdmissible protocol path →
        framework.initialDensity protocol (framework.initialState path) =
          Real.exp
            (framework.beta *
                framework.freeEnergy
                  (framework.initialEnsemble protocol) -
              framework.beta *
                framework.initialEnergy protocol
                  (framework.initialState path))) ∧
    (∀ path,
      framework.pathAdmissible protocol path →
        framework.finalDensity protocol (framework.finalState path) =
          Real.exp
            (framework.beta *
                framework.freeEnergy
                  (framework.finalEnsemble protocol) -
              framework.beta *
                framework.finalEnergy protocol
                  (framework.finalState path)))

def EnergyChangeEndpointEquation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ path,
    framework.pathAdmissible protocol path →
      framework.energyChange protocol path =
        framework.finalEnergy protocol (framework.finalState path) -
          framework.initialEnergy protocol (framework.initialState path)

def SingleHeatBathEntropyEquation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ path,
    framework.pathAdmissible protocol path →
      framework.bathEntropyChange protocol path =
        -framework.beta * framework.heatIntoSystem protocol path

/-- The first-law convention used below equation (8). -/
def FirstLawEquation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ path,
    framework.pathAdmissible protocol path →
      framework.energyChange protocol path =
        framework.workOnSystem protocol path +
          framework.heatIntoSystem protocol path

/-- Equation (8): entropy production becomes `-β ΔF + β W`. -/
def EntropyWorkEquation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ path,
    framework.pathAdmissible protocol path →
      framework.entropyProduction protocol path =
        -framework.beta * framework.FreeEnergyDifference protocol +
          framework.beta * framework.workOnSystem protocol path

def EquilibriumEndpointSetup
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.initiallyEquilibrated protocol ∧
    framework.finallyRelaxedToEquilibrium protocol ∧
    framework.ForwardReverseEndpointMatch protocol

/--
The equilibrium substitution and first-law calculation following equation
(7). Its output includes the oddness needed by the general theorem.
-/
def EquilibriumEntropyWorkCalculation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.EquilibriumEndpointSetup protocol →
    framework.CanonicalEndpointDensityEquations protocol →
      framework.EntropyProductionEquation protocol →
        framework.EnergyChangeEndpointEquation protocol →
          framework.FirstLawEquation protocol →
            framework.SingleHeatBathEntropyEquation protocol →
              framework.HeatIsOddUnderReversal protocol →
                framework.EntropyProductionOddUnderReversal protocol ∧
                  framework.EntropyWorkEquation protocol

/-- The forward/reverse work law obtained by pushing the same path measures
through the scaled work observables. -/
def WorkMeasureFluctuationRelation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  (framework.ForwardScaledWorkLaw protocol).withDensity
      (fun value => ENNReal.ofReal
        (Real.exp (framework.beta * framework.FreeEnergyDifference protocol - value))) =
    (framework.ReverseScaledWorkLaw protocol).map (fun value => -value)

def WorkDistributionPresentationAt
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  Measurable (framework.forwardWorkDensity protocol) ∧
    Measurable (framework.reverseWorkDensity protocol) ∧
      (∀ value, 0 ≤ framework.forwardWorkDensity protocol value) ∧
        (∀ value, 0 ≤ framework.reverseWorkDensity protocol value) ∧
          (framework.workReferenceMeasure protocol).map (fun value => -value) =
              framework.workReferenceMeasure protocol ∧
            framework.ForwardScaledWorkLaw protocol =
              (framework.workReferenceMeasure protocol).withDensity
                (fun value => ENNReal.ofReal (framework.forwardWorkDensity protocol value)) ∧
              framework.ReverseScaledWorkLaw protocol =
                (framework.workReferenceMeasure protocol).withDensity
                  (fun value => ENNReal.ofReal (framework.reverseWorkDensity protocol value))

/-- The work-density exponent derived from the preceding entropy-work equation. -/
def DerivedWorkDensityFluctuationRelation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ work,
    framework.forwardWorkDensity protocol
        (framework.beta * work) =
      Real.exp
          (-framework.beta * framework.FreeEnergyDifference protocol +
            framework.beta * work) *
        framework.reverseWorkDensity protocol
          (-framework.beta * work)

/-- The literal v1 equation (9) omits beta from the free-energy factor.
It is retained separately from the preceding equation's derived expression. -/
def PrintedEquationNineWorkRelation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ work,
    framework.forwardWorkDensity protocol (framework.beta * work) =
      Real.exp (-framework.FreeEnergyDifference protocol + framework.beta * work) *
        framework.reverseWorkDensity protocol (-framework.beta * work)

def WorkFluctuationRelation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.WorkMeasureFluctuationRelation protocol ∧
    framework.WorkDistributionPresentationAt protocol ∧
      framework.DerivedWorkDensityFluctuationRelation protocol

def WorkDistributionTransferCalculation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.FluctuationRelation protocol →
    framework.EntropyWorkEquation protocol →
      framework.WorkFluctuationRelation protocol

/-- Equation (2) of the introduction, the Jarzynski equality. -/
def NonequilibriumWorkRelation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.exponentialWorkAverage protocol =
    Real.exp
      (-framework.beta * framework.FreeEnergyDifference protocol)

def WorkExponentialAverageDefinition
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.exponentialWorkAverage protocol =
    framework.pathAverage protocol fun path =>
      Real.exp
        (-framework.beta * framework.workOnSystem protocol path)

def EntropyIdentityToWorkRelationCalculation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.EntropyExponentialAverageDefinition protocol →
    framework.WorkExponentialAverageDefinition protocol →
      framework.EntropyExponentialIdentity protocol →
        framework.EntropyWorkEquation protocol →
          framework.NonequilibriumWorkRelation protocol

def MeanWorkDefinition
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  (framework.pathEnsemble protocol).IntegrableAt (framework.workOnSystem protocol) ∧
    framework.meanWork protocol =
      framework.pathAverage protocol (framework.workOnSystem protocol)

def MeanWorkBound
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.FreeEnergyDifference protocol ≤ framework.meanWork protocol

def WorkJensenCalculation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  0 < framework.beta →
    framework.WorkExponentialAverageDefinition protocol →
      framework.MeanWorkDefinition protocol →
        framework.NonequilibriumWorkRelation protocol →
          framework.MeanWorkBound protocol

theorem normalized_path_ensemble_derives_work_jensen
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (domain : framework.NormalizedExponentialWorkEnsembleAt protocol) :
    framework.WorkJensenCalculation protocol := by
  intro positiveBeta averageDefinition meanDefinition identity
  exact (framework.pathEnsemble protocol).exponential_identity_implies_mean_work_bound
    framework.beta (framework.FreeEnergyDifference protocol) (framework.meanWork protocol)
    (framework.workOnSystem protocol) positiveBeta
    ((framework.pathEnsemble protocol).exponential_domain_and_finite_mean_give_work_moment_domain
      _ _ domain meanDefinition.1) meanDefinition.2 (averageDefinition.symm.trans identity)

section ActualPathMeasureProofs

set_option backward.isDefEq.respectTransparency false

theorem canonical_endpoints_and_first_law_derive_entropy_work
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (canonical : framework.CanonicalEndpointDensityEquations protocol)
    (entropy : framework.EntropyProductionEquation protocol)
    (energy : framework.EnergyChangeEndpointEquation protocol)
    (firstLaw : framework.FirstLawEquation protocol)
    (bathEntropy : framework.SingleHeatBathEntropyEquation protocol) :
    framework.EntropyWorkEquation protocol := by
  intro path admissible
  rw [entropy path admissible, canonical.1 path admissible, canonical.2 path admissible,
    Real.log_exp, Real.log_exp, bathEntropy path admissible]
  have balance := firstLaw path admissible
  rw [energy path admissible] at balance
  have scaled := congrArg (fun value : Real => framework.beta * value) balance
  dsimp only at scaled
  unfold FreeEnergyDifference
  nlinarith [scaled]

theorem reversed_endpoint_densities_and_heat_derive_entropy_oddness
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (endpoints : framework.ForwardReverseEndpointMatch protocol)
    (reverseAdmissible : framework.ReversePathAdmissibility protocol)
    (forwardEntropy : framework.EntropyProductionEquation protocol)
    (reverseEntropy : framework.EntropyProductionEquation (framework.reverseProtocol protocol))
    (forwardBath : framework.SingleHeatBathEntropyEquation protocol)
    (reverseBath : framework.SingleHeatBathEntropyEquation (framework.reverseProtocol protocol))
    (heatOdd : framework.HeatIsOddUnderReversal protocol) :
    framework.EntropyProductionOddUnderReversal protocol := by
  intro path admissible
  have reverseAllowed := reverseAdmissible path admissible
  rw [reverseEntropy _ reverseAllowed, forwardEntropy path admissible,
    (endpoints.2.2.1 path admissible).1, (endpoints.2.2.1 path admissible).2,
    endpoints.2.2.2.1, endpoints.2.2.2.2,
    reverseBath _ reverseAllowed, heatOdd path admissible, forwardBath path admissible]
  ring

theorem source_equilibrium_data_derives_entropy_work_calculation
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (reverseAdmissible : framework.ReversePathAdmissibility protocol)
    (reverseEntropy : framework.EntropyProductionEquation (framework.reverseProtocol protocol))
    (reverseBath : framework.SingleHeatBathEntropyEquation (framework.reverseProtocol protocol)) :
    framework.EquilibriumEntropyWorkCalculation protocol := by
  intro equilibrium canonical entropy energy firstLaw bathEntropy heatOdd
  exact ⟨framework.reversed_endpoint_densities_and_heat_derive_entropy_oddness
    protocol equilibrium.2.2 reverseAdmissible entropy reverseEntropy bathEntropy reverseBath heatOdd,
    framework.canonical_endpoints_and_first_law_derive_entropy_work
      protocol canonical entropy energy firstLaw bathEntropy⟩

theorem actual_path_measure_derives_entropy_to_work_calculation
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (domain : framework.PathIntegralRealizationAt protocol) :
    framework.EntropyIdentityToWorkRelationCalculation protocol := by
  intro entropyAverage workAverage entropyIdentity entropyWork
  letI := (framework.pathEnsemble protocol).measurableSpace
  have support := framework.source_path_integral_supports_admissible_paths protocol domain
  have actual := PathMeasure.entropy_work_substitution_extracts_free_energy
    (framework.pathEnsemble protocol).measure (framework.entropyProduction protocol)
    (framework.workOnSystem protocol) framework.beta (framework.FreeEnergyDifference protocol)
    (support.mono (fun path admissible => entropyWork path admissible))
    (entropyAverage.symm.trans entropyIdentity)
  exact workAverage.trans actual

end ActualPathMeasureProofs

section SourcePathMeasureRoutes

set_option backward.isDefEq.respectTransparency false

def ContinuousEntropyDensityVersionsAt
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol) : Prop :=
  Measure.IsOpenPosMeasure (framework.entropyReferenceMeasure protocol) ∧
    Continuous (framework.forwardEntropyDensity protocol) ∧
      Continuous (framework.reverseEntropyDensity protocol)

theorem source_path_integral_derives_valid_printed_density_representative
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (domain : framework.PathIntegralRealizationAt protocol)
    (reversal : framework.ReversalTransport protocol)
    (pathRatio : framework.PathWeightRatioEquation protocol)
    (oddness : framework.EntropyProductionOddUnderReversal protocol)
    (presentation : framework.EntropyDistributionPresentationAt protocol) :
    (framework.selectedEntropyDistributionReadout protocol).withFluctuationRepresentative.PresentationAt ∧
      (framework.selectedEntropyDistributionReadout protocol).withFluctuationRepresentative.MeasureRelationAt ∧
        (framework.selectedEntropyDistributionReadout protocol).withFluctuationRepresentative.PrintedRelationAt := by
  have relation := framework.source_path_integral_derives_measure_fluctuation
    protocol domain reversal pathRatio oddness
  have normalized := framework.source_path_integral_normalizes_reverse_entropy_law protocol domain
  exact (framework.selectedEntropyDistributionReadout protocol)
    |>.measure_relation_supplies_valid_printed_density_representative presentation normalized relation.2

theorem source_path_integral_derives_continuous_density_fluctuation_calculation
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (domain : framework.PathIntegralRealizationAt protocol)
    (presentation : framework.EntropyDistributionPresentationAt protocol)
    (versions : framework.ContinuousEntropyDensityVersionsAt protocol) :
    framework.DistributionPushforwardCalculation protocol := by
  intro reversal pathRatio oddness
  have relation := framework.source_path_integral_derives_measure_fluctuation
    protocol domain reversal pathRatio oddness
  have normalized := framework.source_path_integral_normalizes_reverse_entropy_law protocol domain
  exact ⟨relation, presentation,
    (framework.selectedEntropyDistributionReadout protocol)
      |>.continuous_density_versions_recover_printed_relation presentation normalized relation.2
        versions.1 versions.2.1 versions.2.2⟩

theorem source_raw_equations_derive_measure_fluctuation_and_entropy_identity
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (setup : framework.GeneralFluctuationSetup protocol)
    (microscopic : framework.MicroscopicReversibilityEquation protocol)
    (entropy : framework.EntropyProductionEquation protocol)
    (oddness : framework.EntropyProductionOddUnderReversal protocol)
    (averageDefinition : framework.EntropyExponentialAverageDefinition protocol) :
    framework.PathWeightRatioEquation protocol ∧
      framework.MeasureFluctuationRelation protocol ∧
        framework.EntropyExponentialIdentity protocol ∧
          framework.NormalizedExponentialEntropyEnsembleAt protocol := by
  obtain ⟨endpoints, domain⟩ := framework.general_setup_retains_actual_path_integral protocol setup
  have reversal := framework.general_setup_retains_reversal_transport protocol setup
  have pathRatio := framework.source_endpoint_densities_derive_path_weight_ratio
    protocol domain.2.2.2.2.2.2.1 endpoints microscopic entropy
  have measureRelation := framework.source_path_integral_derives_measure_fluctuation
    protocol domain reversal pathRatio oddness
  have normalized := framework.source_path_integral_normalizes_reverse_entropy_law protocol domain
  have actual := framework.actual_entropy_measure_relation_gives_exponential_average
    protocol measureRelation normalized
  exact ⟨pathRatio, measureRelation, averageDefinition.trans actual.2,
    framework.source_path_integral_and_measure_law_give_entropy_domain protocol domain measureRelation⟩

theorem source_raw_equilibrium_equations_derive_nonequilibrium_work_relation
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (setup : framework.GeneralFluctuationSetup protocol)
    (equilibrium : framework.EquilibriumEndpointSetup protocol)
    (canonical : framework.CanonicalEndpointDensityEquations protocol)
    (microscopic : framework.MicroscopicReversibilityEquation protocol)
    (forwardEntropy : framework.EntropyProductionEquation protocol)
    (reverseEntropy : framework.EntropyProductionEquation (framework.reverseProtocol protocol))
    (energy : framework.EnergyChangeEndpointEquation protocol)
    (firstLaw : framework.FirstLawEquation protocol)
    (forwardBath : framework.SingleHeatBathEntropyEquation protocol)
    (reverseBath : framework.SingleHeatBathEntropyEquation (framework.reverseProtocol protocol))
    (heatOdd : framework.HeatIsOddUnderReversal protocol)
    (entropyAverage : framework.EntropyExponentialAverageDefinition protocol)
    (workAverage : framework.WorkExponentialAverageDefinition protocol) :
    framework.MeasureFluctuationRelation protocol ∧
      framework.EntropyWorkEquation protocol ∧
        framework.NonequilibriumWorkRelation protocol ∧
          framework.NormalizedExponentialWorkEnsembleAt protocol := by
  have domain := (framework.general_setup_retains_actual_path_integral protocol setup).2
  have reversal := framework.general_setup_retains_reversal_transport protocol setup
  have oddness := framework.reversed_endpoint_densities_and_heat_derive_entropy_oddness
    protocol equilibrium.2.2 reversal.1 forwardEntropy reverseEntropy forwardBath reverseBath heatOdd
  have entropyWork := framework.canonical_endpoints_and_first_law_derive_entropy_work
    protocol canonical forwardEntropy energy firstLaw forwardBath
  have entropyResult := framework.source_raw_equations_derive_measure_fluctuation_and_entropy_identity
    protocol setup microscopic forwardEntropy oddness entropyAverage
  have workResult := framework.actual_path_measure_derives_entropy_to_work_calculation
    protocol domain entropyAverage workAverage entropyResult.2.2.1 entropyWork
  have workDomain : framework.NormalizedExponentialWorkEnsembleAt protocol := by
    refine ⟨domain.2.2.2.2.1, ?_⟩
    letI := (framework.pathEnsemble protocol).measurableSpace
    apply Integrable.of_integral_ne_zero
    have actual := workAverage.symm.trans workResult
    change framework.pathAverage protocol
      (fun path => Real.exp (-framework.beta * framework.workOnSystem protocol path)) ≠ 0
    rw [actual]
    exact Real.exp_ne_zero _
  exact ⟨entropyResult.2.1, entropyWork, workResult, workDomain⟩

theorem source_path_integral_supports_reverse_admissible_paths
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (domain : framework.PathIntegralRealizationAt protocol) :
    let reverse := framework.reverseProtocol protocol
    letI := (framework.pathEnsemble reverse).measurableSpace
    ∀ᵐ path ∂(framework.pathEnsemble reverse).measure,
      framework.pathAdmissible reverse path := by
  rcases domain with ⟨_measurableData, support, _reference, represented, _rest⟩
  let reference := framework.pathIntegralReference protocol
  letI := reference.measurableSpace
  have actual := (withDensity_absolutelyContinuous reference.reverseReference
    (fun path => ENNReal.ofReal
      (framework.jointPathWeight (framework.reverseProtocol protocol) path))).ae_le support.2
  dsimp only
  rw [represented.2]
  exact actual

theorem reversed_equilibrium_endpoints_negate_free_energy_difference
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (endpoints : framework.ForwardReverseEndpointMatch protocol) :
    framework.FreeEnergyDifference (framework.reverseProtocol protocol) =
      -framework.FreeEnergyDifference protocol := by
  unfold FreeEnergyDifference
  rw [endpoints.1, endpoints.2.1]
  ring

theorem source_entropy_work_equations_identify_both_scaled_work_laws
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (domain : framework.PathIntegralRealizationAt protocol)
    (endpoints : framework.ForwardReverseEndpointMatch protocol)
    (forwardWork : framework.EntropyWorkEquation protocol)
    (reverseWork : framework.EntropyWorkEquation (framework.reverseProtocol protocol)) :
    framework.ForwardScaledWorkLaw protocol =
        (framework.ForwardEntropyLaw protocol).map
          (fun value => value + framework.beta * framework.FreeEnergyDifference protocol) ∧
      framework.ReverseScaledWorkLaw protocol =
        (framework.ReverseEntropyLaw protocol).map
          (fun value => value - framework.beta * framework.FreeEnergyDifference protocol) := by
  have measurableData := framework.source_path_integral_gives_entropy_measurability protocol domain
  have reverseFreeEnergy := framework.reversed_equilibrium_endpoints_negate_free_energy_difference
    protocol endpoints
  constructor
  · letI := (framework.pathEnsemble protocol).measurableSpace
    have support := framework.source_path_integral_supports_admissible_paths protocol domain
    unfold ForwardScaledWorkLaw ForwardEntropyLaw
    rw [Measure.map_map (by fun_prop) measurableData.1]
    apply Measure.map_congr
    filter_upwards [support] with path admissible
    dsimp only [Function.comp_def]
    rw [forwardWork path admissible]
    ring
  · let reverse := framework.reverseProtocol protocol
    letI := (framework.pathEnsemble reverse).measurableSpace
    have support := framework.source_path_integral_supports_reverse_admissible_paths protocol domain
    unfold ReverseScaledWorkLaw ReverseEntropyLaw
    dsimp only
    rw [Measure.map_map (by fun_prop) measurableData.2]
    apply Measure.map_congr
    filter_upwards [support] with path admissible
    dsimp only [Function.comp_def]
    rw [reverseWork path admissible, reverseFreeEnergy]
    ring

theorem source_entropy_measure_and_work_equations_derive_work_measure_relation
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (domain : framework.PathIntegralRealizationAt protocol)
    (endpoints : framework.ForwardReverseEndpointMatch protocol)
    (relation : framework.MeasureFluctuationRelation protocol)
    (forwardWork : framework.EntropyWorkEquation protocol)
    (reverseWork : framework.EntropyWorkEquation (framework.reverseProtocol protocol)) :
    framework.WorkMeasureFluctuationRelation protocol := by
  have identified := framework.source_entropy_work_equations_identify_both_scaled_work_laws
    protocol domain endpoints forwardWork reverseWork
  unfold WorkMeasureFluctuationRelation
  rw [identified.1, identified.2]
  exact PathMeasure.affine_work_shift_transports_entropy_measure_relation
    (framework.ForwardEntropyLaw protocol) (framework.ReverseEntropyLaw protocol)
    (framework.beta * framework.FreeEnergyDifference protocol) relation.2

def derivedWorkExponent (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) (work : Real) : Real :=
  -framework.beta * framework.FreeEnergyDifference protocol + framework.beta * work

def printedEquationNineExponent (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) (work : Real) : Real :=
  -framework.FreeEnergyDifference protocol + framework.beta * work

def PrintedWorkCoefficientComparison
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ work,
    Real.exp (framework.printedEquationNineExponent protocol work) =
        Real.exp (framework.derivedWorkExponent protocol work) ↔
      (framework.beta - 1) * framework.FreeEnergyDifference protocol = 0

theorem printed_and_derived_work_factors_agree_iff
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (work : Real) :
    Real.exp (framework.printedEquationNineExponent protocol work) =
        Real.exp (framework.derivedWorkExponent protocol work) ↔
      (framework.beta - 1) * framework.FreeEnergyDifference protocol = 0 := by
  rw [Real.exp_injective.eq_iff]
  unfold printedEquationNineExponent derivedWorkExponent
  constructor <;> intro equality <;> nlinarith

theorem original_work_coefficient_comparison
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : framework.PrintedWorkCoefficientComparison protocol :=
  framework.printed_and_derived_work_factors_agree_iff protocol

end SourcePathMeasureRoutes

def selectedProtocolWorkContext
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) :
    FluctuationsAndArrow.NonequilibriumWorkContext Unit where
  exactExponentialIdentity := fun _ =>
    framework.NonequilibriumWorkRelation protocol
  averageWorkBound := fun _ =>
    framework.MeanWorkBound protocol

theorem work_jensen_realizes_generic_convexity_transfer
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (averageDefinition :
      framework.WorkExponentialAverageDefinition protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (calculation : framework.WorkJensenCalculation protocol) :
    FluctuationsAndArrow.NonequilibriumWorkContext.ConvexityTransfersIdentityToAverageBound
      (framework.selectedProtocolWorkContext protocol) := by
  intro process identity
  cases process
  exact calculation betaPositive averageDefinition meanDefinition identity

theorem equilibrium_process_yields_work_fluctuation_and_nonequilibrium_work_relations
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (generalSetup : framework.GeneralFluctuationSetup protocol)
    (equilibriumSetup : framework.EquilibriumEndpointSetup protocol)
    (canonical : framework.CanonicalEndpointDensityEquations protocol)
    (microscopicReversibility :
      framework.MicroscopicReversibilityEquation protocol)
    (entropyDefinition : framework.EntropyProductionEquation protocol)
    (energyDifference : framework.EnergyChangeEndpointEquation protocol)
    (firstLaw : framework.FirstLawEquation protocol)
    (bathEntropy : framework.SingleHeatBathEntropyEquation protocol)
    (heatOdd : framework.HeatIsOddUnderReversal protocol)
    (normalized : framework.ReverseEntropyDistributionNormalized protocol)
    (entropyAverageDefinition :
      framework.EntropyExponentialAverageDefinition protocol)
    (workAverageDefinition :
      framework.WorkExponentialAverageDefinition protocol)
    (equilibriumCalculation :
      framework.EquilibriumEntropyWorkCalculation protocol)
    (pathCalculation : framework.PathWeightRatioCalculation protocol)
    (distributionCalculation :
      framework.DistributionPushforwardCalculation protocol)
    (integralCalculation : framework.EntropyIntegralCalculation protocol)
    (workDistributionCalculation :
      framework.WorkDistributionTransferCalculation protocol)
    (workIdentityCalculation :
      framework.EntropyIdentityToWorkRelationCalculation protocol) :
    framework.EntropyProductionOddUnderReversal protocol ∧
      framework.EntropyWorkEquation protocol ∧
      framework.FluctuationRelation protocol ∧
      framework.WorkFluctuationRelation protocol ∧
      framework.NonequilibriumWorkRelation protocol := by
  have reduction :=
    equilibriumCalculation equilibriumSetup canonical entropyDefinition
      energyDifference firstLaw bathEntropy heatOdd
  have fluctuation :=
    framework.generalized_finite_time_fluctuation_relation protocol
      generalSetup microscopicReversibility entropyDefinition reduction.1
        pathCalculation distributionCalculation
  have entropyIdentity :=
    framework.fluctuation_relation_yields_exponential_entropy_identity
      protocol fluctuation.2 normalized entropyAverageDefinition
        integralCalculation
  exact
    ⟨reduction.1, reduction.2, fluctuation.2,
      workDistributionCalculation fluctuation.2 reduction.2,
      workIdentityCalculation entropyAverageDefinition workAverageDefinition
        entropyIdentity reduction.2⟩

theorem nonequilibrium_work_relation_implies_mean_work_bound_through_shared_convexity
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (relation : framework.NonequilibriumWorkRelation protocol)
    (betaPositive : 0 < framework.beta)
    (averageDefinition :
      framework.WorkExponentialAverageDefinition protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (calculation : framework.WorkJensenCalculation protocol) :
    framework.MeanWorkBound protocol :=
  FluctuationsAndArrow.exact_ensemble_identity_yields_average_bound_through_convexity
    (framework.selectedProtocolWorkContext protocol) () relation
      (framework.work_jensen_realizes_generic_convexity_transfer
        protocol betaPositive averageDefinition meanDefinition calculation)

def TimeSymmetricSteadyStateSetup
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.periodicallyDriven protocol ∧
    framework.timeSymmetricDriving protocol ∧
    framework.timeReversalInvariantSteadyState protocol ∧
    framework.measuredOverIntegerCycles protocol

def ForwardReverseEntropyDistributionsCoincide
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ production,
    framework.reverseEntropyDensity protocol production =
      framework.forwardEntropyDensity protocol production

/--
The symmetry argument in the steady-state section. It supplies both the
oddness condition and the identification of forward and reverse ensembles.
-/
def SteadyStateReversalCalculation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.TimeSymmetricSteadyStateSetup protocol →
    framework.EntropyProductionOddUnderReversal protocol ∧
      framework.ForwardReverseEntropyDistributionsCoincide protocol

/-- Equation (10), valid for an integer number of driving cycles. -/
def SteadyStateFluctuationRelation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ production,
    framework.forwardEntropyDensity protocol production =
      Real.exp production *
        framework.forwardEntropyDensity protocol (-production)

theorem time_symmetric_steady_state_yields_self_reverse_fluctuation_relation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (generalSetup : framework.GeneralFluctuationSetup protocol)
    (steadySetup : framework.TimeSymmetricSteadyStateSetup protocol)
    (microscopicReversibility :
      framework.MicroscopicReversibilityEquation protocol)
    (entropyDefinition : framework.EntropyProductionEquation protocol)
    (steadyCalculation : framework.SteadyStateReversalCalculation protocol)
    (pathCalculation : framework.PathWeightRatioCalculation protocol)
    (distributionCalculation :
      framework.DistributionPushforwardCalculation protocol) :
    framework.EntropyProductionOddUnderReversal protocol ∧
      framework.ForwardReverseEntropyDistributionsCoincide protocol ∧
      framework.SteadyStateFluctuationRelation protocol := by
  have reversal := steadyCalculation steadySetup
  have generalRelation :=
    (framework.generalized_finite_time_fluctuation_relation protocol
      generalSetup microscopicReversibility entropyDefinition reversal.1
        pathCalculation distributionCalculation).2
  refine ⟨reversal.1, reversal.2, ?_⟩
  intro production
  rw [generalRelation.2.2 production, reversal.2 (-production)]

def LongTimeHeatDominance
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) (tolerance : Real) : Prop :=
  0 ≤ tolerance ∧
    ∀ path,
      framework.pathAdmissible protocol path →
        |framework.entropyProduction protocol path +
          framework.beta * framework.heatIntoSystem protocol path| ≤
            tolerance

def HeatFluctuationApproximation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) (tolerance : Real) : Prop :=
  ∀ heat,
    |framework.heatFluctuationLogRatio protocol heat -
      framework.beta * heat| ≤ tolerance

/-- The long-time replacement `ω ≈ -βQ`, kept as a controlled calculation. -/
def LongTimeHeatApproximationCalculation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) (tolerance : Real) : Prop :=
  framework.measuredLongComparedWithRelaxation protocol →
    framework.LongTimeHeatDominance protocol tolerance →
      framework.SteadyStateFluctuationRelation protocol →
        framework.HeatFluctuationApproximation protocol tolerance

def GaussianFluctuationDissipationRelation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.entropyVariance protocol =
    2 * framework.meanEntropyProduction protocol

/--
The long-time central-limit and Gaussian calculation. The paper treats
Gaussianity as an approximation, not as a consequence of the exact theorem.
-/
def GaussianLongTimeCalculation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.measuredLongComparedWithRelaxation protocol →
    framework.weaklyCorrelatedEntropyIncrements protocol →
      framework.gaussianEntropyProduction protocol →
        framework.timeSymmetricDriving protocol →
          framework.SteadyStateFluctuationRelation protocol →
            framework.GaussianFluctuationDissipationRelation protocol

theorem long_time_heat_and_gaussian_consequences_retain_approximation_inputs
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) (tolerance : Real)
    (longTime : framework.measuredLongComparedWithRelaxation protocol)
    (dominance : framework.LongTimeHeatDominance protocol tolerance)
    (steadyRelation : framework.SteadyStateFluctuationRelation protocol)
    (weakCorrelation :
      framework.weaklyCorrelatedEntropyIncrements protocol)
    (gaussian : framework.gaussianEntropyProduction protocol)
    (timeSymmetric : framework.timeSymmetricDriving protocol)
    (heatCalculation :
      framework.LongTimeHeatApproximationCalculation protocol tolerance)
    (gaussianCalculation :
      framework.GaussianLongTimeCalculation protocol) :
    framework.HeatFluctuationApproximation protocol tolerance ∧
      framework.GaussianFluctuationDissipationRelation protocol :=
  ⟨heatCalculation longTime dominance steadyRelation,
    gaussianCalculation longTime weakCorrelation gaussian timeSymmetric
      steadyRelation⟩

open PhysicsLogic.Framework

/--
Raw paper-local inputs constituting Crooks's forward/reverse path derivation
of the exponential-work identity and average-work bound. The token stores no
shared applicable route and no established or nonvacuous endpoint.
-/
def CrooksForwardReverseAverageWorkDerivationObtains
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : CrooksForwardReverseAverageWorkDerivation → Prop
  | .forwardReversePathWeightEntropyWorkAndJensen =>
      0 < framework.beta ∧
        framework.GeneralFluctuationSetup protocol ∧
          framework.EquilibriumEndpointSetup protocol ∧
            framework.NormalizedExponentialWorkEnsembleAt protocol ∧
            framework.CanonicalEndpointDensityEquations protocol ∧
              framework.MicroscopicReversibilityEquation protocol ∧
                framework.EntropyProductionEquation protocol ∧
                  framework.EnergyChangeEndpointEquation protocol ∧
                    framework.FirstLawEquation protocol ∧
                      framework.SingleHeatBathEntropyEquation protocol ∧
                        framework.HeatIsOddUnderReversal protocol ∧
                          framework.ReverseEntropyDistributionNormalized
                              protocol ∧
                            framework.EntropyExponentialAverageDefinition
                                protocol ∧
                              framework.WorkExponentialAverageDefinition
                                  protocol ∧
                                framework.EquilibriumEntropyWorkCalculation
                                    protocol ∧
                                  framework.PathWeightRatioCalculation
                                      protocol ∧
                                    framework.DistributionPushforwardCalculation
                                        protocol ∧
                                      framework.EntropyIntegralCalculation
                                          protocol ∧
                                        framework.WorkDistributionTransferCalculation
                                            protocol ∧
                                          framework.EntropyIdentityToWorkRelationCalculation
                                              protocol ∧
                                            framework.MeanWorkDefinition
                                                protocol ∧
                                              framework.WorkJensenCalculation
                                                protocol

/--
The shared context retains Crooks's selected path-work, averaging,
free-energy, and mean-work assignments together with the route-used setup
predicates, but not the forward/reverse machinery used to derive them.
-/
def toNonequilibriumWorkIdentityContext
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) :
    NonequilibriumWorkIdentityContext Protocol Path where
  selectedProcess := protocol
  beta := framework.beta
  work := framework.workOnSystem
  ensemble := framework.pathEnsemble
  freeEnergyDifference := framework.FreeEnergyDifference
  meanWork := framework.meanWork
  finiteClassicalSystem := framework.finiteClassicalSystem
  admissibleNonequilibriumProcess := framework.GeneralFluctuationSetup
  canonicalInitialPreparation := framework.initiallyEquilibrated
  equilibriumReferenceFreeEnergies := framework.EquilibriumEndpointSetup
  workObservableDefined := framework.WorkExponentialAverageDefinition

def sharedNonequilibriumWorkModel
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) :
    NonequilibriumWorkCalculationModel Protocol Path :=
  (framework.toNonequilibriumWorkIdentityContext protocol).selectedModel

theorem nonequilibrium_work_model_retains_paper_semantics
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.SelectedNonequilibriumWorkSemanticsAt
        (framework.sharedNonequilibriumWorkModel protocol) :=
  rfl

theorem crooks_inputs_realize_shared_nonequilibrium_work_setup
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (generalSetup : framework.GeneralFluctuationSetup protocol)
    (equilibriumSetup : framework.EquilibriumEndpointSetup protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (workAverageDefinition :
      framework.WorkExponentialAverageDefinition protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.SelectedSetupAt
        (framework.sharedNonequilibriumWorkModel protocol) :=
  ⟨betaPositive, generalSetup.1, generalSetup,
    equilibriumSetup.1, equilibriumSetup, workAverageDefinition, ensembleDomain⟩

/-- The measure route needs no density presentation or imported fluctuation,
integration, or convexity conclusion. The finite ordinary mean remains a
separate premise of the average-work bound. -/
theorem raw_path_measure_route_exhibits_shared_work_identity_and_bound
    (framework : FluctuationFramework State Path Protocol Ensemble) (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (setup : framework.GeneralFluctuationSetup protocol)
    (equilibrium : framework.EquilibriumEndpointSetup protocol)
    (canonical : framework.CanonicalEndpointDensityEquations protocol)
    (microscopic : framework.MicroscopicReversibilityEquation protocol)
    (forwardEntropy : framework.EntropyProductionEquation protocol)
    (reverseEntropy : framework.EntropyProductionEquation (framework.reverseProtocol protocol))
    (energy : framework.EnergyChangeEndpointEquation protocol)
    (firstLaw : framework.FirstLawEquation protocol)
    (forwardBath : framework.SingleHeatBathEntropyEquation protocol)
    (reverseBath : framework.SingleHeatBathEntropyEquation (framework.reverseProtocol protocol))
    (heatOdd : framework.HeatIsOddUnderReversal protocol)
    (entropyAverage : framework.EntropyExponentialAverageDefinition protocol)
    (workAverage : framework.WorkExponentialAverageDefinition protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.EstablishedExponentialWorkIdentityAndBoundAt
        (framework.sharedNonequilibriumWorkModel protocol) := by
  have result := framework.source_raw_equilibrium_equations_derive_nonequilibrium_work_relation
    protocol setup equilibrium canonical microscopic forwardEntropy reverseEntropy energy
      firstLaw forwardBath reverseBath heatOdd entropyAverage workAverage
  have sharedSetup := framework.crooks_inputs_realize_shared_nonequilibrium_work_setup
    protocol betaPositive setup equilibrium result.2.2.2 workAverage
  have bound := framework.normalized_path_ensemble_derives_work_jensen protocol result.2.2.2
    betaPositive workAverage meanDefinition result.2.2.1
  exact ⟨framework.nonequilibrium_work_model_retains_paper_semantics protocol,
    sharedSetup.1, sharedSetup.2.1, sharedSetup.2.2.1, sharedSetup.2.2.2.1,
    sharedSetup.2.2.2.2.1, sharedSetup.2.2.2.2.2.1, sharedSetup.2.2.2.2.2.2,
    workAverage.symm.trans result.2.2.1, meanDefinition, bound⟩

theorem fluctuation_relation_route_realizes_shared_work_identity_calculation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (canonical : framework.CanonicalEndpointDensityEquations protocol)
    (microscopicReversibility :
      framework.MicroscopicReversibilityEquation protocol)
    (entropyDefinition : framework.EntropyProductionEquation protocol)
    (energyDifference :
      framework.EnergyChangeEndpointEquation protocol)
    (firstLaw : framework.FirstLawEquation protocol)
    (bathEntropy : framework.SingleHeatBathEntropyEquation protocol)
    (heatOdd : framework.HeatIsOddUnderReversal protocol)
    (normalized :
      framework.ReverseEntropyDistributionNormalized protocol)
    (entropyAverageDefinition :
      framework.EntropyExponentialAverageDefinition protocol)
    (equilibriumCalculation :
      framework.EquilibriumEntropyWorkCalculation protocol)
    (pathCalculation : framework.PathWeightRatioCalculation protocol)
    (distributionCalculation :
      framework.DistributionPushforwardCalculation protocol)
    (integralCalculation :
      framework.EntropyIntegralCalculation protocol)
    (workDistributionCalculation :
      framework.WorkDistributionTransferCalculation protocol)
    (workIdentityCalculation :
      framework.EntropyIdentityToWorkRelationCalculation protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.IdentityCalculationAt
        (framework.sharedNonequilibriumWorkModel protocol) := by
  intro sharedSetup
  have result :=
    framework
      |>.equilibrium_process_yields_work_fluctuation_and_nonequilibrium_work_relations
        protocol sharedSetup.2.2.1 sharedSetup.2.2.2.2.1 canonical
          microscopicReversibility entropyDefinition energyDifference
            firstLaw bathEntropy heatOdd normalized
              entropyAverageDefinition sharedSetup.2.2.2.2.2.1
                equilibriumCalculation pathCalculation
                  distributionCalculation integralCalculation
                    workDistributionCalculation workIdentityCalculation
  change
    framework.pathAverage protocol (fun path =>
      Real.exp
        (-framework.beta * framework.workOnSystem protocol path)) =
      Real.exp
        (-framework.beta * framework.FreeEnergyDifference protocol)
  exact sharedSetup.2.2.2.2.2.1.symm.trans result.2.2.2.2

theorem work_jensen_realizes_shared_nonequilibrium_work_convexity_bridge
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (calculation : framework.WorkJensenCalculation protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.ConvexityBridgeAt
        (framework.sharedNonequilibriumWorkModel protocol) := by
  intro sharedSetup meanDefinition identity
  have paperRelation : framework.NonequilibriumWorkRelation protocol := by
    exact sharedSetup.2.2.2.2.2.1.trans identity
  change framework.MeanWorkDefinition protocol at meanDefinition
  change framework.MeanWorkBound protocol
  exact
    framework
      |>.nonequilibrium_work_relation_implies_mean_work_bound_through_shared_convexity
        protocol paperRelation sharedSetup.1 sharedSetup.2.2.2.2.2.1
          meanDefinition calculation

theorem crooks_inputs_make_shared_nonequilibrium_work_route_applicable
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (generalSetup : framework.GeneralFluctuationSetup protocol)
    (equilibriumSetup : framework.EquilibriumEndpointSetup protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (canonical : framework.CanonicalEndpointDensityEquations protocol)
    (microscopicReversibility :
      framework.MicroscopicReversibilityEquation protocol)
    (entropyDefinition : framework.EntropyProductionEquation protocol)
    (energyDifference :
      framework.EnergyChangeEndpointEquation protocol)
    (firstLaw : framework.FirstLawEquation protocol)
    (bathEntropy : framework.SingleHeatBathEntropyEquation protocol)
    (heatOdd : framework.HeatIsOddUnderReversal protocol)
    (normalized :
      framework.ReverseEntropyDistributionNormalized protocol)
    (entropyAverageDefinition :
      framework.EntropyExponentialAverageDefinition protocol)
    (workAverageDefinition :
      framework.WorkExponentialAverageDefinition protocol)
    (equilibriumCalculation :
      framework.EquilibriumEntropyWorkCalculation protocol)
    (pathCalculation : framework.PathWeightRatioCalculation protocol)
    (distributionCalculation :
      framework.DistributionPushforwardCalculation protocol)
    (integralCalculation :
      framework.EntropyIntegralCalculation protocol)
    (workDistributionCalculation :
      framework.WorkDistributionTransferCalculation protocol)
    (workIdentityCalculation :
      framework.EntropyIdentityToWorkRelationCalculation protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (workJensenCalculation :
      framework.WorkJensenCalculation protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.MeanWorkBoundRouteApplicableAt
        (framework.sharedNonequilibriumWorkModel protocol) := by
  let shared := framework.toNonequilibriumWorkIdentityContext protocol
  have selected :=
    framework.nonequilibrium_work_model_retains_paper_semantics protocol
  have setup :=
    framework.crooks_inputs_realize_shared_nonequilibrium_work_setup
      protocol betaPositive generalSetup equilibriumSetup ensembleDomain
        workAverageDefinition
  have identityCalculation :=
    framework
      |>.fluctuation_relation_route_realizes_shared_work_identity_calculation
        protocol canonical microscopicReversibility entropyDefinition
          energyDifference firstLaw bathEntropy heatOdd normalized
            entropyAverageDefinition equilibriumCalculation
              pathCalculation distributionCalculation integralCalculation
                workDistributionCalculation workIdentityCalculation
  have identityRoute :=
    shared.setup_and_identity_calculation_make_identity_route_applicable
      selected setup identityCalculation
  have convexity :=
    framework
      |>.work_jensen_realizes_shared_nonequilibrium_work_convexity_bridge
        protocol workJensenCalculation
  exact
    shared
      |>.identity_route_mean_definition_and_convexity_make_bound_route_applicable
        identityRoute meanDefinition convexity

/--
Crooks's equilibrium-endpoint, microscopic-reversal, path-ratio,
distribution-pushforward, entropy-work, mean-definition, and Jensen route
directly realizes the shared derivational reduction from the exact ensemble
identity to the average-work bound.

Primary-source anchors: original author TeX lines 434-473 for the equilibrium
work relation and lines 645-649 for the convexity inference.
-/
theorem crooks_fluctuation_route_realizes_shared_average_work_derivational_reduction
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (generalSetup : framework.GeneralFluctuationSetup protocol)
    (equilibriumSetup : framework.EquilibriumEndpointSetup protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (canonical : framework.CanonicalEndpointDensityEquations protocol)
    (microscopicReversibility :
      framework.MicroscopicReversibilityEquation protocol)
    (entropyDefinition : framework.EntropyProductionEquation protocol)
    (energyDifference :
      framework.EnergyChangeEndpointEquation protocol)
    (firstLaw : framework.FirstLawEquation protocol)
    (bathEntropy : framework.SingleHeatBathEntropyEquation protocol)
    (heatOdd : framework.HeatIsOddUnderReversal protocol)
    (normalized :
      framework.ReverseEntropyDistributionNormalized protocol)
    (entropyAverageDefinition :
      framework.EntropyExponentialAverageDefinition protocol)
    (workAverageDefinition :
      framework.WorkExponentialAverageDefinition protocol)
    (equilibriumCalculation :
      framework.EquilibriumEntropyWorkCalculation protocol)
    (pathCalculation : framework.PathWeightRatioCalculation protocol)
    (distributionCalculation :
      framework.DistributionPushforwardCalculation protocol)
    (integralCalculation :
      framework.EntropyIntegralCalculation protocol)
    (workDistributionCalculation :
      framework.WorkDistributionTransferCalculation protocol)
    (workIdentityCalculation :
      framework.EntropyIdentityToWorkRelationCalculation protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (workJensenCalculation :
      framework.WorkJensenCalculation protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.DirectAverageWorkDerivationalReductionAt
        (framework.sharedNonequilibriumWorkModel protocol) :=
  (framework.toNonequilibriumWorkIdentityContext protocol)
    |>.applicable_bound_route_realizes_average_work_derivational_reduction
      (framework.crooks_inputs_make_shared_nonequilibrium_work_route_applicable
        protocol betaPositive generalSetup equilibriumSetup ensembleDomain canonical
          microscopicReversibility entropyDefinition energyDifference
            firstLaw bathEntropy heatOdd normalized entropyAverageDefinition
              workAverageDefinition equilibriumCalculation pathCalculation
                distributionCalculation integralCalculation
                  workDistributionCalculation workIdentityCalculation
                    meanDefinition workJensenCalculation)

/--
Crooks's raw forward/reverse route structurally explains the selected
free-energy/mean-work bound without consuming an established work result or
derivational-reduction endpoint.
-/
theorem
    crooks_fluctuation_inputs_realize_structural_nonequilibrium_work_explanation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (generalSetup : framework.GeneralFluctuationSetup protocol)
    (equilibriumSetup : framework.EquilibriumEndpointSetup protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (canonical : framework.CanonicalEndpointDensityEquations protocol)
    (microscopicReversibility :
      framework.MicroscopicReversibilityEquation protocol)
    (entropyDefinition : framework.EntropyProductionEquation protocol)
    (energyDifference :
      framework.EnergyChangeEndpointEquation protocol)
    (firstLaw : framework.FirstLawEquation protocol)
    (bathEntropy : framework.SingleHeatBathEntropyEquation protocol)
    (heatOdd : framework.HeatIsOddUnderReversal protocol)
    (normalized :
      framework.ReverseEntropyDistributionNormalized protocol)
    (entropyAverageDefinition :
      framework.EntropyExponentialAverageDefinition protocol)
    (workAverageDefinition :
      framework.WorkExponentialAverageDefinition protocol)
    (equilibriumCalculation :
      framework.EquilibriumEntropyWorkCalculation protocol)
    (pathCalculation : framework.PathWeightRatioCalculation protocol)
    (distributionCalculation :
      framework.DistributionPushforwardCalculation protocol)
    (integralCalculation :
      framework.EntropyIntegralCalculation protocol)
    (workDistributionCalculation :
      framework.WorkDistributionTransferCalculation protocol)
    (workIdentityCalculation :
      framework.EntropyIdentityToWorkRelationCalculation protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (workJensenCalculation :
      framework.WorkJensenCalculation protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.DirectStructuralNonequilibriumWorkExplanationAt
        (framework.sharedNonequilibriumWorkModel protocol) :=
  (framework.toNonequilibriumWorkIdentityContext protocol)
    |>.applicable_bound_route_realizes_structural_nonequilibrium_work_explanation
      (framework.crooks_inputs_make_shared_nonequilibrium_work_route_applicable
        protocol betaPositive generalSetup equilibriumSetup ensembleDomain canonical
          microscopicReversibility entropyDefinition energyDifference
            firstLaw bathEntropy heatOdd normalized entropyAverageDefinition
              workAverageDefinition equilibriumCalculation pathCalculation
                distributionCalculation integralCalculation
                  workDistributionCalculation workIdentityCalculation
                    meanDefinition workJensenCalculation)

/--
Crooks's typed forward/reverse derivation reconstructs the raw shared bound
route without storing an established endpoint or ordinary explanation.
-/
theorem
    crooks_source_derivation_makes_shared_work_route_applicable
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (source :
      framework.CrooksForwardReverseAverageWorkDerivationObtains protocol
        .forwardReversePathWeightEntropyWorkAndJensen) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.MeanWorkBoundRouteApplicableAt
        (framework.sharedNonequilibriumWorkModel protocol) := by
  rcases source with
    ⟨betaPositive, generalSetup, equilibriumSetup, ensembleDomain, canonical,
      microscopicReversibility, entropyDefinition, energyDifference,
      firstLaw, bathEntropy, heatOdd, normalized, entropyAverageDefinition,
      workAverageDefinition, equilibriumCalculation, pathCalculation,
      distributionCalculation, integralCalculation, workDistributionCalculation,
      workIdentityCalculation, meanDefinition, workJensenCalculation⟩
  exact
    framework.crooks_inputs_make_shared_nonequilibrium_work_route_applicable
      protocol betaPositive generalSetup equilibriumSetup ensembleDomain canonical
        microscopicReversibility entropyDefinition energyDifference
          firstLaw bathEntropy heatOdd normalized entropyAverageDefinition
            workAverageDefinition equilibriumCalculation pathCalculation
              distributionCalculation integralCalculation
                workDistributionCalculation workIdentityCalculation
                  meanDefinition workJensenCalculation

/--
Crooks's typed forward/reverse derivation realizes the source-sensitive work
explanation while remaining distinct from Jarzynski's Hamiltonian route.
-/
theorem
    crooks_source_inputs_realize_source_structural_nonequilibrium_work_explanation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (source :
      framework.CrooksForwardReverseAverageWorkDerivationObtains protocol
        .forwardReversePathWeightEntropyWorkAndJensen) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.DirectSourceStructuralNonequilibriumWorkExplanationAt
        (framework.sharedNonequilibriumWorkModel protocol)
        .forwardReversePathWeightEntropyWorkAndJensen
        (framework.CrooksForwardReverseAverageWorkDerivationObtains
          protocol) := by
  apply
    framework.toNonequilibriumWorkIdentityContext protocol
      |>.source_derivation_and_applicable_bound_route_realize_source_structural_nonequilibrium_work_explanation
        .forwardReversePathWeightEntropyWorkAndJensen
        (framework.CrooksForwardReverseAverageWorkDerivationObtains
          protocol)
  · exact source
  · exact
      framework.crooks_source_derivation_makes_shared_work_route_applicable
        protocol source

/--
Crooks's raw forward/reverse inputs realize a source-sensitive average-work
derivational reduction without identifying the fluctuation-theorem route with
Jarzynski's Hamiltonian/Liouville calculation.

Primary-source anchors: original author TeX lines 189-360 for microscopic
reversibility and the entropy fluctuation relation, lines 434-473 for the
entropy-to-work transfer, and lines 110-129 together with the convexity
formula at lines 645-649 for the reconstructed mean-work bound.
-/
theorem
    crooks_source_inputs_realize_source_average_work_derivational_reduction
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (generalSetup : framework.GeneralFluctuationSetup protocol)
    (equilibriumSetup : framework.EquilibriumEndpointSetup protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (canonical : framework.CanonicalEndpointDensityEquations protocol)
    (microscopicReversibility :
      framework.MicroscopicReversibilityEquation protocol)
    (entropyDefinition : framework.EntropyProductionEquation protocol)
    (energyDifference :
      framework.EnergyChangeEndpointEquation protocol)
    (firstLaw : framework.FirstLawEquation protocol)
    (bathEntropy : framework.SingleHeatBathEntropyEquation protocol)
    (heatOdd : framework.HeatIsOddUnderReversal protocol)
    (normalized :
      framework.ReverseEntropyDistributionNormalized protocol)
    (entropyAverageDefinition :
      framework.EntropyExponentialAverageDefinition protocol)
    (workAverageDefinition :
      framework.WorkExponentialAverageDefinition protocol)
    (equilibriumCalculation :
      framework.EquilibriumEntropyWorkCalculation protocol)
    (pathCalculation : framework.PathWeightRatioCalculation protocol)
    (distributionCalculation :
      framework.DistributionPushforwardCalculation protocol)
    (integralCalculation :
      framework.EntropyIntegralCalculation protocol)
    (workDistributionCalculation :
      framework.WorkDistributionTransferCalculation protocol)
    (workIdentityCalculation :
      framework.EntropyIdentityToWorkRelationCalculation protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (workJensenCalculation :
      framework.WorkJensenCalculation protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.DirectSourceAverageWorkDerivationalReductionAt
        (framework.sharedNonequilibriumWorkModel protocol)
        .forwardReversePathWeightEntropyWorkAndJensen
        (framework.CrooksForwardReverseAverageWorkDerivationObtains
          protocol) := by
  have route :=
    framework.crooks_inputs_make_shared_nonequilibrium_work_route_applicable
      protocol betaPositive generalSetup equilibriumSetup ensembleDomain canonical
        microscopicReversibility entropyDefinition energyDifference
          firstLaw bathEntropy heatOdd normalized entropyAverageDefinition
            workAverageDefinition equilibriumCalculation pathCalculation
              distributionCalculation integralCalculation
                workDistributionCalculation workIdentityCalculation
                  meanDefinition workJensenCalculation
  exact
    framework.toNonequilibriumWorkIdentityContext protocol
      |>.source_derivation_and_applicable_bound_route_realize_source_average_work_derivational_reduction
        .forwardReversePathWeightEntropyWorkAndJensen
        (framework.CrooksForwardReverseAverageWorkDerivationObtains
          protocol)
        ⟨betaPositive, generalSetup, equilibriumSetup, ensembleDomain, canonical,
          microscopicReversibility, entropyDefinition, energyDifference,
          firstLaw, bathEntropy, heatOdd, normalized,
          entropyAverageDefinition, workAverageDefinition,
          equilibriumCalculation, pathCalculation, distributionCalculation,
          integralCalculation, workDistributionCalculation,
          workIdentityCalculation, meanDefinition, workJensenCalculation⟩
        route

theorem crooks_fluctuation_route_realizes_shared_nonequilibrium_work_result
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (generalSetup : framework.GeneralFluctuationSetup protocol)
    (equilibriumSetup : framework.EquilibriumEndpointSetup protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (canonical : framework.CanonicalEndpointDensityEquations protocol)
    (microscopicReversibility :
      framework.MicroscopicReversibilityEquation protocol)
    (entropyDefinition : framework.EntropyProductionEquation protocol)
    (energyDifference :
      framework.EnergyChangeEndpointEquation protocol)
    (firstLaw : framework.FirstLawEquation protocol)
    (bathEntropy : framework.SingleHeatBathEntropyEquation protocol)
    (heatOdd : framework.HeatIsOddUnderReversal protocol)
    (normalized :
      framework.ReverseEntropyDistributionNormalized protocol)
    (entropyAverageDefinition :
      framework.EntropyExponentialAverageDefinition protocol)
    (workAverageDefinition :
      framework.WorkExponentialAverageDefinition protocol)
    (equilibriumCalculation :
      framework.EquilibriumEntropyWorkCalculation protocol)
    (pathCalculation : framework.PathWeightRatioCalculation protocol)
    (distributionCalculation :
      framework.DistributionPushforwardCalculation protocol)
    (integralCalculation :
      framework.EntropyIntegralCalculation protocol)
    (workDistributionCalculation :
      framework.WorkDistributionTransferCalculation protocol)
    (workIdentityCalculation :
      framework.EntropyIdentityToWorkRelationCalculation protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (workJensenCalculation :
      framework.WorkJensenCalculation protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.EstablishedExponentialWorkIdentityAndBoundAt
        (framework.sharedNonequilibriumWorkModel protocol) := by
  have selected :=
    framework.nonequilibrium_work_model_retains_paper_semantics protocol
  have setup :=
    framework.crooks_inputs_realize_shared_nonequilibrium_work_setup
      protocol betaPositive generalSetup equilibriumSetup ensembleDomain
        workAverageDefinition
  have identityCalculation :=
    framework
      |>.fluctuation_relation_route_realizes_shared_work_identity_calculation
        protocol canonical microscopicReversibility entropyDefinition
          energyDifference firstLaw bathEntropy heatOdd normalized
            entropyAverageDefinition equilibriumCalculation
              pathCalculation distributionCalculation integralCalculation
                workDistributionCalculation workIdentityCalculation
  have identity := identityCalculation setup
  have convexity :=
    framework
      |>.work_jensen_realizes_shared_nonequilibrium_work_convexity_bridge
        protocol workJensenCalculation
  have bound := convexity setup meanDefinition identity
  exact
    ⟨selected, setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
      setup.2.2.2.2.1, setup.2.2.2.2.2.1, setup.2.2.2.2.2.2,
      identity, meanDefinition, bound⟩

/--
Crooks's original author TeX states the exponential-work relation in
fluct.tex lines 110-156, derives it from equilibrium endpoint densities and
the fluctuation theorem in lines 434-473, and supplies the exponential
convexity step in lines 645-649. The completed paper-local route therefore
exhibits one direct shared process where the positive-temperature setup,
exact identity, mean-work definition, and bound all hold together.
-/
theorem
    crooks_fluctuation_route_exhibits_nonvacuous_shared_nonequilibrium_work_identity_and_bound
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (generalSetup : framework.GeneralFluctuationSetup protocol)
    (equilibriumSetup : framework.EquilibriumEndpointSetup protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (canonical : framework.CanonicalEndpointDensityEquations protocol)
    (microscopicReversibility :
      framework.MicroscopicReversibilityEquation protocol)
    (entropyDefinition : framework.EntropyProductionEquation protocol)
    (energyDifference :
      framework.EnergyChangeEndpointEquation protocol)
    (firstLaw : framework.FirstLawEquation protocol)
    (bathEntropy : framework.SingleHeatBathEntropyEquation protocol)
    (heatOdd : framework.HeatIsOddUnderReversal protocol)
    (normalized :
      framework.ReverseEntropyDistributionNormalized protocol)
    (entropyAverageDefinition :
      framework.EntropyExponentialAverageDefinition protocol)
    (workAverageDefinition :
      framework.WorkExponentialAverageDefinition protocol)
    (equilibriumCalculation :
      framework.EquilibriumEntropyWorkCalculation protocol)
    (pathCalculation : framework.PathWeightRatioCalculation protocol)
    (distributionCalculation :
      framework.DistributionPushforwardCalculation protocol)
    (integralCalculation :
      framework.EntropyIntegralCalculation protocol)
    (workDistributionCalculation :
      framework.WorkDistributionTransferCalculation protocol)
    (workIdentityCalculation :
      framework.EntropyIdentityToWorkRelationCalculation protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (workJensenCalculation :
      framework.WorkJensenCalculation protocol) :
    framework.sharedNonequilibriumWorkModel protocol
      |>.NonvacuousNonequilibriumWorkIdentityAndBoundAt :=
  (framework
    |>.crooks_fluctuation_route_realizes_shared_nonequilibrium_work_result
      protocol betaPositive generalSetup equilibriumSetup ensembleDomain canonical
        microscopicReversibility entropyDefinition energyDifference
          firstLaw bathEntropy heatOdd normalized
            entropyAverageDefinition workAverageDefinition
              equilibriumCalculation pathCalculation
                distributionCalculation integralCalculation
                  workDistributionCalculation workIdentityCalculation
                    meanDefinition workJensenCalculation).2

inductive CrooksWorkTheory where
  | microscopicallyReversibleStochasticProcess
deriving DecidableEq

inductive CrooksWorkWorld where
  | equilibriumEndpointProcess
deriving DecidableEq

def toNonequilibriumWorkInterpretation
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) :
    NonequilibriumWorkInterpretation
      CrooksWorkTheory CrooksWorkWorld Protocol Path where
  theoryUsesNonequilibriumWorkModel := fun theory model =>
    theory = .microscopicallyReversibleStochasticProcess ∧
      model = framework.sharedNonequilibriumWorkModel protocol ∧
        framework.GeneralFluctuationSetup model.process ∧
          framework.MicroscopicReversibilityEquation model.process
  nonequilibriumWorkModelRepresentsWorld := fun model world =>
    world = .equilibriumEndpointProcess ∧
      model = framework.sharedNonequilibriumWorkModel protocol ∧
        framework.EquilibriumEndpointSetup model.process
  theoryClaim := fun _ model claim =>
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.NonequilibriumWorkClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.NonequilibriumWorkClaimHoldsAt model claim

theorem crooks_model_inputs_establish_theory_model_grounding
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (generalSetup : framework.GeneralFluctuationSetup protocol)
    (equilibriumSetup : framework.EquilibriumEndpointSetup protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (workAverageDefinition :
      framework.WorkExponentialAverageDefinition protocol)
    (microscopicReversibility :
      framework.MicroscopicReversibilityEquation protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.TheoryModelGroundingAt
        (framework.toNonequilibriumWorkInterpretation protocol)
          .microscopicallyReversibleStochasticProcess
          .equilibriumEndpointProcess
          (framework.sharedNonequilibriumWorkModel protocol) := by
  let shared := framework.toNonequilibriumWorkIdentityContext protocol
  let model := framework.sharedNonequilibriumWorkModel protocol
  have selected :=
    framework.nonequilibrium_work_model_retains_paper_semantics protocol
  have setup :=
    framework.crooks_inputs_realize_shared_nonequilibrium_work_setup
      protocol betaPositive generalSetup equilibriumSetup ensembleDomain
        workAverageDefinition
  have theoryUses :
      (framework.toNonequilibriumWorkInterpretation protocol)
        |>.theoryUsesNonequilibriumWorkModel
          .microscopicallyReversibleStochasticProcess model :=
    ⟨rfl, selected, generalSetup, microscopicReversibility⟩
  have represents :
      (framework.toNonequilibriumWorkInterpretation protocol)
        |>.nonequilibriumWorkModelRepresentsWorld
          model .equilibriumEndpointProcess :=
    ⟨rfl, selected, equilibriumSetup⟩
  apply
    shared.theory_model_inputs_establish_grounding
      (framework.toNonequilibriumWorkInterpretation protocol)
  · exact ⟨selected, setup⟩
  · exact theoryUses
  · exact represents
  · intro _claim conclusion
    exact conclusion
  · intro _claim conclusion
    exact conclusion

theorem crooks_fluctuation_route_establishes_grounded_shared_result
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (generalSetup : framework.GeneralFluctuationSetup protocol)
    (equilibriumSetup : framework.EquilibriumEndpointSetup protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (canonical : framework.CanonicalEndpointDensityEquations protocol)
    (microscopicReversibility :
      framework.MicroscopicReversibilityEquation protocol)
    (entropyDefinition : framework.EntropyProductionEquation protocol)
    (energyDifference :
      framework.EnergyChangeEndpointEquation protocol)
    (firstLaw : framework.FirstLawEquation protocol)
    (bathEntropy : framework.SingleHeatBathEntropyEquation protocol)
    (heatOdd : framework.HeatIsOddUnderReversal protocol)
    (normalized :
      framework.ReverseEntropyDistributionNormalized protocol)
    (entropyAverageDefinition :
      framework.EntropyExponentialAverageDefinition protocol)
    (workAverageDefinition :
      framework.WorkExponentialAverageDefinition protocol)
    (equilibriumCalculation :
      framework.EquilibriumEntropyWorkCalculation protocol)
    (pathCalculation : framework.PathWeightRatioCalculation protocol)
    (distributionCalculation :
      framework.DistributionPushforwardCalculation protocol)
    (integralCalculation :
      framework.EntropyIntegralCalculation protocol)
    (workDistributionCalculation :
      framework.WorkDistributionTransferCalculation protocol)
    (workIdentityCalculation :
      framework.EntropyIdentityToWorkRelationCalculation protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (workJensenCalculation :
      framework.WorkJensenCalculation protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.TheoryModelGroundedExponentialWorkIdentityAndBoundAt
        (framework.toNonequilibriumWorkInterpretation protocol)
          .microscopicallyReversibleStochasticProcess
          .equilibriumEndpointProcess
          (framework.sharedNonequilibriumWorkModel protocol) := by
  have established :=
    framework
      |>.crooks_fluctuation_route_realizes_shared_nonequilibrium_work_result
        protocol betaPositive generalSetup equilibriumSetup ensembleDomain canonical
          microscopicReversibility entropyDefinition energyDifference
            firstLaw bathEntropy heatOdd normalized
              entropyAverageDefinition workAverageDefinition
                equilibriumCalculation pathCalculation
                  distributionCalculation integralCalculation
                    workDistributionCalculation workIdentityCalculation
                      meanDefinition workJensenCalculation
  exact
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.established_work_result_and_grounding_establish_grounded_result
        established
        (framework
          |>.crooks_model_inputs_establish_theory_model_grounding
            protocol betaPositive generalSetup equilibriumSetup ensembleDomain
              workAverageDefinition microscopicReversibility)

theorem grounded_crooks_work_result_transfers_every_shared_claim
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (grounded :
      (framework.toNonequilibriumWorkIdentityContext protocol)
        |>.TheoryModelGroundedExponentialWorkIdentityAndBoundAt
          (framework.toNonequilibriumWorkInterpretation protocol)
          .microscopicallyReversibleStochasticProcess
          .equilibriumEndpointProcess
          (framework.sharedNonequilibriumWorkModel protocol)) :
    ∀ claim,
      ((framework.toNonequilibriumWorkIdentityContext protocol)
        |>.toTheoryModelContext
          (framework.toNonequilibriumWorkInterpretation protocol)
        |>.theoryEntails
          (NonequilibriumWorkIdentityContext.nonequilibriumWorkTheoryAt
            CrooksWorkTheory.microscopicallyReversibleStochasticProcess
            (framework.sharedNonequilibriumWorkModel protocol))
          claim ()) ∧
        ((framework.toNonequilibriumWorkIdentityContext protocol)
          |>.toTheoryModelContext
            (framework.toNonequilibriumWorkInterpretation protocol)
          |>.trueIn
            (NonequilibriumWorkIdentityContext.nonequilibriumWorkWorldAt
              CrooksWorkWorld.equilibriumEndpointProcess
              (framework.sharedNonequilibriumWorkModel protocol))
            claim ()) :=
  (framework.toNonequilibriumWorkIdentityContext protocol)
    |>.grounded_work_result_transfers_all_shared_claims grounded

namespace Countermodels

inductive TestPath where
  | forward
  | reverse
deriving DecidableEq

inductive TestProtocol where
  | forward
  | reverse
deriving DecidableEq

def protocolIndexedEntropyProduction : TestProtocol → TestPath → Real
  | .forward, .forward => 1
  | .reverse, .forward => -1
  | _, .reverse => 0

theorem bare_path_does_not_determine_protocol_indexed_entropy_production :
    protocolIndexedEntropyProduction .forward .forward ≠
      protocolIndexedEntropyProduction .reverse .forward := by
  norm_num [protocolIndexedEntropyProduction]

inductive TestState where
  | left
  | right
  | control
deriving DecidableEq

def pathTransitionProbability : TestPath → Real
  | .forward => 1
  | .reverse => 1

def reverseTestPath : TestPath → TestPath
  | .forward => .reverse
  | .reverse => .forward

structure DrivenThreeStateMarkovReadout where
  inverseTemperatureValue : Real
  bathHeatValue : Real
  leftEnergyValue : Real
  rightEnergyValue : Real
  controlEnergyValue : Real
  forwardClockwiseProbability : Real
  forwardCounterclockwiseProbability : Real
  forwardStayProbability : Real
  reverseClockwiseProbability : Real
  reverseCounterclockwiseProbability : Real
  reverseStayProbability : Real
  leftPopulationValue : Real
  rightPopulationValue : Real
  controlPopulationValue : Real

namespace DrivenThreeStateMarkovReadout

def populationAt
    (readout : DrivenThreeStateMarkovReadout) : TestState → Real
  | .left => readout.leftPopulationValue
  | .right => readout.rightPopulationValue
  | .control => readout.controlPopulationValue

def energyAt
    (readout : DrivenThreeStateMarkovReadout) : TestState → Real
  | .left => readout.leftEnergyValue
  | .right => readout.rightEnergyValue
  | .control => readout.controlEnergyValue

def clockwiseProbabilityAt
    (readout : DrivenThreeStateMarkovReadout) : TestProtocol → Real
  | .forward => readout.forwardClockwiseProbability
  | .reverse => readout.reverseClockwiseProbability

def counterclockwiseProbabilityAt
    (readout : DrivenThreeStateMarkovReadout) : TestProtocol → Real
  | .forward => readout.forwardCounterclockwiseProbability
  | .reverse => readout.reverseCounterclockwiseProbability

def stayProbabilityAt
    (readout : DrivenThreeStateMarkovReadout) : TestProtocol → Real
  | .forward => readout.forwardStayProbability
  | .reverse => readout.reverseStayProbability

def transitionProbabilityAt
    (readout : DrivenThreeStateMarkovReadout)
    (protocol : TestProtocol) : TestState → TestState → Real
  | .left, .left => readout.stayProbabilityAt protocol
  | .left, .right => readout.clockwiseProbabilityAt protocol
  | .left, .control => readout.counterclockwiseProbabilityAt protocol
  | .right, .left => readout.counterclockwiseProbabilityAt protocol
  | .right, .right => readout.stayProbabilityAt protocol
  | .right, .control => readout.clockwiseProbabilityAt protocol
  | .control, .left => readout.clockwiseProbabilityAt protocol
  | .control, .right => readout.counterclockwiseProbabilityAt protocol
  | .control, .control => readout.stayProbabilityAt protocol

def StrictlyPositiveKernelAt
    (readout : DrivenThreeStateMarkovReadout)
    (protocol : TestProtocol) : Prop :=
  ∀ initial final,
    0 < readout.transitionProbabilityAt protocol initial final

def NormalizedKernelAt
    (readout : DrivenThreeStateMarkovReadout)
    (protocol : TestProtocol) : Prop :=
  ∀ initial,
    readout.transitionProbabilityAt protocol initial .left +
        readout.transitionProbabilityAt protocol initial .right +
        readout.transitionProbabilityAt protocol initial .control = 1

def PositiveNormalizedPopulationAt
    (readout : DrivenThreeStateMarkovReadout) : Prop :=
  0 < readout.leftPopulationValue ∧
    0 < readout.rightPopulationValue ∧
      0 < readout.controlPopulationValue ∧
        readout.leftPopulationValue + readout.rightPopulationValue +
          readout.controlPopulationValue = 1

def StationaryPopulationAt
    (readout : DrivenThreeStateMarkovReadout)
    (protocol : TestProtocol) : Prop :=
  ∀ final,
    readout.populationAt .left *
          readout.transitionProbabilityAt protocol .left final +
        readout.populationAt .right *
          readout.transitionProbabilityAt protocol .right final +
        readout.populationAt .control *
          readout.transitionProbabilityAt protocol .control final =
      readout.populationAt final

/-- Path reversal also reverses the driving protocol. -/
def MicroscopicPathReversibilityAt
    (readout : DrivenThreeStateMarkovReadout) : Prop :=
  ∀ initial final,
    readout.transitionProbabilityAt .forward initial final =
      Real.exp (-readout.inverseTemperatureValue * readout.bathHeatValue) *
        readout.transitionProbabilityAt .reverse final initial

/-- State detailed balance compares both transitions under the same protocol. -/
def SameProtocolStateDetailedBalanceAt
    (readout : DrivenThreeStateMarkovReadout) : Prop :=
  ∀ initial final,
    readout.transitionProbabilityAt .forward initial final =
      readout.transitionProbabilityAt .forward final initial *
        Real.exp
          (-readout.inverseTemperatureValue *
            (readout.energyAt final - readout.energyAt initial))

def selectedClockwisePopulationCurrent
    (readout : DrivenThreeStateMarkovReadout) : Real :=
  readout.populationAt .left *
      readout.transitionProbabilityAt .forward .left .right -
    readout.populationAt .right *
      readout.transitionProbabilityAt .forward .right .left

def PhysicalForwardReverseMarkovProcessAt
    (readout : DrivenThreeStateMarkovReadout) : Prop :=
  0 < readout.inverseTemperatureValue ∧
    readout.bathHeatValue = 0 ∧
      readout.StrictlyPositiveKernelAt .forward ∧
        readout.NormalizedKernelAt .forward ∧
          readout.StrictlyPositiveKernelAt .reverse ∧
            readout.NormalizedKernelAt .reverse ∧
              readout.PositiveNormalizedPopulationAt ∧
                readout.StationaryPopulationAt .forward ∧
                  readout.StationaryPopulationAt .reverse ∧
                    readout.MicroscopicPathReversibilityAt

end DrivenThreeStateMarkovReadout

def circulatingDrivenMarkovReadout : DrivenThreeStateMarkovReadout where
  inverseTemperatureValue := 1
  bathHeatValue := 0
  leftEnergyValue := 0
  rightEnergyValue := 0
  controlEnergyValue := 0
  forwardClockwiseProbability := 1 / 2
  forwardCounterclockwiseProbability := 1 / 6
  forwardStayProbability := 1 / 3
  reverseClockwiseProbability := 1 / 6
  reverseCounterclockwiseProbability := 1 / 2
  reverseStayProbability := 1 / 3
  leftPopulationValue := 1 / 3
  rightPopulationValue := 1 / 3
  controlPopulationValue := 1 / 3

def balancedDrivenMarkovReadout : DrivenThreeStateMarkovReadout :=
  { circulatingDrivenMarkovReadout with
    forwardClockwiseProbability := 1 / 3
    forwardCounterclockwiseProbability := 1 / 3
    reverseClockwiseProbability := 1 / 3
    reverseCounterclockwiseProbability := 1 / 3 }

def unnormalizedDrivenMarkovReadout : DrivenThreeStateMarkovReadout :=
  { circulatingDrivenMarkovReadout with
    forwardClockwiseProbability := 2 / 3
    reverseCounterclockwiseProbability := 2 / 3 }

def missingReverseSupportMarkovReadout : DrivenThreeStateMarkovReadout :=
  { circulatingDrivenMarkovReadout with
    reverseCounterclockwiseProbability := 0
    reverseStayProbability := 5 / 6 }

def sameProtocolSubstitutedMarkovReadout : DrivenThreeStateMarkovReadout :=
  { circulatingDrivenMarkovReadout with
    reverseClockwiseProbability := 1 / 2
    reverseCounterclockwiseProbability := 1 / 6 }

def nonstationaryDrivenMarkovReadout : DrivenThreeStateMarkovReadout :=
  { circulatingDrivenMarkovReadout with
    leftPopulationValue := 1 / 2
    rightPopulationValue := 1 / 4
    controlPopulationValue := 1 / 4 }

def stateTransitionProbability : TestState → TestState → Real :=
  circulatingDrivenMarkovReadout.transitionProbabilityAt .forward

def microscopicPathRelation : Prop :=
  circulatingDrivenMarkovReadout.MicroscopicPathReversibilityAt

def stateDetailedBalance : Prop :=
  circulatingDrivenMarkovReadout.SameProtocolStateDetailedBalanceAt

theorem circulating_driven_markov_process_is_physically_nonvacuous :
    circulatingDrivenMarkovReadout.PhysicalForwardReverseMarkovProcessAt := by
  constructor
  · norm_num [circulatingDrivenMarkovReadout]
  constructor
  · rfl
  constructor
  · intro initial final
    cases initial <;> cases final <;>
      norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
        DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.stayProbabilityAt,
        circulatingDrivenMarkovReadout]
  constructor
  · intro initial
    cases initial <;>
      norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
        DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.stayProbabilityAt,
        circulatingDrivenMarkovReadout] <;> rfl
  constructor
  · intro initial final
    cases initial <;> cases final <;>
      norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
        DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.stayProbabilityAt,
        circulatingDrivenMarkovReadout]
  constructor
  · intro initial
    cases initial <;>
      norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
        DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.stayProbabilityAt,
        circulatingDrivenMarkovReadout] <;> rfl
  constructor
  · norm_num [DrivenThreeStateMarkovReadout.PositiveNormalizedPopulationAt,
      circulatingDrivenMarkovReadout]
    rfl
  constructor
  · intro final
    cases final <;>
      norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
        DrivenThreeStateMarkovReadout.populationAt,
        DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.stayProbabilityAt,
        circulatingDrivenMarkovReadout]
  constructor
  · intro final
    cases final <;>
      norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
        DrivenThreeStateMarkovReadout.populationAt,
        DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.stayProbabilityAt,
        circulatingDrivenMarkovReadout]
  · intro initial final
    cases initial <;> cases final <;>
      norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
        DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.stayProbabilityAt,
        circulatingDrivenMarkovReadout]

theorem circulating_driven_markov_process_retains_nonzero_probability_current :
    circulatingDrivenMarkovReadout.PhysicalForwardReverseMarkovProcessAt ∧
      circulatingDrivenMarkovReadout.selectedClockwisePopulationCurrent =
          (1 / 9 : Real) ∧
        0 < circulatingDrivenMarkovReadout.selectedClockwisePopulationCurrent ∧
          stateTransitionProbability .left .right = (1 / 2 : Real) ∧
            stateTransitionProbability .right .left = (1 / 6 : Real) ∧
              circulatingDrivenMarkovReadout.transitionProbabilityAt
                  .reverse .right .left = (1 / 2 : Real) := by
  refine ⟨circulating_driven_markov_process_is_physically_nonvacuous,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [DrivenThreeStateMarkovReadout.selectedClockwisePopulationCurrent,
      DrivenThreeStateMarkovReadout.transitionProbabilityAt,
      DrivenThreeStateMarkovReadout.populationAt,
      DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
      DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
      DrivenThreeStateMarkovReadout.stayProbabilityAt,
      stateTransitionProbability, circulatingDrivenMarkovReadout]

theorem path_microscopic_reversibility_does_not_supply_state_detailed_balance :
    microscopicPathRelation ∧ ¬stateDetailedBalance := by
  constructor
  · exact
      circulating_driven_markov_process_is_physically_nonvacuous.2.2.2.2.2.2.2.2.2
  · intro balance
    have inconsistent := balance .left .right
    norm_num [stateDetailedBalance,
      DrivenThreeStateMarkovReadout.SameProtocolStateDetailedBalanceAt,
      DrivenThreeStateMarkovReadout.transitionProbabilityAt,
      DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
      DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
      DrivenThreeStateMarkovReadout.energyAt,
      circulatingDrivenMarkovReadout] at inconsistent

theorem microscopic_reversibility_also_allows_equilibrium_detailed_balance :
    balancedDrivenMarkovReadout.PhysicalForwardReverseMarkovProcessAt ∧
      balancedDrivenMarkovReadout.SameProtocolStateDetailedBalanceAt ∧
        balancedDrivenMarkovReadout.selectedClockwisePopulationCurrent = 0 := by
  constructor
  · constructor
    · norm_num [balancedDrivenMarkovReadout, circulatingDrivenMarkovReadout]
    constructor
    · rfl
    constructor
    · intro initial final
      cases initial <;> cases final <;>
        norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
          DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
          DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
          DrivenThreeStateMarkovReadout.stayProbabilityAt,
          balancedDrivenMarkovReadout, circulatingDrivenMarkovReadout]
    constructor
    · intro initial
      cases initial <;>
        norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
          DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
          DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
          DrivenThreeStateMarkovReadout.stayProbabilityAt,
          balancedDrivenMarkovReadout, circulatingDrivenMarkovReadout] <;> rfl
    constructor
    · intro initial final
      cases initial <;> cases final <;>
        norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
          DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
          DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
          DrivenThreeStateMarkovReadout.stayProbabilityAt,
          balancedDrivenMarkovReadout, circulatingDrivenMarkovReadout]
    constructor
    · intro initial
      cases initial <;>
        norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
          DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
          DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
          DrivenThreeStateMarkovReadout.stayProbabilityAt,
          balancedDrivenMarkovReadout, circulatingDrivenMarkovReadout] <;> rfl
    constructor
    · norm_num [DrivenThreeStateMarkovReadout.PositiveNormalizedPopulationAt,
        balancedDrivenMarkovReadout, circulatingDrivenMarkovReadout]
      rfl
    constructor
    · intro final
      cases final <;>
        norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
          DrivenThreeStateMarkovReadout.populationAt,
          DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
          DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
          DrivenThreeStateMarkovReadout.stayProbabilityAt,
          balancedDrivenMarkovReadout, circulatingDrivenMarkovReadout]
    constructor
    · intro final
      cases final <;>
        norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
          DrivenThreeStateMarkovReadout.populationAt,
          DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
          DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
          DrivenThreeStateMarkovReadout.stayProbabilityAt,
          balancedDrivenMarkovReadout, circulatingDrivenMarkovReadout]
    · intro initial final
      cases initial <;> cases final <;>
        norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
          DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
          DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
          DrivenThreeStateMarkovReadout.stayProbabilityAt,
          balancedDrivenMarkovReadout, circulatingDrivenMarkovReadout]
  constructor
  · intro initial final
    cases initial <;> cases final <;>
      norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
        DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.energyAt,
        DrivenThreeStateMarkovReadout.stayProbabilityAt,
        balancedDrivenMarkovReadout, circulatingDrivenMarkovReadout]
  · norm_num [DrivenThreeStateMarkovReadout.selectedClockwisePopulationCurrent,
      DrivenThreeStateMarkovReadout.transitionProbabilityAt,
      DrivenThreeStateMarkovReadout.populationAt,
      DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
      DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
      balancedDrivenMarkovReadout, circulatingDrivenMarkovReadout]

theorem reversible_path_weights_do_not_supply_markov_normalization :
    unnormalizedDrivenMarkovReadout.MicroscopicPathReversibilityAt ∧
      unnormalizedDrivenMarkovReadout.StrictlyPositiveKernelAt .forward ∧
        ¬unnormalizedDrivenMarkovReadout.NormalizedKernelAt .forward := by
  constructor
  · intro initial final
    cases initial <;> cases final <;>
      norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
        DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.stayProbabilityAt,
        unnormalizedDrivenMarkovReadout, circulatingDrivenMarkovReadout]
  constructor
  · intro initial final
    cases initial <;> cases final <;>
      norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
        DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.stayProbabilityAt,
        unnormalizedDrivenMarkovReadout, circulatingDrivenMarkovReadout]
  · intro normalized
    have row := normalized .left
    norm_num [DrivenThreeStateMarkovReadout.NormalizedKernelAt,
      DrivenThreeStateMarkovReadout.transitionProbabilityAt,
      DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
      DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
      DrivenThreeStateMarkovReadout.stayProbabilityAt,
      unnormalizedDrivenMarkovReadout, circulatingDrivenMarkovReadout] at row
    have larger : (1 : Real) < 1 + 1 / 6 := by norm_num
    exact (ne_of_gt larger) row

theorem normalized_reverse_kernel_does_not_supply_positive_path_support :
    missingReverseSupportMarkovReadout.NormalizedKernelAt .reverse ∧
      ¬missingReverseSupportMarkovReadout.StrictlyPositiveKernelAt .reverse ∧
        ¬missingReverseSupportMarkovReadout.MicroscopicPathReversibilityAt := by
  constructor
  · intro initial
    cases initial <;>
      norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
        DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.stayProbabilityAt,
        missingReverseSupportMarkovReadout, circulatingDrivenMarkovReadout] <;> rfl
  constructor
  · intro positive
    have impossible := positive .right .left
    norm_num [DrivenThreeStateMarkovReadout.StrictlyPositiveKernelAt,
      DrivenThreeStateMarkovReadout.transitionProbabilityAt,
      DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
      missingReverseSupportMarkovReadout,
      circulatingDrivenMarkovReadout] at impossible
  · intro reversible
    have impossible := reversible .left .right
    norm_num [DrivenThreeStateMarkovReadout.MicroscopicPathReversibilityAt,
      DrivenThreeStateMarkovReadout.transitionProbabilityAt,
      DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
      DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
      missingReverseSupportMarkovReadout,
      circulatingDrivenMarkovReadout] at impossible

theorem same_protocol_substitution_destroys_reversed_path_microreversibility :
    sameProtocolSubstitutedMarkovReadout.NormalizedKernelAt .forward ∧
      sameProtocolSubstitutedMarkovReadout.NormalizedKernelAt .reverse ∧
        ¬sameProtocolSubstitutedMarkovReadout.MicroscopicPathReversibilityAt := by
  constructor
  · intro initial
    cases initial <;>
      norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
        DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.stayProbabilityAt,
        sameProtocolSubstitutedMarkovReadout,
        circulatingDrivenMarkovReadout] <;> rfl
  constructor
  · intro initial
    cases initial <;>
      norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
        DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.stayProbabilityAt,
        sameProtocolSubstitutedMarkovReadout,
        circulatingDrivenMarkovReadout] <;> rfl
  · intro reversible
    have impossible := reversible .left .right
    norm_num [DrivenThreeStateMarkovReadout.MicroscopicPathReversibilityAt,
      DrivenThreeStateMarkovReadout.transitionProbabilityAt,
      DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
      DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
      sameProtocolSubstitutedMarkovReadout,
      circulatingDrivenMarkovReadout] at impossible

theorem normalized_state_populations_do_not_supply_stationarity :
    nonstationaryDrivenMarkovReadout.PositiveNormalizedPopulationAt ∧
      nonstationaryDrivenMarkovReadout.StrictlyPositiveKernelAt .forward ∧
        nonstationaryDrivenMarkovReadout.NormalizedKernelAt .forward ∧
          ¬nonstationaryDrivenMarkovReadout.StationaryPopulationAt .forward := by
  constructor
  · norm_num [DrivenThreeStateMarkovReadout.PositiveNormalizedPopulationAt,
      nonstationaryDrivenMarkovReadout, circulatingDrivenMarkovReadout]
    rfl
  constructor
  · intro initial final
    cases initial <;> cases final <;>
      norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
        DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.stayProbabilityAt,
        nonstationaryDrivenMarkovReadout, circulatingDrivenMarkovReadout]
  constructor
  · intro initial
    cases initial <;>
      norm_num [DrivenThreeStateMarkovReadout.transitionProbabilityAt,
        DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
        DrivenThreeStateMarkovReadout.stayProbabilityAt,
        nonstationaryDrivenMarkovReadout, circulatingDrivenMarkovReadout] <;> rfl
  · intro stationary
    have impossible := stationary .left
    norm_num [DrivenThreeStateMarkovReadout.StationaryPopulationAt,
      DrivenThreeStateMarkovReadout.transitionProbabilityAt,
      DrivenThreeStateMarkovReadout.populationAt,
      DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
      DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
      DrivenThreeStateMarkovReadout.stayProbabilityAt,
      nonstationaryDrivenMarkovReadout,
      circulatingDrivenMarkovReadout] at impossible

theorem stationary_probability_current_does_not_supply_state_detailed_balance :
    circulatingDrivenMarkovReadout.PositiveNormalizedPopulationAt ∧
      circulatingDrivenMarkovReadout.StationaryPopulationAt .forward ∧
        0 < circulatingDrivenMarkovReadout.selectedClockwisePopulationCurrent ∧
          ¬stateDetailedBalance := by
  exact ⟨circulating_driven_markov_process_is_physically_nonvacuous.2.2.2.2.2.2.1,
    circulating_driven_markov_process_is_physically_nonvacuous.2.2.2.2.2.2.2.1,
    circulating_driven_markov_process_retains_nonzero_probability_current.2.2.1,
    path_microscopic_reversibility_does_not_supply_state_detailed_balance.2⟩

def collapsedReverseTestPath : TestPath → TestPath
  | .forward => .reverse
  | .reverse => .reverse

def reverseTestProtocol : TestProtocol → TestProtocol
  | .forward => .reverse
  | .reverse => .forward

def testProtocolPathWeight : TestProtocol → TestPath → Real
  | .forward, .forward => 1
  | .forward, .reverse => 1 / 2
  | .reverse, .forward => 1 / 2
  | .reverse, .reverse => 1

def allTestPathsAdmissible (protocol : TestProtocol) (path : TestPath) :
    Prop :=
  0 < testProtocolPathWeight protocol path

/--
With zero bath-entropy change, equation (2) reduces to equality of the
forward path weight and the weight assigned to its designated reverse.
-/
def collapsedMicroscopicPathRelation : Prop :=
  ∀ path,
    pathTransitionProbability path =
      Real.exp 0 *
        pathTransitionProbability (collapsedReverseTestPath path)

def collapsedReversalTransport : Prop :=
  (∀ path,
      allTestPathsAdmissible .forward path →
        allTestPathsAdmissible
          (reverseTestProtocol .forward) (collapsedReverseTestPath path)) ∧
    (∀ path,
      allTestPathsAdmissible (reverseTestProtocol .forward) path →
        allTestPathsAdmissible
          (reverseTestProtocol (reverseTestProtocol .forward))
          (collapsedReverseTestPath path)) ∧
      reverseTestProtocol (reverseTestProtocol .forward) = .forward ∧
      ∀ path,
        collapsedReverseTestPath (collapsedReverseTestPath path) = path

theorem microscopic_reversibility_does_not_supply_reversal_transport :
    collapsedMicroscopicPathRelation ∧ ¬collapsedReversalTransport := by
  constructor
  · intro path
    cases path <;> norm_num [pathTransitionProbability,
      collapsedReverseTestPath]
  · intro transport
    have involution := transport.2.2.2 .forward
    cases involution

inductive TestProduction where
  | positive
  | negative
deriving DecidableEq

def productionValue : TestProduction → Real
  | .positive => 1
  | .negative => -1

def twoPointDensity : TestProduction → Real
  | .positive => Real.exp 1 / (1 + Real.exp 1)
  | .negative => 1 / (1 + Real.exp 1)

def oppositeProduction : TestProduction → TestProduction
  | .positive => .negative
  | .negative => .positive

def exactTwoPointFluctuationRelation : Prop :=
  ∀ production,
    twoPointDensity production =
      Real.exp (productionValue production) *
        twoPointDensity (oppositeProduction production)

theorem exact_fluctuation_relation_allows_negative_entropy_production :
    exactTwoPointFluctuationRelation ∧
      0 < twoPointDensity .negative := by
  constructor
  · intro production
    cases production
    · simp only [twoPointDensity, productionValue, oppositeProduction]
      field_simp [Real.exp_ne_zero]
    · rw [show productionValue .negative = (-1 : Real) by rfl]
      rw [Real.exp_neg]
      simp only [twoPointDensity, oppositeProduction]
      field_simp [Real.exp_ne_zero]
  · exact div_pos zero_lt_one (by positivity)

def unitExponentialAverage : Real := 1

/--
A bare summary deliberately omits the average/mean identification and Jensen
bridge. It witnesses why equation (1) alone is not yet the mean second law.
-/
structure BareEntropySummary where
  exponentialAverage : Real
  meanProduction : Real

def BareEntropyIdentity (summary : BareEntropySummary) : Prop :=
  summary.exponentialAverage = 1

def BareMeanEntropySecondLaw (summary : BareEntropySummary) : Prop :=
  0 ≤ summary.meanProduction

def identityWithUnrelatedNegativeMean : BareEntropySummary :=
  { exponentialAverage := 1
    meanProduction := -1 }

theorem bare_entropy_identity_does_not_supply_mean_second_law :
    BareEntropyIdentity identityWithUnrelatedNegativeMean ∧
      ¬BareMeanEntropySecondLaw identityWithUnrelatedNegativeMean := by
  constructor
  · rfl
  · norm_num [BareMeanEntropySecondLaw, identityWithUnrelatedNegativeMean]

def mismatchedForwardDensity (production : TestProduction) : Real :=
  match production with
  | .positive => 1
  | .negative => 0

def mismatchedReverseDensity (production : TestProduction) : Real :=
  match production with
  | .positive => 0
  | .negative => 1

def PointwiseTestFluctuationRelation : Prop :=
  ∀ production,
    mismatchedForwardDensity production =
      Real.exp (productionValue production) *
        mismatchedReverseDensity (oppositeProduction production)

theorem exponential_identity_does_not_reconstruct_pointwise_fluctuation_relation :
    unitExponentialAverage = 1 ∧
      ¬PointwiseTestFluctuationRelation := by
  constructor
  · rfl
  · intro relation
    have impossible := relation .positive
    have growth : 1 < Real.exp 1 :=
      Real.one_lt_exp_iff.mpr (by norm_num)
    norm_num [mismatchedForwardDensity, mismatchedReverseDensity,
      oppositeProduction, productionValue] at impossible
    linarith

def finiteTimeEntropyProduction : Real := 1
def finiteTimeHeatContribution : Real := 0

def EntropyEqualsNegativeHeat : Prop :=
  finiteTimeEntropyProduction = -finiteTimeHeatContribution

theorem exact_entropy_statement_does_not_justify_finite_time_heat_replacement :
    finiteTimeEntropyProduction = 1 ∧
      ¬EntropyEqualsNegativeHeat := by
  constructor
  · rfl
  · norm_num [EntropyEqualsNegativeHeat, finiteTimeEntropyProduction,
      finiteTimeHeatContribution]

def forwardSteadyDensity : TestProduction → Nat
  | .positive => 1
  | .negative => 0

def reverseSteadyDensity : TestProduction → Nat
  | .positive => 0
  | .negative => 1

def ForwardReverseSteadyDensitiesCoincide : Prop :=
  ∀ production,
    forwardSteadyDensity production = reverseSteadyDensity production

def selectedPeriodicDriving (time : Real) : Real :=
  Real.cos time

def SelectedTimeSymmetricPeriodicDriving : Prop :=
  (∀ time, selectedPeriodicDriving (-time) = selectedPeriodicDriving time) ∧
    (∀ time,
      selectedPeriodicDriving (time + 2 * Real.pi) =
        selectedPeriodicDriving time)

theorem time_symmetric_driving_label_does_not_supply_steady_state_invariance :
    SelectedTimeSymmetricPeriodicDriving ∧
      ¬ForwardReverseSteadyDensitiesCoincide := by
  constructor
  · constructor
    · intro time
      exact Real.cos_neg time
    · intro time
      exact Real.cos_add_two_pi time
  · intro coincide
    have impossible := coincide .positive
    cases impossible

end Countermodels

def MicroscopicPathStateBalanceDistinctionAt
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  framework.MicroscopicReversibilityEquation protocol ∧
    Countermodels.DrivenThreeStateMarkovReadout.PhysicalForwardReverseMarkovProcessAt
          Countermodels.circulatingDrivenMarkovReadout ∧
      0 < Countermodels.DrivenThreeStateMarkovReadout.selectedClockwisePopulationCurrent
            Countermodels.circulatingDrivenMarkovReadout ∧
        ¬Countermodels.stateDetailedBalance ∧
          Countermodels.DrivenThreeStateMarkovReadout.PhysicalForwardReverseMarkovProcessAt
                Countermodels.balancedDrivenMarkovReadout ∧
            Countermodels.DrivenThreeStateMarkovReadout.SameProtocolStateDetailedBalanceAt
                Countermodels.balancedDrivenMarkovReadout

theorem microscopic_reversibility_retains_physical_state_balance_independence
    (framework : FluctuationFramework State Path Protocol Ensemble)
    (protocol : Protocol)
    (microscopic :
      framework.MicroscopicReversibilityEquation protocol) :
    framework.MicroscopicPathStateBalanceDistinctionAt protocol := by
  exact ⟨microscopic,
    Countermodels.circulating_driven_markov_process_is_physically_nonvacuous,
    Countermodels.circulating_driven_markov_process_retains_nonzero_probability_current
      |>.2.2.1,
    Countermodels.path_microscopic_reversibility_does_not_supply_state_detailed_balance.2,
    Countermodels.microscopic_reversibility_also_allows_equilibrium_detailed_balance.1,
    Countermodels.microscopic_reversibility_also_allows_equilibrium_detailed_balance
      |>.2.1⟩

open PhysicsLogic.Framework.NonequilibriumWorkIdentityContext.Countermodels in
theorem paper_markov_witness_realizes_shared_crooks_source_specific_transition_physics :
    Countermodels.DrivenThreeStateMarkovReadout.PhysicalForwardReverseMarkovProcessAt
          Countermodels.circulatingDrivenMarkovReadout ∧
      PhysicalCrooksEquilibriumForwardReverseAt
          physicalCrooksEquilibriumWorkReadout ∧
        Countermodels.circulatingDrivenMarkovReadout.forwardClockwiseProbability =
            physicalCrooksEquilibriumWorkReadout.forwardClockwiseStateTransitionProbability ∧
          Countermodels.circulatingDrivenMarkovReadout.forwardCounterclockwiseProbability =
                physicalCrooksEquilibriumWorkReadout.forwardCounterclockwiseStateTransitionProbability ∧
            Countermodels.DrivenThreeStateMarkovReadout.selectedClockwisePopulationCurrent
                  Countermodels.circulatingDrivenMarkovReadout =
                  physicalCrooksSelectedClockwiseProbabilityCurrent
                    physicalCrooksEquilibriumWorkReadout ∧
              ¬PhysicalCrooksSameProtocolStateDetailedBalanceAt
                  physicalCrooksEquilibriumWorkReadout ∧
                PhysicalCrooksEquilibriumForwardReverseAt
                  physicalCrooksBalancedDetailedBalanceControl := by
  refine ⟨Countermodels.circulating_driven_markov_process_is_physically_nonvacuous,
    physical_crooks_equilibrium_fluctuation_and_work_are_nonvacuous,
    ?_, ?_, ?_, ?_,
    physical_crooks_balanced_forward_reverse_process_is_nonvacuous⟩
  · rfl
  · rfl
  · norm_num [Countermodels.DrivenThreeStateMarkovReadout.selectedClockwisePopulationCurrent,
      Countermodels.DrivenThreeStateMarkovReadout.transitionProbabilityAt,
      Countermodels.DrivenThreeStateMarkovReadout.populationAt,
      Countermodels.DrivenThreeStateMarkovReadout.clockwiseProbabilityAt,
      Countermodels.DrivenThreeStateMarkovReadout.counterclockwiseProbabilityAt,
      Countermodels.circulatingDrivenMarkovReadout,
      physicalCrooksSelectedClockwiseProbabilityCurrent,
      physicalCrooksEquilibriumWorkReadout,
      physicalJarzynskiIsolatedWorkReadout]
  · exact
      crooks_driven_path_reversal_retains_normalized_stationary_circulation
        |>.2.2.2.2.2.2.2.2


/-! ## Finite time-even work windows

The finite-state canonical weights and active driving interval are described
in the original equations (canonical) and (OmegaWork), and in Figure 1.
The reverse experiment is freshly prepared at the final Hamiltonian's
canonical law. No equality with the actual forward terminal law is asserted.
The entropy-production theorem with relaxed endpoints remains separate.
-/

section FiniteWorkWindow

open PhysicsLogic.Framework

variable [Fintype State] [Nonempty State] {steps : Nat}

def FiniteWorkWindowRepresentationAt
    (framework : FluctuationFramework State (FiniteDrivenWork.History State steps) Protocol Ensemble)
    (protocol : Protocol) (data : FiniteDrivenWork.Data State steps) (rows : data.StochasticStepsAt) : Prop :=
  framework.beta = data.beta ∧
    framework.initialState = (fun history => history 0) ∧
      framework.reversePath = FiniteDrivenWork.Data.reverseHistory ∧
        framework.initialDensity protocol = (data.canonicalAt 0).probability ∧
          framework.initialDensity (framework.reverseProtocol protocol) =
            (data.canonicalAt (Fin.last steps)).probability ∧
            framework.pathProbability protocol = data.conditionalWeight ∧
              framework.pathProbability (framework.reverseProtocol protocol) = data.reverse.conditionalWeight ∧
                framework.workOnSystem protocol = data.work ∧
                  framework.workOnSystem (framework.reverseProtocol protocol) = data.reverse.work ∧
                    framework.pathEnsemble protocol = data.ensemble rows ∧
                      framework.freeEnergy (framework.initialEnsemble protocol) = (data.canonicalAt 0).freeEnergy ∧
                        framework.freeEnergy (framework.finalEnsemble protocol) =
                          (data.canonicalAt (Fin.last steps)).freeEnergy ∧
                          framework.finalState = (fun history => history (Fin.last steps)) ∧
                            framework.reverseState = id

/-- Work-window path weights use canonical reference free energies, not a
silently substituted actual nonequilibrium endpoint entropy. -/
def FiniteWindowWorkRatioEquation
    (framework : FluctuationFramework State (FiniteDrivenWork.History State steps) Protocol Ensemble)
    (protocol : Protocol) : Prop :=
  ∀ history, framework.jointPathWeight protocol history =
    Real.exp (framework.beta * (framework.workOnSystem protocol history - framework.FreeEnergyDifference protocol)) *
      framework.jointPathWeight (framework.reverseProtocol protocol) (framework.reversePath history)

theorem actual_finite_schedule_derives_the_paper_work_window_ratio
    (framework : FluctuationFramework State (FiniteDrivenWork.History State steps) Protocol Ensemble)
    (protocol : Protocol) (data : FiniteDrivenWork.Data State steps) (rows : data.StochasticStepsAt)
    (balance : data.DetailedBalanceStepsAt) (separated : data.SeparatedControlAndHeatAt)
    (positiveBeta : 0 < data.beta)
    (representation : framework.FiniteWorkWindowRepresentationAt protocol data rows) :
    data.NonvacuousFiniteReverseWorkAt ∧ framework.FiniteWindowWorkRatioEquation protocol := by
  refine ⟨data.actual_canonical_schedules_realize_nonvacuous_forward_reverse_work
    positiveBeta rows balance separated, ?_⟩
  rcases representation with
    ⟨beta, initialState, reversal, initialDensity, reverseDensity, conditional, reverseConditional,
      work, _reverseWork, _ensemble, initialFreeEnergy, finalFreeEnergy, _finalState, _stateReversal⟩
  intro history
  unfold jointPathWeight FreeEnergyDifference
  rw [beta, initialState, reversal, initialDensity, reverseDensity, conditional, reverseConditional,
    work, initialFreeEnergy, finalFreeEnergy]
  simpa only [FiniteDrivenWork.Data.pathWeight, FiniteDrivenWork.Data.freeEnergyDifference,
    FiniteDrivenWork.Data.reverse, FiniteDrivenWork.Data.canonicalAt,
    FiniteDrivenWork.Data.reverseHistory, Fin.rev_zero] using
    data.canonical_preparations_and_detailed_balance_derive_path_work_ratio
      balance (ne_of_gt positiveBeta) history

theorem actual_finite_schedule_reverses_work_on_positive_weight_paths
    (framework : FluctuationFramework State (FiniteDrivenWork.History State steps) Protocol Ensemble)
    (protocol : Protocol) (data : FiniteDrivenWork.Data State steps) (rows : data.StochasticStepsAt)
    (separated : data.SeparatedControlAndHeatAt)
    (representation : framework.FiniteWorkWindowRepresentationAt protocol data rows)
    (history : FiniteDrivenWork.History State steps) (positive : 0 < data.pathWeight history) :
    framework.workOnSystem (framework.reverseProtocol protocol) (framework.reversePath history) =
      -framework.workOnSystem protocol history := by
  rcases representation with
    ⟨_beta, _initial, reversal, _density, _reverseDensity, _conditional, _reverseConditional,
      work, reverseWork, _ensemble, _initialFreeEnergy, _finalFreeEnergy, _finalState, _stateReversal⟩
  rw [reversal, work, reverseWork]
  exact data.separated_control_and_heat_make_actual_work_odd_under_reversal separated history
    (data.positive_path_weight_supplies_actual_supported_transitions rows history positive)

theorem actual_finite_protocol_derives_the_paper_nonequilibrium_work_relation
    (framework : FluctuationFramework State (FiniteDrivenWork.History State steps) Protocol Ensemble)
    (protocol : Protocol) (data : FiniteDrivenWork.Data State steps) (rows : data.StochasticStepsAt)
    (preserving : data.GibbsPreservingStepsAt) (positiveBeta : 0 < data.beta)
    (representation : framework.FiniteWorkWindowRepresentationAt protocol data rows)
    (average : framework.WorkExponentialAverageDefinition protocol) :
    data.NonvacuousFiniteDrivenWorkAt ∧ framework.NonequilibriumWorkRelation protocol := by
  refine ⟨data.canonical_preparation_and_actual_updates_realize_nonvacuous_driven_work
    preserving positiveBeta, ?_⟩
  rcases representation with
    ⟨beta, _initial, _reversal, _density, _reverseDensity, _conditional, _reverseConditional,
      work, _reverseWork, ensemble, initialFreeEnergy, finalFreeEnergy, _finalState, _stateReversal⟩
  unfold NonequilibriumWorkRelation
  rw [average]
  unfold pathAverage FreeEnergyDifference
  rw [beta, work, ensemble, initialFreeEnergy, finalFreeEnergy]
  exact data.gibbs_preserving_driving_derives_exponential_work_identity preserving (ne_of_gt positiveBeta)


theorem finite_time_even_work_window_derives_actual_endpoint_reversal
    (framework : FluctuationFramework State (FiniteDrivenWork.History State steps) Protocol Ensemble)
    (protocol : Protocol) (data : FiniteDrivenWork.Data State steps) (rows : data.StochasticStepsAt)
    (representation : framework.FiniteWorkWindowRepresentationAt protocol data rows) :
    framework.PathEndpointReversalAt protocol ∧ Function.Involutive framework.reversePath := by
  rcases representation with
    ⟨_beta, initialState, reversal, _density, _reverseDensity, _conditional, _reverseConditional,
      _work, _reverseWork, _ensemble, _initialFreeEnergy, _finalFreeEnergy, finalState, stateReversal⟩
  constructor
  · intro history _admissible
    rw [initialState, finalState, reversal, stateReversal]
    simp only [FiniteDrivenWork.Data.reverseHistory, Fin.rev_zero, Fin.rev_last, id_eq, and_self]
  · intro history
    rw [reversal]
    exact FiniteDrivenWork.Data.reversing_a_time_even_history_twice_recovers_it history

end FiniteWorkWindow

end FluctuationFramework

end PhysicsLogic.Papers.Crooks1999
