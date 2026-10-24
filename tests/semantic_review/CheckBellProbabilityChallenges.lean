import BellProbabilityChallenges

set_option autoImplicit false
noncomputable section
open MeasureTheory PhysicsLogic.Papers.Bell1964
open PhysicsLogic.Papers.Bell1964.BellFramework
open PhysicsLogic.Papers.Bell1964.CommonProbabilityLaw
open BellProbabilityChallenges

example : (fun outcome => match outcome with | .plus => (1 : Real) | .minus => -1) =
    outcomeValue realCorrelationOrder := singleSpinOutcomeValue_preserves_generic_encoding

universe u v
variable {S : Type u} {H : Type v} [MeasurableSpace H] (data : CommonProbabilityLaw S H)

example (hn : data.Normalized) (hm : data.MeasurableResponses) (s : S) :
    data.correlation s s = -1 ↔ ∀ᵐ h ∂data.distribution,
      singleSpinOutcomeValue (data.responses.left s h) =
        -singleSpinOutcomeValue (data.responses.right s h) :=
  data.equal_setting_correlation_iff_opposite_ae hn hm s
example (a b : S) (h : data.OppositeAlmostEverywhereAt b) :
    data.correlation a b = -(∫ h, singleSpinOutcomeValue (data.responses.left a h) *
      singleSpinOutcomeValue (data.responses.left b h) ∂data.distribution) :=
  data.correlation_eq_single_response_integral a b h
example (hn : data.Normalized) (hm : data.MeasurableResponses) (ha : data.PerfectAnticorrelation) :
    ∀ a b c, |data.correlation a b - data.correlation a c| ≤ 1 + data.correlation b c :=
  data.common_probability_law_satisfies_bell_inequality hn hm ha
example (corr : S → S → Real) :
    (∀ a b c, |corr a b - corr a c| ≤ 1 + corr b c) ↔
      SatisfiesBell1964Inequality realCorrelationOrder corr := Iff.rfl
example (data : CommonProbabilityLaw UnitSetting H) (hn : data.Normalized) (hm : data.MeasurableResponses) :
    ¬(∀ a b, data.correlation a b = -(a.val.dot b.val)) :=
  data.no_common_probability_law_reproduces_singlet hn hm
example (data : CommonProbabilityLaw UnitSetting H) (hn : data.Normalized) (hm : data.MeasurableResponses) :
    ¬(∀ a b, data.correlation a b = FiniteSpinPair.correlation
      PhysicsLogic.Framework.FiniteQuantumState.singlet a.val b.val) :=
  data.no_common_probability_law_reproduces_actual_singlet_density_matrix hn hm

example : ∀ s, ∀ᵐ h ∂intervalLaw.distribution,
    singleSpinOutcomeValue (intervalLaw.responses.left s h) =
      -singleSpinOutcomeValue (intervalLaw.responses.right s h) :=
  every_fixed_setting_has_opposite_responses_ae
example : ¬(∀ᵐ h ∂intervalLaw.distribution, ∀ s,
    singleSpinOutcomeValue (intervalLaw.responses.left s h) =
      -singleSpinOutcomeValue (intervalLaw.responses.right s h)) :=
  no_single_null_set_works_for_all_settings
example : intervalLaw.Normalized ∧ intervalLaw.MeasurableResponses ∧
    (∀ s, intervalLaw.correlation s s = -1) ∧
    (∀ a b c, |intervalLaw.correlation a b - intervalLaw.correlation a c| ≤
      1 + intervalLaw.correlation b c) := null_set_order_preserves_the_bell_bound
example : ∀ a b, (contextLaw a b).Normalized ∧ (contextLaw a b).MeasurableResponses ∧
    (∀ s, (contextLaw a b).correlation s s = -1) ∧
    (contextLaw a b).responses = (contextLaw 0 0).responses :=
  each_context_retains_normalization_locality_and_anticorrelation
example : contextCorrelation 0 1 = -1 ∧ contextCorrelation 0 2 = 1 ∧ contextCorrelation 1 2 = -1 ∧
    1 + contextCorrelation 1 2 < |contextCorrelation 0 1 - contextCorrelation 0 2| :=
  context_dependent_laws_violate_the_bell_bound

example : continuousReadoutLaw Set.univ = 1 ∧
    (AEStronglyMeasurable continuousLeftA continuousReadoutLaw ∧
      AEStronglyMeasurable continuousLeftB continuousReadoutLaw ∧
      AEStronglyMeasurable continuousLeftC continuousReadoutLaw ∧
      AEStronglyMeasurable continuousRightB continuousReadoutLaw ∧
      AEStronglyMeasurable continuousRightC continuousReadoutLaw) ∧
    ((∫ h, continuousLeftB h * continuousRightB h ∂continuousReadoutLaw) = -1 ∧
      (∫ h, continuousLeftC h * continuousRightC h ∂continuousReadoutLaw) = -1 ∧
      (∫ h, continuousLeftA h * continuousRightB h ∂continuousReadoutLaw) = -(Real.sqrt 2 / 2) ∧
      (∫ h, continuousLeftA h * continuousRightC h ∂continuousReadoutLaw) = 0 ∧
      (∫ h, continuousLeftB h * continuousRightC h ∂continuousReadoutLaw) = -(Real.sqrt 2 / 2)) :=
  continuous_readouts_match_all_five_correlations
example : ¬(∀ h, (continuousLeftA h = 1 ∨ continuousLeftA h = -1) ∧
    (continuousLeftB h = 1 ∨ continuousLeftB h = -1) ∧
    (continuousLeftC h = 1 ∨ continuousLeftC h = -1) ∧
    (continuousRightB h = 1 ∨ continuousRightB h = -1) ∧
    (continuousRightC h = 1 ∨ continuousRightC h = -1)) :=
  continuous_readouts_are_not_binary_spin_measurements

example : intervalLaw.distribution Set.univ = 1 ∧ ∀ a b,
    AEStronglyMeasurable
      (fun state => singleSpinOutcomeValue (biasedSingletResponses.left a b state))
      intervalLaw.distribution ∧
    AEStronglyMeasurable
      (fun state => singleSpinOutcomeValue (biasedSingletResponses.right a b state))
      intervalLaw.distribution ∧
    ∀ state,
      (singleSpinOutcomeValue (biasedSingletResponses.left a b state) = 1 ∨
        singleSpinOutcomeValue (biasedSingletResponses.left a b state) = -1) ∧
      (singleSpinOutcomeValue (biasedSingletResponses.right a b state) = 1 ∨
        singleSpinOutcomeValue (biasedSingletResponses.right a b state) = -1) :=
  biased_model_has_normalized_measurable_binary_readouts

example :
    (∀ a b, (∫ state,
      singleSpinOutcomeValue (biasedSingletResponses.left a b state) *
      singleSpinOutcomeValue (biasedSingletResponses.right a b state) ∂intervalLaw.distribution) =
        -a.val.dot b.val) ∧
    (∀ a b, (∫ state, singleSpinOutcomeValue (biasedSingletResponses.left a b state)
      ∂intervalLaw.distribution) = 1) ∧
    ¬∀ a b, ∀ r s : Real, (r = 1 ∨ r = -1) → (s = 1 ∨ s = -1) →
      intervalLaw.distribution.real {state |
        singleSpinOutcomeValue (biasedSingletResponses.left a b state) = r ∧
        singleSpinOutcomeValue (biasedSingletResponses.right a b state) = s} =
          (1 - r * s * a.val.dot b.val) / 4 :=
  all_singlet_correlations_do_not_supply_the_singlet_joint_law

example : ∃ a₁ a₂ b : UnitSetting, ∀ state ∈ Set.Ioo (0 : Real) 1,
    biasedSingletResponses.right a₁ b state ≠ biasedSingletResponses.right a₂ b state :=
  biased_model_depends_on_the_distant_setting

#print axioms biased_model_has_normalized_measurable_binary_readouts
#print axioms all_singlet_correlations_do_not_supply_the_singlet_joint_law
#print axioms biased_model_depends_on_the_distant_setting
