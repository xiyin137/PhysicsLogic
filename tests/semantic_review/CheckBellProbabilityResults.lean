import PhysicsLogic.Papers.Bell1964.CommonProbabilityLaw

set_option autoImplicit false
noncomputable section
open MeasureTheory PhysicsLogic.Papers.Bell1964
open PhysicsLogic.Papers.Bell1964.BellFramework
open PhysicsLogic.Papers.Bell1964.CommonProbabilityLaw
universe u v
variable {S : Type u} {H : Type v} [MeasurableSpace H] (data : CommonProbabilityLaw S H)

example (hn : data.Normalized) (hm : data.MeasurableResponses) (s : S) :
    data.correlation s s = -1 ↔ ∀ᵐ h ∂data.distribution,
      singleSpinOutcomeValue (data.responses.left s h) =
        -singleSpinOutcomeValue (data.responses.right s h) :=
  data.equal_setting_correlation_iff_opposite_ae hn hm s
example (a b : S) (h : data.OppositeAlmostEverywhereAt b) :
    data.correlation a b = -(∫ h,
      singleSpinOutcomeValue (data.responses.left a h) *
        singleSpinOutcomeValue (data.responses.left b h) ∂data.distribution) :=
  data.correlation_eq_single_response_integral a b h
example (hn : data.Normalized) (hm : data.MeasurableResponses) (ha : data.PerfectAnticorrelation) :
    ∀ a b c, |data.correlation a b - data.correlation a c| ≤ 1 + data.correlation b c :=
  data.common_probability_law_satisfies_bell_inequality hn hm ha
example (corr : S → S → Real) :
    (∀ a b c, |corr a b - corr a c| ≤ 1 + corr b c) ↔
      SatisfiesBell1964Inequality realCorrelationOrder corr := Iff.rfl
example (hn : data.Normalized) (hm : data.MeasurableResponses) (ha : data.PerfectAnticorrelation) :
    SatisfiesBell1964Inequality realCorrelationOrder data.correlation :=
  data.common_probability_law_satisfies_bell_inequality hn hm ha
example (data : CommonProbabilityLaw UnitSetting H) (hn : data.Normalized) (hm : data.MeasurableResponses) :
    ¬(∀ a b, data.correlation a b = -(a.val.dot b.val)) :=
  data.no_common_probability_law_reproduces_singlet hn hm
example (data : CommonProbabilityLaw UnitSetting H) (hn : data.Normalized) (hm : data.MeasurableResponses) :
    ¬(∀ a b, data.correlation a b = FiniteSpinPair.correlation
      PhysicsLogic.Framework.FiniteQuantumState.singlet a.val b.val) :=
  data.no_common_probability_law_reproduces_actual_singlet_density_matrix hn hm

#print axioms CommonProbabilityLaw.equal_setting_correlation_iff_opposite_ae
#print axioms CommonProbabilityLaw.common_probability_law_satisfies_bell_inequality
#print axioms CommonProbabilityLaw.no_common_probability_law_reproduces_actual_singlet_density_matrix
