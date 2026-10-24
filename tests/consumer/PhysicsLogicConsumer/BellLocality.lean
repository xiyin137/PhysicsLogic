import PhysicsLogic.Framework.DeterministicLocalResponse
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

/-!
Bell 1964, equations (1)-(3) and (12)-(15). The finite hidden-state
specialization keeps one setting-independent normalized distribution,
dichotomic local responses, and perfect equal-setting anticorrelation.
The singlet correlation law is the separately specified quantum prediction;
the conclusion excludes this local representation, not every hidden-variable
theory and not operational no-signalling.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogicConsumer.BellLocality

open PhysicsLogic.Framework.DeterministicLocalResponse
open scoped BigOperators

variable {HiddenState : Type}

def spin (value : Bool) : Int := if value then 1 else -1

def responses (assignment : Fin 3 -> HiddenState -> Bool) :
    LocalResponses (Fin 3) HiddenState Int where
  left := fun setting hidden => spin (assignment setting hidden)
  right := fun setting hidden => -spin (assignment setting hidden)

def bipartite (assignment : Fin 3 -> HiddenState -> Bool) :
    BipartiteResponses (Fin 3) HiddenState Int where
  left := fun left _ hidden => (responses assignment).left left hidden
  right := fun _ right hidden => (responses assignment).right right hidden

theorem local_factorization (assignment : Fin 3 -> HiddenState -> Bool) :
    Factorizes (bipartite assignment) (responses assignment) := by
  intro left right hidden
  exact ⟨rfl, rfl⟩

theorem local_response_is_nonvacuous
    (assignment : Fin 3 -> HiddenState -> Bool) (hidden : HiddenState) :
    (deterministicLocalResponseCalculationModelAt
      (bipartite assignment) (responses assignment)).NonvacuousDeterministicLocalResponseAt := by
  exact established_response_exhibits_nonvacuous_local_factorization _ _
    (applicable_route_establishes_deterministic_local_response _ _
      ⟨⟨hidden⟩, 0, 1, by decide⟩ (local_factorization assignment))

theorem local_response_has_no_signalling_support
    (assignment : Fin 3 -> HiddenState -> Bool) (hidden : HiddenState) :
    (responsePossibility (bipartite assignment)).NoSignallingAt hidden := by
  exact established_response_has_no_signalling_support _ _
    (applicable_route_establishes_deterministic_local_response _ _
      ⟨⟨hidden⟩, 0, 1, by decide⟩ (local_factorization assignment)) hidden

def correlation [Fintype HiddenState] (distribution : PMF HiddenState)
    (assignment : Fin 3 -> HiddenState -> Bool) (left right : Fin 3) : Real :=
  ∑ hidden, (distribution hidden).toReal *
    (((responses assignment).left left hidden : Real) *
      ((responses assignment).right right hidden : Real))

theorem probability_weights_sum_one [Fintype HiddenState] (distribution : PMF HiddenState) :
    ∑ hidden, (distribution hidden).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun hidden _ => distribution.apply_ne_top hidden)]
  simpa only [tsum_fintype, ENNReal.toReal_one] using
    congrArg ENNReal.toReal distribution.tsum_coe

theorem pointwise_bell_identity (a b c : Bool) :
    |(spin a : Real) * (-spin b : Int) - (spin a : Real) * (-spin c : Int)| =
      1 + (spin b : Real) * (-spin c : Int) := by
  have integerIdentity :
      |spin a * (-spin b) - spin a * (-spin c)| = 1 + spin b * (-spin c) := by
    cases a <;> cases b <;> cases c <;> decide
  exact_mod_cast integerIdentity

theorem bell_three_setting_bound [Fintype HiddenState] (distribution : PMF HiddenState)
    (assignment : Fin 3 -> HiddenState -> Bool) (a b c : Fin 3) :
    |correlation distribution assignment a b - correlation distribution assignment a c| ≤
      1 + correlation distribution assignment b c := by
  unfold correlation
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ hidden, |(distribution hidden).toReal *
          (((responses assignment).left a hidden : Real) *
            ((responses assignment).right b hidden : Real)) -
        (distribution hidden).toReal *
          (((responses assignment).left a hidden : Real) *
            ((responses assignment).right c hidden : Real))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ hidden, (distribution hidden).toReal *
        (1 + ((responses assignment).left b hidden : Real) *
          ((responses assignment).right c hidden : Real)) := by
      apply Finset.sum_congr rfl
      intro hidden _
      rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact congrArg ((distribution hidden).toReal * ·)
        (pointwise_bell_identity (assignment a hidden) (assignment b hidden) (assignment c hidden))
    _ = _ := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, probability_weights_sum_one]

/-- Three genuine coplanar unit directions; the quantum input remains the
singlet law P(a,b) = -a.b. -/
def direction : Fin 3 -> Fin 2 -> Real :=
  ![![1, 0], ![1 / 2, Real.sqrt 3 / 2], ![-1 / 2, Real.sqrt 3 / 2]]

def singletCorrelation (left right : Fin 3) : Real :=
  -(dotProduct (direction left) (direction right))

theorem directions_are_unit (setting : Fin 3) :
    dotProduct (direction setting) (direction setting) = 1 := by
  have sqrtSquare : Real.sqrt 3 * Real.sqrt 3 = 3 :=
    Real.mul_self_sqrt (by norm_num)
  fin_cases setting <;> norm_num [direction, dotProduct, Fin.sum_univ_succ] <;>
    nlinarith

theorem singlet_three_correlations :
    singletCorrelation 0 1 = -1 / 2 ∧
      singletCorrelation 0 2 = 1 / 2 ∧ singletCorrelation 1 2 = -1 / 2 := by
  have sqrtSquare : Real.sqrt 3 * Real.sqrt 3 = 3 :=
    Real.mul_self_sqrt (by norm_num)
  have direction0 : direction 0 = ![1, 0] := rfl
  have direction1 : direction 1 = ![1 / 2, Real.sqrt 3 / 2] := rfl
  have direction2 : direction 2 = ![-1 / 2, Real.sqrt 3 / 2] := rfl
  refine ⟨?_, ?_, ?_⟩
  · norm_num [singletCorrelation, direction0, direction1, dotProduct, Fin.sum_univ_succ]
  · norm_num [singletCorrelation, direction0, direction2, dotProduct, Fin.sum_univ_succ]
  · norm_num [singletCorrelation, direction1, direction2, dotProduct, Fin.sum_univ_succ]
    nlinarith

theorem singlet_cannot_have_this_local_representation
    [Fintype HiddenState]
    (distribution : PMF HiddenState) (assignment : Fin 3 -> HiddenState -> Bool) :
    ¬(∀ left right, correlation distribution assignment left right =
      singletCorrelation left right) := by
  intro reproduces
  have bound := bell_three_setting_bound distribution assignment 0 1 2
  rw [reproduces, reproduces, reproduces, singlet_three_correlations.1,
    singlet_three_correlations.2.1, singlet_three_correlations.2.2] at bound
  norm_num at bound

theorem bell_source_logic [Fintype HiddenState]
    (distribution : PMF HiddenState) (assignment : Fin 3 -> HiddenState -> Bool)
    (hidden : HiddenState) :
    (∀ setting, dotProduct (direction setting) (direction setting) = 1) ∧
      (deterministicLocalResponseCalculationModelAt
        (bipartite assignment) (responses assignment)).NonvacuousDeterministicLocalResponseAt ∧
        (responsePossibility (bipartite assignment)).NoSignallingAt hidden ∧
          ¬(∀ left right, correlation distribution assignment left right =
            singletCorrelation left right) :=
  ⟨directions_are_unit, local_response_is_nonvacuous assignment hidden,
    local_response_has_no_signalling_support assignment hidden,
    singlet_cannot_have_this_local_representation distribution assignment⟩

namespace Averaging

/-!
Bell (1964), p. 196 (1)-(2), and CHSH (1969), p. 881, separate local
deterministic responses from their common setting-independent probability law.
The following finite diagnostic uses the same fair hidden bit for every
setting. It is not a singlet model or a Bell-inequality violation. Equal
operational marginals do not establish locality of the chosen response model;
indeed its complete joint law also has a different local realization.
-/

def outcomeLaw (model : BipartiteResponses Bool Bool Bool) (distribution : PMF Bool)
    (left right : Bool) : PMF (Bool × Bool) :=
  distribution.map fun hidden => (model.left left right hidden, model.right left right hidden)

def fairCoin : PMF Bool := PMF.bernoulli (1 / 2) (by norm_num)

def remotePermutation : BipartiteResponses Bool Bool Bool where
  left := fun _ right hidden => Bool.xor right hidden
  right := fun _ _ hidden => hidden

def localRealization : BipartiteResponses Bool Bool Bool where
  left := fun _ _ hidden => hidden
  right := fun _ right hidden => Bool.xor right hidden

theorem factorized_responses_have_local_probability_marginals
    (model : BipartiteResponses Bool Bool Bool) (localResponses : LocalResponses Bool Bool Bool)
    (factorizes : Factorizes model localResponses) (distribution : PMF Bool) (left right : Bool) :
    (outcomeLaw model distribution left right).map Prod.fst =
      distribution.map (localResponses.left left) ∧
    (outcomeLaw model distribution left right).map Prod.snd =
      distribution.map (localResponses.right right) := by
  constructor
  · rw [outcomeLaw, PMF.map_comp]
    apply congrArg (fun f : Bool → Bool => distribution.map f)
    funext hidden
    exact (factorizes left right hidden).1
  · rw [outcomeLaw, PMF.map_comp]
    apply congrArg (fun f : Bool → Bool => distribution.map f)
    funext hidden
    exact (factorizes left right hidden).2

theorem both_hidden_values_have_probability_one_half (hidden : Bool) :
    fairCoin hidden = (1 / 2 : ENNReal) ∧ 0 < fairCoin hidden := by
  cases hidden <;> norm_num [fairCoin, PMF.bernoulli_apply]

theorem every_hidden_state_violates_pointwise_no_signalling (hidden : Bool) :
    ¬(responsePossibility remotePermutation).NoSignallingAt hidden := by
  intro noSignal
  have same := ((deterministic_support_no_signalling_iff_remote_setting_independence
    remotePermutation hidden).mp noSignal).1 false false true
  cases hidden <;> simp [remotePermutation] at same

theorem the_remote_model_admits_no_local_response_factorization :
    ¬AdmitsLocalFactorization remotePermutation := by
  intro factorizes
  exact every_hidden_state_violates_pointwise_no_signalling false
    ((admits_local_factorization_iff_pointwise_no_signalling remotePermutation).mp factorizes false)

theorem the_joint_probability_table_is_the_actual_pushforward (left right first second : Bool) :
    outcomeLaw remotePermutation fairCoin left right (first, second) =
      if Bool.xor first second = right then (1 / 2 : ENNReal) else 0 := by
  cases left <;> cases right <;> cases first <;> cases second <;>
    norm_num [outcomeLaw, remotePermutation, PMF.map_apply, tsum_fintype,
      Fintype.sum_bool, fairCoin, PMF.bernoulli_apply]

theorem both_operational_marginals_are_the_same_fair_law (left right : Bool) :
    (outcomeLaw remotePermutation fairCoin left right).map Prod.fst = fairCoin ∧
    (outcomeLaw remotePermutation fairCoin left right).map Prod.snd = fairCoin := by
  constructor <;> ext outcome <;>
    cases left <;> cases right <;> cases outcome <;>
    norm_num [outcomeLaw, PMF.map_comp, remotePermutation, PMF.map_apply, tsum_fintype,
      Fintype.sum_bool, fairCoin, PMF.bernoulli_apply, Function.comp_def]

theorem the_joint_law_changes_even_though_both_marginals_do_not :
    outcomeLaw remotePermutation fairCoin false false ≠ outcomeLaw remotePermutation fairCoin false true := by
  intro same
  have entry := congrArg (fun law : PMF (Bool × Bool) => law (false, false)) same
  norm_num [the_joint_probability_table_is_the_actual_pushforward] at entry

theorem the_alternative_realization_is_local : AdmitsLocalFactorization localRealization := by
  refine ⟨⟨fun _ hidden => hidden, fun right hidden => Bool.xor right hidden⟩, ?_⟩
  intro left right hidden
  exact ⟨rfl, rfl⟩

theorem the_complete_joint_records_agree_for_the_two_realizations (left right : Bool) :
    outcomeLaw remotePermutation fairCoin left right = outcomeLaw localRealization fairCoin left right := by
  ext ⟨first, second⟩
  cases left <;> cases right <;> cases first <;> cases second <;>
    norm_num [outcomeLaw, PMF.map_apply, remotePermutation, localRealization,
      tsum_fintype, Fintype.sum_bool, fairCoin, PMF.bernoulli_apply]

theorem a_common_joint_law_does_not_identify_locality_of_the_response_model :
    (∀ left right, outcomeLaw remotePermutation fairCoin left right =
      outcomeLaw localRealization fairCoin left right) ∧
    AdmitsLocalFactorization localRealization ∧ ¬AdmitsLocalFactorization remotePermutation :=
  ⟨the_complete_joint_records_agree_for_the_two_realizations,
    the_alternative_realization_is_local, the_remote_model_admits_no_local_response_factorization⟩

end Averaging
end PhysicsLogicConsumer.BellLocality
