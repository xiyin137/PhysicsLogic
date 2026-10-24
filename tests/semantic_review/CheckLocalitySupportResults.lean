import PhysicsLogicConsumer.BellLocality

open PhysicsLogic.Framework.DeterministicLocalResponse
open PhysicsLogicConsumer.BellLocality.Averaging

noncomputable section

example : ∀ (r : BipartiteResponses Bool Bool Bool) (l : LocalResponses Bool Bool Bool)
    (_ : Factorizes r l) (law : PMF Bool) (a b : Bool),
    (outcomeLaw r law a b).map Prod.fst = law.map (l.left a) ∧
    (outcomeLaw r law a b).map Prod.snd = law.map (l.right b) :=
  factorized_responses_have_local_probability_marginals

example : ∀ h : Bool, fairCoin h = (1 / 2 : ENNReal) ∧ 0 < fairCoin h :=
  both_hidden_values_have_probability_one_half

example (h : Bool) : ¬(responsePossibility remotePermutation).NoSignallingAt h :=
  every_hidden_state_violates_pointwise_no_signalling h

example : ¬AdmitsLocalFactorization remotePermutation :=
  the_remote_model_admits_no_local_response_factorization

example (a b x y : Bool) : outcomeLaw remotePermutation fairCoin a b (x, y) =
    if Bool.xor x y = b then (1 / 2 : ENNReal) else 0 :=
  the_joint_probability_table_is_the_actual_pushforward a b x y

example : ∀ a b : Bool,
    (outcomeLaw remotePermutation fairCoin a b).map Prod.fst = fairCoin ∧
    (outcomeLaw remotePermutation fairCoin a b).map Prod.snd = fairCoin :=
  both_operational_marginals_are_the_same_fair_law

example : outcomeLaw remotePermutation fairCoin false false ≠
    outcomeLaw remotePermutation fairCoin false true :=
  the_joint_law_changes_even_though_both_marginals_do_not

example : AdmitsLocalFactorization localRealization := the_alternative_realization_is_local

example (a b : Bool) : outcomeLaw remotePermutation fairCoin a b = outcomeLaw localRealization fairCoin a b :=
  the_complete_joint_records_agree_for_the_two_realizations a b

example : (∀ a b, outcomeLaw remotePermutation fairCoin a b = outcomeLaw localRealization fairCoin a b) ∧
    AdmitsLocalFactorization localRealization ∧ ¬AdmitsLocalFactorization remotePermutation :=
  a_common_joint_law_does_not_identify_locality_of_the_response_model

end
