import PhysicsLogicConsumer.CoarseGraining

set_option autoImplicit false
noncomputable section

open PhysicsLogicConsumer.CoarseGraining.MarkovDecimation
open scoped BigOperators

example : ∀ (bond : Real), -1 ≤ bond → bond ≤ 1 →
    ∀ source target, 0 < transition (bond ^ 2) source target →
      (∀ middle, 0 ≤ conditionalMiddleProbability bond source target middle) ∧
        (∑ middle, conditionalMiddleProbability bond source target middle) = 1 :=
  conditioning_on_supported_endpoints_gives_a_probability_distribution

example : ∀ (bond : Real) source target middle,
    0 < transition (bond ^ 2) source target →
      transition (bond ^ 2) source target * conditionalMiddleProbability bond source target middle =
        transition bond source middle * transition bond middle target :=
  the_conditional_factor_recovers_each_supported_joint_weight

example : ∀ (bond : Real), -1 ≤ bond → bond ≤ 1 →
    (∀ source target, 0 < transition (bond ^ 2) source target) →
      (∀ source target,
        (∀ middle, 0 ≤ conditionalMiddleProbability bond source target middle) ∧
          (∑ middle, conditionalMiddleProbability bond source target middle) = 1) ∧
        ∀ observable : Bool → Bool → Bool → Real,
          (∑ source, ∑ middle, ∑ target,
            (1 / 2 : Real) * transition bond source middle * transition bond middle target *
              observable source middle target) =
            ∑ source, ∑ target, (1 / 2 : Real) * transition (bond ^ 2) source target *
              ∑ middle, conditionalMiddleProbability bond source target middle *
                observable source middle target :=
  the_conditional_model_restores_all_three_spin_predictions

example : (∀ source target, transition ((1 / 2 : Real) ^ 2) source target =
    transition ((-1 / 2 : Real) ^ 2) source target) ∧
      (∀ source target, 0 < transition ((1 / 2 : Real) ^ 2) source target) ∧
        conditionalMiddleProbability (1 / 2) true true true = 9 / 10 ∧
          conditionalMiddleProbability (-1 / 2) true true true = 1 / 10 :=
  equal_decimated_laws_do_not_identify_the_conditional_model

example : conditionalMiddleProbability (1 / 2) true true true = 9 / 10 ∧
    conditionalMiddleProbability (1 / 2) true true false = 1 / 10 ∧
      ¬∃ decode : Bool × Bool → Bool, ∀ source middle target,
        0 < (1 / 2 : Real) * transition (1 / 2) source middle *
          transition (1 / 2) middle target → decode (source, target) = middle :=
  conditional_prediction_does_not_recover_the_actual_eliminated_spin

example : transition ((1 : Real) ^ 2) true false = 0 ∧
    (∑ middle, conditionalMiddleProbability 1 true false middle) = 0 ∧
      (∑ middle, conditionalMiddleProbability 1 true false middle) ≠ 1 :=
  zero_mass_endpoints_do_not_define_a_normalized_conditional_law

-- The reconstruction hypotheses are realized by the actual ferromagnetic
-- example; in particular, they are not merely a conditional empty domain.
example : ∀ observable : Bool → Bool → Bool → Real,
    (∑ source, ∑ middle, ∑ target,
      (1 / 2 : Real) * transition (1 / 2) source middle * transition (1 / 2) middle target *
        observable source middle target) =
      ∑ source, ∑ target, (1 / 2 : Real) * transition ((1 / 2 : Real) ^ 2) source target *
        ∑ middle, conditionalMiddleProbability (1 / 2) source target middle *
          observable source middle target :=
  (the_conditional_model_restores_all_three_spin_predictions (1 / 2) (by norm_num) (by norm_num)
    (by intro source target; cases source <;> cases target <;>
        norm_num [transition, PhysicsLogicConsumer.CoarseGraining.spin])).2

#print axioms PhysicsLogicConsumer.CoarseGraining.MarkovDecimation.the_conditional_model_restores_all_three_spin_predictions
#print axioms PhysicsLogicConsumer.CoarseGraining.MarkovDecimation.conditional_prediction_does_not_recover_the_actual_eliminated_spin
