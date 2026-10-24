import PhysicsLogicConsumer.CoarseGraining

set_option autoImplicit false
noncomputable section

open MeasureTheory PhysicsLogic.Framework PhysicsLogicConsumer.CoarseGraining
open scoped BigOperators

example : reduction.NonvacuousRetainedPredictionAt (fun configuration =>
    coordinate configuration 0 * coordinate configuration 1) ∧
      (∫ configuration, coordinate configuration 0 * coordinate configuration 1 ∂reduction.retainedLaw) = 1 / 9 ∧
        ¬reduction.ClosedInModelFamilyAt pairwiseLawFamily :=
  computed_coarse_graining_preserves_predictions_but_not_pairwise_model_closure

example (observable : Outer -> Real) : reduction.NonvacuousRetainedPredictionAt observable :=
  the_library_retains_every_outer_observable_law observable
example : (∫ configuration, coordinate configuration.2 0 * coordinate configuration.2 1 ∂star.law) = 1 / 9 :=
  the_library_matches_the_computed_microscopic_pair_mean
example : ∀ configuration : Micro, star.energy configuration =
    ∑ site, -(Real.log 2 / 2) * spin configuration.1 * coordinate configuration.2 site :=
  the_star_energy_contains_only_hidden_outer_pair_interactions
example (constant : Real) (field : Fin 4 -> Real) (coupling : Fin 4 -> Fin 4 -> Real) :
    fourSpinCoefficient (pairwiseEnergy constant field coupling) = 0 :=
  every_pairwise_energy_has_zero_four_spin_coefficient constant field coupling
example : fourSpinCoefficient reducedEnergy = Real.log (625 / 544) / 8 :=
  exact_reduced_energy_has_the_computed_four_spin_coefficient
example : ¬∃ observable : Outer -> Real,
    (fun configuration : Micro => spin configuration.1) =ᵐ[star.law] observable ∘ Prod.snd :=
  positive_probability_hidden_spins_cannot_be_reconstructed_almost_surely
example : nullHiddenControl.microscopicLaw {false} = 0 ∧
    nullHiddenControl.microscopicLaw {true} = 1 ∧
      ¬nullHiddenControl.RetainedObservableAt spin ∧
        spin =ᵐ[nullHiddenControl.microscopicLaw] (fun _ : Unit => (1 : Real)) ∘ nullHiddenControl.retain :=
  a_null_fiber_disagreement_blocks_only_pointwise_recovery
example : (∫ configuration, magnetization configuration ^ 2 ∂reduction.retainedLaw) = 16 / 3 :=
  exact_reduced_magnetization_square_mean
example : ((reduction.followedBy magnetization).retainedLaw.map doubledMagnetization).map
    ((fun value : Real => value ^ 2) ∘ doubledMagnetization.symm) =
      (reduction.followedBy magnetization).retainedLaw.map (fun value : Real => value ^ 2) ∧
        (∫ value, value ^ 2 ∂((reduction.followedBy magnetization).retainedLaw.map doubledMagnetization)) ≠
          ∫ configuration, magnetization configuration ^ 2 ∂reduction.retainedLaw :=
  preserved_reexpressed_laws_do_not_fix_unreexpressed_observable_values
example : (reduction.followedBy magnetization).retainedLaw = reduction.retainedLaw.map magnetization :=
  two_step_reduction_preserves_the_actual_magnetization_law

open MarkovDecimation

example (bond : Real) (lower : -1 ≤ bond) (upper : bond ≤ 1) :
    (∀ source target, 0 ≤ transition bond source target) ∧
      ∀ source, ∑ target, transition bond source target = 1 :=
  the_actual_spin_transition_is_stochastic bond lower upper
example : (∀ source target, transition (1 / 2) source target =
    Real.exp (-ferromagneticPairEnergy source target) / 4) ∧
      (∀ source target, transition (-1 / 2) source target =
        Real.exp (-antiferromagneticPairEnergy source target) / 4) :=
  the_two_spin_kernels_are_normalized_Ising_boltzmann_weights

example (bond : Real) : (blockTwo.followedBy blockTwo).NonvacuousExactAgreementAt
    (correlation bond) (correlation ((bond ^ 2) ^ 2)) :=
  the_library_composes_two_actual_Ising_decimations bond
example : blockTwo.NonvacuousExactAgreementAt (correlation (1 / 2)) (correlation (1 / 4)) ∧
    blockTwo.domain 2 ∧ ¬(blockTwo.followedBy blockTwo).domain 2 :=
  the_first_even_separation_need_not_survive_a_second_decimation
example : (∀ source target, transition ((1 / 2 : Real) ^ 2) source target =
    transition ((-1 / 2 : Real) ^ 2) source target) ∧
      (∀ distance, correlation ((1 / 2 : Real) ^ 2) distance = correlation ((-1 / 2 : Real) ^ 2) distance) ∧
        correlation (1 / 2) 1 ≠ correlation (-1 / 2) 1 :=
  equal_decimated_Ising_laws_do_not_reconstruct_the_nearest_neighbor_correlation

#print axioms PhysicsLogicConsumer.CoarseGraining.computed_coarse_graining_preserves_predictions_but_not_pairwise_model_closure
#print axioms PhysicsLogicConsumer.CoarseGraining.positive_probability_hidden_spins_cannot_be_reconstructed_almost_surely
