import OrderedLimitChallenges

open PhysicsLogic.Papers.MerminWagner1966 MerminSpinObservableChallenges

example : SourceFiniteSpinAlgebraAt (model physicalComponents) 1 :=
  physical_spin_components_satisfy_the_source_contract

example : operatorCommutator (skewComponents .x) (skewComponents .y) = Complex.I • skewComponents .z ∧
    operatorCommutator (skewComponents .y) (skewComponents .z) = Complex.I • skewComponents .x ∧
    operatorCommutator (skewComponents .z) (skewComponents .x) = Complex.I • skewComponents .y ∧
    skewComponents .raising = skewComponents .x + Complex.I • skewComponents .y ∧
    skewComponents .lowering = skewComponents .x - Complex.I • skewComponents .y ∧
    skewComponents .x * skewComponents .x + skewComponents .y * skewComponents .y +
      skewComponents .z * skewComponents .z = (3 / 4 : Complex) • 1 :=
  skew_components_retain_commutators_ladders_and_casimir

example : SourceFiniteBravaisBoxAt (model skewComponents) 1 ∧
    SourceGibbsThermalStateAt (model skewComponents) 1 .ferromagnetic 0 ∧
    SourceHeisenbergHamiltonianAt (model skewComponents) 1 .ferromagnetic 0 ∧
    ¬SourceFiniteSpinAlgebraAt (model skewComponents) 1 :=
  nonunitary_spin_algebra_is_rejected_despite_a_valid_gibbs_state

example : let state : Fin 2 → Complex := ![3 / 5, 4 * Complex.I / 5]
    (∑ i, Complex.normSq (state i)) = 1 ∧
    (∑ i, star (state i) * (∑ j, skewComponents .x i j * state j)) = 9 * Complex.I / 25 ∧
    (∑ i, star (state i) * (∑ j, skewComponents .x i j * state j)).im ≠ 0 ∧
    Matrix.conjTranspose (skewComponents .raising) ≠ skewComponents .lowering :=
  the_skew_x_component_has_a_nonreal_normalized_state_expectation

#print axioms physical_spin_components_satisfy_the_source_contract
#print axioms skew_components_retain_commutators_ladders_and_casimir
#print axioms nonunitary_spin_algebra_is_rejected_despite_a_valid_gibbs_state
#print axioms the_skew_x_component_has_a_nonreal_normalized_state_expectation
