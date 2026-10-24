import PhysicsLogic.Papers.MerminWagner1966

open PhysicsLogic.Papers.MerminWagner1966

example : ∀ (model : Model) (size : Nat), SourceFiniteSpinAlgebraAt model size →
    ∀ site : List Int, site ∈ (model.sourceOperatorsAt size).latticeSites →
    let o := model.sourceOperatorsAt size
    Matrix.conjTranspose (o.spinAt site .raising) = o.spinAt site .lowering ∧
      Matrix.conjTranspose (o.spinAt site .lowering) = o.spinAt site .raising :=
  source_spin_ladders_are_mutual_adjoints

example : ∀ (model : Model) (size : Nat) (channel : OrderChannel) (field : Real),
    SourceGibbsThermalStateAt model size channel field →
    ∀ observable : Matrix (Fin (model.sourceOperatorsAt size).hilbertDimension)
      (Fin (model.sourceOperatorsAt size).hilbertDimension) Complex,
    Matrix.conjTranspose observable = observable →
    ((model.sourceOperatorsAt size).thermalAverageAt channel field observable).im = 0 :=
  source_gibbs_average_of_hermitian_observable_is_real

example : ∀ (model : Model) (size : Nat) (channel : OrderChannel) (field : Real),
    SourceFiniteSpinAlgebraAt model size → SourceGibbsThermalStateAt model size channel field →
    ∀ site : List Int, site ∈ (model.sourceOperatorsAt size).latticeSites →
    let o := model.sourceOperatorsAt size
    (o.thermalAverageAt channel field (o.spinAt site .x)).im = 0 ∧
      (o.thermalAverageAt channel field (o.spinAt site .y)).im = 0 ∧
        (o.thermalAverageAt channel field (o.spinAt site .z)).im = 0 :=
  source_spin_components_have_real_thermal_averages

#print axioms source_spin_ladders_are_mutual_adjoints
#print axioms source_gibbs_average_of_hermitian_observable_is_real
#print axioms source_spin_components_have_real_thermal_averages
