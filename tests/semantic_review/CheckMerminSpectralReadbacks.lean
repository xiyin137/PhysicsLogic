import PhysicsLogic.Papers.MerminWagner1966

open PhysicsLogic.Papers.MerminWagner1966

example : ∀ (model : Model) (size : Nat) (channel : OrderChannel) (field : Real),
    SourceGibbsThermalStateAt model size channel field →
    let o := model.sourceOperatorsAt size
    o.hamiltonianAt channel field = o.energyBasisAt channel field *
      Matrix.diagonal (fun i => Complex.ofReal (o.energyAt channel field i)) *
        Matrix.conjTranspose (o.energyBasisAt channel field) :=
  source_gibbs_energy_coordinates_reconstruct_the_hamiltonian

example : ∀ (model : Model) (size : Nat) (channel : OrderChannel) (field : Real),
    SourceGibbsThermalStateAt model size channel field →
    ∀ observable : Matrix (Fin (model.sourceOperatorsAt size).hilbertDimension)
      (Fin (model.sourceOperatorsAt size).hilbertDimension) Complex,
    let o := model.sourceOperatorsAt size
    o.thermalAverageAt channel field observable =
      Matrix.trace (observable * (o.energyBasisAt channel field *
        Matrix.diagonal (fun i => Complex.ofReal (o.gibbsWeightAt channel field i)) *
          Matrix.conjTranspose (o.energyBasisAt channel field))) :=
  source_gibbs_thermal_average_is_the_fixed_coordinate_trace

#print axioms source_gibbs_energy_coordinates_reconstruct_the_hamiltonian
#print axioms source_gibbs_thermal_average_is_the_fixed_coordinate_trace
