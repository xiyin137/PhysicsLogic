import OrderedLimitChallenges

open PhysicsLogic.Papers.MerminWagner1966 MerminSpectralBasisChallenges

example : energy = (![25, -25] : Fin 2 → Real) := rfl
example (field : Real) : basis field =
    if field = 7 then (!![4 / 5, -3 / 5; 3 / 5, 4 / 5] : Matrix (Fin 2) (Fin 2) Complex)
    else !![3 / 5, -4 / 5; 4 / 5, 3 / 5] := rfl
example (field : Real) : hamiltonian field =
    (!![Complex.ofReal field, 24; 24, -Complex.ofReal field] : Matrix (Fin 2) (Fin 2) Complex) := rfl
example : partition = Real.exp (-25) + Real.exp 25 := rfl
example (i : Fin 2) : weight i = Real.exp (-energy i) / partition := rfl

example : readout =
    ({ hilbertDimension := 2
       latticeSites := ∅
       reciprocalWaveVectors := ∅
       spinAt := fun _ _ => 0
       spinFourierAt := fun _ _ => 0
       exchangeFourierAt := fun _ => 0
       orderingWaveVector := fun _ => []
       hamiltonianAt := fun _ => hamiltonian
       energyBasisAt := fun _ => basis
       energyAt := fun _ _ => energy
       partitionFunctionAt := fun _ _ => partition
       gibbsWeightAt := fun _ _ => weight
       thermalAverageAt := fun _ field observable =>
         ∑ i : Fin 2, Complex.ofReal (weight i) *
           (Matrix.conjTranspose (basis field) * observable * basis field) i i
       innerProductAt := fun _ field firstOperator secondOperator =>
         ∑ i : Fin 2, ∑ j : Fin 2,
           if energy i = energy j then 0 else
             star ((Matrix.conjTranspose (basis field) * firstOperator * basis field) i j) *
               (Matrix.conjTranspose (basis field) * secondOperator * basis field) i j *
                 Complex.ofReal ((weight i - weight j) / (energy j - energy i))
       selectedCAt := fun _ _ => 0
       selectedAAt := fun _ _ => 0 } : SourceOperatorReadout) := rfl

example : model =
    { assignedFiniteAndThermodynamicMagnetization with
      boltzmann := 1, temperature := 1, sourceOperatorsAt := fun _ => readout } := rfl
