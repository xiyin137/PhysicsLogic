import PhysicsLogic.Papers.MerminWagner1966

open PhysicsLogic.Papers.MerminWagner1966

example (operators : SourceOperatorReadout) (channel : OrderChannel) (field : Real)
    (observable : Matrix (Fin operators.hilbertDimension) (Fin operators.hilbertDimension) Complex) :
    operators.inEnergyBasis channel field observable =
      Matrix.conjTranspose (operators.energyBasisAt channel field) * observable *
        operators.energyBasisAt channel field := rfl

example (model : Model) (size : Nat) (channel : OrderChannel) (field : Real) :
    SourceGibbsThermalStateAt model size channel field ↔
      let o := model.sourceOperatorsAt size
      let beta := 1 / (model.boltzmann * model.temperature)
      0 < beta ∧
        o.partitionFunctionAt channel field =
          (∑ i : Fin o.hilbertDimension, Real.exp (-beta * o.energyAt channel field i)) ∧
        0 < o.partitionFunctionAt channel field ∧
        (∀ i, o.gibbsWeightAt channel field i =
          Real.exp (-beta * o.energyAt channel field i) / o.partitionFunctionAt channel field) ∧
        (Matrix.conjTranspose (o.energyBasisAt channel field) * o.energyBasisAt channel field = 1 ∧
          o.energyBasisAt channel field * Matrix.conjTranspose (o.energyBasisAt channel field) = 1) ∧
        (∀ i j, o.inEnergyBasis channel field (o.hamiltonianAt channel field) i j =
          if i = j then Complex.ofReal (o.energyAt channel field i) else 0) ∧
        ∀ observable, o.thermalAverageAt channel field observable =
          ∑ i : Fin o.hilbertDimension, Complex.ofReal (o.gibbsWeightAt channel field i) *
            o.inEnergyBasis channel field observable i i := Iff.rfl

example (model : Model) (size : Nat) (channel : OrderChannel) (field : Real) :
    SourceBogoliubovSpectralInnerProductAt model size channel field ↔
      let o := model.sourceOperatorsAt size
      let beta := 1 / (model.boltzmann * model.temperature)
      (∀ i j, o.energyAt channel field i ≠ o.energyAt channel field j →
        let coefficient := (o.gibbsWeightAt channel field i - o.gibbsWeightAt channel field j) /
          (o.energyAt channel field j - o.energyAt channel field i)
        0 < coefficient ∧ coefficient ≤ beta / 2 *
          (o.gibbsWeightAt channel field i + o.gibbsWeightAt channel field j)) ∧
      ∀ a b, o.innerProductAt channel field a b =
        ∑ i : Fin o.hilbertDimension, ∑ j : Fin o.hilbertDimension,
          if o.energyAt channel field i = o.energyAt channel field j then 0 else
            star (o.inEnergyBasis channel field a i j) * o.inEnergyBasis channel field b i j *
              Complex.ofReal ((o.gibbsWeightAt channel field i - o.gibbsWeightAt channel field j) /
                (o.energyAt channel field j - o.energyAt channel field i)) := Iff.rfl
