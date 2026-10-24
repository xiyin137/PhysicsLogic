import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982

universe uLevel uHilbert
variable {Level : Type uLevel} {Hilbert : Type uHilbert}
  [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]
  {spectrum : PairedSpectralData Level}

example (data : SpectralOperatorData spectrum Hilbert) (value : Real) :
    data.GroundEnergyInfimumAt value =
      IsGLB {energy : Real | ∃ state : data.domain, ‖state‖ = 1 ∧
        data.operators.energyData.energy state = energy} value := rfl
