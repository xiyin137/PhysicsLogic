import PhysicsLogic.Papers.WittenIndex1982.PeriodicModes

open PhysicsLogic.Papers.WittenIndex1982.PeriodicModes

example : SpatialWave = (Fin 3 → Int) := rfl
example (rank : Nat) : CartanWave rank = (Fin 3 × Fin rank → Int) := rfl
example (length : Real) (wave : SpatialWave) : spatialMomentum length wave =
    fun axis => (2 * Real.pi / length) * (wave axis : Real) := rfl
example (length : Real) : nonzeroMomentumThreshold length = 2 * Real.pi / length := rfl
example {rank : Nat} (basis : Matrix (Fin rank) (Fin rank) Real) (length : Real) (wave : CartanWave rank) :
    cartanMomentum basis length wave = fun mode => length * basis.transpose⁻¹.mulVec
      (fun direction => (wave (mode.1, direction) : Real)) mode.2 := rfl
example {rank : Nat} (basis : Matrix (Fin rank) (Fin rank) Real) (length : Real) (wave : CartanWave rank)
    (coordinates : Fin 3 × Fin rank → Real) : cartanProfile basis length wave coordinates =
      Complex.exp (Complex.I * ((∑ mode, cartanMomentum basis length wave mode * coordinates mode : Real) : Complex)) := rfl
example {rank : Nat} (basis : Matrix (Fin rank) (Fin rank) Real) (wave : CartanWave rank) :
    cartanLevel basis wave = ∑ mode : Fin 3 × Fin rank, (basis.transpose⁻¹.mulVec
      (fun direction => (wave (mode.1, direction) : Real)) mode.2) ^ 2 := rfl
example {rank : Nat} (basis : Matrix (Fin rank) (Fin rank) Real) (length coupling : Real) (wave : CartanWave rank) :
    printedCartanEnergy basis length coupling wave =
      coupling / length ^ 3 * ∑ mode, (cartanMomentum basis length wave mode) ^ 2 := rfl
example {colors : Nat} (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) : IsSUCartanPeriodBasis frame basis ↔
      ∀ coordinates : Fin (colors - 1) → Real,
        (∀ entry : Fin colors, ∃ integer : Int,
          frame.mulVec (fun direction => (coordinates direction : Complex)) entry = (integer : Complex)) ↔
          ∃ integers : Fin (colors - 1) → Int,
            basis.mulVec (fun direction => (integers direction : Real)) = coordinates := Iff.rfl
example {rank : Nat} (spectrum : Spectrum rank) : spectrum.WeakAt ↔
    0 < spectrum.squaredCoupling ∧ 0 < spectrum.relativeTolerance ∧
      spectrum.relativeTolerance < 1 ∧ spectrum.squaredCoupling ≤ spectrum.relativeTolerance := Iff.rfl
example {rank : Nat} (spectrum : Spectrum rank) (length : Real) :
    spectrum.HasDiscardedMomentumGap length ↔
      0 < length ∧ spectrum.discarded.Nonempty ∧ ∀ state ∈ spectrum.discarded,
        state.wave ≠ 0 ∧ 2 * Real.pi / length ≤ state.energy := Iff.rfl
example {rank : Nat} (spectrum : Spectrum rank) (length : Real) :
    spectrum.RealizesPrintedCartanHamiltonian length ↔
      0 < length ∧ spectrum.periodBasis.det ≠ 0 ∧ ∀ wave, spectrum.cartanEnergy wave =
        printedCartanEnergy spectrum.periodBasis length spectrum.squaredCoupling wave := Iff.rfl

example {rank : Nat} (spectrum : Spectrum rank) : spectrum.bosonicZeroModeCount =
    Nat.card {wave : CartanWave rank // spectrum.cartanEnergy wave = 0} := rfl
