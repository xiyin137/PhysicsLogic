import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982
open PhysicsLogic.Framework.SupersymmetricOperator

universe uLevel uHilbert
variable {Level : Type uLevel} {Hilbert : Type uHilbert}
  [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]
  {spectrum : PairedSpectralData Level}

example : ∀ (data : SpectralOperatorData spectrum Hilbert) (value : Real),
    data.GroundEnergyInfimumAt value ↔
      (∀ state : data.domain, ‖state‖ = 1 → value ≤ data.operators.energyData.energy state) ∧
      (∀ lower : Real,
        (∀ state : data.domain, ‖state‖ = 1 → lower ≤ data.operators.energyData.energy state) →
          lower ≤ value) :=
  PhysicsLogic.Papers.WittenIndex1982.SpectralOperatorData.ground_energy_infimum_iff_explicit_normalized_state_bounds

example (data : SpectralOperatorData spectrum Hilbert) (value : Real) :
    data.GroundEnergyInfimumAt value =
      IsGLB {energy : Real | ∃ state : data.domain, ‖state‖ = 1 ∧
        data.operators.energyData.energy state = energy} value := rfl

example : ∀ (data : SpectralOperatorData spectrum Hilbert) (value : Real),
    data.GroundEnergyInfimumAt value → ∀ state : data.domain,
    data.operators.energyData.NonvacuousUnbrokenChargeVacuumAt state →
      value = 0 ∧ data.operators.energyData.AttainedGroundEnergyAt value :=
  PhysicsLogic.Papers.WittenIndex1982.SpectralOperatorData.an_actual_vacuum_identifies_and_attains_the_ground_energy

example : ∀ (data : SpectralOperatorData spectrum Hilbert),
    data.RepresentsSpectrumAt → ∀ count : Nat, spectrum.index.natAbs = count →
      ∃ states : Fin count → data.domain,
        Orthonormal Complex (fun label => (states label : Hilbert)) ∧
          ∀ label, data.operators.energyData.NonvacuousUnbrokenChargeVacuumAt (states label) :=
  PhysicsLogic.Papers.WittenIndex1982.SpectralOperatorData.index_magnitude_supplies_an_orthonormal_family_of_actual_vacua

-- The vectors are independent in the actual Hilbert space.
example (data : SpectralOperatorData spectrum Hilbert) (represented : data.RepresentsSpectrumAt)
    (count : Nat) (magnitude : spectrum.index.natAbs = count) :
    ∃ states : Fin count → data.domain,
      LinearIndependent Complex (fun label => (states label : Hilbert)) ∧
        ∀ label, data.operators.energyData.NonvacuousUnbrokenChargeVacuumAt (states label) := by
  obtain ⟨states, orthogonal, vacua⟩ :=
    data.index_magnitude_supplies_an_orthonormal_family_of_actual_vacua represented count magnitude
  exact ⟨states, orthogonal.linearIndependent, vacua⟩

-- Repeating any one vector cannot meet the two-state orthonormal conclusion.
example (state : Hilbert) : ¬Orthonormal Complex (fun _ : Fin 2 => state) := by
  intro orthogonal
  have same : (0 : Fin 2) = 1 := orthogonal.linearIndependent.injective rfl
  exact (by decide : (0 : Fin 2) ≠ 1) same

#print axioms PhysicsLogic.Papers.WittenIndex1982.SpectralOperatorData.index_magnitude_supplies_an_orthonormal_family_of_actual_vacua
