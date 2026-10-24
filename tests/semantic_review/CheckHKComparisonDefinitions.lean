import PhysicsLogic.Papers.HohenbergKohn1964.GroundStateComparison

set_option autoImplicit false
noncomputable section
open PhysicsLogic.Papers.HohenbergKohn1964
universe u v w
variable {P : Type u} {S : Type v} {D : Type w} (data : GroundStateComparison P S D)

example : GroundStateComparison P S D → S → D := GroundStateComparison.densityOf
example : GroundStateComparison P S D → D → Nat := GroundStateComparison.particleNumber
example : GroundStateComparison P S D → P → Real := GroundStateComparison.groundEnergy
example : GroundStateComparison P S D → S → Real := GroundStateComparison.kineticEnergy
example : GroundStateComparison P S D → S → Real := GroundStateComparison.coulombRepulsionEnergy
example : GroundStateComparison P S D → P → D → Real := GroundStateComparison.potentialEnergy
example : GroundStateComparison P S D → P → P → D → Real := GroundStateComparison.potentialDifferenceIntegral
example : GroundStateComparison P S D → S → P → Prop := GroundStateComparison.groundStateFor
example : GroundStateComparison P S D → S → P → Prop := GroundStateComparison.nondegenerateGroundStateFor
example : GroundStateComparison P S D → P → P → Prop := GroundStateComparison.potentialsDifferOnlyByConstant

example (potential : P) (state : S) : data.StateEnergyUnder potential state =
    data.potentialEnergy potential (data.densityOf state) +
      (data.kineticEnergy state + data.coulombRepulsionEnergy state) := rfl
example : data.GroundStateEnergyEquation ↔ ∀ state potential, data.groundStateFor state potential →
    data.StateEnergyUnder potential state = data.groundEnergy potential := Iff.rfl
example : data.PotentialEnergyDifferenceEquation ↔ ∀ first second density,
    data.potentialEnergy first density = data.potentialEnergy second density +
      data.potentialDifferenceIntegral first second density := Iff.rfl
example : data.StrictNondegenerateVariationalPrinciple ↔ ∀ correct candidate potential,
    data.groundStateFor correct potential → data.nondegenerateGroundStateFor correct potential →
      data.particleNumber (data.densityOf correct) = data.particleNumber (data.densityOf candidate) →
        correct ≠ candidate → data.groundEnergy potential < data.StateEnergyUnder potential candidate := Iff.rfl
example : data.NonconstantPotentialsGiveDistinctGroundStates ↔ ∀ left right leftPotential rightPotential,
    data.groundStateFor left leftPotential → data.groundStateFor right rightPotential →
      ¬data.potentialsDifferOnlyByConstant leftPotential rightPotential → left ≠ right := Iff.rfl
example : data.ConstantShiftPreservesGroundStates ↔ ∀ state first second,
    data.groundStateFor state first → data.potentialsDifferOnlyByConstant first second →
      data.groundStateFor state second := Iff.rfl
example : data.NondegenerateGroundStateUniqueness ↔ ∀ correct candidate potential,
    data.groundStateFor correct potential → data.nondegenerateGroundStateFor correct potential →
      data.groundStateFor candidate potential → correct = candidate := Iff.rfl
example (state : S) (number : Nat) : data.NondegenerateGroundStateAtParticleNumber state number ↔
    ∃ potential, data.groundStateFor state potential ∧ data.nondegenerateGroundStateFor state potential ∧
      data.particleNumber (data.densityOf state) = number := Iff.rfl
