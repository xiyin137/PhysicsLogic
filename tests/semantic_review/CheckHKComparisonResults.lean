import PhysicsLogic.Papers.HohenbergKohn1964.GroundStateComparison

set_option autoImplicit false
noncomputable section
open PhysicsLogic.Papers.HohenbergKohn1964
universe u v w
variable {P : Type u} {S : Type v} {D : Type w} (data : GroundStateComparison P S D)

example : data.PotentialEnergyDifferenceEquation → ∀ first second density,
    data.potentialDifferenceIntegral first second density = -data.potentialDifferenceIntegral second first density :=
  data.potential_difference_integral_is_antisymmetric

example : ∀ (left right : S) (leftPotential rightPotential : P),
    data.groundStateFor left leftPotential → data.nondegenerateGroundStateFor left leftPotential →
      data.groundStateFor right rightPotential → data.nondegenerateGroundStateFor right rightPotential →
        left ≠ right → data.densityOf left = data.densityOf right → data.GroundStateEnergyEquation →
          data.PotentialEnergyDifferenceEquation → data.StrictNondegenerateVariationalPrinciple →
            (data.groundEnergy rightPotential < data.groundEnergy leftPotential +
              data.potentialDifferenceIntegral rightPotential leftPotential (data.densityOf left) ∧
             data.groundEnergy leftPotential < data.groundEnergy rightPotential +
              data.potentialDifferenceIntegral leftPotential rightPotential (data.densityOf right)) :=
  data.strict_variational_inequalities_for_common_density

example : ∀ (left right : S) (leftPotential rightPotential : P),
    data.groundStateFor left leftPotential → data.nondegenerateGroundStateFor left leftPotential →
      data.groundStateFor right rightPotential → data.nondegenerateGroundStateFor right rightPotential →
        data.densityOf left = data.densityOf right → data.NonconstantPotentialsGiveDistinctGroundStates →
          data.GroundStateEnergyEquation → data.PotentialEnergyDifferenceEquation →
            data.StrictNondegenerateVariationalPrinciple →
              data.potentialsDifferOnlyByConstant leftPotential rightPotential :=
  data.same_density_forces_potentials_to_differ_only_by_constant

example : ∀ (left right : S) (number : Nat),
    data.NondegenerateGroundStateAtParticleNumber left number →
      data.NondegenerateGroundStateAtParticleNumber right number → data.densityOf left = data.densityOf right →
        data.NonconstantPotentialsGiveDistinctGroundStates → data.GroundStateEnergyEquation →
          data.PotentialEnergyDifferenceEquation → data.StrictNondegenerateVariationalPrinciple →
            data.ConstantShiftPreservesGroundStates → data.NondegenerateGroundStateUniqueness → left = right :=
  data.same_density_determines_nondegenerate_ground_state
