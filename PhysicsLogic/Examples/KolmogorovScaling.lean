import PhysicsLogic.FluidMechanics.Basic

/-!
# Kolmogorov Scaling

Concrete dimensional-analysis checks for the K41 exponent computations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.KolmogorovScaling

open PhysicsLogic.FluidMechanics

theorem secondOrderCandidateHasVelocitySquaredDimension :
    dimensionMatches
      (dissipationLengthMonomialDimension ((2 : ℝ) / 3) ((2 : ℝ) / 3))
      velocitySquaredDimension :=
  k41_secondOrderStructure_dimension_matches

theorem secondOrderPowersAreUnique
    {dissipationPower separationPower : ℝ}
    (h_dim :
      dimensionMatches
        (dissipationLengthMonomialDimension dissipationPower separationPower)
        velocitySquaredDimension) :
    dissipationPower = (2 : ℝ) / 3 ∧ separationPower = (2 : ℝ) / 3 :=
  k41_secondOrderStructureDimension_forces_two_thirds h_dim

theorem thirdOrderPowersAreLinear
    {dissipationPower separationPower : ℝ}
    (h_dim :
      dimensionMatches
        (dissipationLengthMonomialDimension dissipationPower separationPower)
        velocityCubedDimension) :
    dissipationPower = 1 ∧ separationPower = 1 :=
  k41_thirdOrderStructureDimension_forces_linear_scaling h_dim

theorem energySpectrumPowersAreFiveThirds
    {dissipationPower wavenumberPower : ℝ}
    (h_dim :
      dimensionMatches
        (dissipationWavenumberMonomialDimension dissipationPower wavenumberPower)
        energySpectrumDimension) :
    dissipationPower = (2 : ℝ) / 3 ∧ wavenumberPower = -(5 : ℝ) / 3 :=
  k41_energySpectrumDimension_forces_five_thirds h_dim

end PhysicsLogic.Examples.KolmogorovScaling
