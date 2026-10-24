import PhysicsLogic.Papers.Onsager1931

open PhysicsLogic.Papers.Onsager1931

namespace FunctionalContract
open DissipationFunctional
variable {Flow : Type} [AddCommGroup Flow] [Module Real Flow]

example (data : Data Flow) (reciprocal : data.ReciprocalAt) (strict : data.StrictDissipationAt)
    (physical : Flow) (active : physical ≠ 0) (constitutive : data.ConstitutiveAt physical) :
    physical ≠ 0 ∧ 0 < data.dissipation physical ∧ data.ConstitutiveAt physical ∧
      data.MaximumAt physical ∧ data.UniqueMaximumAt physical ∧
        data.entropySupply physical = 2 * data.dissipation physical :=
  data.an_active_constitutive_flow_has_a_nonvacuous_variational_maximum reciprocal strict physical active constitutive

example (temperature : Real) (resistance : Matrix (Fin 2) (Fin 2) Real)
    (force first second : Fin 2 → Real) :
    (Data.ofResistance temperature resistance force).resistancePairing first second =
      (∑ i, ∑ j, first i * resistance i j * second j) / temperature :=
  Data.the_finite_pairing_retains_the_resistance_and_temperature temperature resistance force first second

example (data : Data Flow) (reciprocal : data.ReciprocalAt) (physical : Flow)
    (constitutive : data.ConstitutiveAt physical) (variation : Flow) :
    data.functional (physical + variation) = data.functional physical - data.dissipation variation :=
  data.reciprocity_and_the_constitutive_equation_give_the_exact_variation_gap reciprocal physical constitutive variation

example (data : Data Flow) (physical : Flow) (constitutive : data.ConstitutiveAt physical)
    (active : 0 < data.dissipation physical) :
    data.entropySupply physical = 2 * data.dissipation physical ∧
      data.entropySupply ((2 : Real) • physical) ≠ 2 * data.dissipation ((2 : Real) • physical) :=
  data.the_physical_entropy_identity_is_not_an_identity_in_varied_flow physical constitutive active

open Countermodels
example : 0 < degenerate.dissipation degeneratePhysical ∧ degenerate.MaximumAt degeneratePhysical ∧
    ¬degenerate.UniqueMaximumAt degeneratePhysical :=
  a_positive_dissipating_physical_flow_need_not_have_a_unique_maximum
example : skew.StrictDissipationAt ∧ skew.ConstitutiveAt skewPhysical ∧ ¬skew.MaximumAt skewPhysical :=
  positive_dissipation_and_a_constitutive_flow_do_not_supply_a_variational_maximum
example : reciprocal.MaximumAt physical ∧ ¬∀ flow, reciprocal.dissipation flow ≤ reciprocal.dissipation physical :=
  replacing_the_linear_entropy_supply_by_twice_dissipation_changes_the_extremum
example : reciprocal.MaximumAt physical ∧ ¬∀ flow, reciprocal.entropySupply flow ≤ reciprocal.entropySupply physical :=
  the_variational_maximum_is_not_an_unconstrained_entropy_maximum
end FunctionalContract

namespace SpatialContract
variable {Flow : Type} [AddCommGroup Flow] [Module Real Flow]

example (readout : HeatDissipationReadout Flow) (positive : readout.PositiveTemperatureAt)
    (regular : readout.DifferentiabilityDomainAt) (position : HeatPosition) (axis : Fin 3) :
    readout.inverseTemperatureGradientAt position axis =
      -deriv (fun step : Real => readout.temperatureValueAt
        (position + step • (Pi.single axis (1 : Real) : HeatPosition))) 0 /
          readout.temperatureValueAt position ^ 2 :=
  readout.the_inverse_temperature_gradient_has_its_actual_derivative positive regular position axis

example (readout : HeatDissipationReadout Flow) (positive : readout.PositiveTemperatureAt)
    (regular : readout.DifferentiabilityDomainAt) (physical : Flow) :
    readout.PointwiseConstitutiveAt physical ↔ ∀ position axis,
      (∑ secondAxis, readout.resistanceValueAt position axis secondAxis *
        readout.flowValueAt physical position secondAxis) =
      -deriv (fun step : Real => readout.temperatureValueAt
        (position + step • (Pi.single axis (1 : Real) : HeatPosition))) 0 /
          readout.temperatureValueAt position :=
  readout.the_constitutive_relation_uses_onsagers_normalized_temperature_force positive regular physical

example (readout : HeatDissipationReadout Flow) (inverse : readout.InverseConductivityAt)
    (reciprocal : readout.ReciprocalConductivityAt) :
    ∀ position, (readout.resistanceValueAt position).transpose = readout.resistanceValueAt position :=
  readout.inverse_reciprocal_conductivity_has_reciprocal_resistance inverse reciprocal

example (readout : HeatDissipationReadout Flow) (reciprocal : readout.ReciprocalResistanceAt)
    (pairing : readout.PairingIntegralCalculationAt) : readout.functionalData.ReciprocalAt :=
  readout.the_actual_spatial_resistance_pairing_inherits_reciprocity reciprocal pairing

example (readout : HeatDissipationReadout Flow) (pairing : readout.PairingIntegralCalculationAt)
    (entropy : readout.EntropyIntegralCalculationAt) (physical : Flow)
    (constitutive : readout.PointwiseConstitutiveAt physical) :
    ∀ variation, readout.functionalData.entropySupply variation =
      readout.functionalData.resistancePairing variation physical :=
  readout.the_pointwise_heat_law_identifies_the_actual_entropy_force pairing entropy physical constitutive

example (readout : HeatDissipationReadout Flow) (balance : readout.GreenEntropyBalanceAt)
    (physical : Flow) (isolated : readout.IsolatedAt physical)
    (maximum : readout.functionalData.MaximumAt physical) (trial : Flow)
    (trialIsolated : readout.IsolatedAt trial) :
    readout.systemEntropyRate trial - readout.functionalData.dissipation trial ≤
      readout.systemEntropyRate physical - readout.functionalData.dissipation physical :=
  readout.the_isolated_variation_keeps_the_boundary_constraint balance physical isolated maximum trial trialIsolated

example (readout : HeatDissipationReadout Flow) (balance : readout.GreenEntropyBalanceAt)
    (physical : Flow) (physicalConstraint : readout.StationaryPowerConstraintAt physical)
    (maximum : readout.functionalData.MaximumAt physical) (trial : Flow)
    (trialConstraint : readout.StationaryPowerConstraintAt trial) :
    readout.boundaryEntropyRate trial ≤ readout.boundaryEntropyRate physical :=
  readout.stationary_power_constraints_turn_the_variational_maximum_into_an_entropy_bound
    balance physical physicalConstraint maximum trial trialConstraint

example (readout : HeatDissipationReadout Flow) (balance : readout.GreenEntropyBalanceAt)
    (prescribed : HeatPosition → Real) (physical : Flow)
    (physicalStationary : readout.StationaryAt physical)
    (physicalBoundary : readout.PrescribedNormalFluxAt prescribed physical)
    (maximum : readout.functionalData.MaximumAt physical) (trial : Flow)
    (trialStationary : readout.StationaryAt trial)
    (trialBoundary : readout.PrescribedNormalFluxAt prescribed trial) :
    readout.functionalData.dissipation physical ≤ readout.functionalData.dissipation trial :=
  readout.prescribed_normal_flux_gives_least_dissipation_among_stationary_trials
    balance prescribed physical physicalStationary physicalBoundary maximum trial trialStationary trialBoundary
end SpatialContract

#print axioms DissipationFunctional.Data.an_active_constitutive_flow_has_a_nonvacuous_variational_maximum
#print axioms HeatDissipationReadout.the_constitutive_relation_uses_onsagers_normalized_temperature_force
