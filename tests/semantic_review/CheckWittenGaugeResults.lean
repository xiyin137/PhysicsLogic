import PhysicsLogic.Papers.WittenIndex1982.CartanFock

set_option autoImplicit false
noncomputable section
open PhysicsLogic.Papers.WittenIndex1982.CartanFock
universe u v w

example : ∀ {colors : Nat} (d : GaugeActionReadout colors)
    (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) (length : Real),
    d.PeriodicShiftsAt basis length → d.GaussLawAt → d.PeriodicPhysicalProfilesAt basis length :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.GaugeActionReadout.gauss_law_derives_periodic_physical_profiles
example : ∀ {colors : Nat} (d : GaugeActionReadout colors),
    d.WeylRepresentativesConnectedAt → d.GaussLawAt → d.WeylInvariantPhysicalStatesAt :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.GaugeActionReadout.gauss_law_derives_weyl_invariant_physical_states
example : ∀ {colors : Nat} (d : GaugeActionReadout colors)
    (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) (length : Real)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex) (character : VacuumCharacter),
    d.PeriodicShiftsAt basis length → d.GaussLawAt → d.WeylRepresentativesConnectedAt →
      d.WeylCartanCovarianceAt frame character →
      ∀ state ∈ d.physicalStates, d.cartanProfile state ∈ jointGaugeProfiles basis length frame character :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.GaugeActionReadout.gauss_law_and_cartan_covariance_derive_the_joint_profile_constraint

example : ∀ (basis : Matrix (Fin 2) (Fin 2) Real) (length : Real),
    ThreeColorDiagnostic.incompatibleGaugeReadout.GaussLawAt ∧
      ThreeColorDiagnostic.incompatibleGaugeReadout.PeriodicShiftsAt basis length ∧
      ThreeColorDiagnostic.incompatibleGaugeReadout.WeylRepresentativesConnectedAt ∧
      ThreeColorDiagnostic.incompatibleGaugeReadout.WeylInvariantPhysicalStatesAt ∧
      ThreeColorDiagnostic.incompatibleGaugeReadout.cartanProfile (1 : Complex) ≠ 0 ∧
      ¬ThreeColorDiagnostic.incompatibleGaugeReadout.WeylCartanCovarianceAt ThreeColorDiagnostic.frame .invariant :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.ThreeColorDiagnostic.nonzero_gauss_invariant_states_do_not_supply_cartan_covariance
