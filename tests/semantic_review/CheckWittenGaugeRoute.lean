import PhysicsLogic.Papers.WittenIndex1982

set_option autoImplicit false
noncomputable section
open PhysicsLogic.Papers.WittenIndex1982
open CartanFock
universe u v w

example : ∀ {Volume : Type u} {Regime : Type v} {Energy : Type w}
    (s : PeriodicIndexData Volume Regime Energy) (regime : Regime),
    s.periodicGaugeShiftsIdentifyCartanCoordinates regime →
      s.gaussLawRequiresIdentityConnectedGaugeInvariance regime → s.cartanZeroModesArePeriodicVariables regime :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.gauge_shifts_and_gauss_law_derive_periodic_cartan_profiles
example : ∀ {Volume : Type u} {Regime : Type v} {Energy : Type w}
    (s : PeriodicIndexData Volume Regime Energy) (regime : Regime),
    s.weylTransformationsAreIdentityConnectedGaugeTransformations regime →
      s.gaussLawRequiresIdentityConnectedGaugeInvariance regime → s.physicalStatesAreWeylInvariant regime :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.connected_weyl_representatives_and_gauss_law_derive_physical_invariance

example : ∀ {Volume : Type u} {Regime : Type v} {Energy : Type w}
    (s : PeriodicIndexData Volume Regime Energy),
    s.PeriodicCartanGaugeConstraintData ↔
      (s.periodicGaugeShiftsIdentifyCartanCoordinates s.periodicZeroModeTheory ∧
        s.gaussLawRequiresIdentityConnectedGaugeInvariance s.periodicZeroModeTheory ∧
        (s.periodicGaugeShiftsIdentifyCartanCoordinates s.periodicZeroModeTheory →
          s.gaussLawRequiresIdentityConnectedGaugeInvariance s.periodicZeroModeTheory →
          s.cartanZeroModesArePeriodicVariables s.periodicZeroModeTheory) ∧
        s.weylTransformationsAreIdentityConnectedGaugeTransformations s.periodicZeroModeTheory ∧
        (s.weylTransformationsAreIdentityConnectedGaugeTransformations s.periodicZeroModeTheory →
          s.gaussLawRequiresIdentityConnectedGaugeInvariance s.periodicZeroModeTheory →
          s.physicalStatesAreWeylInvariant s.periodicZeroModeTheory) ∧
        (s.periodicCartanGaugeReadout s.periodicZeroModeTheory).RealizesPeriodicGaugeIdentification) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.gauge_data_iff_the_full_source_inference_contract

example : ∀ {Volume : Type u} {Regime : Type v} {Energy : Type w}
    (s : PeriodicIndexData Volume Regime Energy) (colors : Nat)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex) (character : VacuumCharacter)
    (rankIdentification : s.fermionicCartanZeroModePairCount s.periodicZeroModeTheory = colors - 1),
    s.PureN1SUTheory colors → s.PeriodicCartanGaugeConstraintData →
      (s.cartanGaugeActionReadout s.periodicZeroModeTheory colors).WeylCartanCovarianceAt frame character →
      ∀ state ∈ (s.cartanGaugeActionReadout s.periodicZeroModeTheory colors).physicalStates,
        (s.cartanGaugeActionReadout s.periodicZeroModeTheory colors).cartanProfile state ∈
          jointGaugeProfiles (s.periodBasisInSUFrame colors rankIdentification)
            (s.periodicCartanGaugeReadout s.calculablePeriodic).boxLength frame character :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.gauge_data_and_covariance_derive_joint_cartan_profiles
