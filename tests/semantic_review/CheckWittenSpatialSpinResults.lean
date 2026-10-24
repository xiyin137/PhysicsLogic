import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982
open SpatialSpinBoundaryReadout
universe u v w
variable {Volume : Type u} {Regime : Type v} {Energy : Type w}

example : ∀ (readout : SpatialSpinBoundaryReadout) (length : Real),
    readout.PeriodicSpatialSpinsAt ↔
      ∀ profile : Coordinate → Complex,
        (PhaseBoundaryAt readout.bosonicPhase length profile ↔ PeriodicComponentAt length profile) ∧
        (PhaseBoundaryAt readout.fermionicPhase length profile ↔ PeriodicComponentAt length profile) :=
  PhysicsLogic.Papers.WittenIndex1982.SpatialSpinBoundaryReadout.spatial_spin_boundary_iff_periodic_component_domains

example : (0 : Real) < 1 ∧
    PhaseBoundaryAt mixedSpatialSpins.bosonicPhase 1 (fun _ => 1) ∧
    PhaseBoundaryAt mixedSpatialSpins.fermionicPhase 1 antiperiodicComponent ∧
    antiperiodicComponent 0 ≠ 0 ∧ ¬mixedSpatialSpins.PeriodicSpatialSpinsAt :=
  PhysicsLogic.Papers.WittenIndex1982.SpatialSpinBoundaryReadout.a_periodic_bosonic_component_does_not_fix_the_fermionic_spatial_spin

example : ∀ (system : PeriodicIndexData Volume Regime Energy) (regime : Regime),
    system.SupersymmetricFiniteVolumeSetup regime ↔
      0 < (system.periodicCartanGaugeReadout regime).boxLength ∧
      system.bosonsAndFermionsShareBoundaryCondition regime ∧
      system.boundaryConditionPreservesSupersymmetry regime ∧
      ∀ axis : Fin 3, (system.spatialSpinBoundaryReadout regime).bosonicPhase axis = 1 ∧
        (system.spatialSpinBoundaryReadout regime).fermionicPhase axis = 1 :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.setup_iff_explicit_spatial_spin_phases_and_quantum_obligations

example : ∀ (system : PeriodicIndexData Volume Regime Energy) (regime : Regime),
    system.SupersymmetricFiniteVolumeSetup regime →
      ∀ profile : Coordinate → Complex,
        (PhaseBoundaryAt (system.spatialSpinBoundaryReadout regime).bosonicPhase
            (system.periodicCartanGaugeReadout regime).boxLength profile ↔
          PeriodicComponentAt (system.periodicCartanGaugeReadout regime).boxLength profile) ∧
        (PhaseBoundaryAt (system.spatialSpinBoundaryReadout regime).fermionicPhase
            (system.periodicCartanGaugeReadout regime).boxLength profile ↔
          PeriodicComponentAt (system.periodicCartanGaugeReadout regime).boxLength profile) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.finite_volume_setup_identifies_periodic_spatial_component_domains

#print axioms PhysicsLogic.Papers.WittenIndex1982.SpatialSpinBoundaryReadout.spatial_spin_boundary_iff_periodic_component_domains
#print axioms PhysicsLogic.Papers.WittenIndex1982.SpatialSpinBoundaryReadout.a_periodic_bosonic_component_does_not_fix_the_fermionic_spatial_spin
#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.setup_iff_explicit_spatial_spin_phases_and_quantum_obligations
#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.finite_volume_setup_identifies_periodic_spatial_component_domains
