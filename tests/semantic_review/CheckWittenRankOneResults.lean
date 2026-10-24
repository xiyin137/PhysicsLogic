import PhysicsLogic.Papers.WittenIndex1982

set_option autoImplicit false
open PhysicsLogic.Papers.WittenIndex1982
open PhysicsLogic.Papers.WittenIndex1982.RankOneCartan

example :
    (∀ spin other, creator spin * creator other + creator other * creator spin = 0) ∧
      ∀ spin other, (creator spin).conjTranspose * creator other +
        creator other * (creator spin).conjTranspose = if spin = other then 1 else 0 :=
  PhysicsLogic.Papers.WittenIndex1982.RankOneCartan.the_two_creators_and_adjoints_satisfy_canonical_anticommutation
example (character : VacuumCharacter) :
    ∀ spin, weyl character * creator spin = -(creator spin * weyl character) :=
  PhysicsLogic.Papers.WittenIndex1982.RankOneCartan.weyl_reverses_each_actual_creator character
example (character : VacuumCharacter) :
    (physicalProjector character).conjTranspose = physicalProjector character ∧
      physicalProjector character * physicalProjector character = physicalProjector character ∧
        weyl character * physicalProjector character = physicalProjector character :=
  PhysicsLogic.Papers.WittenIndex1982.RankOneCartan.the_average_is_a_hermitian_projector character
example : Matrix.trace grading = 0 ∧ projectedSupertrace .invariant = 2 ∧
    projectedSupertrace .pseudoInvariant = -2 :=
  PhysicsLogic.Papers.WittenIndex1982.RankOneCartan.the_gauge_projected_traces_are_computed_not_assigned
example : numberOperator = Matrix.diagonal (fun label => (occupation label : Complex)) :=
  PhysicsLogic.Papers.WittenIndex1982.RankOneCartan.number_is_the_actual_occupation_operator
example (character : VacuumCharacter) (state : State) :
    (physicalProjector character).mulVec state = state ↔
      (weyl character).mulVec state = state :=
  PhysicsLogic.Papers.WittenIndex1982.RankOneCartan.the_projector_selects_exactly_the_gauge_invariant_states
    character state
example (length : Real) (character : VacuumCharacter) (state : State) :
    SourceGaugeStateAt length character (constantProfile state) ↔
      0 < length ∧ (weyl character).mulVec state = state :=
  PhysicsLogic.Papers.WittenIndex1982.RankOneCartan.constant_profiles_obey_the_full_coordinate_constraint_iff
    length character state
example (length : Real) (positive : 0 < length) :
    PeriodicAt length (constantProfile (basisState 0)) ∧ basisState 0 ≠ 0 ∧
      ¬SourceGaugeStateAt length .pseudoInvariant (constantProfile (basisState 0)) ∧
        SourceGaugeStateAt length .pseudoInvariant (constantProfile (basisState 1)) :=
  PhysicsLogic.Papers.WittenIndex1982.RankOneCartan.periodicity_alone_does_not_select_the_physical_constant_states
    length positive
example (length : Real) (positive : 0 < length) :
    SourceGaugeStateAt length .invariant (oddCoordinateProfile length) ∧
      oddCoordinateProfile length 0 = 0 ∧
        ∃ coordinates, oddCoordinateProfile length coordinates ≠ 0 :=
  PhysicsLogic.Papers.WittenIndex1982.RankOneCartan.the_joint_gauge_constraint_allows_odd_fermions_with_odd_coordinate_dependence
    length positive

universe u v w
variable {Volume : Type u} {Regime : Type v} {Energy : Type w}

example : ∀ (system : PeriodicIndexData Volume Regime Energy) (character : VacuumCharacter),
    system.PureN1SUTheory 2 → system.PeriodicWeakCouplingReduction →
    system.PeriodicCartanGaugeConstraintData → system.PeriodicZeroModeCalculationData 2 →
    (system.PureN1SUTheory 2 →
      system.PeriodicWeakCouplingReduction → system.PeriodicCartanGaugeConstraintData →
        system.PeriodicZeroModeCalculationData 2 →
          (system.index system.calculablePeriodic : Complex) = projectedSupertrace character) →
    (system.index system.calculablePeriodic).natAbs = 2 :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.periodic_rank_one_projector_determines_two_magnitude

example : ∀ (system : PeriodicIndexData Volume Regime Energy) (character : VacuumCharacter),
    system.PureN1SUTheory 2 → system.PeriodicWeakCouplingReduction →
    system.PeriodicCartanGaugeConstraintData → system.PeriodicZeroModeCalculationData 2 →
    (system.PureN1SUTheory 2 →
      system.PeriodicWeakCouplingReduction → system.PeriodicCartanGaugeConstraintData →
        system.PeriodicZeroModeCalculationData 2 →
          (system.index system.calculablePeriodic : Complex) = projectedSupertrace character) →
    system.PositiveEnergyCancellationPrinciple → system.PeriodicFiniteVolumeIndexSetup →
    system.IndexInvariantUnderAdmissibleDeformation → system.EveryPeriodicVolumeConnectsToCalculation →
    system.ZeroEnergyStateSetsGroundStateEnergy → system.PeriodicZeroEnergyLimitPrinciple →
    ¬system.InfiniteVolumeSupersymmetryBroken :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_rank_one_projector

#print axioms PhysicsLogic.Papers.WittenIndex1982.RankOneCartan.the_gauge_projected_traces_are_computed_not_assigned
#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_rank_one_projector
