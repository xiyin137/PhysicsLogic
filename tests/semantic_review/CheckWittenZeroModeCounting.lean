import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982

example : ∀ m : PseudoInvariantMultiplet,
    (Finset.range m.componentCount).sum (fun _ => (-1 : Int) ^ m.fermionSignExponent) =
      m.IndexContribution :=
  PhysicsLogic.Papers.WittenIndex1982.PseudoInvariantMultiplet.the_finite_component_supertrace_is_the_reported_index

example : ∀ t : InvariantPairTower,
    (Finset.range t.stateCount).sum (fun p => (-1 : Int) ^ t.fermionNumberAt p) =
      Int.ofNat t.stateCount :=
  PhysicsLogic.Papers.WittenIndex1982.InvariantPairTower.common_even_parity_evaluates_the_finite_supertrace

example : ∀ (m : PseudoInvariantMultiplet) (r : Nat),
    m.RealizesVConstruction r → m.fermionSignExponent = r + 1 →
      m.IndexContribution = -((-1 : Int) ^ m.twiceSpin * Int.ofNat m.componentCount) ∧
      m.IndexContribution.natAbs = r + 1 ∧ ¬m.HasSpinParity :=
  PhysicsLogic.Papers.WittenIndex1982.PseudoInvariantMultiplet.the_printed_v_grade_disagrees_with_spin_but_preserves_magnitude

-- Same component/spin geometry, different reported grades. Neither is a SYM model.
private def spinGradedRankOne : PseudoInvariantMultiplet := ⟨2, 1, 1⟩
private def printedGradedRankOne : PseudoInvariantMultiplet := ⟨2, 1, 2⟩

example : spinGradedRankOne.RealizesVConstruction 1 ∧ spinGradedRankOne.HasSpinParity ∧
    spinGradedRankOne.IndexContribution = -2 := by
  norm_num [spinGradedRankOne, PseudoInvariantMultiplet.RealizesVConstruction,
    PseudoInvariantMultiplet.HasSpinParity, PseudoInvariantMultiplet.IndexContribution]

example : printedGradedRankOne.RealizesVConstruction 1 ∧ ¬printedGradedRankOne.HasSpinParity ∧
    printedGradedRankOne.IndexContribution = 2 ∧
    pseudoInvariantBranchIndex 2 = printedGradedRankOne.IndexContribution := by
  norm_num [printedGradedRankOne, PseudoInvariantMultiplet.RealizesVConstruction,
    PseudoInvariantMultiplet.HasSpinParity, PseudoInvariantMultiplet.IndexContribution,
    pseudoInvariantBranchIndex]

variable {V R E : Type}

example : ∀ (s : IndexSystem V R E) (n : Nat),
    s.suRank n + 1 = n → (s.invariantPairTower n).stateCount = n →
      (s.pseudoInvariantMultiplet n).RealizesVConstruction (s.suRank n) →
      (s.index s.calculablePeriodic =
        (Finset.range (s.invariantPairTower n).stateCount).sum
          (fun p => (-1 : Int) ^ (s.invariantPairTower n).fermionNumberAt p) ∨
       s.index s.calculablePeriodic =
        (Finset.range (s.pseudoInvariantMultiplet n).componentCount).sum
          (fun _ => (-1 : Int) ^ (s.pseudoInvariantMultiplet n).fermionSignExponent)) →
      s.PeriodicIndexCalculation n :=
  PhysicsLogic.Papers.WittenIndex1982.IndexSystem.periodic_graded_sums_determine_reported_branches

example : ∀ (s : IndexSystem V R E) (n : Nat), s.PureN1SUTheory n →
    s.PeriodicWeakCouplingReduction → s.PeriodicCartanGaugeConstraintData →
    s.PeriodicZeroModeCalculationData n → s.PeriodicZeroModeIndexEvaluation →
    s.PositiveEnergyCancellationPrinciple → s.PeriodicFiniteVolumeIndexSetup →
    s.IndexInvariantUnderAdmissibleDeformation → s.EveryPeriodicVolumeConnectsToCalculation →
    s.ZeroEnergyStateSetsGroundStateEnergy → s.PeriodicZeroEnergyLimitPrinciple →
      ¬s.InfiniteVolumeSupersymmetryBroken :=
  PhysicsLogic.Papers.WittenIndex1982.IndexSystem.no_dynamical_supersymmetry_breaking_from_zero_mode_route

#print axioms PhysicsLogic.Papers.WittenIndex1982.IndexSystem.periodic_graded_sums_determine_reported_branches
#print axioms PhysicsLogic.Papers.WittenIndex1982.IndexSystem.no_dynamical_supersymmetry_breaking_from_zero_mode_route
