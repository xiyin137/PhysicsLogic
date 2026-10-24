import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982
universe u v w

example {Volume : Type u} {Regime : Type v} {Energy : Type w}
    (s : PeriodicIndexData Volume Regime Energy) (n : Nat)
    (frame : Matrix (Fin n) (Fin (n - 1)) Complex) (character : CartanFock.VacuumCharacter) :
    s.PhysicalCartanZeroModeTraceAt n frame character ↔
      (s.PureN1SUTheory n → s.PeriodicWeakCouplingReduction → s.PeriodicCartanGaugeConstraintData →
        s.PeriodicZeroModeCalculationData n → CartanFock.IsSUCartanFrame frame →
          ∀ rankIdentification : s.fermionicCartanZeroModePairCount s.periodicZeroModeTheory = n - 1,
            PeriodicModes.IsSUCartanPeriodBasis frame (s.periodBasisInSUFrame n rankIdentification) ∧
            (s.cartanGaugeActionReadout s.periodicZeroModeTheory n).WeylCartanCovarianceAt frame character ∧
            ((∀ state ∈ (s.cartanGaugeActionReadout s.periodicZeroModeTheory n).physicalStates,
              (s.cartanGaugeActionReadout s.periodicZeroModeTheory n).cartanProfile state ∈
                CartanFock.jointGaugeProfiles (s.periodBasisInSUFrame n rankIdentification)
                  (s.periodicCartanGaugeReadout s.calculablePeriodic).boxLength frame character) →
            (s.index s.calculablePeriodic : Complex) =
              LinearMap.trace Complex
                (CartanFock.constantGaugeProfiles (s.periodBasisInSUFrame n rankIdentification)
                  (s.periodicCartanGaugeReadout s.calculablePeriodic).boxLength frame character)
                (CartanFock.constantGaugeGrading (s.periodBasisInSUFrame n rankIdentification)
                  (s.periodicCartanGaugeReadout s.calculablePeriodic).boxLength frame character))) := Iff.rfl
