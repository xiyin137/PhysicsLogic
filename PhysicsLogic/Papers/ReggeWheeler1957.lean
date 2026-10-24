import PhysicsLogic.Framework.SchwarzschildMasterEquationReduction
import PhysicsLogic.Framework.SchwarzschildLinearModeStability

/-!
# Formal Logic of Regge and Wheeler 1957

This module parses the original stability analysis of a Schwarzschild
background. Linearization, tensor-harmonic parity decomposition, the odd
master equation, boundary exclusion of imaginary-frequency modes, the less
explicit even-sector argument, static interpretation, and first-order scope
remain separate proposition-valued routes.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ReggeWheeler1957

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

universe
  uSystem uMetric uPerturbation uParity uAngularMode uGauge uEquation
  uMasterVariable uCoordinate uPotential uFrequency uBoundary uApproximation
  uInterpretation

inductive Regime where
  | schwarzschildVacuum
  | linearFirstOrder
  | harmonicDecomposition
  | oddMasterReduction
  | oddBoundaryStability
  | evenBoundaryStability
  | staticSector
  | conclusionScope
deriving DecidableEq, Repr

inductive Theory where
  | vacuumGeneralRelativity
deriving DecidableEq, Repr

inductive World where
  | isolatedSphericalVacuumField
deriving DecidableEq, Repr

/-- The paper-local route to the odd-parity Schwarzschild master equation. -/
inductive ReggeWheelerOddMasterDerivation where
  | tensorHarmonicCanonicalGaugeOddRadialMasterPotential
deriving DecidableEq, Repr

/-- The paper-local wormhole-boundary growing-mode exclusion derivation. -/
inductive ReggeWheelerGrowingModeExclusionDerivation where
  | wormholeMismatchAndEvenBoundaryExtension
deriving DecidableEq, Repr

/-- The original odd master calculation joined to its wormhole argument. -/
inductive ReggeWheelerMasterBoundaryHandoffDerivation where
  | originalOddMasterWormholeMismatchAndQualifiedEvenExtension
deriving DecidableEq, Repr

/-- Source-valued exterior data for the original odd-parity equations
(23)-(26b), without identifying the effective wave number with the
Schwarzschild potential. -/
structure OriginalOddExteriorReadout where
  massValue : Real
  radiusValue : Real
  angularModeValue : Real
  lapseValue : Real
  inverseRadialMetricValue : Real
  tortoiseDerivativeValue : Real
  radialMetricAmplitudeValue : Real
  masterAmplitudeValue : Real
  frequencyValue : Real
  effectivePotentialValue : Real
  effectiveWaveNumberSquaredValue : Real
  masterSecondDerivativeValue : Real

namespace OriginalOddExteriorReadout

def HasSchwarzschildExteriorMetric
    (readout : OriginalOddExteriorReadout) : Prop :=
  0 < readout.massValue ∧
    2 * readout.massValue < readout.radiusValue ∧
      1 < readout.angularModeValue ∧
        readout.lapseValue =
          1 - 2 * readout.massValue / readout.radiusValue ∧
          readout.inverseRadialMetricValue = readout.lapseValue

def HasPrintedTortoiseCoordinate
    (readout : OriginalOddExteriorReadout) : Prop :=
  readout.tortoiseDerivativeValue = 1 / readout.lapseValue

def HasPrintedOddMasterVariable
    (readout : OriginalOddExteriorReadout) : Prop :=
  readout.masterAmplitudeValue =
      readout.lapseValue * readout.radialMetricAmplitudeValue /
        readout.radiusValue ∧
    readout.masterAmplitudeValue ≠ 0

def HasPrintedOddEffectivePotential
    (readout : OriginalOddExteriorReadout) : Prop :=
  readout.effectivePotentialValue =
      readout.lapseValue *
        (readout.angularModeValue * (readout.angularModeValue + 1) /
            readout.radiusValue ^ 2 -
          6 * readout.massValue / readout.radiusValue ^ 3) ∧
    0 < readout.effectivePotentialValue

def HasPrintedOddWaveEquation
    (readout : OriginalOddExteriorReadout) : Prop :=
  readout.effectiveWaveNumberSquaredValue =
      readout.frequencyValue ^ 2 - readout.effectivePotentialValue ∧
    readout.masterSecondDerivativeValue +
        readout.effectiveWaveNumberSquaredValue *
          readout.masterAmplitudeValue =
      0

def HasOriginalOddMasterReduction
    (readout : OriginalOddExteriorReadout) : Prop :=
  readout.HasSchwarzschildExteriorMetric ∧
    readout.HasPrintedTortoiseCoordinate ∧
      readout.HasPrintedOddMasterVariable ∧
        readout.HasPrintedOddEffectivePotential ∧
          readout.HasPrintedOddWaveEquation

noncomputable def originalExteriorAtThreeSchwarzschildMasses :
    OriginalOddExteriorReadout where
  massValue := 1
  radiusValue := 3
  angularModeValue := 2
  lapseValue := 1 / 3
  inverseRadialMetricValue := 1 / 3
  tortoiseDerivativeValue := 3
  radialMetricAmplitudeValue := 9
  masterAmplitudeValue := 1
  frequencyValue := 1
  effectivePotentialValue := 4 / 27
  effectiveWaveNumberSquaredValue := 23 / 27
  masterSecondDerivativeValue := -(23 / 27)

theorem
    original_schwarzschild_exterior_realizes_the_tortoise_potential_and_odd_wave_equation :
    originalExteriorAtThreeSchwarzschildMasses.HasOriginalOddMasterReduction := by
  norm_num [HasOriginalOddMasterReduction, HasSchwarzschildExteriorMetric,
    HasPrintedTortoiseCoordinate, HasPrintedOddMasterVariable,
    HasPrintedOddEffectivePotential, HasPrintedOddWaveEquation,
    originalExteriorAtThreeSchwarzschildMasses]
  exact (div_self (by norm_num : (3 : Real) ≠ 0)).symm

end OriginalOddExteriorReadout

/-- The original paper's two-ended wormhole boundary problem retains
independent ingoing/outgoing amplitudes and smooth continuation, not an
invented divergent inner mode. -/
structure OriginalWormholeBoundaryReadout where
  asymptoticRegionCount : Nat
  ingoingAmplitudeValue : Real
  outgoingAmplitudeValue : Real
  outerDecayRateValue : Real
  innerDecayRateValue : Real
  imaginaryFrequencySquaredValue : Real
  growthRateValue : Real
  throatContinuationResidualValue : Real
  admissibleGrowingOddModeCount : Nat

namespace OriginalWormholeBoundaryReadout

def HasTwoEndedWormhole
    (readout : OriginalWormholeBoundaryReadout) : Prop :=
  readout.asymptoticRegionCount = 2 ∧
    0 < readout.ingoingAmplitudeValue ∧
      0 < readout.outgoingAmplitudeValue

def HasUnequalIngoingAndOutgoingWaves
    (readout : OriginalWormholeBoundaryReadout) : Prop :=
  readout.ingoingAmplitudeValue ≠ readout.outgoingAmplitudeValue

def HasDoubleEndedDecay
    (readout : OriginalWormholeBoundaryReadout) : Prop :=
  0 < readout.outerDecayRateValue ∧ 0 < readout.innerDecayRateValue

def HasImaginaryGrowingFrequency
    (readout : OriginalWormholeBoundaryReadout) : Prop :=
  readout.imaginaryFrequencySquaredValue < 0 ∧
    0 < readout.growthRateValue ∧
      readout.growthRateValue ^ 2 =
        -readout.imaginaryFrequencySquaredValue

def HasFailedSmoothThroatContinuation
    (readout : OriginalWormholeBoundaryReadout) : Prop :=
  readout.HasDoubleEndedDecay ∧
    readout.throatContinuationResidualValue ≠ 0

def HasSourceOddGrowingModeExclusion
    (readout : OriginalWormholeBoundaryReadout) : Prop :=
  readout.HasTwoEndedWormhole ∧
    readout.HasImaginaryGrowingFrequency ∧
      readout.HasFailedSmoothThroatContinuation ∧
        readout.admissibleGrowingOddModeCount = 0

noncomputable def originalTwoEndedWormholeBoundary :
    OriginalWormholeBoundaryReadout where
  asymptoticRegionCount := 2
  ingoingAmplitudeValue := 1
  outgoingAmplitudeValue := 2
  outerDecayRateValue := 1
  innerDecayRateValue := 1
  imaginaryFrequencySquaredValue := -1
  growthRateValue := 1
  throatContinuationResidualValue := 1
  admissibleGrowingOddModeCount := 0

theorem
    original_wormhole_has_double_ended_decay_but_no_smooth_growing_mode :
    originalTwoEndedWormholeBoundary.HasSourceOddGrowingModeExclusion := by
  norm_num [HasSourceOddGrowingModeExclusion, HasTwoEndedWormhole,
    HasImaginaryGrowingFrequency,
    HasFailedSmoothThroatContinuation, HasDoubleEndedDecay,
    originalTwoEndedWormholeBoundary]

end OriginalWormholeBoundaryReadout

/-- Independent even constraint (28), distinct static wormhole-source
solutions, and the strictly first-order scope of the 1957 analysis. -/
structure OriginalEvenStaticScopeReadout where
  constraintMassValue : Real
  constraintRadiusValue : Real
  evenConstraintResidualValue : Real
  evenConstraintRadialDerivativeValue : Real
  evenConstraintTransportCoefficientValue : Real
  firstOrderEvenEquationCount : Nat
  secondOrderEvenEquationCount : Nat
  independentEvenConstraintCount : Nat
  unconstrainedSpuriousEvenSolutionCount : Nat
  constrainedSpuriousEvenSolutionCount : Nat
  convenientEvenPotentialCount : Nat
  laterZerilliPotentialCount : Nat
  dynamicFrequencyValue : Real
  staticFrequencyValue : Real
  staticOddSolutionCount : Nat
  staticEvenSolutionCount : Nat
  presentRegionSourceCount : Nat
  otherWormholeRegionSourceCount : Nat
  analyzedOddModeCount : Nat
  analyzedEvenModeCount : Nat
  nonlinearResidualValue : Real
  nonlinearStabilityClaimCount : Nat

namespace OriginalEvenStaticScopeReadout

def HasEquationTwentyNineFirstIntegralTransport
    (readout : OriginalEvenStaticScopeReadout) : Prop :=
  0 < readout.constraintMassValue ∧
    2 * readout.constraintMassValue < readout.constraintRadiusValue ∧
      readout.evenConstraintTransportCoefficientValue =
          (readout.constraintMassValue / readout.constraintRadiusValue ^ 2) /
            (1 - 2 * readout.constraintMassValue /
              readout.constraintRadiusValue) ∧
        readout.evenConstraintRadialDerivativeValue +
            readout.evenConstraintTransportCoefficientValue *
              readout.evenConstraintResidualValue =
          0

def HasIndependentEvenConstraint
    (readout : OriginalEvenStaticScopeReadout) : Prop :=
  readout.firstOrderEvenEquationCount = 3 ∧
    readout.secondOrderEvenEquationCount = 3 ∧
      readout.independentEvenConstraintCount = 1 ∧
        0 < readout.unconstrainedSpuriousEvenSolutionCount ∧
          readout.constrainedSpuriousEvenSolutionCount = 0 ∧
            readout.dynamicFrequencyValue ≠ 0 ∧
              readout.evenConstraintResidualValue = 0 ∧
                readout.HasEquationTwentyNineFirstIntegralTransport

def HasNoOriginalEvenPotential
    (readout : OriginalEvenStaticScopeReadout) : Prop :=
  readout.convenientEvenPotentialCount = 0 ∧
    readout.laterZerilliPotentialCount = 0

def HasSeparateTwoEndedStaticAnalysis
    (readout : OriginalEvenStaticScopeReadout) : Prop :=
  readout.staticFrequencyValue = 0 ∧
    readout.dynamicFrequencyValue ≠ readout.staticFrequencyValue ∧
      0 < readout.staticOddSolutionCount ∧
        0 < readout.staticEvenSolutionCount ∧
          0 < readout.presentRegionSourceCount ∧
            0 < readout.otherWormholeRegionSourceCount

def HasOnlyFirstOrderModeStability
    (readout : OriginalEvenStaticScopeReadout) : Prop :=
  0 < readout.analyzedOddModeCount ∧
    0 < readout.analyzedEvenModeCount ∧
      readout.nonlinearResidualValue ≠ 0 ∧
        readout.nonlinearStabilityClaimCount = 0

noncomputable def originalConstrainedEvenStaticAndLinearScope :
    OriginalEvenStaticScopeReadout where
  constraintMassValue := 1
  constraintRadiusValue := 3
  evenConstraintResidualValue := 0
  evenConstraintRadialDerivativeValue := 0
  evenConstraintTransportCoefficientValue := 1 / 3
  firstOrderEvenEquationCount := 3
  secondOrderEvenEquationCount := 3
  independentEvenConstraintCount := 1
  unconstrainedSpuriousEvenSolutionCount := 1
  constrainedSpuriousEvenSolutionCount := 0
  convenientEvenPotentialCount := 0
  laterZerilliPotentialCount := 0
  dynamicFrequencyValue := 1
  staticFrequencyValue := 0
  staticOddSolutionCount := 1
  staticEvenSolutionCount := 1
  presentRegionSourceCount := 1
  otherWormholeRegionSourceCount := 1
  analyzedOddModeCount := 1
  analyzedEvenModeCount := 1
  nonlinearResidualValue := 1 / 100
  nonlinearStabilityClaimCount := 0

theorem original_even_constraint_static_sources_and_first_order_scope_are_inhabited :
    originalConstrainedEvenStaticAndLinearScope.HasIndependentEvenConstraint ∧
      originalConstrainedEvenStaticAndLinearScope.HasNoOriginalEvenPotential ∧
        originalConstrainedEvenStaticAndLinearScope.HasSeparateTwoEndedStaticAnalysis ∧
          originalConstrainedEvenStaticAndLinearScope.HasOnlyFirstOrderModeStability := by
  norm_num [HasIndependentEvenConstraint,
    HasEquationTwentyNineFirstIntegralTransport, HasNoOriginalEvenPotential,
    HasSeparateTwoEndedStaticAnalysis, HasOnlyFirstOrderModeStability,
    originalConstrainedEvenStaticAndLinearScope]

end OriginalEvenStaticScopeReadout

structure ReggeWheelerTypes where
  System : Type uSystem
  Metric : Type uMetric
  Perturbation : Type uPerturbation
  Parity : Type uParity
  AngularMode : Type uAngularMode
  Gauge : Type uGauge
  Equation : Type uEquation
  MasterVariable : Type uMasterVariable
  Coordinate : Type uCoordinate
  Potential : Type uPotential
  Frequency : Type uFrequency
  BoundaryCondition : Type uBoundary
  Approximation : Type uApproximation
  Interpretation : Type uInterpretation

structure Framework (T : ReggeWheelerTypes) where
  system : T.System
  schwarzschildMetric : T.Metric
  perturbationFamily : T.Perturbation
  oddPerturbation : T.Perturbation
  evenPerturbation : T.Perturbation
  oddParity : T.Parity
  evenParity : T.Parity
  angularMode : T.AngularMode
  canonicalGauge : T.Gauge
  linearizedEquation : T.Equation
  oddRadialSystem : T.Equation
  evenRadialSystem : T.Equation
  evenConstraint : T.Equation
  oddMasterEquation : T.Equation
  oddMasterVariable : T.MasterVariable
  tortoiseCoordinate : T.Coordinate
  oddEffectivePotential : T.Potential
  imaginaryFrequency : T.Frequency
  realFrequency : T.Frequency
  outerRegularity : T.BoundaryCondition
  innerWormholeMatching : T.BoundaryCondition
  linearApproximation : T.Approximation
  jwkbApproximation : T.Approximation
  externalSourceInterpretation : T.Interpretation
  originalOddExteriorReadout : OriginalOddExteriorReadout
  originalWormholeBoundaryReadout : OriginalWormholeBoundaryReadout
  originalEvenStaticScopeReadout : OriginalEvenStaticScopeReadout

  schwarzschildMassValueAt : T.Metric -> Real
  angularMomentumNumberAt : T.AngularMode -> Nat
  frequencyValueAt : T.Frequency -> Real
  oddHOneAmplitudeValueAt : T.Perturbation -> Real -> Real
  masterVariableValueAt : T.MasterVariable -> Real -> Real
  secondTortoiseDerivativeValueAt :
    T.MasterVariable -> T.Coordinate -> Real -> Real
  tortoiseRadialDerivativeValueAt :
    T.Coordinate -> T.Metric -> Real -> Real
  metricNuValueAt : T.Metric -> Real -> Real
  metricLambdaValueAt : T.Metric -> Real -> Real
  effectiveWaveNumberSquaredValueAt : T.Potential -> Real -> Real

  validity : ValidityContext T.System Regime

  schwarzschildMetricSelectedAt :
    T.Metric -> T.System -> Regime -> Prop
  vacuumEinsteinEquationSatisfiedAt :
    T.Metric -> T.System -> Regime -> Prop
  smallPerturbationFamilySelectedAt :
    T.Perturbation -> T.Metric -> T.System -> Regime -> Prop
  firstOrderTruncationSelectedAt :
    T.Approximation -> T.Perturbation -> T.System -> Regime -> Prop
  linearizedVacuumEquationDerivedAt :
    T.Equation -> T.Perturbation -> T.Metric -> T.Approximation -> T.System ->
      Regime -> Prop
  separatedFrequencyModesSelectedAt :
    T.Perturbation -> T.Frequency -> T.System -> Regime -> Prop

  tensorHarmonicDecompositionCalculatedAt :
    T.Perturbation -> T.AngularMode -> T.System -> Regime -> Prop
  oddParityClassDefinedAt :
    T.Perturbation -> T.Parity -> T.AngularMode -> T.System -> Regime -> Prop
  evenParityClassDefinedAt :
    T.Perturbation -> T.Parity -> T.AngularMode -> T.System -> Regime -> Prop
  angularMomentumAndParityConservedAt :
    T.AngularMode -> T.Parity -> T.System -> Regime -> Prop
  gaugeFreedomIdentifiedAt :
    T.Gauge -> T.Perturbation -> T.System -> Regime -> Prop
  canonicalGaugeReductionCalculatedAt :
    T.Gauge -> T.Perturbation -> T.Perturbation -> T.System -> Regime -> Prop

  oddRadialSystemDerivedAt :
    T.Equation -> T.Perturbation -> T.Equation -> T.System -> Regime -> Prop
  oddMasterVariableDefinedAt :
    T.MasterVariable -> T.Perturbation -> T.System -> Regime -> Prop
  tortoiseCoordinateDefinedAt :
    T.Coordinate -> T.Metric -> T.System -> Regime -> Prop
  oddMasterEquationDerivedAt :
    T.Equation -> T.MasterVariable -> T.Coordinate -> T.Frequency ->
      T.Potential -> T.System -> Regime -> Prop
  oddEffectivePotentialCalculatedAt :
    T.Potential -> T.Metric -> T.AngularMode -> T.System -> Regime -> Prop
  oddPotentialBoundaryBehaviorCalculatedAt :
    T.Potential -> T.BoundaryCondition -> T.BoundaryCondition -> T.System ->
      Regime -> Prop

  outerRegularitySelectedAt :
    T.BoundaryCondition -> T.Perturbation -> T.System -> Regime -> Prop
  innerWormholeMatchingSelectedAt :
    T.BoundaryCondition -> T.Perturbation -> T.System -> Regime -> Prop
  imaginaryFrequencyRepresentsGrowthAt :
    T.Frequency -> T.Perturbation -> T.System -> Regime -> Prop
  oddImaginaryFrequencyBehaviorCalculatedAt :
    T.Equation -> T.Frequency -> T.BoundaryCondition -> T.System -> Regime ->
      Prop
  oddOuterDecayCannotMatchInnerRegularityAt :
    T.Equation -> T.BoundaryCondition -> T.BoundaryCondition -> T.System ->
      Regime -> Prop
  noAdmissibleGrowingOddModeAt :
    T.Perturbation -> T.Frequency -> T.System -> Regime -> Prop
  realFrequencyOddModesOscillatoryAt :
    T.Perturbation -> T.Frequency -> T.System -> Regime -> Prop

  evenRadialSystemDerivedAt :
    T.Equation -> T.Perturbation -> T.Equation -> T.System -> Regime -> Prop
  evenAlgebraicConstraintDerivedAt :
    T.Equation -> T.Equation -> T.System -> Regime -> Prop
  evenConstraintRemovesSpuriousSolutionsAt :
    T.Equation -> T.Perturbation -> T.System -> Regime -> Prop
  convenientEvenEffectivePotentialAbsentAt : T.System -> Regime -> Prop
  evenBoundaryBehaviorCalculatedAt :
    T.Equation -> T.BoundaryCondition -> T.BoundaryCondition -> T.System ->
      Regime -> Prop
  oddBoundaryArgumentExtendedToEvenAt :
    T.Equation -> T.Perturbation -> T.System -> Regime -> Prop
  noAdmissibleGrowingEvenModeAt :
    T.Perturbation -> T.Frequency -> T.System -> Regime -> Prop

  staticSolutionsCalculatedAt :
    T.Perturbation -> T.Equation -> T.System -> Regime -> Prop
  staticSolutionsInterpretedAsExternalSourcesAt :
    T.Interpretation -> T.Perturbation -> T.System -> Regime -> Prop
  staticSectorSeparatedFromDynamicalStabilityAt :
    T.Perturbation -> T.System -> Regime -> Prop

  exactRadialSolutionAvoidedAt : T.System -> Regime -> Prop
  jwkbApproximationUsedAt :
    T.Approximation -> T.Equation -> T.System -> Regime -> Prop
  completeModeFamilyAssertedAt :
    T.Perturbation -> T.System -> Regime -> Prop
  linearModeStabilityConcludedAt :
    T.Metric -> T.Perturbation -> T.System -> Regime -> Prop
  nonlinearStabilityNotClaimedAt : T.Metric -> T.System -> Regime -> Prop

  theoryUsesSystem : Theory -> T.System -> Prop
  systemRepresentsWorld : T.System -> World -> Prop

namespace Framework

variable {T : ReggeWheelerTypes}

/-! ## Linearized Schwarzschild perturbation problem, pp. 1063-1064 -/

def LinearProblemSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .schwarzschildVacuum ∧
    framework.schwarzschildMetricSelectedAt
        framework.schwarzschildMetric framework.system
          .schwarzschildVacuum ∧
      framework.vacuumEinsteinEquationSatisfiedAt
          framework.schwarzschildMetric framework.system
            .schwarzschildVacuum ∧
        framework.smallPerturbationFamilySelectedAt
            framework.perturbationFamily framework.schwarzschildMetric
              framework.system .linearFirstOrder ∧
          framework.firstOrderTruncationSelectedAt
            framework.linearApproximation framework.perturbationFamily
              framework.system .linearFirstOrder

def LinearProblemResult (framework : Framework T) : Prop :=
  framework.linearizedVacuumEquationDerivedAt
      framework.linearizedEquation framework.perturbationFamily
        framework.schwarzschildMetric framework.linearApproximation
          framework.system .linearFirstOrder ∧
    framework.separatedFrequencyModesSelectedAt
      framework.perturbationFamily framework.realFrequency framework.system
        .linearFirstOrder

def LinearProblemCalculation (framework : Framework T) : Prop :=
  framework.LinearProblemSetup -> framework.LinearProblemResult

def EstablishedLinearProblem (framework : Framework T) : Prop :=
  framework.LinearProblemSetup ∧
    framework.LinearProblemResult

theorem first_order_vacuum_equations_define_the_mode_problem
    (framework : Framework T)
    (setup : framework.LinearProblemSetup)
    (calculation : framework.LinearProblemCalculation) :
    framework.EstablishedLinearProblem := by
  exact ⟨setup, calculation setup⟩

/-! ## Tensor harmonics, parity, and canonical gauge, pp. 1064-1066 -/

def ParityDecompositionSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .harmonicDecomposition

def ParityDecompositionResult (framework : Framework T) : Prop :=
  framework.tensorHarmonicDecompositionCalculatedAt
      framework.perturbationFamily framework.angularMode framework.system
        .harmonicDecomposition ∧
    framework.oddParityClassDefinedAt
        framework.oddPerturbation framework.oddParity framework.angularMode
          framework.system .harmonicDecomposition ∧
      framework.evenParityClassDefinedAt
          framework.evenPerturbation framework.evenParity
            framework.angularMode framework.system .harmonicDecomposition ∧
        framework.angularMomentumAndParityConservedAt
            framework.angularMode framework.oddParity framework.system
              .harmonicDecomposition ∧
          framework.angularMomentumAndParityConservedAt
              framework.angularMode framework.evenParity framework.system
                .harmonicDecomposition ∧
            framework.gaugeFreedomIdentifiedAt
                framework.canonicalGauge framework.perturbationFamily
                  framework.system .harmonicDecomposition ∧
              framework.canonicalGaugeReductionCalculatedAt
                  framework.canonicalGauge framework.perturbationFamily
                    framework.oddPerturbation framework.system
                      .harmonicDecomposition ∧
                framework.canonicalGaugeReductionCalculatedAt
                  framework.canonicalGauge framework.perturbationFamily
                    framework.evenPerturbation framework.system
                      .harmonicDecomposition

def ParityDecompositionCalculation (framework : Framework T) : Prop :=
  framework.EstablishedLinearProblem ->
    framework.ParityDecompositionSetup ->
      framework.ParityDecompositionResult

def EstablishedParityDecomposition (framework : Framework T) : Prop :=
  framework.EstablishedLinearProblem ∧
    framework.ParityDecompositionSetup ∧
      framework.ParityDecompositionResult

theorem tensor_harmonics_and_gauge_split_odd_and_even_modes
    (framework : Framework T)
    (linear : framework.EstablishedLinearProblem)
    (setup : framework.ParityDecompositionSetup)
    (calculation : framework.ParityDecompositionCalculation) :
    framework.EstablishedParityDecomposition := by
  exact ⟨linear, setup, calculation linear setup⟩

/-! ## Odd-parity master equation and potential, pp. 1066-1068 -/

def OddMasterSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .oddMasterReduction

/--
Original journal p. 1066, equations (23)-(25) and (26b). The radial
amplitudes, derivatives, metric functions, and effective-wave-number values
are explicit imported paper-local data; this proposition retains the printed
relations without claiming that Lean differentiates or solves the radial
equation.
-/
noncomputable def PrintedOddMasterEquationsTwentyThreeThroughTwentySixB
    (framework : Framework T) : Prop :=
  let mass := framework.schwarzschildMassValueAt framework.schwarzschildMetric
  let ell : Real :=
    framework.angularMomentumNumberAt framework.angularMode
  let frequency := framework.frequencyValueAt framework.realFrequency
  0 < mass ∧
    ∀ radius : Real,
      2 * mass < radius ->
        framework.masterVariableValueAt
            framework.oddMasterVariable radius =
          (1 - 2 * mass / radius) *
              framework.oddHOneAmplitudeValueAt
                framework.oddPerturbation radius /
            radius ∧
          framework.secondTortoiseDerivativeValueAt
              framework.oddMasterVariable framework.tortoiseCoordinate
                radius +
              framework.effectiveWaveNumberSquaredValueAt
                  framework.oddEffectivePotential radius *
                framework.masterVariableValueAt
                  framework.oddMasterVariable radius = 0 ∧
            framework.tortoiseRadialDerivativeValueAt
                framework.tortoiseCoordinate framework.schwarzschildMetric
                  radius =
              Real.exp
                ((framework.metricLambdaValueAt
                    framework.schwarzschildMetric radius -
                  framework.metricNuValueAt
                    framework.schwarzschildMetric radius) / 2) ∧
              framework.effectiveWaveNumberSquaredValueAt
                  framework.oddEffectivePotential radius =
                frequency ^ 2 -
                    ell * (ell + 1) *
                        Real.exp
                          (framework.metricNuValueAt
                            framework.schwarzschildMetric radius) /
                      radius ^ 2 +
                  6 * mass *
                      Real.exp
                        (framework.metricNuValueAt
                          framework.schwarzschildMetric radius) /
                    radius ^ 3 ∧
                Real.exp
                    (framework.metricNuValueAt
                      framework.schwarzschildMetric radius) =
                  1 - 2 * mass / radius ∧
                  Real.exp
                      (-framework.metricLambdaValueAt
                        framework.schwarzschildMetric radius) =
                    1 - 2 * mass / radius

noncomputable def OriginalOddExteriorValuesAt
    (framework : Framework T) : Prop :=
  let readout := framework.originalOddExteriorReadout
  readout.massValue =
      framework.schwarzschildMassValueAt framework.schwarzschildMetric ∧
    readout.angularModeValue =
        framework.angularMomentumNumberAt framework.angularMode ∧
      readout.frequencyValue =
          framework.frequencyValueAt framework.realFrequency ∧
        readout.radialMetricAmplitudeValue =
            framework.oddHOneAmplitudeValueAt framework.oddPerturbation
              readout.radiusValue ∧
          readout.masterAmplitudeValue =
              framework.masterVariableValueAt framework.oddMasterVariable
                readout.radiusValue ∧
            readout.masterSecondDerivativeValue =
                framework.secondTortoiseDerivativeValueAt
                  framework.oddMasterVariable framework.tortoiseCoordinate
                    readout.radiusValue ∧
              readout.tortoiseDerivativeValue =
                  framework.tortoiseRadialDerivativeValueAt
                    framework.tortoiseCoordinate framework.schwarzschildMetric
                      readout.radiusValue ∧
                readout.effectiveWaveNumberSquaredValue =
                    framework.effectiveWaveNumberSquaredValueAt
                      framework.oddEffectivePotential readout.radiusValue ∧
                  readout.lapseValue =
                      Real.exp
                        (framework.metricNuValueAt framework.schwarzschildMetric
                          readout.radiusValue) ∧
                    readout.inverseRadialMetricValue =
                        Real.exp
                          (-framework.metricLambdaValueAt
                            framework.schwarzschildMetric readout.radiusValue) ∧
                      readout.HasOriginalOddMasterReduction

def OddMasterResult (framework : Framework T) : Prop :=
  framework.oddRadialSystemDerivedAt
      framework.oddRadialSystem framework.oddPerturbation
        framework.linearizedEquation framework.system .oddMasterReduction ∧
    framework.oddMasterVariableDefinedAt
        framework.oddMasterVariable framework.oddPerturbation framework.system
          .oddMasterReduction ∧
      framework.tortoiseCoordinateDefinedAt
          framework.tortoiseCoordinate framework.schwarzschildMetric
            framework.system .oddMasterReduction ∧
        framework.oddEffectivePotentialCalculatedAt
            framework.oddEffectivePotential framework.schwarzschildMetric
              framework.angularMode framework.system .oddMasterReduction ∧
          framework.oddMasterEquationDerivedAt
              framework.oddMasterEquation framework.oddMasterVariable
                framework.tortoiseCoordinate framework.realFrequency
                  framework.oddEffectivePotential framework.system
                    .oddMasterReduction ∧
            framework.PrintedOddMasterEquationsTwentyThreeThroughTwentySixB ∧
              framework.oddPotentialBoundaryBehaviorCalculatedAt
                framework.oddEffectivePotential framework.outerRegularity
                  framework.innerWormholeMatching framework.system
                    .oddMasterReduction ∧
                framework.OriginalOddExteriorValuesAt

def OddMasterCalculation (framework : Framework T) : Prop :=
  framework.EstablishedParityDecomposition ->
    framework.OddMasterSetup ->
      framework.OddMasterResult

theorem odd_master_calculation_retains_printed_equations_twenty_three_through_twenty_six_b
    (framework : Framework T)
    (parity : framework.EstablishedParityDecomposition)
    (setup : framework.OddMasterSetup)
    (calculation : framework.OddMasterCalculation) :
    framework.PrintedOddMasterEquationsTwentyThreeThroughTwentySixB := by
  exact (calculation parity setup).2.2.2.2.2.1

def EstablishedOddMasterReduction (framework : Framework T) : Prop :=
  framework.EstablishedParityDecomposition ∧
    framework.OddMasterSetup ∧
      framework.OddMasterResult

theorem odd_radial_equations_reduce_to_a_single_effective_potential_equation
    (framework : Framework T)
    (parity : framework.EstablishedParityDecomposition)
    (setup : framework.OddMasterSetup)
    (calculation : framework.OddMasterCalculation)
    (printedEquations :
      framework.PrintedOddMasterEquationsTwentyThreeThroughTwentySixB) :
    framework.EstablishedOddMasterReduction := by
  rcases calculation parity setup with
    ⟨radial, masterVariable, tortoise, potential, equation,
      _calculatedEquations, boundaries, sourceExterior⟩
  exact
    ⟨parity, setup, radial, masterVariable, tortoise, potential, equation,
      printedEquations, boundaries, sourceExterior⟩

theorem odd_master_route_retains_original_exterior_tortoise_and_potential_values
    (framework : Framework T)
    (parity : framework.EstablishedParityDecomposition)
    (setup : framework.OddMasterSetup)
    (calculation : framework.OddMasterCalculation) :
    framework.OriginalOddExteriorValuesAt := by
  exact (calculation parity setup).2.2.2.2.2.2.2

/-! ## Odd-parity boundary exclusion of growing modes, pp. 1068-1069 -/

def OddStabilitySetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .oddBoundaryStability ∧
    framework.outerRegularitySelectedAt
        framework.outerRegularity framework.oddPerturbation framework.system
          .oddBoundaryStability ∧
      framework.innerWormholeMatchingSelectedAt
        framework.innerWormholeMatching framework.oddPerturbation
          framework.system .oddBoundaryStability ∧
        framework.imaginaryFrequencyRepresentsGrowthAt
          framework.imaginaryFrequency framework.oddPerturbation
            framework.system .oddBoundaryStability

def OddStabilityResult (framework : Framework T) : Prop :=
  framework.oddImaginaryFrequencyBehaviorCalculatedAt
      framework.oddMasterEquation framework.imaginaryFrequency
        framework.outerRegularity framework.system .oddBoundaryStability ∧
    framework.oddOuterDecayCannotMatchInnerRegularityAt
        framework.oddMasterEquation framework.outerRegularity
          framework.innerWormholeMatching framework.system
            .oddBoundaryStability ∧
      framework.noAdmissibleGrowingOddModeAt
          framework.oddPerturbation framework.imaginaryFrequency
            framework.system .oddBoundaryStability ∧
        framework.realFrequencyOddModesOscillatoryAt
          framework.oddPerturbation framework.realFrequency framework.system
            .oddBoundaryStability ∧
          framework.originalWormholeBoundaryReadout.HasSourceOddGrowingModeExclusion

def OddStabilityCalculation (framework : Framework T) : Prop :=
  framework.EstablishedOddMasterReduction ->
    framework.OddStabilitySetup ->
      framework.OddStabilityResult

def EstablishedOddModeStability (framework : Framework T) : Prop :=
  framework.EstablishedOddMasterReduction ∧
    framework.OddStabilitySetup ∧
      framework.OddStabilityResult

theorem incompatible_inner_and_outer_behavior_excludes_growing_odd_modes
    (framework : Framework T)
    (master : framework.EstablishedOddMasterReduction)
    (setup : framework.OddStabilitySetup)
    (calculation : framework.OddStabilityCalculation) :
    framework.EstablishedOddModeStability := by
  exact ⟨master, setup, calculation master setup⟩

theorem odd_stability_route_retains_double_decay_and_failed_wormhole_continuation
    (framework : Framework T)
    (master : framework.EstablishedOddMasterReduction)
    (setup : framework.OddStabilitySetup)
    (calculation : framework.OddStabilityCalculation) :
    framework.originalWormholeBoundaryReadout
      |>.HasSourceOddGrowingModeExclusion := by
  exact (calculation master setup).2.2.2.2

/-! ## Even-parity constrained system and stability claim, pp. 1066-1069 -/

def EvenStabilitySetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .evenBoundaryStability

def EvenStabilityResult (framework : Framework T) : Prop :=
  framework.evenRadialSystemDerivedAt
      framework.evenRadialSystem framework.evenPerturbation
        framework.linearizedEquation framework.system .evenBoundaryStability ∧
    framework.evenAlgebraicConstraintDerivedAt
        framework.evenConstraint framework.evenRadialSystem framework.system
          .evenBoundaryStability ∧
      framework.evenConstraintRemovesSpuriousSolutionsAt
          framework.evenConstraint framework.evenPerturbation framework.system
            .evenBoundaryStability ∧
        framework.convenientEvenEffectivePotentialAbsentAt
            framework.system .evenBoundaryStability ∧
          framework.evenBoundaryBehaviorCalculatedAt
              framework.evenRadialSystem framework.outerRegularity
                framework.innerWormholeMatching framework.system
                  .evenBoundaryStability ∧
            framework.oddBoundaryArgumentExtendedToEvenAt
                framework.evenRadialSystem framework.evenPerturbation
                  framework.system .evenBoundaryStability ∧
              framework.noAdmissibleGrowingEvenModeAt
                framework.evenPerturbation framework.imaginaryFrequency
                  framework.system .evenBoundaryStability ∧
                framework.originalEvenStaticScopeReadout.HasIndependentEvenConstraint ∧
                  framework.originalEvenStaticScopeReadout.HasNoOriginalEvenPotential

def EvenStabilityCalculation (framework : Framework T) : Prop :=
  framework.EstablishedParityDecomposition ->
    framework.EstablishedOddModeStability ->
      framework.EvenStabilitySetup ->
        framework.EvenStabilityResult

def EstablishedEvenModeStability (framework : Framework T) : Prop :=
  framework.EstablishedParityDecomposition ∧
    framework.EstablishedOddModeStability ∧
      framework.EvenStabilitySetup ∧
        framework.EvenStabilityResult

theorem constrained_even_equations_extend_the_boundary_stability_argument
    (framework : Framework T)
    (parity : framework.EstablishedParityDecomposition)
    (odd : framework.EstablishedOddModeStability)
    (setup : framework.EvenStabilitySetup)
    (calculation : framework.EvenStabilityCalculation) :
    framework.EstablishedEvenModeStability := by
  exact ⟨parity, odd, setup, calculation parity odd setup⟩

theorem even_stability_route_retains_constraint_without_later_even_potential
    (framework : Framework T)
    (parity : framework.EstablishedParityDecomposition)
    (odd : framework.EstablishedOddModeStability)
    (setup : framework.EvenStabilitySetup)
    (calculation : framework.EvenStabilityCalculation) :
    framework.originalEvenStaticScopeReadout.HasIndependentEvenConstraint ∧
      framework.originalEvenStaticScopeReadout.HasNoOriginalEvenPotential := by
  exact (calculation parity odd setup).2.2.2.2.2.2.2

/-! ## Static sector and its interpretation, pp. 1067-1068 -/

def StaticSectorSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .staticSector

def StaticSectorResult (framework : Framework T) : Prop :=
  framework.staticSolutionsCalculatedAt
      framework.perturbationFamily framework.linearizedEquation
        framework.system .staticSector ∧
    framework.staticSolutionsInterpretedAsExternalSourcesAt
        framework.externalSourceInterpretation framework.perturbationFamily
          framework.system .staticSector ∧
      framework.staticSectorSeparatedFromDynamicalStabilityAt
        framework.perturbationFamily framework.system .staticSector ∧
        framework.originalEvenStaticScopeReadout.HasSeparateTwoEndedStaticAnalysis

def StaticSectorCalculation (framework : Framework T) : Prop :=
  framework.EstablishedParityDecomposition ->
    framework.StaticSectorSetup ->
      framework.StaticSectorResult

def EstablishedStaticSectorInterpretation (framework : Framework T) : Prop :=
  framework.EstablishedParityDecomposition ∧
    framework.StaticSectorSetup ∧
      framework.StaticSectorResult

theorem static_deformations_are_separate_from_the_dynamical_stability_test
    (framework : Framework T)
    (parity : framework.EstablishedParityDecomposition)
    (setup : framework.StaticSectorSetup)
    (calculation : framework.StaticSectorCalculation) :
    framework.EstablishedStaticSectorInterpretation := by
  exact ⟨parity, setup, calculation parity setup⟩

theorem static_route_retains_odd_even_sources_from_both_wormhole_regions
    (framework : Framework T)
    (parity : framework.EstablishedParityDecomposition)
    (setup : framework.StaticSectorSetup)
    (calculation : framework.StaticSectorCalculation) :
    framework.originalEvenStaticScopeReadout
      |>.HasSeparateTwoEndedStaticAnalysis := by
  exact (calculation parity setup).2.2.2

/-! ## First-order scope and paper conclusion, pp. 1063-1069 -/

def ScopeAndConclusionSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .conclusionScope

def ScopeAndConclusionResult (framework : Framework T) : Prop :=
  framework.exactRadialSolutionAvoidedAt framework.system .conclusionScope ∧
    framework.jwkbApproximationUsedAt
        framework.jwkbApproximation framework.oddMasterEquation
          framework.system .conclusionScope ∧
      framework.completeModeFamilyAssertedAt
          framework.perturbationFamily framework.system .conclusionScope ∧
        framework.linearModeStabilityConcludedAt
            framework.schwarzschildMetric framework.perturbationFamily
              framework.system .conclusionScope ∧
          framework.nonlinearStabilityNotClaimedAt
            framework.schwarzschildMetric framework.system .conclusionScope ∧
            framework.originalEvenStaticScopeReadout.HasOnlyFirstOrderModeStability

def ScopeAndConclusionCalculation (framework : Framework T) : Prop :=
  framework.EstablishedOddModeStability ->
    framework.EstablishedEvenModeStability ->
      framework.EstablishedStaticSectorInterpretation ->
        framework.ScopeAndConclusionSetup ->
          framework.ScopeAndConclusionResult

def EstablishedScopedStabilityConclusion (framework : Framework T) : Prop :=
  framework.EstablishedOddModeStability ∧
    framework.EstablishedEvenModeStability ∧
      framework.EstablishedStaticSectorInterpretation ∧
        framework.ScopeAndConclusionSetup ∧
          framework.ScopeAndConclusionResult

theorem odd_and_even_mode_exclusion_supports_only_first_order_stability
    (framework : Framework T)
    (odd : framework.EstablishedOddModeStability)
    (even : framework.EstablishedEvenModeStability)
    (staticSector : framework.EstablishedStaticSectorInterpretation)
    (setup : framework.ScopeAndConclusionSetup)
    (calculation : framework.ScopeAndConclusionCalculation) :
    framework.EstablishedScopedStabilityConclusion := by
  exact ⟨odd, even, staticSector, setup,
    calculation odd even staticSector setup⟩

theorem scoped_stability_route_keeps_nonzero_nonlinear_residual_unproved
    (framework : Framework T)
    (odd : framework.EstablishedOddModeStability)
    (even : framework.EstablishedEvenModeStability)
    (staticSector : framework.EstablishedStaticSectorInterpretation)
    (setup : framework.ScopeAndConclusionSetup)
    (calculation : framework.ScopeAndConclusionCalculation) :
    framework.originalEvenStaticScopeReadout
      |>.HasOnlyFirstOrderModeStability := by
  exact (calculation odd even staticSector setup).2.2.2.2.2

def CompleteResult (framework : Framework T) : Prop :=
  framework.EstablishedLinearProblem ∧
    framework.EstablishedParityDecomposition ∧
      framework.EstablishedOddMasterReduction ∧
        framework.EstablishedOddModeStability ∧
          framework.EstablishedEvenModeStability ∧
            framework.EstablishedStaticSectorInterpretation ∧
              framework.EstablishedScopedStabilityConclusion

theorem complete_regge_wheeler_1957_logic
    (framework : Framework T)
    (linear : framework.EstablishedLinearProblem)
    (parity : framework.EstablishedParityDecomposition)
    (master : framework.EstablishedOddMasterReduction)
    (odd : framework.EstablishedOddModeStability)
    (even : framework.EstablishedEvenModeStability)
    (staticSector : framework.EstablishedStaticSectorInterpretation)
    (scope : framework.EstablishedScopedStabilityConclusion) :
    framework.CompleteResult :=
  ⟨linear, parity, master, odd, even, staticSector, scope⟩

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.theoryUsesSystem .vacuumGeneralRelativity framework.system ∧
    framework.systemRepresentsWorld
      framework.system .isolatedSphericalVacuumField

def GroundedCompleteResult (framework : Framework T) : Prop :=
  framework.CompleteResult ∧ framework.TheoryModelGrounding

theorem complete_logic_and_grounding_establish_grounded_result
    (framework : Framework T)
    (result : framework.CompleteResult)
    (grounding : framework.TheoryModelGrounding) :
    framework.GroundedCompleteResult :=
  ⟨result, grounding⟩

namespace Countermodels

/-!
Every source-facing calculation in the paper can hold vacuously when its
required predecessor result is absent. The direct odd master reduction and
the final first-order stability conclusion therefore require their setups and
calculated physical outputs, not the implication contracts themselves.
-/

structure ReducedReggeWheelerRouteModel where
  backgroundMassValue : Real
  radiusValue : Real
  perturbationAmplitudeValue : Real
  linearizedResidualValue : Real
  oddHarmonicCount : Nat
  evenHarmonicCount : Nat
  parityResidualValue : Real
  angularModeValue : Real
  oddMasterResidualValue : Real
  outerBoundaryWeightValue : Real
  innerBoundaryWeightValue : Real
  oddGrowingModeCount : Nat
  evenGrowingModeCount : Nat
  staticModeCount : Nat
  staticInterpretationResidualValue : Real
  scopedModeCount : Nat
  scopedStabilityResidualValue : Real

def testLinearProblemSetup
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  0 < model.backgroundMassValue ∧
    2 * model.backgroundMassValue < model.radiusValue ∧
      |model.perturbationAmplitudeValue| < 1

def testLinearProblemResult
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  model.linearizedResidualValue = 0

def testLinearProblemCalculation
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  testLinearProblemSetup model -> testLinearProblemResult model

def testEstablishedLinearProblem
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  testLinearProblemSetup model ∧ testLinearProblemResult model

def testParityDecompositionSetup
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  0 < model.oddHarmonicCount ∧ 0 < model.evenHarmonicCount

def testParityDecompositionResult
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  model.parityResidualValue = 0

def testParityDecompositionCalculation
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  testEstablishedLinearProblem model ->
    testParityDecompositionSetup model -> testParityDecompositionResult model

def testEstablishedParityDecomposition
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  testEstablishedLinearProblem model ∧
    testParityDecompositionSetup model ∧ testParityDecompositionResult model

def testOddMasterSetup
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  1 < model.angularModeValue

def testOddMasterResult
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  model.oddMasterResidualValue = 0

def testOddMasterCalculation
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  testEstablishedParityDecomposition model -> testOddMasterSetup model ->
    testOddMasterResult model

def testEstablishedOddMasterReduction
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  testEstablishedParityDecomposition model ∧ testOddMasterSetup model ∧
    testOddMasterResult model

def testOddStabilitySetup
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  0 < model.outerBoundaryWeightValue ∧
    0 < model.innerBoundaryWeightValue

def testOddStabilityResult
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  model.oddGrowingModeCount = 0

def testOddStabilityCalculation
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  testEstablishedOddMasterReduction model -> testOddStabilitySetup model ->
    testOddStabilityResult model

def testEstablishedOddModeStability
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  testEstablishedOddMasterReduction model ∧ testOddStabilitySetup model ∧
    testOddStabilityResult model

def testEvenStabilitySetup
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  0 < model.evenHarmonicCount

def testEvenStabilityResult
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  model.evenGrowingModeCount = 0

def testEvenStabilityCalculation
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  testEstablishedParityDecomposition model ->
    testEstablishedOddModeStability model -> testEvenStabilitySetup model ->
      testEvenStabilityResult model

def testEstablishedEvenModeStability
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  testEstablishedParityDecomposition model ∧
    testEstablishedOddModeStability model ∧ testEvenStabilitySetup model ∧
      testEvenStabilityResult model

def testStaticSectorSetup
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  0 < model.staticModeCount

def testStaticSectorResult
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  model.staticInterpretationResidualValue = 0

def testStaticSectorCalculation
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  testEstablishedParityDecomposition model -> testStaticSectorSetup model ->
    testStaticSectorResult model

def testEstablishedStaticSectorInterpretation
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  testEstablishedParityDecomposition model ∧ testStaticSectorSetup model ∧
    testStaticSectorResult model

def testScopeAndConclusionSetup
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  0 < model.scopedModeCount

def testScopeAndConclusionResult
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  model.scopedStabilityResidualValue = 0

def testScopeAndConclusionCalculation
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  testEstablishedOddModeStability model ->
    testEstablishedEvenModeStability model ->
      testEstablishedStaticSectorInterpretation model ->
        testScopeAndConclusionSetup model ->
          testScopeAndConclusionResult model

def testEstablishedScopedStabilityConclusion
    (model : ReducedReggeWheelerRouteModel) : Prop :=
  testEstablishedOddModeStability model ∧
    testEstablishedEvenModeStability model ∧
      testEstablishedStaticSectorInterpretation model ∧
        testScopeAndConclusionSetup model ∧
          testScopeAndConclusionResult model

def invalidBackgroundRouteModel : ReducedReggeWheelerRouteModel where
  backgroundMassValue := 0
  radiusValue := 1
  perturbationAmplitudeValue := 0
  linearizedResidualValue := 1
  oddHarmonicCount := 1
  evenHarmonicCount := 1
  parityResidualValue := 1
  angularModeValue := 2
  oddMasterResidualValue := 1
  outerBoundaryWeightValue := 1
  innerBoundaryWeightValue := 1
  oddGrowingModeCount := 1
  evenGrowingModeCount := 1
  staticModeCount := 1
  staticInterpretationResidualValue := 1
  scopedModeCount := 1
  scopedStabilityResidualValue := 1

theorem
    vacuous_regge_wheeler_calculations_do_not_establish_linear_mode_stability :
    testLinearProblemCalculation invalidBackgroundRouteModel ∧
      testParityDecompositionCalculation invalidBackgroundRouteModel ∧
        testOddMasterCalculation invalidBackgroundRouteModel ∧
          testOddStabilityCalculation invalidBackgroundRouteModel ∧
            testEvenStabilityCalculation invalidBackgroundRouteModel ∧
              testStaticSectorCalculation invalidBackgroundRouteModel ∧
                testScopeAndConclusionCalculation
                    invalidBackgroundRouteModel ∧
                  ¬testEstablishedOddMasterReduction
                      invalidBackgroundRouteModel ∧
                    ¬testEstablishedScopedStabilityConclusion
                      invalidBackgroundRouteModel := by
  simp [testLinearProblemCalculation, testParityDecompositionCalculation,
    testOddMasterCalculation, testOddStabilityCalculation,
    testEvenStabilityCalculation, testStaticSectorCalculation,
    testScopeAndConclusionCalculation,
    testEstablishedScopedStabilityConclusion,
    testEstablishedStaticSectorInterpretation,
    testEstablishedEvenModeStability, testEstablishedOddModeStability,
    testEstablishedOddMasterReduction, testEstablishedParityDecomposition,
    testEstablishedLinearProblem, testLinearProblemSetup,
    testLinearProblemResult, testParityDecompositionSetup,
    testParityDecompositionResult, testOddMasterSetup, testOddMasterResult,
    testOddStabilitySetup, testOddStabilityResult, testEvenStabilitySetup,
    testEvenStabilityResult, testStaticSectorSetup, testStaticSectorResult,
    testScopeAndConclusionSetup, testScopeAndConclusionResult,
    invalidBackgroundRouteModel]

structure ReducedLinearizedPerturbationModel where
  backgroundMassValue : Real
  radiusValue : Real
  perturbationAmplitudeValue : Real
  linearizedFieldResidualValue : Real

def HasSelectedSmallPerturbationAt
    (model : ReducedLinearizedPerturbationModel) : Prop :=
  0 < model.backgroundMassValue ∧
    2 * model.backgroundMassValue < model.radiusValue ∧
      |model.perturbationAmplitudeValue| < 1

def SatisfiesLinearizedFieldEquationAt
    (model : ReducedLinearizedPerturbationModel) : Prop :=
  model.linearizedFieldResidualValue = 0

def smallPerturbationWithoutLinearizedEquation :
    ReducedLinearizedPerturbationModel where
  backgroundMassValue := 1
  radiusValue := 3
  perturbationAmplitudeValue := 0
  linearizedFieldResidualValue := 1

theorem selecting_a_small_perturbation_does_not_derive_its_field_equation :
    HasSelectedSmallPerturbationAt
        smallPerturbationWithoutLinearizedEquation ∧
      ¬SatisfiesLinearizedFieldEquationAt
        smallPerturbationWithoutLinearizedEquation := by
  norm_num [HasSelectedSmallPerturbationAt,
    SatisfiesLinearizedFieldEquationAt,
    smallPerturbationWithoutLinearizedEquation]

structure ReducedPrintedOddMasterEquationModel where
  mass : Real
  radius : Real
  q : Real
  hOne : Real
  qSecondTortoiseDerivative : Real
  effectiveWaveNumberSquared : Real
  frequency : Real
  ell : Real
  expNu : Real
  expNegLambda : Real
  tortoiseRadialDerivative : Real
  tortoiseFactor : Real

def hasNamedOddMasterEquation
    (model : ReducedPrintedOddMasterEquationModel) : Prop :=
  0 < model.mass ∧
    2 * model.mass < model.radius ∧
      1 < model.ell ∧
        model.q =
          (1 - 2 * model.mass / model.radius) * model.hOne /
            model.radius ∧
          model.tortoiseRadialDerivative = model.tortoiseFactor ∧
            model.tortoiseFactor =
                1 / (1 - 2 * model.mass / model.radius) ∧
              model.expNu = 1 - 2 * model.mass / model.radius ∧
                model.expNegLambda =
                  1 - 2 * model.mass / model.radius

def realizesPrintedOddMasterEquations
    (model : ReducedPrintedOddMasterEquationModel) : Prop :=
  0 < model.mass ∧
    2 * model.mass < model.radius ∧
      model.q =
        (1 - 2 * model.mass / model.radius) * model.hOne /
          model.radius ∧
        model.qSecondTortoiseDerivative +
            model.effectiveWaveNumberSquared * model.q = 0 ∧
          model.tortoiseRadialDerivative = model.tortoiseFactor ∧
            model.tortoiseFactor =
                1 / (1 - 2 * model.mass / model.radius) ∧
              model.effectiveWaveNumberSquared =
                model.frequency ^ 2 -
                    model.ell * (model.ell + 1) * model.expNu /
                      model.radius ^ 2 +
                  6 * model.mass * model.expNu / model.radius ^ 3 ∧
                model.expNu = 1 - 2 * model.mass / model.radius ∧
                  model.expNegLambda =
                    1 - 2 * model.mass / model.radius

noncomputable def wrongPrintedOddMasterEquationModel :
    ReducedPrintedOddMasterEquationModel where
  mass := 1
  radius := 3
  q := 1 / 9
  hOne := 1
  qSecondTortoiseDerivative := 0
  effectiveWaveNumberSquared := 0
  frequency := 0
  ell := 2
  expNu := 1 / 3
  expNegLambda := 1 / 3
  tortoiseRadialDerivative := 3
  tortoiseFactor := 3

theorem
    named_odd_master_equation_does_not_supply_printed_equations_twenty_three_through_twenty_six_b :
    hasNamedOddMasterEquation wrongPrintedOddMasterEquationModel ∧
      ¬realizesPrintedOddMasterEquations
        wrongPrintedOddMasterEquationModel := by
  simp [hasNamedOddMasterEquation, realizesPrintedOddMasterEquations,
    wrongPrintedOddMasterEquationModel]
  norm_num

inductive OddBoundaryBehavior where
  | unresolved
  | decaying
  | regular
  | divergent
deriving DecidableEq, Repr

structure ReducedOddBoundaryExclusionModel where
  masterEquation : ReducedPrintedOddMasterEquationModel
  outerBehavior : OddBoundaryBehavior
  innerBehavior : OddBoundaryBehavior
  throatContinuationResidual : Real

def oddBoundaryMismatchCalculatedAt
    (model : ReducedOddBoundaryExclusionModel) : Prop :=
  model.outerBehavior = .decaying ∧
    model.innerBehavior = .decaying ∧
      model.throatContinuationResidual ≠ 0

noncomputable def masterEquationWithoutBoundaryAnalysis :
    ReducedOddBoundaryExclusionModel where
  masterEquation :=
    { mass := 1
      radius := 3
      q := 1
      hOne := 9
      qSecondTortoiseDerivative := 4 / 27
      effectiveWaveNumberSquared := -(4 / 27)
      frequency := 0
      ell := 2
      expNu := 1 / 3
      expNegLambda := 1 / 3
      tortoiseRadialDerivative := 3
      tortoiseFactor := 3 }
  outerBehavior := .unresolved
  innerBehavior := .unresolved
  throatContinuationResidual := 0

/--
The printed odd master equation can hold at a selected Schwarzschild radius
while the original outer-decay/inner-decay smooth-continuation mismatch needed
to exclude a growing mode remains unresolved. A radial equation is not a
wormhole-boundary argument.
-/
theorem a_master_equation_does_not_by_itself_exclude_growing_modes :
    realizesPrintedOddMasterEquations
        masterEquationWithoutBoundaryAnalysis.masterEquation ∧
      masterEquationWithoutBoundaryAnalysis.masterEquation.q ≠ 0 ∧
        ¬oddBoundaryMismatchCalculatedAt
          masterEquationWithoutBoundaryAnalysis := by
  norm_num [realizesPrintedOddMasterEquations,
    oddBoundaryMismatchCalculatedAt, masterEquationWithoutBoundaryAnalysis]
  constructor
  · exact (div_self (by norm_num : (3 : Real) ≠ 0)).symm
  · change (-(4 / 27) : Real) = -(2 / 9) + 2 / 27
    norm_num

noncomputable def reggeWheelerMasterWithoutBoundaryExclusionReadout :
    PhysicsLogic.Framework.SchwarzschildMasterStabilityBoundaryReadout Unit
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  system := ()
  backgroundMetric := ()
  perturbation := ()
  parity := ()
  angularMode := ()
  masterVariable := ()
  tortoiseCoordinate := ()
  effectivePotential := ()
  masterEquation := ()
  frequency := ()
  regime := ()
  effectivePotentialValue :=
    -masterEquationWithoutBoundaryAnalysis.masterEquation.effectiveWaveNumberSquared
  potentialFormulaResidualValue := 0
  masterAmplitudeValue :=
    masterEquationWithoutBoundaryAnalysis.masterEquation.q
  homogeneousResidualValue := 0
  boundaryCalculationCount := 0
  outerDecayResidualValue := 1
  innerRegularityResidualValue := 0
  admissibleGrowingModeCount := 1

/--
The printed odd master equation and positive exterior potential do not supply
the separate wormhole-boundary mismatch needed to exclude a growing mode.
-/
theorem regge_wheeler_realizes_shared_master_stability_boundary :
    reggeWheelerMasterWithoutBoundaryExclusionReadout.HasHomogeneousMasterEquationAt ∧
      realizesPrintedOddMasterEquations
          masterEquationWithoutBoundaryAnalysis.masterEquation ∧
        ¬reggeWheelerMasterWithoutBoundaryExclusionReadout.HasGrowingModeBoundaryExclusionAt ∧
          ¬oddBoundaryMismatchCalculatedAt
            masterEquationWithoutBoundaryAnalysis := by
  refine ⟨?_,
    a_master_equation_does_not_by_itself_exclude_growing_modes.1,
    ?_,
    a_master_equation_does_not_by_itself_exclude_growing_modes.2.2⟩
  · norm_num [PhysicsLogic.Framework.SchwarzschildMasterStabilityBoundaryReadout.HasHomogeneousMasterEquationAt,
      PhysicsLogic.Framework.SchwarzschildMasterStabilityBoundaryReadout.HasCalculatedEffectivePotentialAt,
      reggeWheelerMasterWithoutBoundaryExclusionReadout,
      masterEquationWithoutBoundaryAnalysis]
  · norm_num [PhysicsLogic.Framework.SchwarzschildMasterStabilityBoundaryReadout.HasGrowingModeBoundaryExclusionAt,
      reggeWheelerMasterWithoutBoundaryExclusionReadout]

structure ReducedParityStabilityModel where
  oddGrowingModeCount : Nat
  evenGrowingModeCount : Nat

def HasNoOddGrowingModesAt
    (model : ReducedParityStabilityModel) : Prop :=
  model.oddGrowingModeCount = 0

def HasNoEvenGrowingModesAt
    (model : ReducedParityStabilityModel) : Prop :=
  model.evenGrowingModeCount = 0

def oddStableWithEvenGrowingMode : ReducedParityStabilityModel where
  oddGrowingModeCount := 0
  evenGrowingModeCount := 1

theorem odd_sector_stability_does_not_supply_even_sector_stability :
    HasNoOddGrowingModesAt oddStableWithEvenGrowingMode ∧
      ¬HasNoEvenGrowingModesAt oddStableWithEvenGrowingMode := by
  norm_num [HasNoOddGrowingModesAt, HasNoEvenGrowingModesAt,
    oddStableWithEvenGrowingMode]

structure ReducedLinearNonlinearStabilityModel where
  linearGrowingModeCount : Nat
  nonlinearDeviationValue : Real
  allowedNonlinearDeviationValue : Real

def HasNoGrowingLinearModesAt
    (model : ReducedLinearNonlinearStabilityModel) : Prop :=
  model.linearGrowingModeCount = 0

def IsNonlinearlyStableAt
    (model : ReducedLinearNonlinearStabilityModel) : Prop :=
  |model.nonlinearDeviationValue| ≤ model.allowedNonlinearDeviationValue

def linearModeStableWithNonlinearDeparture :
    ReducedLinearNonlinearStabilityModel where
  linearGrowingModeCount := 0
  nonlinearDeviationValue := 1
  allowedNonlinearDeviationValue := 0

theorem absence_of_growing_linear_modes_does_not_prove_nonlinear_stability :
    HasNoGrowingLinearModesAt linearModeStableWithNonlinearDeparture ∧
      ¬IsNonlinearlyStableAt linearModeStableWithNonlinearDeparture := by
  norm_num [HasNoGrowingLinearModesAt, IsNonlinearlyStableAt,
    linearModeStableWithNonlinearDeparture]

noncomputable def reggeWheelerLinearWithoutNonlinearControlReadout :
    PhysicsLogic.Framework.SchwarzschildStabilityScopeBoundaryReadout Unit
      Unit Unit Unit Unit Unit Unit Unit where
  system := ()
  backgroundMetric := ()
  perturbationFamily := ()
  oddParity := ()
  evenParity := ()
  growingFrequency := ()
  realFrequency := ()
  innerBoundary := ()
  outerBoundary := ()
  analyzedModeFamily := ()
  regime := ()
  analyzedOddModeCount := 1
  oddGrowingModeCount := 0
  totalOddModeCount := 1
  analyzedEvenModeCount := 1
  evenGrowingModeCount := 0
  totalEvenModeCount := 1
  regularPacketCount := 1
  packetAmplitudeValue := 1
  allowedPacketAmplitudeValue := 1
  nonlinearDeviationValue :=
    linearModeStableWithNonlinearDeparture.nonlinearDeviationValue
  allowedNonlinearDeviationValue :=
    linearModeStableWithNonlinearDeparture.allowedNonlinearDeviationValue

/--
Regge-Wheeler's first-order mode analysis can retain a complete non-growing
linear family and regular packets while leaving nonlinear departure
uncontrolled.
-/
theorem regge_wheeler_realizes_shared_linear_stability_scope_boundary :
    reggeWheelerLinearWithoutNonlinearControlReadout.HasArbitraryInitialDataExpansionAt ∧
      reggeWheelerLinearWithoutNonlinearControlReadout.HasRegularLinearPacketsAt ∧
        HasNoGrowingLinearModesAt linearModeStableWithNonlinearDeparture ∧
          ¬reggeWheelerLinearWithoutNonlinearControlReadout.HasNonlinearStabilityAt ∧
            ¬IsNonlinearlyStableAt linearModeStableWithNonlinearDeparture := by
  refine ⟨?_, ?_,
    absence_of_growing_linear_modes_does_not_prove_nonlinear_stability.1,
    ?_,
    absence_of_growing_linear_modes_does_not_prove_nonlinear_stability.2⟩
  · norm_num [PhysicsLogic.Framework.SchwarzschildStabilityScopeBoundaryReadout.HasArbitraryInitialDataExpansionAt,
      PhysicsLogic.Framework.SchwarzschildStabilityScopeBoundaryReadout.HasOddAndEvenModeExclusionAt,
      reggeWheelerLinearWithoutNonlinearControlReadout]
  · norm_num [PhysicsLogic.Framework.SchwarzschildStabilityScopeBoundaryReadout.HasRegularLinearPacketsAt,
      reggeWheelerLinearWithoutNonlinearControlReadout]
  · norm_num [PhysicsLogic.Framework.SchwarzschildStabilityScopeBoundaryReadout.HasNonlinearStabilityAt,
      reggeWheelerLinearWithoutNonlinearControlReadout,
      linearModeStableWithNonlinearDeparture]

noncomputable def schwarzschildExteriorWithFlatTortoise :
    OriginalOddExteriorReadout :=
  { OriginalOddExteriorReadout.originalExteriorAtThreeSchwarzschildMasses with
    tortoiseDerivativeValue := 1 }

theorem schwarzschild_lapse_does_not_supply_the_printed_tortoise_derivative :
    schwarzschildExteriorWithFlatTortoise.HasSchwarzschildExteriorMetric ∧
      ¬schwarzschildExteriorWithFlatTortoise.HasPrintedTortoiseCoordinate := by
  norm_num [OriginalOddExteriorReadout.HasSchwarzschildExteriorMetric,
    OriginalOddExteriorReadout.HasPrintedTortoiseCoordinate,
    schwarzschildExteriorWithFlatTortoise,
    OriginalOddExteriorReadout.originalExteriorAtThreeSchwarzschildMasses]

noncomputable def correctTortoiseWithoutMasterAmplitude :
    OriginalOddExteriorReadout :=
  { OriginalOddExteriorReadout.originalExteriorAtThreeSchwarzschildMasses with
    masterAmplitudeValue := 2 }

theorem the_correct_tortoise_coordinate_does_not_define_the_odd_master_variable :
    correctTortoiseWithoutMasterAmplitude.HasPrintedTortoiseCoordinate ∧
      ¬correctTortoiseWithoutMasterAmplitude.HasPrintedOddMasterVariable := by
  norm_num [OriginalOddExteriorReadout.HasPrintedTortoiseCoordinate,
    OriginalOddExteriorReadout.HasPrintedOddMasterVariable,
    correctTortoiseWithoutMasterAmplitude,
    OriginalOddExteriorReadout.originalExteriorAtThreeSchwarzschildMasses]
  intro equality
  have reduced : (2 : Real) = 1 :=
    equality.trans (div_self (by norm_num : (3 : Real) ≠ 0))
  norm_num at reduced

noncomputable def angularBarrierWithoutGravitationalCurvatureTerm :
    OriginalOddExteriorReadout :=
  { OriginalOddExteriorReadout.originalExteriorAtThreeSchwarzschildMasses with
    effectivePotentialValue := 2 / 9 }

def HasAngularBarrierWithoutCurvatureCorrection
    (readout : OriginalOddExteriorReadout) : Prop :=
  readout.effectivePotentialValue =
    readout.lapseValue * readout.angularModeValue *
      (readout.angularModeValue + 1) / readout.radiusValue ^ 2

theorem the_angular_barrier_does_not_include_the_gravitational_curvature_term :
    HasAngularBarrierWithoutCurvatureCorrection
        angularBarrierWithoutGravitationalCurvatureTerm ∧
      ¬angularBarrierWithoutGravitationalCurvatureTerm.HasPrintedOddEffectivePotential := by
  norm_num [HasAngularBarrierWithoutCurvatureCorrection,
    OriginalOddExteriorReadout.HasPrintedOddEffectivePotential,
    angularBarrierWithoutGravitationalCurvatureTerm,
    OriginalOddExteriorReadout.originalExteriorAtThreeSchwarzschildMasses]

noncomputable def positivePotentialWithoutCorrectWaveNumber :
    OriginalOddExteriorReadout :=
  { OriginalOddExteriorReadout.originalExteriorAtThreeSchwarzschildMasses with
    effectiveWaveNumberSquaredValue := 0
    masterSecondDerivativeValue := 0 }

theorem a_positive_schwarzschild_potential_does_not_fix_the_frequency_equation :
    positivePotentialWithoutCorrectWaveNumber.HasPrintedOddEffectivePotential ∧
      ¬positivePotentialWithoutCorrectWaveNumber.HasPrintedOddWaveEquation := by
  norm_num [OriginalOddExteriorReadout.HasPrintedOddEffectivePotential,
    OriginalOddExteriorReadout.HasPrintedOddWaveEquation,
    positivePotentialWithoutCorrectWaveNumber,
    OriginalOddExteriorReadout.originalExteriorAtThreeSchwarzschildMasses]

noncomputable def singleEndedWormholeWithIndependentWaves :
    OriginalWormholeBoundaryReadout :=
  { OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary with
    asymptoticRegionCount := 1 }

theorem independent_wave_amplitudes_do_not_supply_two_asymptotic_regions :
    singleEndedWormholeWithIndependentWaves.HasUnequalIngoingAndOutgoingWaves ∧
      ¬singleEndedWormholeWithIndependentWaves.HasTwoEndedWormhole := by
  norm_num [OriginalWormholeBoundaryReadout.HasUnequalIngoingAndOutgoingWaves,
    OriginalWormholeBoundaryReadout.HasTwoEndedWormhole,
    singleEndedWormholeWithIndependentWaves,
    OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary]

theorem a_two_ended_wormhole_does_not_require_equal_ingoing_and_outgoing_waves :
    OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary.HasTwoEndedWormhole ∧
      ¬(OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary.ingoingAmplitudeValue =
          OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary.outgoingAmplitudeValue) := by
  norm_num [OriginalWormholeBoundaryReadout.HasTwoEndedWormhole,
    OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary]

noncomputable def equalAmplitudeTwoEndedWormhole :
    OriginalWormholeBoundaryReadout :=
  { OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary with
    outgoingAmplitudeValue := 1 }

theorem the_wormhole_boundary_argument_does_not_require_unequal_wave_amplitudes :
    equalAmplitudeTwoEndedWormhole.HasSourceOddGrowingModeExclusion ∧
      ¬equalAmplitudeTwoEndedWormhole.HasUnequalIngoingAndOutgoingWaves := by
  norm_num [OriginalWormholeBoundaryReadout.HasSourceOddGrowingModeExclusion,
    OriginalWormholeBoundaryReadout.HasTwoEndedWormhole,
    OriginalWormholeBoundaryReadout.HasImaginaryGrowingFrequency,
    OriginalWormholeBoundaryReadout.HasFailedSmoothThroatContinuation,
    OriginalWormholeBoundaryReadout.HasDoubleEndedDecay,
    OriginalWormholeBoundaryReadout.HasUnequalIngoingAndOutgoingWaves,
    equalAmplitudeTwoEndedWormhole,
    OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary]

noncomputable def doubleDecayWithoutThroatMismatch :
    OriginalWormholeBoundaryReadout :=
  { OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary with
    throatContinuationResidualValue := 0 }

theorem decay_at_both_ends_does_not_supply_a_failed_wormhole_continuation :
    doubleDecayWithoutThroatMismatch.HasDoubleEndedDecay ∧
      ¬doubleDecayWithoutThroatMismatch.HasFailedSmoothThroatContinuation := by
  norm_num [OriginalWormholeBoundaryReadout.HasDoubleEndedDecay,
    OriginalWormholeBoundaryReadout.HasFailedSmoothThroatContinuation,
    doubleDecayWithoutThroatMismatch,
    OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary]

theorem imaginary_frequency_growth_does_not_supply_the_throat_matching_argument :
    doubleDecayWithoutThroatMismatch.HasImaginaryGrowingFrequency ∧
      ¬doubleDecayWithoutThroatMismatch.HasFailedSmoothThroatContinuation := by
  norm_num [OriginalWormholeBoundaryReadout.HasImaginaryGrowingFrequency,
    OriginalWormholeBoundaryReadout.HasFailedSmoothThroatContinuation,
    OriginalWormholeBoundaryReadout.HasDoubleEndedDecay,
    doubleDecayWithoutThroatMismatch,
    OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary]

theorem the_original_failed_continuation_retains_decay_at_the_inner_boundary :
    OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary.HasFailedSmoothThroatContinuation ∧
      ¬(OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary.innerDecayRateValue ≤ 0) := by
  norm_num [OriginalWormholeBoundaryReadout.HasFailedSmoothThroatContinuation,
    OriginalWormholeBoundaryReadout.HasDoubleEndedDecay,
    OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary]

noncomputable def throatMismatchWithoutImaginaryFrequency :
    OriginalWormholeBoundaryReadout :=
  { OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary with
    imaginaryFrequencySquaredValue := 1 }

theorem a_throat_mismatch_does_not_identify_an_imaginary_growing_frequency :
    throatMismatchWithoutImaginaryFrequency.HasFailedSmoothThroatContinuation ∧
      ¬throatMismatchWithoutImaginaryFrequency.HasImaginaryGrowingFrequency := by
  norm_num [OriginalWormholeBoundaryReadout.HasFailedSmoothThroatContinuation,
    OriginalWormholeBoundaryReadout.HasDoubleEndedDecay,
    OriginalWormholeBoundaryReadout.HasImaginaryGrowingFrequency,
    throatMismatchWithoutImaginaryFrequency,
    OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary]

noncomputable def threeEvenEquationsWithoutIndependentConstraint :
    OriginalEvenStaticScopeReadout :=
  { OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope with
    independentEvenConstraintCount := 0 }

def HasThreeFirstOrderEvenEquations
    (readout : OriginalEvenStaticScopeReadout) : Prop :=
  readout.firstOrderEvenEquationCount = 3

theorem three_first_order_even_equations_do_not_supply_constraint_twenty_eight :
    HasThreeFirstOrderEvenEquations
        threeEvenEquationsWithoutIndependentConstraint ∧
      ¬threeEvenEquationsWithoutIndependentConstraint.HasIndependentEvenConstraint := by
  norm_num [HasThreeFirstOrderEvenEquations,
    OriginalEvenStaticScopeReadout.HasIndependentEvenConstraint,
    threeEvenEquationsWithoutIndependentConstraint,
    OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope]

noncomputable def firstIntegralWithoutZeroConstraintBoundary :
    OriginalEvenStaticScopeReadout :=
  { OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope with
    evenConstraintResidualValue := 1
    evenConstraintRadialDerivativeValue := -(1 / 3) }

theorem constraint_first_integral_transport_does_not_set_the_constraint_to_zero :
    firstIntegralWithoutZeroConstraintBoundary.HasEquationTwentyNineFirstIntegralTransport ∧
      ¬(firstIntegralWithoutZeroConstraintBoundary.evenConstraintResidualValue = 0) := by
  norm_num [OriginalEvenStaticScopeReadout.HasEquationTwentyNineFirstIntegralTransport,
    firstIntegralWithoutZeroConstraintBoundary,
    OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope]

theorem odd_wormhole_mode_exclusion_does_not_supply_the_even_constraint :
    OriginalWormholeBoundaryReadout.originalTwoEndedWormholeBoundary.HasSourceOddGrowingModeExclusion ∧
      ¬threeEvenEquationsWithoutIndependentConstraint.HasIndependentEvenConstraint := by
  exact
    ⟨OriginalWormholeBoundaryReadout.original_wormhole_has_double_ended_decay_but_no_smooth_growing_mode,
      three_first_order_even_equations_do_not_supply_constraint_twenty_eight.2⟩

theorem the_original_even_constraint_does_not_construct_a_later_zerilli_potential :
    OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.HasIndependentEvenConstraint ∧
      ¬(0 < OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.laterZerilliPotentialCount) := by
  norm_num [OriginalEvenStaticScopeReadout.HasIndependentEvenConstraint,
    OriginalEvenStaticScopeReadout.HasEquationTwentyNineFirstIntegralTransport,
    OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope]

theorem absence_of_an_even_potential_does_not_remove_the_even_mode_sector :
    OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.HasNoOriginalEvenPotential ∧
      ¬(OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.analyzedEvenModeCount = 0) := by
  norm_num [OriginalEvenStaticScopeReadout.HasNoOriginalEvenPotential,
    OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope]

theorem a_nonzero_frequency_even_constraint_does_not_apply_to_the_static_frequency :
    OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.HasIndependentEvenConstraint ∧
      ¬(OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.staticFrequencyValue =
        OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.dynamicFrequencyValue) := by
  norm_num [OriginalEvenStaticScopeReadout.HasIndependentEvenConstraint,
    OriginalEvenStaticScopeReadout.HasEquationTwentyNineFirstIntegralTransport,
    OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope]

noncomputable def oneSidedStaticSources : OriginalEvenStaticScopeReadout :=
  { OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope with
    otherWormholeRegionSourceCount := 0 }

theorem a_static_source_on_one_side_does_not_supply_sources_on_both_wormhole_sides :
    0 < oneSidedStaticSources.presentRegionSourceCount ∧
      ¬oneSidedStaticSources.HasSeparateTwoEndedStaticAnalysis := by
  norm_num [OriginalEvenStaticScopeReadout.HasSeparateTwoEndedStaticAnalysis,
    oneSidedStaticSources,
    OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope]

noncomputable def staticEvenSourcesWithoutOddSector :
    OriginalEvenStaticScopeReadout :=
  { OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope with
    staticOddSolutionCount := 0 }

theorem static_even_sources_do_not_supply_the_separate_static_odd_solution :
    0 < staticEvenSourcesWithoutOddSector.staticEvenSolutionCount ∧
      ¬staticEvenSourcesWithoutOddSector.HasSeparateTwoEndedStaticAnalysis := by
  norm_num [OriginalEvenStaticScopeReadout.HasSeparateTwoEndedStaticAnalysis,
    staticEvenSourcesWithoutOddSector,
    OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope]

theorem first_order_two_parity_stability_does_not_cancel_the_nonlinear_residual :
    OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.HasOnlyFirstOrderModeStability ∧
      ¬(OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope.nonlinearResidualValue = 0) := by
  norm_num [OriginalEvenStaticScopeReadout.HasOnlyFirstOrderModeStability,
    OriginalEvenStaticScopeReadout.originalConstrainedEvenStaticAndLinearScope]

theorem technical_completion_does_not_supply_theory_world_grounding :
    PhysicsLogic.Framework.SchwarzschildLinearModeStabilityContext.Countermodels.completedContext.EstablishedScopedSchwarzschildLinearModeStabilityAt
        PhysicsLogic.Framework.SchwarzschildLinearModeStabilityContext.Countermodels.completedModel ∧
      ¬PhysicsLogic.Framework.SchwarzschildLinearModeStabilityContext.Countermodels.completedContext.TheoryModelGroundingAt
        PhysicsLogic.Framework.SchwarzschildLinearModeStabilityContext.Countermodels.rejectingInterpretation
          () ()
        PhysicsLogic.Framework.SchwarzschildLinearModeStabilityContext.Countermodels.completedModel :=
  PhysicsLogic.Framework.SchwarzschildLinearModeStabilityContext.Countermodels.completed_technical_route_does_not_supply_grounding

theorem theory_world_grounding_does_not_reconstruct_the_stability_route :
    PhysicsLogic.Framework.SchwarzschildLinearModeStabilityContext.Countermodels.groundingWithoutRouteContext.TheoryModelGroundingAt
        PhysicsLogic.Framework.SchwarzschildLinearModeStabilityContext.Countermodels.allClaimsDeclaredTrue
          () ()
        PhysicsLogic.Framework.SchwarzschildLinearModeStabilityContext.Countermodels.groundingWithoutRouteModel ∧
      ¬PhysicsLogic.Framework.SchwarzschildLinearModeStabilityContext.Countermodels.groundingWithoutRouteContext.SchwarzschildLinearModeStabilityRouteApplicableAt
        PhysicsLogic.Framework.SchwarzschildLinearModeStabilityContext.Countermodels.groundingWithoutRouteModel :=
  PhysicsLogic.Framework.SchwarzschildLinearModeStabilityContext.Countermodels.theory_model_grounding_does_not_supply_the_linear_stability_route

end Countermodels

/-! ## Shared Schwarzschild master-equation realization -/

/--
Raw paper-local inputs constituting Regge and Wheeler's odd-parity derivation.
The token retains neither an applicable shared route nor an established or
nonvacuous shared endpoint.
-/
def ReggeWheelerOddMasterDerivationObtains
    (framework : Framework T) : ReggeWheelerOddMasterDerivation -> Prop
  | .tensorHarmonicCanonicalGaugeOddRadialMasterPotential =>
      framework.EstablishedParityDecomposition ∧
        framework.OddMasterSetup ∧
          framework.OddMasterCalculation

def selectedSchwarzschildMasterEquationContext
    (framework : Framework T) :
    SchwarzschildMasterEquationContext T.System T.Metric T.Perturbation
      T.Parity T.AngularMode T.Gauge T.Equation T.MasterVariable T.Coordinate
        T.Potential T.Equation T.Frequency Regime where
  selectedSystem := framework.system
  selectedBackgroundMetric := framework.schwarzschildMetric
  selectedPerturbation := framework.oddPerturbation
  selectedParity := framework.oddParity
  selectedAngularMode := framework.angularMode
  selectedCanonicalGauge := framework.canonicalGauge
  selectedCoupledEquations := framework.oddRadialSystem
  selectedMasterVariable := framework.oddMasterVariable
  selectedTortoiseCoordinate := framework.tortoiseCoordinate
  selectedEffectivePotential := framework.oddEffectivePotential
  selectedMasterEquation := framework.oddMasterEquation
  selectedFrequency := framework.realFrequency
  selectedRegime := .oddMasterReduction
  validity := framework.validity
  systemSelectedAt := fun system regime =>
    system = framework.system ∧ regime = .oddMasterReduction
  schwarzschildVacuumBackgroundSelectedAt := fun metric system regime =>
    metric = framework.schwarzschildMetric ∧
      system = framework.system ∧ regime = .oddMasterReduction ∧
        framework.schwarzschildMetricSelectedAt
          framework.schwarzschildMetric framework.system
            .schwarzschildVacuum
  linearPerturbationSelectedAt := fun perturbation metric system regime =>
    perturbation = framework.oddPerturbation ∧
      metric = framework.schwarzschildMetric ∧
        system = framework.system ∧ regime = .oddMasterReduction ∧
          framework.smallPerturbationFamilySelectedAt
              framework.perturbationFamily framework.schwarzschildMetric
                framework.system .linearFirstOrder ∧
            framework.oddParityClassDefinedAt
              framework.oddPerturbation framework.oddParity
                framework.angularMode framework.system .harmonicDecomposition
  parityAngularModeSelectedAt :=
    fun perturbation parity angularMode system regime =>
      perturbation = framework.oddPerturbation ∧
        parity = framework.oddParity ∧
          angularMode = framework.angularMode ∧
            system = framework.system ∧ regime = .oddMasterReduction ∧
              framework.oddParityClassDefinedAt
                framework.oddPerturbation framework.oddParity
                  framework.angularMode framework.system
                    .harmonicDecomposition
  canonicalGaugeSelectedAt := fun gauge perturbation system regime =>
    gauge = framework.canonicalGauge ∧
      perturbation = framework.oddPerturbation ∧
        system = framework.system ∧ regime = .oddMasterReduction ∧
          framework.canonicalGaugeReductionCalculatedAt
            framework.canonicalGauge framework.perturbationFamily
              framework.oddPerturbation framework.system
                .harmonicDecomposition
  coupledEquationSystemObtainedAt :=
    fun equation perturbation gauge system regime =>
      equation = framework.oddRadialSystem ∧
        perturbation = framework.oddPerturbation ∧
          gauge = framework.canonicalGauge ∧
            system = framework.system ∧ regime = .oddMasterReduction ∧
              framework.oddRadialSystemDerivedAt
                framework.oddRadialSystem framework.oddPerturbation
                  framework.linearizedEquation framework.system
                    .oddMasterReduction
  masterVariableTransformationCalculatedAt :=
    fun masterVariable equation perturbation system regime =>
      masterVariable = framework.oddMasterVariable ∧
        equation = framework.oddRadialSystem ∧
          perturbation = framework.oddPerturbation ∧
            system = framework.system ∧ regime = .oddMasterReduction ∧
              framework.oddMasterVariableDefinedAt
                framework.oddMasterVariable framework.oddPerturbation
                  framework.system .oddMasterReduction
  tortoiseCoordinateIntroducedAt := fun coordinate metric system regime =>
    coordinate = framework.tortoiseCoordinate ∧
      metric = framework.schwarzschildMetric ∧
        system = framework.system ∧ regime = .oddMasterReduction ∧
          framework.tortoiseCoordinateDefinedAt
            framework.tortoiseCoordinate framework.schwarzschildMetric
              framework.system .oddMasterReduction
  effectivePotentialCalculatedAt :=
    fun potential masterVariable metric angularMode system regime =>
      potential = framework.oddEffectivePotential ∧
        masterVariable = framework.oddMasterVariable ∧
          metric = framework.schwarzschildMetric ∧
            angularMode = framework.angularMode ∧
              system = framework.system ∧
                regime = .oddMasterReduction ∧
                  framework.oddEffectivePotentialCalculatedAt
                    framework.oddEffectivePotential
                      framework.schwarzschildMetric framework.angularMode
                        framework.system .oddMasterReduction
  schrodingerMasterEquationDerivedAt :=
    fun equation masterVariable coordinate potential frequency system regime =>
      equation = framework.oddMasterEquation ∧
        masterVariable = framework.oddMasterVariable ∧
          coordinate = framework.tortoiseCoordinate ∧
            potential = framework.oddEffectivePotential ∧
              frequency = framework.realFrequency ∧
                system = framework.system ∧ regime = .oddMasterReduction ∧
                  framework.oddMasterEquationDerivedAt
                    framework.oddMasterEquation framework.oddMasterVariable
                      framework.tortoiseCoordinate framework.realFrequency
                        framework.oddEffectivePotential framework.system
                          .oddMasterReduction
  homogeneousLinearScopeRetainedAt :=
    fun equation perturbation system regime =>
      equation = framework.oddMasterEquation ∧
        perturbation = framework.oddPerturbation ∧
          system = framework.system ∧ regime = .oddMasterReduction ∧
            framework.oddMasterEquationDerivedAt
              framework.oddMasterEquation framework.oddMasterVariable
                framework.tortoiseCoordinate framework.realFrequency
                  framework.oddEffectivePotential framework.system
                    .oddMasterReduction
  stabilityConclusionNotSuppliedAt := fun equation metric system regime =>
    equation = framework.oddMasterEquation ∧
      metric = framework.schwarzschildMetric ∧
        system = framework.system ∧ regime = .oddMasterReduction ∧
          regime ≠ .oddBoundaryStability ∧
            framework.oddMasterEquationDerivedAt
              framework.oddMasterEquation framework.oddMasterVariable
                framework.tortoiseCoordinate framework.realFrequency
                  framework.oddEffectivePotential framework.system
                    .oddMasterReduction

def selectedSchwarzschildMasterEquationModel
    (framework : Framework T) :
    SchwarzschildMasterEquationModel T.System T.Metric T.Perturbation
      T.Parity T.AngularMode T.Gauge T.Equation T.MasterVariable T.Coordinate
        T.Potential T.Equation T.Frequency Regime :=
  framework.selectedSchwarzschildMasterEquationContext.selectedModel

theorem schwarzschild_master_equation_model_retains_paper_semantics
    (framework : Framework T) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.SelectedMasterEquationSemanticsAt
        framework.selectedSchwarzschildMasterEquationModel :=
  rfl

def selectedSchwarzschildMasterEquationInterpretation
    (framework : Framework T) :
    SchwarzschildMasterEquationInterpretation Theory World T.System T.Metric
      T.Perturbation T.Parity T.AngularMode T.Gauge T.Equation
        T.MasterVariable T.Coordinate T.Potential T.Equation T.Frequency
          Regime where
  theoryUsesMasterEquationModel := fun theory model =>
    theory = .vacuumGeneralRelativity ∧
      framework.theoryUsesSystem theory model.system
  masterEquationModelRepresentsWorld := fun model world =>
    world = .isolatedSphericalVacuumField ∧
      framework.systemRepresentsWorld model.system world
  theoryClaim := fun theory model claim =>
    theory = .vacuumGeneralRelativity ∧
      (framework.selectedSchwarzschildMasterEquationContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .isolatedSphericalVacuumField ∧
      (framework.selectedSchwarzschildMasterEquationContext
        |>.SharedClaimHoldsAt model claim)

theorem regge_wheeler_setup_realizes_shared_selected_linear_mode_setup
    (framework : Framework T)
    (parity : framework.EstablishedParityDecomposition)
    (setup : framework.OddMasterSetup) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.SelectedLinearModeSetupAt
        framework.selectedSchwarzschildMasterEquationModel := by
  rcases parity with
    ⟨linear, _paritySetup,
      ⟨_harmonics, oddParity, _evenParity, _oddConserved, _evenConserved,
        _gaugeFreedom, oddCanonical, _evenCanonical⟩⟩
  rcases linear with
    ⟨⟨_validVacuum, background, _vacuumEquation, small, _firstOrder⟩,
      ⟨_linearized, _separated⟩⟩
  exact
    ⟨framework.schwarzschild_master_equation_model_retains_paper_semantics,
      setup, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, background⟩,
      ⟨rfl, rfl, rfl, rfl, small, oddParity⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, oddParity⟩,
      ⟨rfl, rfl, rfl, rfl, oddCanonical⟩⟩

/--
The paper's odd-parity calculation supplies the shared master-equation route
directly from its source premises. Its boundary-behavior output remains local
to Regge-Wheeler and is not promoted into the shared reduction.
-/
theorem regge_wheeler_source_inputs_make_shared_master_equation_route_applicable
    (framework : Framework T)
    (parity : framework.EstablishedParityDecomposition)
    (setup : framework.OddMasterSetup)
    (calculation : framework.OddMasterCalculation) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.SchwarzschildMasterEquationRouteApplicableAt
        framework.selectedSchwarzschildMasterEquationModel := by
  rcases calculation parity setup with
    ⟨radial, masterVariable, tortoise, potential, equation,
      _printedEquations, _boundaries, _sourceExterior⟩
  have sharedSelectedSetup :=
    framework.regge_wheeler_setup_realizes_shared_selected_linear_mode_setup
      parity setup
  apply
    framework.selectedSchwarzschildMasterEquationContext
      |>.setup_and_calculations_make_master_equation_route_applicable
        sharedSelectedSetup.1 sharedSelectedSetup.2
  · intro _sharedSetup
    exact ⟨rfl, rfl, rfl, rfl, rfl, radial⟩
  · intro _sharedSetup _coupled
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, masterVariable⟩,
        ⟨rfl, rfl, rfl, rfl, tortoise⟩⟩
  · intro _sharedSetup _transformation _coordinate
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, potential⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, equation⟩⟩
  · intro _sharedSetup
    exact
      ⟨⟨rfl, rfl, rfl, rfl, equation⟩,
        ⟨rfl, rfl, rfl, rfl, by
          change Regime.oddMasterReduction ≠ Regime.oddBoundaryStability
          decide, equation⟩⟩

/--
The raw odd-parity harmonic, gauge, radial, and master-equation inputs
structurally explain the selected scoped homogeneous master equation without
consuming an established endpoint or derivational-reduction wrapper.
-/
theorem
    regge_wheeler_source_inputs_realize_structural_master_equation_explanation
    (framework : Framework T)
    (parity : framework.EstablishedParityDecomposition)
    (setup : framework.OddMasterSetup)
    (calculation : framework.OddMasterCalculation) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.DirectStructuralSchwarzschildMasterEquationExplanationAt
        framework.selectedSchwarzschildMasterEquationModel :=
  framework.selectedSchwarzschildMasterEquationContext
    |>.applicable_route_realizes_structural_schwarzschild_master_equation_explanation
      (framework
        |>.regge_wheeler_source_inputs_make_shared_master_equation_route_applicable
          parity setup calculation)

/--
The typed Regge-Wheeler source reconstructs the raw shared route rather than
storing an established master equation or ordinary explanation.
-/
theorem
    regge_wheeler_source_derivation_makes_shared_master_equation_route_applicable
    (framework : Framework T)
    (source :
      framework.ReggeWheelerOddMasterDerivationObtains
        .tensorHarmonicCanonicalGaugeOddRadialMasterPotential) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.SchwarzschildMasterEquationRouteApplicableAt
        framework.selectedSchwarzschildMasterEquationModel := by
  rcases source with ⟨parity, setup, calculation⟩
  exact
    framework
      |>.regge_wheeler_source_inputs_make_shared_master_equation_route_applicable
        parity setup calculation

/--
The typed odd-parity source realizes the stronger source-sensitive structural
explanation without identifying it with Zerilli's corrected even-parity
transformation.
-/
theorem
    regge_wheeler_source_inputs_realize_source_structural_master_equation_explanation
    (framework : Framework T)
    (source :
      framework.ReggeWheelerOddMasterDerivationObtains
        .tensorHarmonicCanonicalGaugeOddRadialMasterPotential) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.DirectSourceStructuralSchwarzschildMasterEquationExplanationAt
        framework.selectedSchwarzschildMasterEquationModel
        .tensorHarmonicCanonicalGaugeOddRadialMasterPotential
        framework.ReggeWheelerOddMasterDerivationObtains := by
  apply
    framework.selectedSchwarzschildMasterEquationContext
      |>.source_derivation_and_applicable_route_realize_source_structural_schwarzschild_master_equation_explanation
        framework.selectedSchwarzschildMasterEquationModel
        .tensorHarmonicCanonicalGaugeOddRadialMasterPotential
        framework.ReggeWheelerOddMasterDerivationObtains
  · exact source
  · exact
      framework
        |>.regge_wheeler_source_derivation_makes_shared_master_equation_route_applicable
          source

/--
The Regge-Wheeler odd radial calculation realizes an exact derivational
reduction without taking an established master-equation result as a premise.
-/
theorem regge_wheeler_source_inputs_realize_master_derivational_reduction
    (framework : Framework T)
    (parity : framework.EstablishedParityDecomposition)
    (setup : framework.OddMasterSetup)
    (calculation : framework.OddMasterCalculation) :
    framework.selectedSchwarzschildMasterEquationModel
      |>.DirectSchwarzschildMasterDerivationalReductionAt :=
  framework.selectedSchwarzschildMasterEquationContext
    |>.applicable_route_realizes_schwarzschild_master_derivational_reduction
      (framework
        |>.regge_wheeler_source_inputs_make_shared_master_equation_route_applicable
          parity setup calculation)

/--
Regge and Wheeler's raw odd-parity inputs realize the source-sensitive master
reduction without identifying their harmonic/gauge/radial derivation with
Zerilli's corrected even-parity transformation.

Primary-source anchors: original paper text lines 97-181 for parity and mode
decomposition, 183-274 for gauge reduction and canonical odd form, and
250-264 together with 354-393 for the radial master variable, tortoise
coordinate, equation, and effective potential.
-/
theorem
    regge_wheeler_source_inputs_realize_source_master_derivational_reduction
    (framework : Framework T)
    (parity : framework.EstablishedParityDecomposition)
    (setup : framework.OddMasterSetup)
    (calculation : framework.OddMasterCalculation) :
    framework.selectedSchwarzschildMasterEquationModel
      |>.DirectSourceSchwarzschildMasterDerivationalReductionAt
        .tensorHarmonicCanonicalGaugeOddRadialMasterPotential
        framework.ReggeWheelerOddMasterDerivationObtains := by
  have route :=
    framework
      |>.regge_wheeler_source_inputs_make_shared_master_equation_route_applicable
        parity setup calculation
  exact
    framework.selectedSchwarzschildMasterEquationContext
      |>.source_derivation_and_applicable_route_realize_source_schwarzschild_master_derivational_reduction
        .tensorHarmonicCanonicalGaugeOddRadialMasterPotential
        framework.ReggeWheelerOddMasterDerivationObtains
        ⟨parity, setup, calculation⟩ route

theorem
    regge_wheeler_master_result_realizes_shared_nonvacuous_reduction
    (framework : Framework T)
    (master : framework.EstablishedOddMasterReduction) :
    framework.selectedSchwarzschildMasterEquationModel
      |>.NonvacuousSchwarzschildMasterEquationReductionAt := by
  rcases master with
    ⟨parity, validMaster,
      ⟨radial, masterVariable, tortoise, potential, equation,
        _printedEquations, _boundaries, _sourceExterior⟩⟩
  have sharedSetup :
      framework.selectedSchwarzschildMasterEquationContext
        |>.LinearModeSetupAt
          framework.selectedSchwarzschildMasterEquationModel :=
    (framework
      |>.regge_wheeler_setup_realizes_shared_selected_linear_mode_setup
        parity validMaster).2
  have coupledRoute :
      framework.selectedSchwarzschildMasterEquationContext
        |>.CoupledEquationCalculationAt
          framework.selectedSchwarzschildMasterEquationModel := by
    intro _setup
    exact ⟨rfl, rfl, rfl, rfl, rfl, radial⟩
  have transformationRoute :
      framework.selectedSchwarzschildMasterEquationContext
        |>.MasterTransformationCalculationAt
          framework.selectedSchwarzschildMasterEquationModel := by
    intro _setup _coupled
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, masterVariable⟩,
        ⟨rfl, rfl, rfl, rfl, tortoise⟩⟩
  have potentialRoute :
      framework.selectedSchwarzschildMasterEquationContext
        |>.EffectivePotentialCalculationAt
          framework.selectedSchwarzschildMasterEquationModel := by
    intro _setup _transformation _coordinate
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, potential⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, equation⟩⟩
  have scopeRoute :
      framework.selectedSchwarzschildMasterEquationContext
        |>.ScopeAssessmentAt
          framework.selectedSchwarzschildMasterEquationModel := by
    intro _setup
    exact
      ⟨⟨rfl, rfl, rfl, rfl, equation⟩,
        ⟨rfl, rfl, rfl, rfl, by
          change Regime.oddMasterReduction ≠ Regime.oddBoundaryStability
          decide, equation⟩⟩
  have coupledOutput := coupledRoute sharedSetup
  rcases transformationRoute sharedSetup coupledOutput with
    ⟨transformationOutput, coordinateOutput⟩
  rcases potentialRoute sharedSetup transformationOutput coordinateOutput with
    ⟨potentialOutput, equationOutput⟩
  rcases scopeRoute sharedSetup with ⟨linearScope, noStability⟩
  exact
    ⟨sharedSetup, coupledOutput, transformationOutput, coordinateOutput,
      potentialOutput, equationOutput, linearScope, noStability⟩

theorem regge_wheeler_routes_make_shared_master_equation_route_applicable
    (framework : Framework T)
    (master : framework.EstablishedOddMasterReduction) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.SchwarzschildMasterEquationRouteApplicableAt
        framework.selectedSchwarzschildMasterEquationModel :=
  framework.selectedSchwarzschildMasterEquationContext
    |>.established_master_reduction_exposes_complete_route
      ⟨framework.schwarzschild_master_equation_model_retains_paper_semantics,
        framework
          |>.regge_wheeler_master_result_realizes_shared_nonvacuous_reduction
            master⟩

theorem regge_wheeler_routes_establish_shared_schwarzschild_master_equation
    (framework : Framework T)
    (master : framework.EstablishedOddMasterReduction) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.EstablishedSchwarzschildMasterEquationReductionAt
        framework.selectedSchwarzschildMasterEquationModel :=
  ⟨framework.schwarzschild_master_equation_model_retains_paper_semantics,
    framework
      |>.regge_wheeler_master_result_realizes_shared_nonvacuous_reduction
        master⟩

/--
The odd-parity radial system and its calculated master transformation realize
an exact derivational reduction to the Regge-Wheeler equation. The separate
mode-stability route is not a premise or conclusion of this theorem.
-/
theorem regge_wheeler_master_reduction_realizes_derivational_reduction
    (framework : Framework T)
    (master : framework.EstablishedOddMasterReduction) :
    framework.selectedSchwarzschildMasterEquationModel
      |>.DirectSchwarzschildMasterDerivationalReductionAt :=
  framework.selectedSchwarzschildMasterEquationContext
    |>.established_master_equation_reduction_realizes_derivational_reduction
      (framework
        |>.regge_wheeler_routes_establish_shared_schwarzschild_master_equation
          master)

theorem
    regge_wheeler_routes_exhibit_nonvacuous_shared_master_equation_reduction
    (framework : Framework T)
    (master : framework.EstablishedOddMasterReduction) :
    framework.selectedSchwarzschildMasterEquationModel
      |>.NonvacuousSchwarzschildMasterEquationReductionAt :=
  framework.regge_wheeler_master_result_realizes_shared_nonvacuous_reduction
    master

theorem master_equation_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (parity : framework.EstablishedParityDecomposition)
    (setup : framework.OddMasterSetup)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.TheoryModelGroundingAt
        framework.selectedSchwarzschildMasterEquationInterpretation
          .vacuumGeneralRelativity .isolatedSphericalVacuumField
            framework.selectedSchwarzschildMasterEquationModel := by
  apply
    framework.selectedSchwarzschildMasterEquationContext
      |>.theory_model_inputs_establish_grounding
        framework.selectedSchwarzschildMasterEquationInterpretation
  · exact
      framework
        |>.regge_wheeler_setup_realizes_shared_selected_linear_mode_setup
          parity setup
  · exact ⟨rfl, grounding.1⟩
  · exact ⟨rfl, grounding.2⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem regge_wheeler_routes_establish_grounded_shared_master_equation
    (framework : Framework T)
    (master : framework.EstablishedOddMasterReduction)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.TheoryModelGroundedSchwarzschildMasterEquationReductionAt
        framework.selectedSchwarzschildMasterEquationInterpretation
          .vacuumGeneralRelativity .isolatedSphericalVacuumField
            framework.selectedSchwarzschildMasterEquationModel := by
  apply
    framework.selectedSchwarzschildMasterEquationContext
      |>.established_master_reduction_and_grounding_establish_grounded_result
        framework.selectedSchwarzschildMasterEquationInterpretation
  · exact
      framework
        |>.regge_wheeler_routes_establish_shared_schwarzschild_master_equation
          master
  · exact framework.master_equation_model_inputs_establish_theory_model_grounding
      master.1 master.2.1 grounding

theorem grounded_regge_wheeler_master_equation_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.selectedSchwarzschildMasterEquationContext
        |>.TheoryModelGroundedSchwarzschildMasterEquationReductionAt
          framework.selectedSchwarzschildMasterEquationInterpretation
            .vacuumGeneralRelativity .isolatedSphericalVacuumField
              framework.selectedSchwarzschildMasterEquationModel) :
    forall claim : SchwarzschildMasterEquationClaim,
      ((framework.selectedSchwarzschildMasterEquationContext
        |>.toTheoryModelContext
          framework.selectedSchwarzschildMasterEquationInterpretation)
        |>.theoryEntails
          (SchwarzschildMasterEquationContext.masterEquationTheoryAt
            Theory.vacuumGeneralRelativity
              framework.selectedSchwarzschildMasterEquationModel) claim ()) ∧
        ((framework.selectedSchwarzschildMasterEquationContext
          |>.toTheoryModelContext
            framework.selectedSchwarzschildMasterEquationInterpretation)
          |>.trueIn
            (SchwarzschildMasterEquationContext.masterEquationWorldAt
              World.isolatedSphericalVacuumField
                framework.selectedSchwarzschildMasterEquationModel) claim ()) :=
  framework.selectedSchwarzschildMasterEquationContext
    |>.grounded_master_reduction_transfers_all_claims_to_theory_and_world
      framework.selectedSchwarzschildMasterEquationInterpretation grounded

/-! ## Shared scoped Schwarzschild linear-mode stability realization -/

def selectedSchwarzschildLinearModeStabilityContext
    (framework : Framework T) :
    SchwarzschildLinearModeStabilityContext T.System T.Metric T.Perturbation
      T.Parity T.Frequency T.BoundaryCondition T.AngularMode Regime where
  selectedSystem := framework.system
  selectedBackgroundMetric := framework.schwarzschildMetric
  selectedPerturbationFamily := framework.perturbationFamily
  selectedOddParity := framework.oddParity
  selectedEvenParity := framework.evenParity
  selectedGrowingFrequency := framework.imaginaryFrequency
  selectedRealFrequency := framework.realFrequency
  selectedInnerBoundary := framework.innerWormholeMatching
  selectedOuterBoundary := framework.outerRegularity
  selectedAnalyzedModeFamily := framework.angularMode
  selectedRegime := .conclusionScope
  validity := framework.validity
  systemSelectedAt := fun system regime =>
    system = framework.system ∧ regime = .conclusionScope
  schwarzschildVacuumBackgroundSelectedAt := fun metric system regime =>
    metric = framework.schwarzschildMetric ∧
      system = framework.system ∧ regime = .conclusionScope ∧
        framework.schwarzschildMetricSelectedAt
          framework.schwarzschildMetric framework.system
            .schwarzschildVacuum
  smallLinearPerturbationSelectedAt := fun perturbation metric system regime =>
    perturbation = framework.perturbationFamily ∧
      metric = framework.schwarzschildMetric ∧
        system = framework.system ∧ regime = .conclusionScope ∧
          framework.smallPerturbationFamilySelectedAt
              framework.perturbationFamily framework.schwarzschildMetric
                framework.system .linearFirstOrder ∧
            framework.firstOrderTruncationSelectedAt
              framework.linearApproximation framework.perturbationFamily
                framework.system .linearFirstOrder
  oddAndEvenModeFamiliesSelectedAt :=
    fun modeFamily perturbation oddParity evenParity system regime =>
      modeFamily = framework.angularMode ∧
        perturbation = framework.perturbationFamily ∧
          oddParity = framework.oddParity ∧
            evenParity = framework.evenParity ∧
              system = framework.system ∧ regime = .conclusionScope ∧
                framework.tensorHarmonicDecompositionCalculatedAt
                    framework.perturbationFamily framework.angularMode
                      framework.system .harmonicDecomposition ∧
                  framework.oddParityClassDefinedAt
                      framework.oddPerturbation framework.oddParity
                        framework.angularMode framework.system
                          .harmonicDecomposition ∧
                    framework.evenParityClassDefinedAt
                      framework.evenPerturbation framework.evenParity
                        framework.angularMode framework.system
                          .harmonicDecomposition
  growingFrequencyCriterionSelectedAt :=
    fun frequency perturbation system regime =>
      frequency = framework.imaginaryFrequency ∧
        perturbation = framework.perturbationFamily ∧
          system = framework.system ∧ regime = .conclusionScope ∧
            framework.imaginaryFrequencyRepresentsGrowthAt
              framework.imaginaryFrequency framework.oddPerturbation
                framework.system .oddBoundaryStability
  outerBoundaryConditionSelectedAt :=
    fun boundary perturbation system regime =>
      boundary = framework.outerRegularity ∧
        perturbation = framework.perturbationFamily ∧
          system = framework.system ∧ regime = .conclusionScope ∧
            framework.outerRegularitySelectedAt
              framework.outerRegularity framework.oddPerturbation
                framework.system .oddBoundaryStability
  innerBoundaryCriterionSelectedAt :=
    fun boundary metric system regime =>
      boundary = framework.innerWormholeMatching ∧
        metric = framework.schwarzschildMetric ∧
          system = framework.system ∧ regime = .conclusionScope ∧
            framework.innerWormholeMatchingSelectedAt
              framework.innerWormholeMatching framework.oddPerturbation
                framework.system .oddBoundaryStability
  growingModeBoundaryBehaviorCalculatedAt :=
    fun modeFamily frequency innerBoundary outerBoundary system regime =>
      modeFamily = framework.angularMode ∧
        frequency = framework.imaginaryFrequency ∧
          innerBoundary = framework.innerWormholeMatching ∧
            outerBoundary = framework.outerRegularity ∧
              system = framework.system ∧ regime = .conclusionScope ∧
                framework.oddImaginaryFrequencyBehaviorCalculatedAt
                    framework.oddMasterEquation framework.imaginaryFrequency
                      framework.outerRegularity framework.system
                        .oddBoundaryStability ∧
                  framework.oddOuterDecayCannotMatchInnerRegularityAt
                      framework.oddMasterEquation framework.outerRegularity
                        framework.innerWormholeMatching framework.system
                          .oddBoundaryStability ∧
                    framework.evenBoundaryBehaviorCalculatedAt
                        framework.evenRadialSystem framework.outerRegularity
                          framework.innerWormholeMatching framework.system
                            .evenBoundaryStability ∧
                      framework.oddBoundaryArgumentExtendedToEvenAt
                        framework.evenRadialSystem framework.evenPerturbation
                          framework.system .evenBoundaryStability
  noAdmissibleGrowingOddModeAt :=
    fun perturbation parity frequency system regime =>
      perturbation = framework.perturbationFamily ∧
        parity = framework.oddParity ∧
          frequency = framework.imaginaryFrequency ∧
            system = framework.system ∧ regime = .conclusionScope ∧
              framework.noAdmissibleGrowingOddModeAt
                framework.oddPerturbation framework.imaginaryFrequency
                  framework.system .oddBoundaryStability
  noAdmissibleGrowingEvenModeAt :=
    fun perturbation parity frequency system regime =>
      perturbation = framework.perturbationFamily ∧
        parity = framework.evenParity ∧
          frequency = framework.imaginaryFrequency ∧
            system = framework.system ∧ regime = .conclusionScope ∧
              framework.noAdmissibleGrowingEvenModeAt
                framework.evenPerturbation framework.imaginaryFrequency
                  framework.system .evenBoundaryStability
  realFrequencyModesRetainedAt :=
    fun perturbation frequency system regime =>
      perturbation = framework.perturbationFamily ∧
        frequency = framework.realFrequency ∧
          system = framework.system ∧ regime = .conclusionScope ∧
            framework.realFrequencyOddModesOscillatoryAt
                framework.oddPerturbation framework.realFrequency
                  framework.system .oddBoundaryStability ∧
              framework.oddBoundaryArgumentExtendedToEvenAt
                framework.evenRadialSystem framework.evenPerturbation
                  framework.system .evenBoundaryStability
  arbitraryPerturbationCompletenessScopeRecordedAt :=
    fun modeFamily system regime =>
      modeFamily = framework.angularMode ∧
        system = framework.system ∧ regime = .conclusionScope ∧
          framework.completeModeFamilyAssertedAt
            framework.perturbationFamily framework.system .conclusionScope
  linearModeStabilityConcludedAt :=
    fun metric perturbation system regime =>
      metric = framework.schwarzschildMetric ∧
        perturbation = framework.perturbationFamily ∧
          system = framework.system ∧ regime = .conclusionScope ∧
            framework.linearModeStabilityConcludedAt
              framework.schwarzschildMetric framework.perturbationFamily
                framework.system .conclusionScope
  nonlinearStabilityNotSuppliedAt := fun metric system regime =>
    metric = framework.schwarzschildMetric ∧
      system = framework.system ∧ regime = .conclusionScope ∧
        framework.nonlinearStabilityNotClaimedAt
          framework.schwarzschildMetric framework.system .conclusionScope

def selectedSchwarzschildLinearModeStabilityModel
    (framework : Framework T) :
    SchwarzschildLinearModeStabilityModel T.System T.Metric T.Perturbation
      T.Parity T.Frequency T.BoundaryCondition T.AngularMode Regime :=
  framework.selectedSchwarzschildLinearModeStabilityContext.selectedModel

theorem schwarzschild_linear_mode_stability_model_retains_paper_semantics
    (framework : Framework T) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.SelectedLinearModeStabilitySemanticsAt
        framework.selectedSchwarzschildLinearModeStabilityModel :=
  rfl

/-!
Journal pp. 1066-1069: the source relation retains the odd master-equation
boundary behavior, incompatibility of outer decay with wormhole regularity,
and the constrained even-sector extension. It contains neither the later
scoped stability conclusion nor an arbitrary-data or nonlinear theorem.
-/
def reggeWheelerGrowingModeExclusionDerivationObtains
    (framework : Framework T) :
    ReggeWheelerGrowingModeExclusionDerivation -> Prop
  | .wormholeMismatchAndEvenBoundaryExtension =>
      framework.EstablishedOddModeStability ∧
        framework.EstablishedEvenModeStability ∧
          framework.ScopeAndConclusionSetup

/--
The paper's linear problem, harmonic/parity decomposition, wormhole boundary
setup, and conclusion-scope setup fix the exact shared pre-output boundary.
No growing-mode exclusion or stability conclusion is used here.
-/
theorem regge_wheeler_inputs_realize_selected_linear_mode_stability_setup
    (framework : Framework T)
    (linear : framework.EstablishedLinearProblem)
    (parity : framework.ParityDecompositionResult)
    (boundarySetup : framework.OddStabilitySetup)
    (scopeSetup : framework.ScopeAndConclusionSetup) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.SelectedLinearModeStabilitySetupAt
        framework.selectedSchwarzschildLinearModeStabilityModel := by
  rcases linear with
    ⟨⟨_validVacuum, background, _vacuumEquation, small, firstOrder⟩,
      _linearResult⟩
  rcases parity with
    ⟨harmonics, oddClass, evenClass, _oddConserved, _evenConserved, _gauge,
      _oddCanonical, _evenCanonical⟩
  rcases boundarySetup with ⟨_validOdd, outer, inner, growth⟩
  exact
    ⟨framework
        |>.schwarzschild_linear_mode_stability_model_retains_paper_semantics,
      scopeSetup, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, background⟩,
      ⟨rfl, rfl, rfl, rfl, small, firstOrder⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, harmonics, oddClass, evenClass⟩,
      ⟨rfl, rfl, rfl, rfl, growth⟩,
      ⟨rfl, rfl, rfl, rfl, outer⟩,
      ⟨rfl, rfl, rfl, rfl, inner⟩⟩

/--
The wormhole-matching boundary calculation and its extension to the even
sector realize the narrow shared growing-mode exclusion route without using
the paper's later scoped stability conclusion.
-/
theorem regge_wheeler_mode_exclusion_inputs_make_shared_route_applicable
    (framework : Framework T)
    (odd : framework.EstablishedOddModeStability)
    (even : framework.EstablishedEvenModeStability)
    (scopeSetup : framework.ScopeAndConclusionSetup) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.GrowingModeExclusionRouteApplicableAt
        framework.selectedSchwarzschildLinearModeStabilityModel := by
  have parity := odd.1.1
  have linear := parity.1
  have parityResult := parity.2.2
  have selectedSetup :=
    framework.regge_wheeler_inputs_realize_selected_linear_mode_stability_setup
      linear parityResult odd.2.1 scopeSetup
  rcases odd with
    ⟨_master, _oddSetup,
      ⟨oddBehavior, mismatch, noOdd, _oscillatory, _sourceBoundary⟩⟩
  rcases even with
    ⟨_evenParity, _evenOdd, _evenSetup,
      ⟨_radial, _constraint, _removesSpurious, _noPotential, evenBoundary,
        extended, noEven, _sourceConstraint, _sourcePotential⟩⟩
  have boundaryRoute :
      framework.selectedSchwarzschildLinearModeStabilityContext
        |>.GrowingModeBoundaryCalculationAt
          framework.selectedSchwarzschildLinearModeStabilityModel := by
    intro _setup
    exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, oddBehavior, mismatch,
        evenBoundary, extended⟩
  have exclusionRoute :
      framework.selectedSchwarzschildLinearModeStabilityContext
        |>.OddEvenModeExclusionCalculationAt
          framework.selectedSchwarzschildLinearModeStabilityModel := by
    intro _setup _boundary
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, noOdd⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, noEven⟩⟩
  exact
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.setup_and_calculations_make_growing_mode_exclusion_route_applicable
        selectedSetup boundaryRoute exclusionRoute

/--
Regge and Wheeler's selected wormhole and outer-boundary incompatibility
structurally explains only the odd/even growing-mode exclusions.

Primary-source anchors: journal pp. 1068-1069. No arbitrary-data
completeness, nonlinear stability, or decay conclusion is asserted.
-/
theorem regge_wheeler_boundary_route_realizes_structural_growing_mode_exclusion
    (framework : Framework T)
    (odd : framework.EstablishedOddModeStability)
    (even : framework.EstablishedEvenModeStability)
    (scopeSetup : framework.ScopeAndConclusionSetup) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.RouteStructuralGrowingModeExclusionExplanationAt
        framework.selectedSchwarzschildLinearModeStabilityModel :=
  framework.selectedSchwarzschildLinearModeStabilityContext
    |>.applicable_growing_mode_exclusion_route_realizes_structural_explanation
      (framework
        |>.regge_wheeler_mode_exclusion_inputs_make_shared_route_applicable
          odd even scopeSetup)

/-!
Regge and Wheeler's wormhole-mismatch route realizes the source-sensitive
explanation directly from the paper-local odd/even results and selected scope.
The theorem consumes neither an established shared stability endpoint nor the
ordinary explanation.
-/
theorem
    wormhole_boundary_inputs_realize_source_structural_growing_mode_exclusion
    (framework : Framework T)
    (odd : framework.EstablishedOddModeStability)
    (even : framework.EstablishedEvenModeStability)
    (scopeSetup : framework.ScopeAndConclusionSetup) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.RouteSourceStructuralGrowingModeExclusionExplanationAt
        framework.selectedSchwarzschildLinearModeStabilityModel
          .wormholeMismatchAndEvenBoundaryExtension
            framework.reggeWheelerGrowingModeExclusionDerivationObtains :=
  framework.selectedSchwarzschildLinearModeStabilityContext
    |>.source_derivation_and_applicable_growing_mode_exclusion_route_realize_source_structural_explanation
      .wormholeMismatchAndEvenBoundaryExtension
        framework.reggeWheelerGrowingModeExclusionDerivationObtains
          ⟨odd, even, scopeSetup⟩
          (framework
            |>.regge_wheeler_mode_exclusion_inputs_make_shared_route_applicable
              odd even scopeSetup)

def selectedSchwarzschildLinearModeStabilityInterpretation
    (framework : Framework T) :
    SchwarzschildLinearModeStabilityInterpretation Theory World T.System
      T.Metric T.Perturbation T.Parity T.Frequency T.BoundaryCondition
        T.AngularMode Regime where
  theoryUsesLinearModeStabilityModel := fun theory model =>
    theory = .vacuumGeneralRelativity ∧
      framework.theoryUsesSystem theory model.system
  linearModeStabilityModelRepresentsWorld := fun model world =>
    world = .isolatedSphericalVacuumField ∧
      framework.systemRepresentsWorld model.system world
  theoryClaim := fun theory model claim =>
    theory = .vacuumGeneralRelativity ∧
      (framework.selectedSchwarzschildLinearModeStabilityContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .isolatedSphericalVacuumField ∧
      (framework.selectedSchwarzschildLinearModeStabilityContext
        |>.SharedClaimHoldsAt model claim)

theorem regge_wheeler_routes_make_shared_linear_mode_stability_route_applicable
    (framework : Framework T)
    (scope : framework.EstablishedScopedStabilityConclusion) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.SchwarzschildLinearModeStabilityRouteApplicableAt
        framework.selectedSchwarzschildLinearModeStabilityModel := by
  rcases scope with
    ⟨odd, even, _staticScope, validScope,
      ⟨_avoided, _jwkb, complete, stable, nonlinearAbsent,
        _sourceScope⟩⟩
  rcases odd with
    ⟨master, ⟨_validOdd, outer, inner, growth⟩,
      ⟨oddBehavior, mismatch, noOdd, oscillatory, _sourceBoundary⟩⟩
  rcases master with ⟨parity, _masterSetup, _masterResult⟩
  rcases parity with
    ⟨linear, _paritySetup,
      ⟨harmonics, oddClass, evenClass, _oddConserved, _evenConserved,
        _gauge, _oddCanonical, _evenCanonical⟩⟩
  rcases linear with
    ⟨⟨_validVacuum, background, _vacuumEquation, small, firstOrder⟩,
      ⟨_linearized, _separated⟩⟩
  rcases even with
    ⟨_evenParity, _evenOdd, _evenSetup,
      ⟨_radial, _constraint, _removesSpurious, _noPotential, evenBoundary,
        extended, noEven, _sourceConstraint, _sourcePotential⟩⟩
  have sharedSetup :
      framework.selectedSchwarzschildLinearModeStabilityContext
        |>.LinearStabilitySetupAt
          framework.selectedSchwarzschildLinearModeStabilityModel :=
    ⟨validScope, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, background⟩,
      ⟨rfl, rfl, rfl, rfl, small, firstOrder⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, harmonics, oddClass, evenClass⟩,
      ⟨rfl, rfl, rfl, rfl, growth⟩,
      ⟨rfl, rfl, rfl, rfl, outer⟩,
      ⟨rfl, rfl, rfl, rfl, inner⟩⟩
  have boundaryRoute :
      framework.selectedSchwarzschildLinearModeStabilityContext
        |>.GrowingModeBoundaryCalculationAt
          framework.selectedSchwarzschildLinearModeStabilityModel := by
    intro _setup
    exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, oddBehavior, mismatch,
        evenBoundary, extended⟩
  have exclusionRoute :
      framework.selectedSchwarzschildLinearModeStabilityContext
        |>.OddEvenModeExclusionCalculationAt
          framework.selectedSchwarzschildLinearModeStabilityModel := by
    intro _setup _boundary
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, noOdd⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, noEven⟩⟩
  have scopeRoute :
      framework.selectedSchwarzschildLinearModeStabilityContext
        |>.ScopeAssessmentAt
          framework.selectedSchwarzschildLinearModeStabilityModel := by
    intro _setup
    exact
      ⟨⟨rfl, rfl, rfl, rfl, oscillatory, extended⟩,
        ⟨rfl, rfl, rfl, complete⟩,
        ⟨rfl, rfl, rfl, rfl, stable⟩,
        ⟨rfl, rfl, rfl, nonlinearAbsent⟩⟩
  exact
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.setup_and_calculations_make_linear_mode_stability_route_applicable
        ⟨framework
            |>.schwarzschild_linear_mode_stability_model_retains_paper_semantics,
          sharedSetup⟩
        boundaryRoute exclusionRoute scopeRoute

theorem regge_wheeler_routes_establish_shared_linear_mode_stability
    (framework : Framework T)
    (scope : framework.EstablishedScopedStabilityConclusion) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.EstablishedScopedSchwarzschildLinearModeStabilityAt
        framework.selectedSchwarzschildLinearModeStabilityModel :=
  framework.selectedSchwarzschildLinearModeStabilityContext
    |>.applicable_route_establishes_scoped_schwarzschild_linear_mode_stability
      (framework
        |>.regge_wheeler_routes_make_shared_linear_mode_stability_route_applicable
          scope)

/--
Journal pp. 1063-1069 supply one inhabited shared route: the first-order
Schwarzschild perturbation, odd/even decomposition, wormhole-matching and
outer boundary conditions, mode exclusions, retained real-frequency behavior,
and historical linear-scope conclusion stay tied to one selected model. The
projection does not promote the paper to nonlinear or modern global
Schwarzschild stability.
-/
theorem
    regge_wheeler_routes_exhibit_nonvacuous_shared_linear_mode_stability
    (framework : Framework T)
    (scope : framework.EstablishedScopedStabilityConclusion) :
    framework.selectedSchwarzschildLinearModeStabilityModel
      |>.NonvacuousScopedSchwarzschildLinearModeStabilityAt :=
  framework.selectedSchwarzschildLinearModeStabilityContext
    |>.established_linear_mode_stability_exhibits_nonvacuous_scoped_schwarzschild_linear_mode_stability
      (framework.regge_wheeler_routes_establish_shared_linear_mode_stability
        scope)

/--
The odd master equation is handed to the wormhole-boundary calculation in a
different source regime. Its real master frequency is not identified with the
imaginary growing-mode frequency tested at the boundaries.
-/
def selectedOddMasterBoundaryHandoff
    (framework : Framework T) :
    SchwarzschildOddMasterBoundaryHandoff T.System T.Metric T.Perturbation
      T.Parity T.AngularMode T.Gauge T.Equation T.MasterVariable T.Coordinate
        T.Potential T.Equation T.Frequency T.BoundaryCondition T.AngularMode
          Regime where
  masterModel := framework.selectedSchwarzschildMasterEquationModel
  stabilityModel := framework.selectedSchwarzschildLinearModeStabilityModel
  oddMasterBelongsToAnalyzedFamilyAt :=
    fun oddPerturbation perturbationFamily parity angularMode analyzedMode
        system masterRegime stabilityRegime =>
      oddPerturbation = framework.oddPerturbation ∧
        perturbationFamily = framework.perturbationFamily ∧
          parity = framework.oddParity ∧
            angularMode = framework.angularMode ∧
              analyzedMode = framework.angularMode ∧
                system = framework.system ∧
                  masterRegime = .oddMasterReduction ∧
                    stabilityRegime = .conclusionScope ∧
                      framework.oddParityClassDefinedAt
                        oddPerturbation parity angularMode system
                          .harmonicDecomposition
  masterEquationDrivesOddBoundaryCalculationAt :=
    fun equation masterVariable coordinate potential masterFrequency
        growingFrequency innerBoundary outerBoundary oddPerturbation system
        masterRegime stabilityRegime =>
      equation = framework.oddMasterEquation ∧
        masterVariable = framework.oddMasterVariable ∧
          coordinate = framework.tortoiseCoordinate ∧
            potential = framework.oddEffectivePotential ∧
              masterFrequency = framework.realFrequency ∧
                growingFrequency = framework.imaginaryFrequency ∧
                  innerBoundary = framework.innerWormholeMatching ∧
                    outerBoundary = framework.outerRegularity ∧
                      oddPerturbation = framework.oddPerturbation ∧
                        system = framework.system ∧
                          masterRegime = .oddMasterReduction ∧
                            stabilityRegime = .conclusionScope ∧
                              framework.oddMasterEquationDerivedAt
                                  equation masterVariable coordinate
                                    masterFrequency potential system
                                      .oddMasterReduction ∧
                                framework.oddImaginaryFrequencyBehaviorCalculatedAt
                                    equation growingFrequency outerBoundary
                                      system .oddBoundaryStability ∧
                                  framework.oddOuterDecayCannotMatchInnerRegularityAt
                                    equation outerBoundary innerBoundary system
                                      .oddBoundaryStability

/--
The joining source retains the original odd radial/master calculation,
printed equations (23)-(26b), real master and imaginary test frequencies,
separate outer and wormhole conditions, the actual mismatch, and the
paper's explicit first-order rather than nonlinear scope.
-/
def reggeWheelerMasterBoundaryHandoffDerivationObtains
    (framework : Framework T) :
    ReggeWheelerMasterBoundaryHandoffDerivation -> Prop
  | .originalOddMasterWormholeMismatchAndQualifiedEvenExtension =>
      framework.ReggeWheelerOddMasterDerivationObtains
          .tensorHarmonicCanonicalGaugeOddRadialMasterPotential ∧
        framework.reggeWheelerGrowingModeExclusionDerivationObtains
            .wormholeMismatchAndEvenBoundaryExtension ∧
          framework.PrintedOddMasterEquationsTwentyThreeThroughTwentySixB ∧
            framework.oddMasterEquationDerivedAt
                framework.oddMasterEquation framework.oddMasterVariable
                  framework.tortoiseCoordinate framework.realFrequency
                    framework.oddEffectivePotential framework.system
                      .oddMasterReduction ∧
              framework.outerRegularitySelectedAt
                  framework.outerRegularity framework.oddPerturbation
                    framework.system .oddBoundaryStability ∧
                framework.innerWormholeMatchingSelectedAt
                    framework.innerWormholeMatching framework.oddPerturbation
                      framework.system .oddBoundaryStability ∧
                  framework.oddImaginaryFrequencyBehaviorCalculatedAt
                      framework.oddMasterEquation framework.imaginaryFrequency
                        framework.outerRegularity framework.system
                          .oddBoundaryStability ∧
                    framework.oddOuterDecayCannotMatchInnerRegularityAt
                        framework.oddMasterEquation framework.outerRegularity
                          framework.innerWormholeMatching framework.system
                            .oddBoundaryStability ∧
                      framework.realFrequencyOddModesOscillatoryAt
                          framework.oddPerturbation framework.realFrequency
                            framework.system .oddBoundaryStability ∧
                        framework.nonlinearStabilityNotClaimedAt
                          framework.schwarzschildMetric framework.system
                            .conclusionScope

/--
Journal pp. 1066-1069 compose the actual odd master reduction with the
separate wormhole-mismatch calculation and the qualified two-parity stability
result. The master and instability frequencies and their source regimes stay
distinct throughout the handoff.
-/
theorem regge_wheeler_master_boundary_route_realizes_composed_scoped_stability
    (framework : Framework T)
    (scope : framework.EstablishedScopedStabilityConclusion) :
    framework.selectedOddMasterBoundaryHandoff
      |>.NonvacuousMasterGroundedScopedSchwarzschildLinearModeStabilityAt := by
  have master :=
    framework.regge_wheeler_master_result_realizes_shared_nonvacuous_reduction
      scope.1.1
  have stability :=
    framework.regge_wheeler_routes_exhibit_nonvacuous_shared_linear_mode_stability
      scope
  apply
    framework.selectedOddMasterBoundaryHandoff
      |>.master_reduction_handoff_and_scoped_stability_realize_composition
        master _ stability
  rcases scope.1 with ⟨masterResult, _boundarySetup, oddBoundary⟩
  rcases masterResult with
    ⟨⟨_linear, _paritySetup,
        ⟨_harmonics, oddClass, _evenClass, _oddConserved, _evenConserved,
          _gauge, _oddCanonical, _evenCanonical⟩⟩,
      _masterSetup,
      ⟨_radial, _masterVariable, _tortoise, _potential, masterEquation,
        _printed, _potentialBoundary, _sourceExterior⟩⟩
  rcases oddBoundary with
    ⟨oddBehavior, mismatch, _noOdd, _oscillatory, _sourceBoundary⟩
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, oddClass⟩
  · exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        masterEquation, oddBehavior, mismatch⟩

/--
The original odd master equation is independently derived, unlike the
later adopted Vishveshwara input. Its source explanation, separate wormhole
boundary explanation, and third joining argument retain the original printed
formulas, distinct frequency roles, and qualified first-order conclusion.
-/
theorem
    original_master_and_wormhole_boundary_realize_source_sensitive_scoped_stability
    (framework : Framework T)
    (masterSource :
      framework.ReggeWheelerOddMasterDerivationObtains
        .tensorHarmonicCanonicalGaugeOddRadialMasterPotential)
    (scope : framework.EstablishedScopedStabilityConclusion) :
    framework.selectedOddMasterBoundaryHandoff
      |>.SourceSensitiveMasterGroundedScopedSchwarzschildLinearModeStabilityAt
        framework.selectedSchwarzschildMasterEquationContext
        framework.selectedSchwarzschildLinearModeStabilityContext
        .independentlyDerived
        .tensorHarmonicCanonicalGaugeOddRadialMasterPotential
        framework.ReggeWheelerOddMasterDerivationObtains
        framework.ReggeWheelerOddMasterDerivationObtains
        .wormholeMismatchAndEvenBoundaryExtension
        framework.reggeWheelerGrowingModeExclusionDerivationObtains
        .originalOddMasterWormholeMismatchAndQualifiedEvenExtension
        framework.reggeWheelerMasterBoundaryHandoffDerivationObtains := by
  have ordinary :=
    framework.regge_wheeler_master_boundary_route_realizes_composed_scoped_stability
      scope
  have odd := scope.1
  have even := scope.2.1
  have scopeSetup := scope.2.2.2.1
  have boundarySource :
      framework.reggeWheelerGrowingModeExclusionDerivationObtains
        .wormholeMismatchAndEvenBoundaryExtension :=
    ⟨odd, even, scopeSetup⟩
  have masterEvidence :
      framework.selectedOddMasterBoundaryHandoff
        |>.SelectedOddMasterSourceEvidenceAt
          framework.selectedSchwarzschildMasterEquationContext
          .independentlyDerived
          .tensorHarmonicCanonicalGaugeOddRadialMasterPotential
          framework.ReggeWheelerOddMasterDerivationObtains
          framework.ReggeWheelerOddMasterDerivationObtains :=
    ⟨framework.schwarzschild_master_equation_model_retains_paper_semantics,
      masterSource, masterSource,
      framework
        |>.regge_wheeler_source_inputs_realize_source_structural_master_equation_explanation
          masterSource⟩
  have oddDetails := odd
  rcases oddDetails with ⟨masterResult, boundarySetup, boundaryResult⟩
  rcases masterResult with
    ⟨_parity, _masterSetup,
      ⟨_radial, _masterVariable, _tortoise, _potential, masterEquation,
        printedEquations, _potentialBoundary, _sourceExterior⟩⟩
  rcases boundarySetup with ⟨_valid, outer, inner, _growth⟩
  rcases boundaryResult with
    ⟨oddBehavior, mismatch, _noOdd, oscillatory, _sourceBoundary⟩
  rcases scope.2.2.2.2 with
    ⟨_exact, _jwkb, _complete, _linear, nonlinear, _sourceScope⟩
  exact
    framework.selectedOddMasterBoundaryHandoff
      |>.master_source_and_boundary_explanation_realize_source_sensitive_stability_composition
        framework.selectedSchwarzschildMasterEquationContext
        framework.selectedSchwarzschildLinearModeStabilityContext
        .independentlyDerived
        ReggeWheelerOddMasterDerivation.tensorHarmonicCanonicalGaugeOddRadialMasterPotential
        framework.ReggeWheelerOddMasterDerivationObtains
        framework.ReggeWheelerOddMasterDerivationObtains
        ReggeWheelerGrowingModeExclusionDerivation.wormholeMismatchAndEvenBoundaryExtension
        framework.reggeWheelerGrowingModeExclusionDerivationObtains
        ReggeWheelerMasterBoundaryHandoffDerivation.originalOddMasterWormholeMismatchAndQualifiedEvenExtension
        framework.reggeWheelerMasterBoundaryHandoffDerivationObtains
        ordinary masterEvidence
        framework.schwarzschild_linear_mode_stability_model_retains_paper_semantics
        (framework
          |>.wormhole_boundary_inputs_realize_source_structural_growing_mode_exclusion
            odd even scopeSetup)
        ⟨masterSource, boundarySource, printedEquations, masterEquation,
          outer, inner, oddBehavior, mismatch, oscillatory, nonlinear⟩

theorem linear_mode_stability_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (linear : framework.EstablishedLinearProblem)
    (parity : framework.ParityDecompositionResult)
    (boundarySetup : framework.OddStabilitySetup)
    (scopeSetup : framework.ScopeAndConclusionSetup)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.TheoryModelGroundingAt
        framework.selectedSchwarzschildLinearModeStabilityInterpretation
          .vacuumGeneralRelativity .isolatedSphericalVacuumField
            framework.selectedSchwarzschildLinearModeStabilityModel := by
  apply
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.theory_model_inputs_establish_grounding
        framework.selectedSchwarzschildLinearModeStabilityInterpretation
  · exact
      framework
        |>.regge_wheeler_inputs_realize_selected_linear_mode_stability_setup
          linear parity boundarySetup scopeSetup
  · exact ⟨rfl, grounding.1⟩
  · exact ⟨rfl, grounding.2⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem regge_wheeler_routes_establish_grounded_shared_linear_mode_stability
    (framework : Framework T)
    (scope : framework.EstablishedScopedStabilityConclusion)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.TheoryModelGroundedSchwarzschildLinearModeStabilityAt
        framework.selectedSchwarzschildLinearModeStabilityInterpretation
          .vacuumGeneralRelativity .isolatedSphericalVacuumField
            framework.selectedSchwarzschildLinearModeStabilityModel := by
  have established :=
    framework.regge_wheeler_routes_establish_shared_linear_mode_stability scope
  rcases scope with
    ⟨odd, _even, _staticScope, scopeSetup, _scopeResult⟩
  rcases odd with ⟨master, boundarySetup, _oddResult⟩
  rcases master with ⟨parityEstablished, _masterSetup, _masterResult⟩
  rcases parityEstablished with ⟨linear, _paritySetup, parityResult⟩
  apply
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.established_linear_mode_stability_and_grounding_establish_grounded_result
        framework.selectedSchwarzschildLinearModeStabilityInterpretation
  · exact
      established
  · exact
      framework
        |>.linear_mode_stability_model_inputs_establish_theory_model_grounding
          linear parityResult boundarySetup scopeSetup grounding

theorem grounded_regge_wheeler_linear_mode_stability_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.selectedSchwarzschildLinearModeStabilityContext
        |>.TheoryModelGroundedSchwarzschildLinearModeStabilityAt
          framework.selectedSchwarzschildLinearModeStabilityInterpretation
            .vacuumGeneralRelativity .isolatedSphericalVacuumField
              framework.selectedSchwarzschildLinearModeStabilityModel) :
    forall claim : SchwarzschildLinearModeStabilityClaim,
      ((framework.selectedSchwarzschildLinearModeStabilityContext
        |>.toTheoryModelContext
          framework.selectedSchwarzschildLinearModeStabilityInterpretation)
        |>.theoryEntails
          (SchwarzschildLinearModeStabilityContext.linearModeStabilityTheoryAt
            Theory.vacuumGeneralRelativity
              framework.selectedSchwarzschildLinearModeStabilityModel)
                claim ()) ∧
        ((framework.selectedSchwarzschildLinearModeStabilityContext
          |>.toTheoryModelContext
            framework.selectedSchwarzschildLinearModeStabilityInterpretation)
          |>.trueIn
            (SchwarzschildLinearModeStabilityContext.linearModeStabilityWorldAt
              World.isolatedSphericalVacuumField
                framework.selectedSchwarzschildLinearModeStabilityModel)
                  claim ()) :=
  framework.selectedSchwarzschildLinearModeStabilityContext
    |>.grounded_linear_mode_stability_transfers_all_claims_to_theory_and_world
      framework.selectedSchwarzschildLinearModeStabilityInterpretation grounded

end Framework

end PhysicsLogic.Papers.ReggeWheeler1957
