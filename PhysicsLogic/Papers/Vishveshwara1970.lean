import PhysicsLogic.Framework.SchwarzschildLinearModeStability
import PhysicsLogic.Framework.SchwarzschildMasterEquationReduction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic

/-!
# Formal Logic of Vishveshwara 1970

This module parses the original Schwarzschild stability paper. Kruskal
regularity, odd higher modes, the odd dipole gauge mode, even modes, real wave
packets, stationary perturbations, complex-frequency interpretation, and the
explicit completeness gap remain separate proposition-valued routes. The
paper's explicit odd variable `Q`, tortoise coordinate, effective potential,
and homogeneous wave equation realize the shared master-equation reduction;
the subsequent Kruskal boundary exclusion remains a separate paper-local
calculation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Vishveshwara1970

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

universe
  uSystem uMetric uPerturbation uParity uAngularMode uGauge uEquation
  uMasterVariable uCoordinate uPotential uFrequency uBoundary uWavePacket
  uStationaryMode uInterpretation uApproximation

inductive Regime where
  | kruskalLinearProblem
  | oddHigherModes
  | oddDipoleGauge
  | evenModes
  | realWavePackets
  | stationarySector
  | complexFrequencyScope
  | completenessScope
deriving DecidableEq, Repr

inductive Theory where
  | schwarzschildExteriorPerturbationTheory
deriving DecidableEq, Repr

inductive World where
  | collapsedSphericalExterior
deriving DecidableEq, Repr

/-- The paper-local Kruskal growing-mode exclusion derivation. -/
inductive VishveshwaraGrowingModeExclusionDerivation where
  | kruskalRegularityOddDipoleGaugeAndEvenBoundaryDivergence
deriving DecidableEq, Repr

/-- The paper adopts and corrects an earlier odd master-equation reduction. -/
inductive VishveshwaraAdoptedOddMasterSource where
  | adoptedReggeWheelerModesCorrectedRadialAndPrintedOddEquations
deriving DecidableEq, Repr

/-- The adopted odd master input feeds a new Kruskal boundary calculation. -/
inductive VishveshwaraMasterBoundaryHandoffDerivation where
  | adoptedOddMasterCorrectedKruskalDivergenceAndIncompleteEvenScope
deriving DecidableEq, Repr

structure VishveshwaraTypes where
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
  WavePacket : Type uWavePacket
  StationaryMode : Type uStationaryMode
  Interpretation : Type uInterpretation
  Approximation : Type uApproximation

structure Framework (T : VishveshwaraTypes) where
  system : T.System
  schwarzschildMetric : T.Metric
  perturbationFamily : T.Perturbation
  oddHigherPerturbation : T.Perturbation
  oddDipolePerturbation : T.Perturbation
  evenPerturbation : T.Perturbation
  oddParity : T.Parity
  evenParity : T.Parity
  higherAngularMode : T.AngularMode
  dipoleAngularMode : T.AngularMode
  canonicalGauge : T.Gauge
  dipoleRemovingGauge : T.Gauge
  linearizedEquation : T.Equation
  oddMasterEquation : T.Equation
  evenRadialEquation : T.Equation
  oddMasterVariable : T.MasterVariable
  kruskalCoordinate : T.Coordinate
  tortoiseCoordinate : T.Coordinate
  oddEffectivePotential : T.Potential
  imaginaryFrequency : T.Frequency
  realFrequency : T.Frequency
  complexFrequency : T.Frequency
  outerAsymptoticFlatness : T.BoundaryCondition
  horizonKruskalRegularity : T.BoundaryCondition
  incomingWavePacket : T.WavePacket
  outgoingWavePacket : T.WavePacket
  rotationalStationaryMode : T.StationaryMode
  radiationDampingInterpretation : T.Interpretation
  resonanceInterpretation : T.Interpretation
  linearApproximation : T.Approximation

  schwarzschildMassValueAt : T.Metric -> Real
  angularMomentumNumberAt : T.AngularMode -> Nat
  frequencyValueAt : T.Frequency -> Complex
  imaginaryGrowthRateValueAt : T.Frequency -> Real
  tortoiseCoordinateValueAt : T.Coordinate -> Real -> Real
  oddMasterVariableValueAt : T.MasterVariable -> Real -> Complex
  oddRadialMetricAmplitudeValueAt : T.Perturbation -> Real -> Complex
  oddTemporalMetricAmplitudeValueAt : T.Perturbation -> Real -> Complex
  oddMasterSecondTortoiseDerivativeValueAt :
    T.MasterVariable -> T.Coordinate -> Real -> Complex
  radialWeightedMasterFirstTortoiseDerivativeValueAt :
    T.MasterVariable -> T.Coordinate -> Real -> Complex
  oddEffectivePotentialValueAt : T.Potential -> Real -> Real

  validity : ValidityContext T.System Regime

  schwarzschildExteriorSelectedAt :
    T.Metric -> T.System -> Regime -> Prop
  collapsedExteriorInterpretationSelectedAt :
    T.Metric -> T.System -> Regime -> Prop
  smallPerturbationFamilySelectedAt :
    T.Perturbation -> T.Metric -> T.System -> Regime -> Prop
  firstOrderVacuumEquationsSelectedAt :
    T.Equation -> T.Perturbation -> T.Approximation -> T.System -> Regime ->
      Prop
  tensorHarmonicParityModesAdoptedAt :
    T.Perturbation -> T.Parity -> T.AngularMode -> T.System -> Regime -> Prop
  canonicalGaugeSelectedAt :
    T.Gauge -> T.Perturbation -> T.System -> Regime -> Prop
  correctedRadialEquationsUsedAt :
    T.Equation -> T.Perturbation -> T.System -> Regime -> Prop
  kruskalCoordinateRegularAtHorizonAt :
    T.Coordinate -> T.Metric -> T.System -> Regime -> Prop
  outerAsymptoticFlatnessSelectedAt :
    T.BoundaryCondition -> T.Perturbation -> T.System -> Regime -> Prop
  horizonSmallnessCriterionSelectedAt :
    T.BoundaryCondition -> T.Coordinate -> T.Perturbation -> T.Metric ->
      T.System -> Regime -> Prop

  oddHigherMasterEquationUsedAt :
    T.Equation -> T.MasterVariable -> T.Perturbation -> T.Coordinate ->
      T.Potential -> T.System -> Regime -> Prop
  oddMasterVariableDefinedAt :
    T.MasterVariable -> T.Perturbation -> T.System -> Regime -> Prop
  tortoiseCoordinateDefinedAt :
    T.Coordinate -> T.Metric -> T.System -> Regime -> Prop
  oddPotentialRealPositiveAndBoundaryVanishingAt :
    T.Potential -> T.System -> Regime -> Prop
  oddMasterReductionRequiresSeparateBoundaryAnalysisAt :
    T.Equation -> T.System -> Regime -> Prop
  imaginaryFrequencyRepresentsExponentialGrowthAt :
    T.Frequency -> T.Perturbation -> T.System -> Regime -> Prop
  outerDecayingOddSolutionSelectedAt :
    T.Equation -> T.Frequency -> T.BoundaryCondition -> T.System -> Regime ->
      Prop
  oddOuterDecayForcesHorizonBranchAt :
    T.Equation -> T.Frequency -> T.System -> Regime -> Prop
  oddHorizonBranchDivergesInKruskalAt :
    T.Perturbation -> T.Coordinate -> T.Metric -> T.System -> Regime -> Prop
  noAdmissibleGrowingOddHigherModeAt :
    T.Perturbation -> T.Frequency -> T.System -> Regime -> Prop

  oddDipoleFieldEquationsReduceToGaugeRelationAt :
    T.Equation -> T.Perturbation -> T.System -> Regime -> Prop
  oddDipoleRemovedByGaugeAt :
    T.Gauge -> T.Perturbation -> T.System -> Regime -> Prop
  oddDipoleHasNoPhysicalGrowingModeAt :
    T.Perturbation -> T.Frequency -> T.System -> Regime -> Prop

  evenRadialEquationDerivedAt :
    T.Equation -> T.Perturbation -> T.System -> Regime -> Prop
  evenAsymptoticBranchesCalculatedAt :
    T.Equation -> T.Frequency -> T.BoundaryCondition -> T.BoundaryCondition ->
      T.System -> Regime -> Prop
  evenCoefficientPositivityEstablishedAt :
    T.Equation -> T.System -> Regime -> Prop
  evenOuterDecayCannotMatchHorizonDecayAt :
    T.Equation -> T.Frequency -> T.System -> Regime -> Prop
  evenAlternativeBranchDivergesInKruskalAt :
    T.Perturbation -> T.Coordinate -> T.Metric -> T.System -> Regime -> Prop
  evenDipoleRemovedByGaugeAt :
    T.Gauge -> T.Perturbation -> T.System -> Regime -> Prop
  noAdmissibleGrowingEvenModeAt :
    T.Perturbation -> T.Frequency -> T.System -> Regime -> Prop

  realFrequencyBoundaryWavesCalculatedAt :
    T.Perturbation -> T.Frequency -> T.System -> Regime -> Prop
  monochromaticKruskalSingularityIdentifiedAt :
    T.Perturbation -> T.Coordinate -> T.System -> Regime -> Prop
  wavePacketSuperpositionRemovesCoordinateSingularityAt :
    T.WavePacket -> T.Perturbation -> T.Coordinate -> T.System -> Regime ->
      Prop
  regularRealFrequencyPacketsAdmissibleAt :
    T.WavePacket -> T.Frequency -> T.System -> Regime -> Prop

  stationaryOddDipoleCalculatedAt :
    T.StationaryMode -> T.Perturbation -> T.System -> Regime -> Prop
  stationaryOddDipoleInterpretedAsRotationAt :
    T.StationaryMode -> T.Metric -> T.System -> Regime -> Prop
  higherStationaryPerturbationsExcludedAt :
    T.Perturbation -> T.System -> Regime -> Prop

  outgoingInfinityIncomingHorizonConditionAt :
    T.Frequency -> T.Perturbation -> T.System -> Regime -> Prop
  complexFrequencyHasNegativeImaginaryPartAt :
    T.Frequency -> T.System -> Regime -> Prop
  complexFrequencyInterpretedAsRadiationDampingAt :
    T.Interpretation -> T.Frequency -> T.System -> Regime -> Prop
  complexFrequencyInterpretedAsResonanceAt :
    T.Interpretation -> T.Frequency -> T.System -> Regime -> Prop
  scatteringCausalitySupportedAt : T.System -> Regime -> Prop

  oddRealFrequencyModesCompleteBySturmLiouvilleAt :
    T.Equation -> T.System -> Regime -> Prop
  evenRealFrequencyCompletenessTheoremAbsentAt :
    T.Equation -> T.System -> Regime -> Prop
  modeByModeGrowingSolutionsExcludedAt :
    T.Perturbation -> T.System -> Regime -> Prop
  rigorousArbitraryPerturbationStabilityProofAbsentAt :
    T.Metric -> T.System -> Regime -> Prop
  formalLinearStabilityConclusionAt :
    T.Metric -> T.Perturbation -> T.System -> Regime -> Prop
  nonlinearStabilityNotClaimedAt : T.Metric -> T.System -> Regime -> Prop

  theoryUsesSystem : Theory -> T.System -> Prop
  systemRepresentsWorld : T.System -> World -> Prop

namespace Framework

variable {T : VishveshwaraTypes}

/-!
## Printed odd master equations, pp. 2874-2875

These are selected value-level readouts of the original equations. The
derivative values are imported paper-local data: this module records the
physics logic of the displayed relations without claiming that Lean solves
the radial differential equation.
-/

/-- Journal p. 2874, equation (4.6a), in the equivalent unscaled form. -/
noncomputable def EquationFourSixATortoiseCoordinateFormulaAt
    (framework : Framework T) : Prop :=
  let mass :=
    framework.schwarzschildMassValueAt framework.schwarzschildMetric
  0 < mass ∧
    ∀ radius : Real,
      2 * mass < radius ->
        framework.tortoiseCoordinateValueAt
            framework.tortoiseCoordinate radius =
          radius +
            2 * mass * Real.log (radius / (2 * mass) - 1)

/--
Journal p. 2874, equations (4.7a)-(4.7c): the odd master wave equation,
the definitions of Q and V_eff, and the reconstruction of h_0.
-/
noncomputable def EquationsFourSevenAThroughCFormulaAt
    (framework : Framework T) : Prop :=
  let mass :=
    framework.schwarzschildMassValueAt framework.schwarzschildMetric
  let ell : Real :=
    framework.angularMomentumNumberAt framework.higherAngularMode
  let frequency := framework.frequencyValueAt framework.imaginaryFrequency
  0 < mass ∧
    1 < framework.angularMomentumNumberAt framework.higherAngularMode ∧
      frequency ≠ 0 ∧
        ∀ radius : Real,
          2 * mass < radius ->
            let tortoise :=
              framework.tortoiseCoordinateValueAt
                framework.tortoiseCoordinate radius
            let masterValue :=
              framework.oddMasterVariableValueAt
                framework.oddMasterVariable tortoise
            let potentialValue :=
              framework.oddEffectivePotentialValueAt
                framework.oddEffectivePotential radius
            framework.oddMasterSecondTortoiseDerivativeValueAt
                framework.oddMasterVariable framework.tortoiseCoordinate
                  radius +
                (frequency ^ 2 - Complex.ofReal potentialValue) *
                  masterValue = 0 ∧
              masterValue =
                Complex.ofReal
                    ((1 - 2 * mass / radius) / radius) *
                  framework.oddRadialMetricAmplitudeValueAt
                    framework.oddHigherPerturbation radius ∧
                potentialValue =
                  (1 - 2 * mass / radius) *
                    (ell * (ell + 1) / radius ^ 2 -
                      6 * mass / radius ^ 3) ∧
                  framework.oddTemporalMetricAmplitudeValueAt
                      framework.oddHigherPerturbation radius =
                    (Complex.I / frequency) *
                      framework.radialWeightedMasterFirstTortoiseDerivativeValueAt
                        framework.oddMasterVariable
                          framework.tortoiseCoordinate radius

/--
Journal p. 2875, equations (4.8a)-(4.8b): k = i alpha with positive alpha
turns the odd wave equation and h_0 reconstruction into their growing-mode
forms.
-/
noncomputable def EquationsFourEightAAndBFormulaAt
    (framework : Framework T) : Prop :=
  let mass :=
    framework.schwarzschildMassValueAt framework.schwarzschildMetric
  let frequency := framework.frequencyValueAt framework.imaginaryFrequency
  let growth :=
    framework.imaginaryGrowthRateValueAt framework.imaginaryFrequency
  0 < mass ∧
    0 < growth ∧
      frequency = Complex.I * Complex.ofReal growth ∧
        ∀ radius : Real,
          2 * mass < radius ->
            let tortoise :=
              framework.tortoiseCoordinateValueAt
                framework.tortoiseCoordinate radius
            let masterValue :=
              framework.oddMasterVariableValueAt
                framework.oddMasterVariable tortoise
            let potentialValue :=
              framework.oddEffectivePotentialValueAt
                framework.oddEffectivePotential radius
            framework.oddMasterSecondTortoiseDerivativeValueAt
                framework.oddMasterVariable framework.tortoiseCoordinate
                  radius =
                Complex.ofReal (growth ^ 2 + potentialValue) *
                  masterValue ∧
              framework.oddTemporalMetricAmplitudeValueAt
                  framework.oddHigherPerturbation radius =
                Complex.ofReal (1 / growth) *
                  framework.radialWeightedMasterFirstTortoiseDerivativeValueAt
                    framework.oddMasterVariable
                      framework.tortoiseCoordinate radius

/-- Literal odd-sector formulas retained by Vishveshwara's source route. -/
def PrintedOddMasterEquationsFourSixAThroughFourEightBAt
    (framework : Framework T) : Prop :=
  framework.EquationFourSixATortoiseCoordinateFormulaAt ∧
    framework.EquationsFourSevenAThroughCFormulaAt ∧
      framework.EquationsFourEightAAndBFormulaAt

/-! ## Kruskal-regular linear perturbation problem, pp. 2870-2873 -/

def KruskalProblemSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .kruskalLinearProblem ∧
    framework.schwarzschildExteriorSelectedAt
        framework.schwarzschildMetric framework.system
          .kruskalLinearProblem ∧
      framework.collapsedExteriorInterpretationSelectedAt
          framework.schwarzschildMetric framework.system
            .kruskalLinearProblem ∧
        framework.smallPerturbationFamilySelectedAt
            framework.perturbationFamily framework.schwarzschildMetric
              framework.system .kruskalLinearProblem ∧
          framework.firstOrderVacuumEquationsSelectedAt
              framework.linearizedEquation framework.perturbationFamily
                framework.linearApproximation framework.system
                  .kruskalLinearProblem ∧
            framework.tensorHarmonicParityModesAdoptedAt
                framework.oddHigherPerturbation framework.oddParity
                  framework.higherAngularMode framework.system
                    .kruskalLinearProblem ∧
              framework.tensorHarmonicParityModesAdoptedAt
                  framework.evenPerturbation framework.evenParity
                    framework.higherAngularMode framework.system
                      .kruskalLinearProblem ∧
                framework.canonicalGaugeSelectedAt
                    framework.canonicalGauge framework.perturbationFamily
                      framework.system .kruskalLinearProblem

def KruskalBoundaryCalculation (framework : Framework T) : Prop :=
  framework.KruskalProblemSetup ->
    framework.correctedRadialEquationsUsedAt
        framework.linearizedEquation framework.perturbationFamily
          framework.system .kruskalLinearProblem ∧
      framework.kruskalCoordinateRegularAtHorizonAt
          framework.kruskalCoordinate framework.schwarzschildMetric
            framework.system .kruskalLinearProblem ∧
        framework.outerAsymptoticFlatnessSelectedAt
            framework.outerAsymptoticFlatness framework.perturbationFamily
              framework.system .kruskalLinearProblem ∧
          framework.horizonSmallnessCriterionSelectedAt
            framework.horizonKruskalRegularity framework.kruskalCoordinate
              framework.perturbationFamily framework.schwarzschildMetric
                framework.system .kruskalLinearProblem

def EstablishedKruskalProblem (framework : Framework T) : Prop :=
  framework.KruskalProblemSetup ∧
    framework.KruskalBoundaryCalculation ∧
      framework.correctedRadialEquationsUsedAt
          framework.linearizedEquation framework.perturbationFamily
            framework.system .kruskalLinearProblem ∧
        framework.kruskalCoordinateRegularAtHorizonAt
            framework.kruskalCoordinate framework.schwarzschildMetric
              framework.system .kruskalLinearProblem ∧
          framework.outerAsymptoticFlatnessSelectedAt
              framework.outerAsymptoticFlatness framework.perturbationFamily
                framework.system .kruskalLinearProblem ∧
            framework.horizonSmallnessCriterionSelectedAt
              framework.horizonKruskalRegularity framework.kruskalCoordinate
                framework.perturbationFamily framework.schwarzschildMetric
                  framework.system .kruskalLinearProblem

theorem corrected_equations_and_kruskal_regularity_define_the_stability_test
    (framework : Framework T)
    (setup : framework.KruskalProblemSetup)
    (calculation : framework.KruskalBoundaryCalculation) :
    framework.EstablishedKruskalProblem := by
  rcases calculation setup with ⟨corrected, regular, outer, horizon⟩
  exact ⟨setup, calculation, corrected, regular, outer, horizon⟩

/-! ## Odd higher-mode exclusion, pp. 2874-2876 -/

def OddHigherModeLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .oddHigherModes ∧
    framework.oddMasterVariableDefinedAt
        framework.oddMasterVariable framework.oddHigherPerturbation
          framework.system .oddHigherModes ∧
      framework.tortoiseCoordinateDefinedAt
          framework.tortoiseCoordinate framework.schwarzschildMetric
            framework.system .oddHigherModes ∧
        framework.oddHigherMasterEquationUsedAt
            framework.oddMasterEquation framework.oddMasterVariable
              framework.oddHigherPerturbation framework.tortoiseCoordinate
                framework.oddEffectivePotential framework.system
                  .oddHigherModes ∧
          framework.oddPotentialRealPositiveAndBoundaryVanishingAt
              framework.oddEffectivePotential framework.system
                .oddHigherModes ∧
            framework.imaginaryFrequencyRepresentsExponentialGrowthAt
                framework.imaginaryFrequency
                  framework.oddHigherPerturbation framework.system
                    .oddHigherModes ∧
              framework.oddMasterReductionRequiresSeparateBoundaryAnalysisAt
                framework.oddMasterEquation framework.system
                  .oddHigherModes ∧
                framework.PrintedOddMasterEquationsFourSixAThroughFourEightBAt

def OddHigherModeSetup (framework : Framework T) : Prop :=
  framework.EstablishedKruskalProblem ∧
    framework.OddHigherModeLocalSetup

/--
The odd-higher setup retains the displayed tortoise, master-variable,
potential, wave-equation, and imaginary-frequency formulas, not only their
named paper-local predicates.
-/
theorem odd_higher_setup_retains_printed_master_equations
    (framework : Framework T)
    (setup : framework.OddHigherModeSetup) :
    framework.PrintedOddMasterEquationsFourSixAThroughFourEightBAt := by
  rcases setup with
    ⟨_kruskal, _valid, _masterVariable, _tortoise, _masterEquation,
      _potential, _growth, _separateBoundary, formulas⟩
  exact formulas

def OddHigherModeCalculation (framework : Framework T) : Prop :=
  framework.OddHigherModeSetup ->
    framework.outerDecayingOddSolutionSelectedAt
        framework.oddMasterEquation framework.imaginaryFrequency
          framework.outerAsymptoticFlatness framework.system
            .oddHigherModes ∧
      framework.oddOuterDecayForcesHorizonBranchAt
          framework.oddMasterEquation framework.imaginaryFrequency
            framework.system .oddHigherModes ∧
        framework.oddHorizonBranchDivergesInKruskalAt
            framework.oddHigherPerturbation framework.kruskalCoordinate
              framework.schwarzschildMetric framework.system
                .oddHigherModes ∧
          framework.noAdmissibleGrowingOddHigherModeAt
            framework.oddHigherPerturbation framework.imaginaryFrequency
              framework.system .oddHigherModes

def EstablishedOddHigherModeStability (framework : Framework T) : Prop :=
  framework.OddHigherModeSetup ∧
    framework.OddHigherModeCalculation ∧
      framework.outerDecayingOddSolutionSelectedAt
          framework.oddMasterEquation framework.imaginaryFrequency
            framework.outerAsymptoticFlatness framework.system
              .oddHigherModes ∧
        framework.oddOuterDecayForcesHorizonBranchAt
            framework.oddMasterEquation framework.imaginaryFrequency
              framework.system .oddHigherModes ∧
          framework.oddHorizonBranchDivergesInKruskalAt
              framework.oddHigherPerturbation framework.kruskalCoordinate
                framework.schwarzschildMetric framework.system
                  .oddHigherModes ∧
            framework.noAdmissibleGrowingOddHigherModeAt
              framework.oddHigherPerturbation framework.imaginaryFrequency
                framework.system .oddHigherModes

theorem kruskal_divergence_excludes_imaginary_frequency_odd_higher_modes
    (framework : Framework T)
    (setup : framework.OddHigherModeSetup)
    (calculation : framework.OddHigherModeCalculation) :
    framework.EstablishedOddHigherModeStability := by
  rcases calculation setup with ⟨outer, branch, diverges, excluded⟩
  exact ⟨setup, calculation, outer, branch, diverges, excluded⟩

/-- The established odd exclusion still carries the printed master formulas. -/
theorem odd_higher_result_retains_printed_master_equations
    (framework : Framework T)
    (result : framework.EstablishedOddHigherModeStability) :
    framework.PrintedOddMasterEquationsFourSixAThroughFourEightBAt :=
  framework.odd_higher_setup_retains_printed_master_equations result.1

/-! ## Odd dipole is pure gauge for nonzero frequency, p. 2876 -/

def OddDipoleGaugeLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .oddDipoleGauge ∧
    framework.tensorHarmonicParityModesAdoptedAt
        framework.oddDipolePerturbation framework.oddParity
          framework.dipoleAngularMode framework.system .oddDipoleGauge

def OddDipoleGaugeSetup (framework : Framework T) : Prop :=
  framework.EstablishedKruskalProblem ∧
    framework.OddDipoleGaugeLocalSetup

def OddDipoleGaugeCalculation (framework : Framework T) : Prop :=
  framework.OddDipoleGaugeSetup ->
    framework.oddDipoleFieldEquationsReduceToGaugeRelationAt
        framework.linearizedEquation framework.oddDipolePerturbation
          framework.system .oddDipoleGauge ∧
      framework.oddDipoleRemovedByGaugeAt
          framework.dipoleRemovingGauge framework.oddDipolePerturbation
            framework.system .oddDipoleGauge ∧
        framework.oddDipoleHasNoPhysicalGrowingModeAt
          framework.oddDipolePerturbation framework.imaginaryFrequency
            framework.system .oddDipoleGauge

def EstablishedOddDipoleGaugeRemoval (framework : Framework T) : Prop :=
  framework.OddDipoleGaugeSetup ∧
    framework.OddDipoleGaugeCalculation ∧
      framework.oddDipoleFieldEquationsReduceToGaugeRelationAt
          framework.linearizedEquation framework.oddDipolePerturbation
            framework.system .oddDipoleGauge ∧
        framework.oddDipoleRemovedByGaugeAt
            framework.dipoleRemovingGauge framework.oddDipolePerturbation
              framework.system .oddDipoleGauge ∧
          framework.oddDipoleHasNoPhysicalGrowingModeAt
            framework.oddDipolePerturbation framework.imaginaryFrequency
              framework.system .oddDipoleGauge

theorem nonstationary_odd_dipole_is_gauge_not_a_growing_physical_mode
    (framework : Framework T)
    (setup : framework.OddDipoleGaugeSetup)
    (calculation : framework.OddDipoleGaugeCalculation) :
    framework.EstablishedOddDipoleGaugeRemoval := by
  rcases calculation setup with ⟨relation, removed, noGrowing⟩
  exact ⟨setup, calculation, relation, removed, noGrowing⟩

/-! ## Even-mode exclusion, pp. 2877-2878 -/

def EvenModeLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .evenModes ∧
    framework.tensorHarmonicParityModesAdoptedAt
        framework.evenPerturbation framework.evenParity
          framework.higherAngularMode framework.system .evenModes ∧
      framework.imaginaryFrequencyRepresentsExponentialGrowthAt
        framework.imaginaryFrequency framework.evenPerturbation
          framework.system .evenModes

def EvenModeSetup (framework : Framework T) : Prop :=
  framework.EstablishedKruskalProblem ∧
    framework.EvenModeLocalSetup

def EvenModeCalculation (framework : Framework T) : Prop :=
  framework.EvenModeSetup ->
    framework.evenRadialEquationDerivedAt
        framework.evenRadialEquation framework.evenPerturbation
          framework.system .evenModes ∧
      framework.evenAsymptoticBranchesCalculatedAt
          framework.evenRadialEquation framework.imaginaryFrequency
            framework.outerAsymptoticFlatness
              framework.horizonKruskalRegularity framework.system
                .evenModes ∧
        framework.evenCoefficientPositivityEstablishedAt
            framework.evenRadialEquation framework.system .evenModes ∧
          framework.evenOuterDecayCannotMatchHorizonDecayAt
              framework.evenRadialEquation framework.imaginaryFrequency
                framework.system .evenModes ∧
            framework.evenAlternativeBranchDivergesInKruskalAt
                framework.evenPerturbation framework.kruskalCoordinate
                  framework.schwarzschildMetric framework.system
                    .evenModes ∧
              framework.evenDipoleRemovedByGaugeAt
                  framework.dipoleRemovingGauge framework.evenPerturbation
                    framework.system .evenModes ∧
                framework.noAdmissibleGrowingEvenModeAt
                  framework.evenPerturbation framework.imaginaryFrequency
                    framework.system .evenModes

def EstablishedEvenModeStability (framework : Framework T) : Prop :=
  framework.EvenModeSetup ∧
    framework.EvenModeCalculation ∧
      framework.evenRadialEquationDerivedAt
          framework.evenRadialEquation framework.evenPerturbation
            framework.system .evenModes ∧
        framework.evenAsymptoticBranchesCalculatedAt
            framework.evenRadialEquation framework.imaginaryFrequency
              framework.outerAsymptoticFlatness
                framework.horizonKruskalRegularity framework.system
                  .evenModes ∧
          framework.evenCoefficientPositivityEstablishedAt
              framework.evenRadialEquation framework.system .evenModes ∧
            framework.evenOuterDecayCannotMatchHorizonDecayAt
                framework.evenRadialEquation framework.imaginaryFrequency
                  framework.system .evenModes ∧
              framework.evenAlternativeBranchDivergesInKruskalAt
                  framework.evenPerturbation framework.kruskalCoordinate
                    framework.schwarzschildMetric framework.system
                      .evenModes ∧
                framework.evenDipoleRemovedByGaugeAt
                    framework.dipoleRemovingGauge framework.evenPerturbation
                      framework.system .evenModes ∧
                  framework.noAdmissibleGrowingEvenModeAt
                    framework.evenPerturbation framework.imaginaryFrequency
                      framework.system .evenModes

theorem positivity_and_kruskal_regularity_exclude_growing_even_modes
    (framework : Framework T)
    (setup : framework.EvenModeSetup)
    (calculation : framework.EvenModeCalculation) :
    framework.EstablishedEvenModeStability := by
  rcases calculation setup with
    ⟨radial, asymptotic, positive, mismatch, diverges, dipole, excluded⟩
  exact
    ⟨setup, calculation, radial, asymptotic, positive, mismatch, diverges,
      dipole, excluded⟩

/-! ## Real-frequency gravitational-wave packets, pp. 2876-2878 -/

def RealFrequencyWavePacketLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .realWavePackets

def RealFrequencyWavePacketSetup (framework : Framework T) : Prop :=
  framework.EstablishedOddHigherModeStability ∧
    framework.EstablishedEvenModeStability ∧
      framework.RealFrequencyWavePacketLocalSetup

def RealFrequencyWavePacketCalculation (framework : Framework T) : Prop :=
  framework.RealFrequencyWavePacketSetup ->
    framework.realFrequencyBoundaryWavesCalculatedAt
        framework.perturbationFamily framework.realFrequency
          framework.system .realWavePackets ∧
      framework.monochromaticKruskalSingularityIdentifiedAt
          framework.perturbationFamily framework.kruskalCoordinate
            framework.system .realWavePackets ∧
        framework.wavePacketSuperpositionRemovesCoordinateSingularityAt
            framework.incomingWavePacket framework.perturbationFamily
              framework.kruskalCoordinate framework.system
                .realWavePackets ∧
          framework.wavePacketSuperpositionRemovesCoordinateSingularityAt
              framework.outgoingWavePacket framework.perturbationFamily
                framework.kruskalCoordinate framework.system
                  .realWavePackets ∧
            framework.regularRealFrequencyPacketsAdmissibleAt
                framework.incomingWavePacket framework.realFrequency
                  framework.system .realWavePackets ∧
              framework.regularRealFrequencyPacketsAdmissibleAt
                framework.outgoingWavePacket framework.realFrequency
                  framework.system .realWavePackets

def EstablishedRealFrequencyWavePackets (framework : Framework T) : Prop :=
  framework.RealFrequencyWavePacketSetup ∧
    framework.RealFrequencyWavePacketCalculation ∧
      framework.realFrequencyBoundaryWavesCalculatedAt
          framework.perturbationFamily framework.realFrequency
            framework.system .realWavePackets ∧
        framework.monochromaticKruskalSingularityIdentifiedAt
            framework.perturbationFamily framework.kruskalCoordinate
              framework.system .realWavePackets ∧
          framework.wavePacketSuperpositionRemovesCoordinateSingularityAt
              framework.incomingWavePacket framework.perturbationFamily
                framework.kruskalCoordinate framework.system
                  .realWavePackets ∧
            framework.wavePacketSuperpositionRemovesCoordinateSingularityAt
                framework.outgoingWavePacket framework.perturbationFamily
                  framework.kruskalCoordinate framework.system
                    .realWavePackets ∧
              framework.regularRealFrequencyPacketsAdmissibleAt
                  framework.incomingWavePacket framework.realFrequency
                    framework.system .realWavePackets ∧
                framework.regularRealFrequencyPacketsAdmissibleAt
                  framework.outgoingWavePacket framework.realFrequency
                    framework.system .realWavePackets

theorem real_frequency_superposition_removes_monochromatic_coordinate_singularities
    (framework : Framework T)
    (setup : framework.RealFrequencyWavePacketSetup)
    (calculation : framework.RealFrequencyWavePacketCalculation) :
    framework.EstablishedRealFrequencyWavePackets := by
  rcases calculation setup with
    ⟨waves, singular, incoming, outgoing, incomingRegular, outgoingRegular⟩
  exact
    ⟨setup, calculation, waves, singular, incoming, outgoing,
      incomingRegular, outgoingRegular⟩

/-! ## Stationary perturbations, pp. 2878-2879 -/

def StationarySectorLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .stationarySector

def StationarySectorSetup (framework : Framework T) : Prop :=
  framework.EstablishedKruskalProblem ∧
    framework.StationarySectorLocalSetup

def StationarySectorCalculation (framework : Framework T) : Prop :=
  framework.StationarySectorSetup ->
    framework.stationaryOddDipoleCalculatedAt
        framework.rotationalStationaryMode framework.oddDipolePerturbation
          framework.system .stationarySector ∧
      framework.stationaryOddDipoleInterpretedAsRotationAt
          framework.rotationalStationaryMode framework.schwarzschildMetric
            framework.system .stationarySector ∧
        framework.higherStationaryPerturbationsExcludedAt
            framework.oddHigherPerturbation framework.system
              .stationarySector ∧
          framework.higherStationaryPerturbationsExcludedAt
            framework.evenPerturbation framework.system .stationarySector

def EstablishedStationarySector (framework : Framework T) : Prop :=
  framework.StationarySectorSetup ∧
    framework.StationarySectorCalculation ∧
      framework.stationaryOddDipoleCalculatedAt
          framework.rotationalStationaryMode framework.oddDipolePerturbation
            framework.system .stationarySector ∧
        framework.stationaryOddDipoleInterpretedAsRotationAt
            framework.rotationalStationaryMode framework.schwarzschildMetric
              framework.system .stationarySector ∧
          framework.higherStationaryPerturbationsExcludedAt
              framework.oddHigherPerturbation framework.system
                .stationarySector ∧
            framework.higherStationaryPerturbationsExcludedAt
              framework.evenPerturbation framework.system .stationarySector

theorem the_only_nontrivial_stationary_mode_is_the_rotational_odd_dipole
    (framework : Framework T)
    (setup : framework.StationarySectorSetup)
    (calculation : framework.StationarySectorCalculation) :
    framework.EstablishedStationarySector := by
  rcases calculation setup with ⟨dipole, rotation, oddHigher, evenHigher⟩
  exact ⟨setup, calculation, dipole, rotation, oddHigher, evenHigher⟩

/-! ## Complex-frequency interpretation, p. 2879 -/

def ComplexFrequencyLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .complexFrequencyScope

def ComplexFrequencySetup (framework : Framework T) : Prop :=
  framework.EstablishedRealFrequencyWavePackets ∧
    framework.ComplexFrequencyLocalSetup

def ComplexFrequencyCalculation (framework : Framework T) : Prop :=
  framework.ComplexFrequencySetup ->
    framework.outgoingInfinityIncomingHorizonConditionAt
        framework.complexFrequency framework.perturbationFamily
          framework.system .complexFrequencyScope ∧
      framework.complexFrequencyHasNegativeImaginaryPartAt
          framework.complexFrequency framework.system
            .complexFrequencyScope ∧
        framework.complexFrequencyInterpretedAsRadiationDampingAt
            framework.radiationDampingInterpretation
              framework.complexFrequency framework.system
                .complexFrequencyScope ∧
          framework.complexFrequencyInterpretedAsResonanceAt
              framework.resonanceInterpretation framework.complexFrequency
                framework.system .complexFrequencyScope ∧
            framework.scatteringCausalitySupportedAt
              framework.system .complexFrequencyScope

def EstablishedComplexFrequencyInterpretation
    (framework : Framework T) : Prop :=
  framework.ComplexFrequencySetup ∧
    framework.ComplexFrequencyCalculation ∧
      framework.outgoingInfinityIncomingHorizonConditionAt
          framework.complexFrequency framework.perturbationFamily
            framework.system .complexFrequencyScope ∧
        framework.complexFrequencyHasNegativeImaginaryPartAt
            framework.complexFrequency framework.system
              .complexFrequencyScope ∧
          framework.complexFrequencyInterpretedAsRadiationDampingAt
              framework.radiationDampingInterpretation
                framework.complexFrequency framework.system
                  .complexFrequencyScope ∧
            framework.complexFrequencyInterpretedAsResonanceAt
                framework.resonanceInterpretation framework.complexFrequency
                  framework.system .complexFrequencyScope ∧
              framework.scatteringCausalitySupportedAt
                framework.system .complexFrequencyScope

theorem complex_frequencies_encode_damping_resonance_and_scattering_causality
    (framework : Framework T)
    (setup : framework.ComplexFrequencySetup)
    (calculation : framework.ComplexFrequencyCalculation) :
    framework.EstablishedComplexFrequencyInterpretation := by
  rcases calculation setup with
    ⟨boundary, negative, damping, resonance, causality⟩
  exact
    ⟨setup, calculation, boundary, negative, damping, resonance,
      causality⟩

/-! ## Completeness limitation and scoped conclusion, p. 2879 -/

def CompletenessScopeLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .completenessScope

def CompletenessScopeSetup (framework : Framework T) : Prop :=
  framework.EstablishedOddHigherModeStability ∧
    framework.EstablishedOddDipoleGaugeRemoval ∧
      framework.EstablishedEvenModeStability ∧
        framework.EstablishedRealFrequencyWavePackets ∧
          framework.EstablishedStationarySector ∧
            framework.EstablishedComplexFrequencyInterpretation ∧
              framework.CompletenessScopeLocalSetup

def OddCompletenessInput (framework : Framework T) : Prop :=
  framework.CompletenessScopeSetup ->
    framework.oddRealFrequencyModesCompleteBySturmLiouvilleAt
        framework.oddMasterEquation framework.system .completenessScope

def EvenCompletenessGap (framework : Framework T) : Prop :=
  framework.CompletenessScopeSetup ->
    framework.evenRealFrequencyCompletenessTheoremAbsentAt
        framework.evenRadialEquation framework.system
          .completenessScope ∧
      framework.modeByModeGrowingSolutionsExcludedAt
          framework.perturbationFamily framework.system
            .completenessScope ∧
        framework.rigorousArbitraryPerturbationStabilityProofAbsentAt
            framework.schwarzschildMetric framework.system
              .completenessScope ∧
          framework.formalLinearStabilityConclusionAt
              framework.schwarzschildMetric framework.perturbationFamily
                framework.system .completenessScope ∧
            framework.nonlinearStabilityNotClaimedAt
              framework.schwarzschildMetric framework.system
                .completenessScope

def CompletenessScopeAssessment (framework : Framework T) : Prop :=
  framework.OddCompletenessInput ∧
    framework.EvenCompletenessGap

def EstablishedCompletenessScope (framework : Framework T) : Prop :=
  framework.CompletenessScopeSetup ∧
    framework.CompletenessScopeAssessment ∧
      framework.oddRealFrequencyModesCompleteBySturmLiouvilleAt
          framework.oddMasterEquation framework.system .completenessScope ∧
        framework.evenRealFrequencyCompletenessTheoremAbsentAt
            framework.evenRadialEquation framework.system
              .completenessScope ∧
          framework.modeByModeGrowingSolutionsExcludedAt
              framework.perturbationFamily framework.system
                .completenessScope ∧
            framework.rigorousArbitraryPerturbationStabilityProofAbsentAt
                framework.schwarzschildMetric framework.system
                  .completenessScope ∧
              framework.formalLinearStabilityConclusionAt
                  framework.schwarzschildMetric framework.perturbationFamily
                    framework.system .completenessScope ∧
                framework.nonlinearStabilityNotClaimedAt
                  framework.schwarzschildMetric framework.system
                    .completenessScope

theorem mode_exclusion_yields_a_formal_but_not_fully_rigorous_stability_conclusion
    (framework : Framework T)
    (setup : framework.CompletenessScopeSetup)
    (oddInput : framework.OddCompletenessInput)
    (evenGap : framework.EvenCompletenessGap) :
    framework.EstablishedCompletenessScope := by
  have oddComplete := oddInput setup
  rcases evenGap setup with
    ⟨evenAbsent, modeExclusion, rigorousAbsent, formal, nonlinearAbsent⟩
  exact
    ⟨setup, ⟨oddInput, evenGap⟩, oddComplete, evenAbsent, modeExclusion,
      rigorousAbsent, formal, nonlinearAbsent⟩

def CompleteResult (framework : Framework T) : Prop :=
  framework.EstablishedKruskalProblem ∧
    framework.EstablishedOddHigherModeStability ∧
      framework.EstablishedOddDipoleGaugeRemoval ∧
        framework.EstablishedEvenModeStability ∧
          framework.EstablishedRealFrequencyWavePackets ∧
            framework.EstablishedStationarySector ∧
              framework.EstablishedComplexFrequencyInterpretation ∧
                framework.EstablishedCompletenessScope

theorem complete_vishveshwara_1970_logic
    (framework : Framework T)
    (kruskal : framework.EstablishedKruskalProblem)
    (oddHigher : framework.EstablishedOddHigherModeStability)
    (oddDipole : framework.EstablishedOddDipoleGaugeRemoval)
    (even : framework.EstablishedEvenModeStability)
    (realPackets : framework.EstablishedRealFrequencyWavePackets)
    (stationary : framework.EstablishedStationarySector)
    (complex : framework.EstablishedComplexFrequencyInterpretation)
    (scope : framework.EstablishedCompletenessScope) :
    framework.CompleteResult :=
  ⟨kruskal, oddHigher, oddDipole, even, realPackets, stationary, complex,
    scope⟩

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.theoryUsesSystem
      .schwarzschildExteriorPerturbationTheory framework.system ∧
    framework.systemRepresentsWorld
      framework.system .collapsedSphericalExterior

def GroundedCompleteResult (framework : Framework T) : Prop :=
  framework.CompleteResult ∧ framework.TheoryModelGrounding

theorem complete_logic_and_grounding_establish_grounded_result
    (framework : Framework T)
    (result : framework.CompleteResult)
    (grounding : framework.TheoryModelGrounding) :
    framework.GroundedCompleteResult :=
  ⟨result, grounding⟩

/-! ## Shared odd Schwarzschild master-equation realization -/

def selectedSchwarzschildMasterEquationContext
    (framework : Framework T) :
    SchwarzschildMasterEquationContext T.System T.Metric T.Perturbation
      T.Parity T.AngularMode T.Gauge T.Equation T.MasterVariable T.Coordinate
        T.Potential T.Equation T.Frequency Regime where
  selectedSystem := framework.system
  selectedBackgroundMetric := framework.schwarzschildMetric
  selectedPerturbation := framework.oddHigherPerturbation
  selectedParity := framework.oddParity
  selectedAngularMode := framework.higherAngularMode
  selectedCanonicalGauge := framework.canonicalGauge
  selectedCoupledEquations := framework.linearizedEquation
  selectedMasterVariable := framework.oddMasterVariable
  selectedTortoiseCoordinate := framework.tortoiseCoordinate
  selectedEffectivePotential := framework.oddEffectivePotential
  selectedMasterEquation := framework.oddMasterEquation
  selectedFrequency := framework.imaginaryFrequency
  selectedRegime := .oddHigherModes
  validity := framework.validity
  systemSelectedAt := fun system regime =>
    system = framework.system ∧ regime = .oddHigherModes
  schwarzschildVacuumBackgroundSelectedAt := fun metric system regime =>
    metric = framework.schwarzschildMetric ∧
      system = framework.system ∧ regime = .oddHigherModes ∧
        framework.schwarzschildExteriorSelectedAt
          framework.schwarzschildMetric framework.system
            .kruskalLinearProblem
  linearPerturbationSelectedAt := fun perturbation metric system regime =>
    perturbation = framework.oddHigherPerturbation ∧
      metric = framework.schwarzschildMetric ∧
        system = framework.system ∧ regime = .oddHigherModes ∧
          framework.smallPerturbationFamilySelectedAt
              framework.perturbationFamily framework.schwarzschildMetric
                framework.system .kruskalLinearProblem ∧
            framework.tensorHarmonicParityModesAdoptedAt
              framework.oddHigherPerturbation framework.oddParity
                framework.higherAngularMode framework.system
                  .kruskalLinearProblem
  parityAngularModeSelectedAt :=
    fun perturbation parity angularMode system regime =>
      perturbation = framework.oddHigherPerturbation ∧
        parity = framework.oddParity ∧
          angularMode = framework.higherAngularMode ∧
            system = framework.system ∧ regime = .oddHigherModes ∧
              framework.tensorHarmonicParityModesAdoptedAt
                framework.oddHigherPerturbation framework.oddParity
                  framework.higherAngularMode framework.system
                    .kruskalLinearProblem
  canonicalGaugeSelectedAt := fun gauge perturbation system regime =>
    gauge = framework.canonicalGauge ∧
      perturbation = framework.oddHigherPerturbation ∧
        system = framework.system ∧ regime = .oddHigherModes ∧
          framework.canonicalGaugeSelectedAt
            framework.canonicalGauge framework.perturbationFamily
              framework.system .kruskalLinearProblem
  coupledEquationSystemObtainedAt :=
    fun equation perturbation gauge system regime =>
      equation = framework.linearizedEquation ∧
        perturbation = framework.oddHigherPerturbation ∧
          gauge = framework.canonicalGauge ∧
            system = framework.system ∧ regime = .oddHigherModes ∧
              framework.correctedRadialEquationsUsedAt
                framework.linearizedEquation framework.perturbationFamily
                  framework.system .kruskalLinearProblem
  masterVariableTransformationCalculatedAt :=
    fun masterVariable equation perturbation system regime =>
      masterVariable = framework.oddMasterVariable ∧
        equation = framework.linearizedEquation ∧
          perturbation = framework.oddHigherPerturbation ∧
            system = framework.system ∧ regime = .oddHigherModes ∧
              framework.oddMasterVariableDefinedAt
                framework.oddMasterVariable framework.oddHigherPerturbation
                  framework.system .oddHigherModes
  tortoiseCoordinateIntroducedAt := fun coordinate metric system regime =>
    coordinate = framework.tortoiseCoordinate ∧
      metric = framework.schwarzschildMetric ∧
        system = framework.system ∧ regime = .oddHigherModes ∧
          framework.tortoiseCoordinateDefinedAt
            framework.tortoiseCoordinate framework.schwarzschildMetric
              framework.system .oddHigherModes
  effectivePotentialCalculatedAt :=
    fun potential masterVariable metric angularMode system regime =>
      potential = framework.oddEffectivePotential ∧
        masterVariable = framework.oddMasterVariable ∧
          metric = framework.schwarzschildMetric ∧
            angularMode = framework.higherAngularMode ∧
              system = framework.system ∧ regime = .oddHigherModes ∧
                framework.oddHigherMasterEquationUsedAt
                    framework.oddMasterEquation framework.oddMasterVariable
                      framework.oddHigherPerturbation
                        framework.tortoiseCoordinate
                          framework.oddEffectivePotential framework.system
                            .oddHigherModes ∧
                  framework.oddPotentialRealPositiveAndBoundaryVanishingAt
                    framework.oddEffectivePotential framework.system
                      .oddHigherModes
  schrodingerMasterEquationDerivedAt :=
    fun equation masterVariable coordinate potential frequency system regime =>
      equation = framework.oddMasterEquation ∧
        masterVariable = framework.oddMasterVariable ∧
          coordinate = framework.tortoiseCoordinate ∧
            potential = framework.oddEffectivePotential ∧
              frequency = framework.imaginaryFrequency ∧
                system = framework.system ∧ regime = .oddHigherModes ∧
                  framework.oddHigherMasterEquationUsedAt
                    framework.oddMasterEquation framework.oddMasterVariable
                      framework.oddHigherPerturbation
                        framework.tortoiseCoordinate
                          framework.oddEffectivePotential framework.system
                            .oddHigherModes
  homogeneousLinearScopeRetainedAt :=
    fun equation perturbation system regime =>
      equation = framework.oddMasterEquation ∧
        perturbation = framework.oddHigherPerturbation ∧
          system = framework.system ∧ regime = .oddHigherModes ∧
            framework.oddHigherMasterEquationUsedAt
              framework.oddMasterEquation framework.oddMasterVariable
                framework.oddHigherPerturbation framework.tortoiseCoordinate
                  framework.oddEffectivePotential framework.system
                    .oddHigherModes
  stabilityConclusionNotSuppliedAt := fun equation metric system regime =>
    equation = framework.oddMasterEquation ∧
      metric = framework.schwarzschildMetric ∧
        system = framework.system ∧ regime = .oddHigherModes ∧
          framework.oddMasterReductionRequiresSeparateBoundaryAnalysisAt
            framework.oddMasterEquation framework.system .oddHigherModes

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

/--
Vishveshwara explicitly adopts the Regge-Wheeler tensor modes and uses
previously corrected radial equations. Its displayed tortoise, odd master,
potential, wave equation, and growing-frequency formulas remain genuine
source data, but the paper does not independently derive the prior master
reduction from raw coupled-equation inputs.
-/
def vishveshwaraAdoptedOddMasterSourceObtains
    (framework : Framework T) : VishveshwaraAdoptedOddMasterSource -> Prop
  | .adoptedReggeWheelerModesCorrectedRadialAndPrintedOddEquations =>
      framework.OddHigherModeSetup ∧
        framework.tensorHarmonicParityModesAdoptedAt
            framework.oddHigherPerturbation framework.oddParity
              framework.higherAngularMode framework.system
                .kruskalLinearProblem ∧
          framework.correctedRadialEquationsUsedAt
              framework.linearizedEquation framework.perturbationFamily
                framework.system .kruskalLinearProblem ∧
            framework.oddHigherMasterEquationUsedAt
                framework.oddMasterEquation framework.oddMasterVariable
                  framework.oddHigherPerturbation framework.tortoiseCoordinate
                    framework.oddEffectivePotential framework.system
                      .oddHigherModes ∧
              framework.PrintedOddMasterEquationsFourSixAThroughFourEightBAt ∧
                framework.oddMasterReductionRequiresSeparateBoundaryAnalysisAt
                  framework.oddMasterEquation framework.system .oddHigherModes

/-- This later paper does not perform an independent odd master derivation. -/
def vishveshwaraIndependentOddMasterDerivationObtains
    (_framework : Framework T) : VishveshwaraAdoptedOddMasterSource -> Prop :=
  fun _ => False

/--
The pre-boundary odd setup supplies inherited source evidence, not an
independent Regge-Wheeler-style master-equation derivation.
-/
theorem corrected_kruskal_odd_setup_realizes_adopted_master_source
    (framework : Framework T)
    (setup : framework.OddHigherModeSetup) :
    framework.vishveshwaraAdoptedOddMasterSourceObtains
      .adoptedReggeWheelerModesCorrectedRadialAndPrintedOddEquations := by
  have sourceSetup := setup
  rcases sourceSetup with
    ⟨kruskal, _validOdd, _masterVariable, _tortoise, masterEquation,
      _potential, _growth, separateBoundary, printedEquations⟩
  have corrected := kruskal.2.2.1
  rcases kruskal.1 with
    ⟨_valid, _background, _collapsed, _small, _firstOrder, tensorOdd,
      _tensorEven, _canonical⟩
  exact
    ⟨setup, tensorOdd, corrected, masterEquation, printedEquations,
      separateBoundary⟩

def selectedSchwarzschildMasterEquationInterpretation
    (framework : Framework T) :
    SchwarzschildMasterEquationInterpretation Theory World T.System T.Metric
      T.Perturbation T.Parity T.AngularMode T.Gauge T.Equation
        T.MasterVariable T.Coordinate T.Potential T.Equation T.Frequency
          Regime where
  theoryUsesMasterEquationModel := fun theory model =>
    theory = .schwarzschildExteriorPerturbationTheory ∧
      framework.theoryUsesSystem theory model.system
  masterEquationModelRepresentsWorld := fun model world =>
    world = .collapsedSphericalExterior ∧
      framework.systemRepresentsWorld model.system world
  theoryClaim := fun theory model claim =>
    theory = .schwarzschildExteriorPerturbationTheory ∧
      (framework.selectedSchwarzschildMasterEquationContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .collapsedSphericalExterior ∧
      (framework.selectedSchwarzschildMasterEquationContext
        |>.SharedClaimHoldsAt model claim)

theorem vishveshwara_setup_realizes_shared_selected_linear_mode_setup
    (framework : Framework T)
    (kruskalSetup : framework.KruskalProblemSetup)
    (validOdd : framework.validity.validAt framework.system .oddHigherModes) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.SelectedLinearModeSetupAt
        framework.selectedSchwarzschildMasterEquationModel := by
  rcases kruskalSetup with
    ⟨_validKruskal, background, _collapsed, small, _firstOrder, tensorOdd,
      _tensorEven, canonical⟩
  exact
    ⟨framework.schwarzschild_master_equation_model_retains_paper_semantics,
      validOdd, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, background⟩,
      ⟨rfl, rfl, rfl, rfl, small, tensorOdd⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, tensorOdd⟩,
      ⟨rfl, rfl, rfl, rfl, canonical⟩⟩

theorem
    vishveshwara_odd_result_realizes_shared_nonvacuous_master_equation_reduction
    (framework : Framework T)
    (setup : framework.OddHigherModeSetup) :
    framework.selectedSchwarzschildMasterEquationModel
      |>.NonvacuousSchwarzschildMasterEquationReductionAt := by
  rcases setup with
    ⟨kruskal, validOdd, masterVariable, tortoise, masterEquation, potential,
      _growth, separateBoundary, _printedEquations⟩
  rcases kruskal with
    ⟨kruskalSetup, _kruskalCalculation, corrected, _regular, _outer,
      _horizon⟩
  have sharedSetup :
      framework.selectedSchwarzschildMasterEquationContext
        |>.LinearModeSetupAt
          framework.selectedSchwarzschildMasterEquationModel :=
    (framework
      |>.vishveshwara_setup_realizes_shared_selected_linear_mode_setup
        kruskalSetup validOdd).2
  have coupledRoute :
      framework.selectedSchwarzschildMasterEquationContext
        |>.CoupledEquationCalculationAt
          framework.selectedSchwarzschildMasterEquationModel := by
    intro _setup
    exact ⟨rfl, rfl, rfl, rfl, rfl, corrected⟩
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
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, masterEquation, potential⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, masterEquation⟩⟩
  have scopeRoute :
      framework.selectedSchwarzschildMasterEquationContext
        |>.ScopeAssessmentAt
          framework.selectedSchwarzschildMasterEquationModel := by
    intro _setup
    exact
      ⟨⟨rfl, rfl, rfl, rfl, masterEquation⟩,
        ⟨rfl, rfl, rfl, rfl, separateBoundary⟩⟩
  have coupledOutput := coupledRoute sharedSetup
  rcases transformationRoute sharedSetup coupledOutput with
    ⟨transformationOutput, coordinateOutput⟩
  rcases potentialRoute sharedSetup transformationOutput coordinateOutput with
    ⟨potentialOutput, equationOutput⟩
  rcases scopeRoute sharedSetup with ⟨linearScope, noStability⟩
  exact
    ⟨sharedSetup, coupledOutput, transformationOutput, coordinateOutput,
      potentialOutput, equationOutput, linearScope, noStability⟩

theorem vishveshwara_odd_setup_makes_shared_master_equation_route_applicable
    (framework : Framework T)
    (setup : framework.OddHigherModeSetup) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.SchwarzschildMasterEquationRouteApplicableAt
        framework.selectedSchwarzschildMasterEquationModel :=
  framework.selectedSchwarzschildMasterEquationContext
    |>.established_master_reduction_exposes_complete_route
      ⟨framework.schwarzschild_master_equation_model_retains_paper_semantics,
        framework
          |>.vishveshwara_odd_result_realizes_shared_nonvacuous_master_equation_reduction
            setup⟩

theorem vishveshwara_odd_setup_establishes_shared_master_equation
    (framework : Framework T)
    (setup : framework.OddHigherModeSetup) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.EstablishedSchwarzschildMasterEquationReductionAt
        framework.selectedSchwarzschildMasterEquationModel :=
  ⟨framework.schwarzschild_master_equation_model_retains_paper_semantics,
    framework
      |>.vishveshwara_odd_result_realizes_shared_nonvacuous_master_equation_reduction
        setup⟩

theorem
    vishveshwara_odd_setup_exhibits_nonvacuous_shared_master_equation_reduction
    (framework : Framework T)
    (setup : framework.OddHigherModeSetup) :
    framework.selectedSchwarzschildMasterEquationModel
      |>.NonvacuousSchwarzschildMasterEquationReductionAt :=
  framework
    |>.vishveshwara_odd_result_realizes_shared_nonvacuous_master_equation_reduction
      setup

theorem master_equation_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (kruskalSetup : framework.KruskalProblemSetup)
    (validOdd : framework.validity.validAt framework.system .oddHigherModes)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.TheoryModelGroundingAt
        framework.selectedSchwarzschildMasterEquationInterpretation
          .schwarzschildExteriorPerturbationTheory .collapsedSphericalExterior
            framework.selectedSchwarzschildMasterEquationModel := by
  apply
    framework.selectedSchwarzschildMasterEquationContext
      |>.theory_model_inputs_establish_grounding
        framework.selectedSchwarzschildMasterEquationInterpretation
  · exact
      framework.vishveshwara_setup_realizes_shared_selected_linear_mode_setup
        kruskalSetup validOdd
  · exact ⟨rfl, grounding.1⟩
  · exact ⟨rfl, grounding.2⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem vishveshwara_odd_setup_establishes_grounded_shared_master_equation
    (framework : Framework T)
    (setup : framework.OddHigherModeSetup)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedSchwarzschildMasterEquationContext
      |>.TheoryModelGroundedSchwarzschildMasterEquationReductionAt
        framework.selectedSchwarzschildMasterEquationInterpretation
          .schwarzschildExteriorPerturbationTheory .collapsedSphericalExterior
            framework.selectedSchwarzschildMasterEquationModel := by
  apply
    framework.selectedSchwarzschildMasterEquationContext
      |>.established_master_reduction_and_grounding_establish_grounded_result
        framework.selectedSchwarzschildMasterEquationInterpretation
  · exact
      framework
        |>.vishveshwara_odd_setup_establishes_shared_master_equation setup
  · exact
      framework
        |>.master_equation_model_inputs_establish_theory_model_grounding
          setup.1.1 setup.2.1 grounding

theorem grounded_vishveshwara_master_equation_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.selectedSchwarzschildMasterEquationContext
        |>.TheoryModelGroundedSchwarzschildMasterEquationReductionAt
          framework.selectedSchwarzschildMasterEquationInterpretation
            .schwarzschildExteriorPerturbationTheory
              .collapsedSphericalExterior
                framework.selectedSchwarzschildMasterEquationModel) :
    forall claim : SchwarzschildMasterEquationClaim,
      ((framework.selectedSchwarzschildMasterEquationContext
        |>.toTheoryModelContext
          framework.selectedSchwarzschildMasterEquationInterpretation)
        |>.theoryEntails
          (SchwarzschildMasterEquationContext.masterEquationTheoryAt
            Theory.schwarzschildExteriorPerturbationTheory
              framework.selectedSchwarzschildMasterEquationModel) claim ()) ∧
        ((framework.selectedSchwarzschildMasterEquationContext
          |>.toTheoryModelContext
            framework.selectedSchwarzschildMasterEquationInterpretation)
          |>.trueIn
            (SchwarzschildMasterEquationContext.masterEquationWorldAt
              World.collapsedSphericalExterior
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
  selectedInnerBoundary := framework.horizonKruskalRegularity
  selectedOuterBoundary := framework.outerAsymptoticFlatness
  selectedAnalyzedModeFamily := framework.higherAngularMode
  selectedRegime := .completenessScope
  validity := framework.validity
  systemSelectedAt := fun system regime =>
    system = framework.system ∧ regime = .completenessScope
  schwarzschildVacuumBackgroundSelectedAt := fun metric system regime =>
    metric = framework.schwarzschildMetric ∧
      system = framework.system ∧ regime = .completenessScope ∧
        framework.schwarzschildExteriorSelectedAt
          framework.schwarzschildMetric framework.system
            .kruskalLinearProblem
  smallLinearPerturbationSelectedAt := fun perturbation metric system regime =>
    perturbation = framework.perturbationFamily ∧
      metric = framework.schwarzschildMetric ∧
        system = framework.system ∧ regime = .completenessScope ∧
          framework.smallPerturbationFamilySelectedAt
              framework.perturbationFamily framework.schwarzschildMetric
                framework.system .kruskalLinearProblem ∧
            framework.firstOrderVacuumEquationsSelectedAt
              framework.linearizedEquation framework.perturbationFamily
                framework.linearApproximation framework.system
                  .kruskalLinearProblem
  oddAndEvenModeFamiliesSelectedAt :=
    fun modeFamily perturbation oddParity evenParity system regime =>
      modeFamily = framework.higherAngularMode ∧
        perturbation = framework.perturbationFamily ∧
          oddParity = framework.oddParity ∧
            evenParity = framework.evenParity ∧
              system = framework.system ∧
                regime = .completenessScope ∧
                  framework.tensorHarmonicParityModesAdoptedAt
                      framework.oddHigherPerturbation framework.oddParity
                        framework.higherAngularMode framework.system
                          .kruskalLinearProblem ∧
                    framework.tensorHarmonicParityModesAdoptedAt
                      framework.evenPerturbation framework.evenParity
                        framework.higherAngularMode framework.system
                          .kruskalLinearProblem
  growingFrequencyCriterionSelectedAt :=
    fun frequency perturbation system regime =>
      frequency = framework.imaginaryFrequency ∧
        perturbation = framework.perturbationFamily ∧
          system = framework.system ∧ regime = .completenessScope ∧
            framework.imaginaryFrequencyRepresentsExponentialGrowthAt
                framework.imaginaryFrequency framework.oddHigherPerturbation
                  framework.system .oddHigherModes ∧
              framework.imaginaryFrequencyRepresentsExponentialGrowthAt
                framework.imaginaryFrequency framework.evenPerturbation
                  framework.system .evenModes
  outerBoundaryConditionSelectedAt :=
    fun boundary perturbation system regime =>
      boundary = framework.outerAsymptoticFlatness ∧
        perturbation = framework.perturbationFamily ∧
          system = framework.system ∧ regime = .completenessScope ∧
            framework.outerAsymptoticFlatnessSelectedAt
              framework.outerAsymptoticFlatness framework.perturbationFamily
                framework.system .kruskalLinearProblem
  innerBoundaryCriterionSelectedAt :=
    fun boundary metric system regime =>
      boundary = framework.horizonKruskalRegularity ∧
        metric = framework.schwarzschildMetric ∧
          system = framework.system ∧ regime = .completenessScope ∧
            framework.kruskalCoordinateRegularAtHorizonAt
                framework.kruskalCoordinate framework.schwarzschildMetric
                  framework.system .kruskalLinearProblem ∧
              framework.horizonSmallnessCriterionSelectedAt
                framework.horizonKruskalRegularity
                  framework.kruskalCoordinate framework.perturbationFamily
                    framework.schwarzschildMetric framework.system
                      .kruskalLinearProblem
  growingModeBoundaryBehaviorCalculatedAt :=
    fun modeFamily frequency innerBoundary outerBoundary system regime =>
      modeFamily = framework.higherAngularMode ∧
        frequency = framework.imaginaryFrequency ∧
          innerBoundary = framework.horizonKruskalRegularity ∧
            outerBoundary = framework.outerAsymptoticFlatness ∧
              system = framework.system ∧ regime = .completenessScope ∧
                framework.outerDecayingOddSolutionSelectedAt
                    framework.oddMasterEquation framework.imaginaryFrequency
                      framework.outerAsymptoticFlatness framework.system
                        .oddHigherModes ∧
                  framework.oddOuterDecayForcesHorizonBranchAt
                      framework.oddMasterEquation framework.imaginaryFrequency
                        framework.system .oddHigherModes ∧
                    framework.oddHorizonBranchDivergesInKruskalAt
                        framework.oddHigherPerturbation
                          framework.kruskalCoordinate
                            framework.schwarzschildMetric framework.system
                              .oddHigherModes ∧
                      framework.evenAsymptoticBranchesCalculatedAt
                          framework.evenRadialEquation
                            framework.imaginaryFrequency
                              framework.outerAsymptoticFlatness
                                framework.horizonKruskalRegularity
                                  framework.system .evenModes ∧
                        framework.evenOuterDecayCannotMatchHorizonDecayAt
                            framework.evenRadialEquation
                              framework.imaginaryFrequency framework.system
                                .evenModes ∧
                          framework.evenAlternativeBranchDivergesInKruskalAt
                            framework.evenPerturbation
                              framework.kruskalCoordinate
                                framework.schwarzschildMetric framework.system
                                  .evenModes
  noAdmissibleGrowingOddModeAt :=
    fun perturbation parity frequency system regime =>
      perturbation = framework.perturbationFamily ∧
        parity = framework.oddParity ∧
          frequency = framework.imaginaryFrequency ∧
            system = framework.system ∧ regime = .completenessScope ∧
              framework.noAdmissibleGrowingOddHigherModeAt
                  framework.oddHigherPerturbation framework.imaginaryFrequency
                    framework.system .oddHigherModes ∧
                framework.oddDipoleHasNoPhysicalGrowingModeAt
                  framework.oddDipolePerturbation framework.imaginaryFrequency
                    framework.system .oddDipoleGauge
  noAdmissibleGrowingEvenModeAt :=
    fun perturbation parity frequency system regime =>
      perturbation = framework.perturbationFamily ∧
        parity = framework.evenParity ∧
          frequency = framework.imaginaryFrequency ∧
            system = framework.system ∧ regime = .completenessScope ∧
              framework.noAdmissibleGrowingEvenModeAt
                framework.evenPerturbation framework.imaginaryFrequency
                  framework.system .evenModes
  realFrequencyModesRetainedAt :=
    fun perturbation frequency system regime =>
      perturbation = framework.perturbationFamily ∧
        frequency = framework.realFrequency ∧
          system = framework.system ∧ regime = .completenessScope ∧
            framework.realFrequencyBoundaryWavesCalculatedAt
                framework.perturbationFamily framework.realFrequency
                  framework.system .realWavePackets ∧
              framework.regularRealFrequencyPacketsAdmissibleAt
                  framework.incomingWavePacket framework.realFrequency
                    framework.system .realWavePackets ∧
                framework.regularRealFrequencyPacketsAdmissibleAt
                  framework.outgoingWavePacket framework.realFrequency
                    framework.system .realWavePackets
  arbitraryPerturbationCompletenessScopeRecordedAt :=
    fun modeFamily system regime =>
      modeFamily = framework.higherAngularMode ∧
        system = framework.system ∧ regime = .completenessScope ∧
          framework.oddRealFrequencyModesCompleteBySturmLiouvilleAt
              framework.oddMasterEquation framework.system
                .completenessScope ∧
            framework.evenRealFrequencyCompletenessTheoremAbsentAt
                framework.evenRadialEquation framework.system
                  .completenessScope ∧
              framework.rigorousArbitraryPerturbationStabilityProofAbsentAt
                framework.schwarzschildMetric framework.system
                  .completenessScope
  linearModeStabilityConcludedAt :=
    fun metric perturbation system regime =>
      metric = framework.schwarzschildMetric ∧
        perturbation = framework.perturbationFamily ∧
          system = framework.system ∧ regime = .completenessScope ∧
            framework.formalLinearStabilityConclusionAt
              framework.schwarzschildMetric framework.perturbationFamily
                framework.system .completenessScope
  nonlinearStabilityNotSuppliedAt := fun metric system regime =>
    metric = framework.schwarzschildMetric ∧
      system = framework.system ∧ regime = .completenessScope ∧
        framework.nonlinearStabilityNotClaimedAt
          framework.schwarzschildMetric framework.system .completenessScope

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
Journal pp. 2874-2878: the source relation retains Kruskal-horizon regularity,
odd higher-mode divergence, separate removal of the nonstationary odd dipole
as gauge, and the even-sector asymptotic divergence calculation. It contains
neither real-frequency packets nor the later completeness and formal-stability
assessment.
-/
def vishveshwaraGrowingModeExclusionDerivationObtains
    (framework : Framework T) :
    VishveshwaraGrowingModeExclusionDerivation -> Prop
  | .kruskalRegularityOddDipoleGaugeAndEvenBoundaryDivergence =>
      framework.EstablishedOddHigherModeStability ∧
        framework.EstablishedOddDipoleGaugeRemoval ∧
          framework.EstablishedEvenModeStability ∧
            framework.CompletenessScopeLocalSetup

/--
Kruskal regularity, the odd/even growth setups, and the local completeness
scope fix the exact shared pre-output boundary. No growing-mode exclusion,
packet result, completeness assessment, or stability conclusion is used.
-/
theorem vishveshwara_inputs_realize_selected_linear_mode_stability_setup
    (framework : Framework T)
    (kruskal : framework.EstablishedKruskalProblem)
    (oddSetup : framework.OddHigherModeSetup)
    (evenSetup : framework.EvenModeSetup)
    (scopeSetup : framework.CompletenessScopeLocalSetup) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.SelectedLinearModeStabilitySetupAt
        framework.selectedSchwarzschildLinearModeStabilityModel := by
  rcases kruskal with
    ⟨⟨_validKruskal, background, _collapsed, small, firstOrder, tensorOdd,
        tensorEven, _canonical⟩,
      _kruskalCalculation, _corrected, regular, outer, horizon⟩
  rcases oddSetup with
    ⟨_kruskalOdd,
      ⟨_validOdd, _masterVariable, _tortoise, _oddMaster, _positive,
        growthOdd, _separateBoundary, _printedEquations⟩⟩
  rcases evenSetup with
    ⟨_kruskalEven, ⟨_validEven, _tensorEvenAgain, growthEven⟩⟩
  exact
    ⟨framework
        |>.schwarzschild_linear_mode_stability_model_retains_paper_semantics,
      scopeSetup, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, background⟩,
      ⟨rfl, rfl, rfl, rfl, small, firstOrder⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, tensorOdd, tensorEven⟩,
      ⟨rfl, rfl, rfl, rfl, growthOdd, growthEven⟩,
      ⟨rfl, rfl, rfl, rfl, outer⟩,
      ⟨rfl, rfl, rfl, rfl, regular, horizon⟩⟩

/--
Kruskal regularity and the odd/even asymptotic calculations realize the
narrow shared growing-mode exclusion route before real-frequency packets or
the paper's incomplete arbitrary-data stability argument are used.
-/
theorem vishveshwara_mode_exclusion_inputs_make_shared_route_applicable
    (framework : Framework T)
    (oddHigher : framework.EstablishedOddHigherModeStability)
    (oddDipole : framework.EstablishedOddDipoleGaugeRemoval)
    (even : framework.EstablishedEvenModeStability)
    (scopeSetup : framework.CompletenessScopeLocalSetup) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.GrowingModeExclusionRouteApplicableAt
        framework.selectedSchwarzschildLinearModeStabilityModel := by
  have kruskal := oddHigher.1.1
  have selectedSetup :=
    framework.vishveshwara_inputs_realize_selected_linear_mode_stability_setup
      kruskal oddHigher.1 even.1 scopeSetup
  rcases oddHigher with
    ⟨_oddSetup, _oddCalculation, outerDecay, branch, oddDiverges,
      noOddHigher⟩
  rcases oddDipole with
    ⟨_dipoleSetup, _dipoleCalculation, _dipoleRelation, _dipoleRemoved,
      noOddDipole⟩
  rcases even with
    ⟨_evenSetup, _evenCalculation, _evenRadial, evenAsymptotic,
      _positiveEven, mismatch, evenDiverges, _evenDipole, noEven⟩
  have boundaryRoute :
      framework.selectedSchwarzschildLinearModeStabilityContext
        |>.GrowingModeBoundaryCalculationAt
          framework.selectedSchwarzschildLinearModeStabilityModel := by
    intro _setup
    exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, outerDecay, branch, oddDiverges,
        evenAsymptotic, mismatch, evenDiverges⟩
  have exclusionRoute :
      framework.selectedSchwarzschildLinearModeStabilityContext
        |>.OddEvenModeExclusionCalculationAt
          framework.selectedSchwarzschildLinearModeStabilityModel := by
    intro _setup _boundary
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, noOddHigher, noOddDipole⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, noEven⟩⟩
  exact
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.setup_and_calculations_make_growing_mode_exclusion_route_applicable
        selectedSetup boundaryRoute exclusionRoute

/--
Vishveshwara's Kruskal-regular inner boundary and asymptotic mismatch
structurally explain only the odd/even imaginary-frequency mode exclusions.

Primary-source anchors: journal pp. 2874-2879. The paper explicitly leaves
even-sector completeness, a fully rigorous arbitrary-data theorem, nonlinear
stability, and decay outside this result.
-/
theorem vishveshwara_boundary_route_realizes_structural_growing_mode_exclusion
    (framework : Framework T)
    (oddHigher : framework.EstablishedOddHigherModeStability)
    (oddDipole : framework.EstablishedOddDipoleGaugeRemoval)
    (even : framework.EstablishedEvenModeStability)
    (scopeSetup : framework.CompletenessScopeLocalSetup) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.RouteStructuralGrowingModeExclusionExplanationAt
        framework.selectedSchwarzschildLinearModeStabilityModel :=
  framework.selectedSchwarzschildLinearModeStabilityContext
    |>.applicable_growing_mode_exclusion_route_realizes_structural_explanation
      (framework
        |>.vishveshwara_mode_exclusion_inputs_make_shared_route_applicable
          oddHigher oddDipole even scopeSetup)

/-!
Vishveshwara's Kruskal-regular route realizes the source-sensitive exclusion
explanation directly from the odd-higher, odd-dipole, and even calculations.
No established shared stability endpoint, ordinary explanation,
real-frequency packet, or completeness conclusion is consumed.
-/
theorem
    kruskal_boundary_inputs_realize_source_structural_growing_mode_exclusion
    (framework : Framework T)
    (oddHigher : framework.EstablishedOddHigherModeStability)
    (oddDipole : framework.EstablishedOddDipoleGaugeRemoval)
    (even : framework.EstablishedEvenModeStability)
    (scopeSetup : framework.CompletenessScopeLocalSetup) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.RouteSourceStructuralGrowingModeExclusionExplanationAt
        framework.selectedSchwarzschildLinearModeStabilityModel
          .kruskalRegularityOddDipoleGaugeAndEvenBoundaryDivergence
            framework.vishveshwaraGrowingModeExclusionDerivationObtains :=
  framework.selectedSchwarzschildLinearModeStabilityContext
    |>.source_derivation_and_applicable_growing_mode_exclusion_route_realize_source_structural_explanation
      .kruskalRegularityOddDipoleGaugeAndEvenBoundaryDivergence
        framework.vishveshwaraGrowingModeExclusionDerivationObtains
          ⟨oddHigher, oddDipole, even, scopeSetup⟩
          (framework
            |>.vishveshwara_mode_exclusion_inputs_make_shared_route_applicable
              oddHigher oddDipole even scopeSetup)

def selectedSchwarzschildLinearModeStabilityInterpretation
    (framework : Framework T) :
    SchwarzschildLinearModeStabilityInterpretation Theory World T.System
      T.Metric T.Perturbation T.Parity T.Frequency T.BoundaryCondition
        T.AngularMode Regime where
  theoryUsesLinearModeStabilityModel := fun theory model =>
    theory = .schwarzschildExteriorPerturbationTheory ∧
      framework.theoryUsesSystem theory model.system
  linearModeStabilityModelRepresentsWorld := fun model world =>
    world = .collapsedSphericalExterior ∧
      framework.systemRepresentsWorld model.system world
  theoryClaim := fun theory model claim =>
    theory = .schwarzschildExteriorPerturbationTheory ∧
      (framework.selectedSchwarzschildLinearModeStabilityContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .collapsedSphericalExterior ∧
      (framework.selectedSchwarzschildLinearModeStabilityContext
        |>.SharedClaimHoldsAt model claim)

theorem vishveshwara_routes_make_shared_linear_mode_stability_route_applicable
    (framework : Framework T)
    (kruskal : framework.EstablishedKruskalProblem)
    (oddHigher : framework.EstablishedOddHigherModeStability)
    (oddDipole : framework.EstablishedOddDipoleGaugeRemoval)
    (even : framework.EstablishedEvenModeStability)
    (realPackets : framework.EstablishedRealFrequencyWavePackets)
    (scope : framework.EstablishedCompletenessScope) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.SchwarzschildLinearModeStabilityRouteApplicableAt
        framework.selectedSchwarzschildLinearModeStabilityModel := by
  rcases kruskal with
    ⟨⟨_validKruskal, background, _collapsed, small, firstOrder,
        tensorOdd, tensorEven, _canonical⟩,
      _kruskalCalculation, _corrected, regular, outer, horizon⟩
  rcases oddHigher with
    ⟨⟨_kruskalOdd, _validOdd, _masterVariable, _tortoise, _oddMaster,
        _positive, growthOdd, _separateBoundary, _printedEquations⟩,
      _oddCalculation, outerDecay, branch, oddDiverges, noOddHigher⟩
  rcases oddDipole with
    ⟨_oddDipoleSetup, _oddDipoleCalculation, _dipoleRelation,
      _dipoleRemoved, noOddDipole⟩
  rcases even with
    ⟨⟨_kruskalEven, _validEven, _tensorEvenAgain, growthEven⟩,
      _evenCalculation, _evenRadial, evenAsymptotic, _positiveEven, mismatch,
      evenDiverges, _evenDipole, noEven⟩
  rcases realPackets with
    ⟨_realSetup, _realCalculation, waves, _singular, _incomingRemoval,
      _outgoingRemoval, incomingRegular, outgoingRegular⟩
  rcases scope with
    ⟨⟨_oddScope, _dipoleScope, _evenScope, _realScope, _stationaryScope,
        _complexScope, validScope⟩,
      _scopeAssessment, oddComplete, evenAbsent, _modeExclusion,
      rigorousAbsent, formal, nonlinearAbsent⟩
  have sharedSetup :
      framework.selectedSchwarzschildLinearModeStabilityContext
        |>.LinearStabilitySetupAt
          framework.selectedSchwarzschildLinearModeStabilityModel :=
    ⟨validScope, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, background⟩,
      ⟨rfl, rfl, rfl, rfl, small, firstOrder⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, tensorOdd, tensorEven⟩,
      ⟨rfl, rfl, rfl, rfl, growthOdd, growthEven⟩,
      ⟨rfl, rfl, rfl, rfl, outer⟩,
      ⟨rfl, rfl, rfl, rfl, regular, horizon⟩⟩
  have boundaryRoute :
      framework.selectedSchwarzschildLinearModeStabilityContext
        |>.GrowingModeBoundaryCalculationAt
          framework.selectedSchwarzschildLinearModeStabilityModel := by
    intro _setup
    exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, outerDecay, branch, oddDiverges,
        evenAsymptotic, mismatch, evenDiverges⟩
  have exclusionRoute :
      framework.selectedSchwarzschildLinearModeStabilityContext
        |>.OddEvenModeExclusionCalculationAt
          framework.selectedSchwarzschildLinearModeStabilityModel := by
    intro _setup _boundary
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, noOddHigher, noOddDipole⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, noEven⟩⟩
  have scopeRoute :
      framework.selectedSchwarzschildLinearModeStabilityContext
        |>.ScopeAssessmentAt
          framework.selectedSchwarzschildLinearModeStabilityModel := by
    intro _setup
    exact
      ⟨⟨rfl, rfl, rfl, rfl, waves, incomingRegular, outgoingRegular⟩,
        ⟨rfl, rfl, rfl, oddComplete, evenAbsent, rigorousAbsent⟩,
        ⟨rfl, rfl, rfl, rfl, formal⟩,
        ⟨rfl, rfl, rfl, nonlinearAbsent⟩⟩
  exact
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.setup_and_calculations_make_linear_mode_stability_route_applicable
        ⟨framework
            |>.schwarzschild_linear_mode_stability_model_retains_paper_semantics,
          sharedSetup⟩
        boundaryRoute exclusionRoute scopeRoute

theorem vishveshwara_routes_establish_shared_linear_mode_stability
    (framework : Framework T)
    (kruskal : framework.EstablishedKruskalProblem)
    (oddHigher : framework.EstablishedOddHigherModeStability)
    (oddDipole : framework.EstablishedOddDipoleGaugeRemoval)
    (even : framework.EstablishedEvenModeStability)
    (realPackets : framework.EstablishedRealFrequencyWavePackets)
    (scope : framework.EstablishedCompletenessScope) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.EstablishedScopedSchwarzschildLinearModeStabilityAt
        framework.selectedSchwarzschildLinearModeStabilityModel :=
  framework.selectedSchwarzschildLinearModeStabilityContext
    |>.applicable_route_establishes_scoped_schwarzschild_linear_mode_stability
      (framework
        |>.vishveshwara_routes_make_shared_linear_mode_stability_route_applicable
          kruskal oddHigher oddDipole even realPackets scope)

/--
Journal pp. 2870-2879 supply one inhabited shared route: Kruskal regularity,
odd/even growing-mode exclusions, real-frequency packets, the explicitly
incomplete even completeness status, and the formal linear conclusion remain
tied to one selected model. This projection keeps the paper's missing
arbitrary-perturbation theorem and nonlinear exclusion visible.
-/
theorem
    vishveshwara_routes_exhibit_nonvacuous_shared_linear_mode_stability
    (framework : Framework T)
    (kruskal : framework.EstablishedKruskalProblem)
    (oddHigher : framework.EstablishedOddHigherModeStability)
    (oddDipole : framework.EstablishedOddDipoleGaugeRemoval)
    (even : framework.EstablishedEvenModeStability)
    (realPackets : framework.EstablishedRealFrequencyWavePackets)
    (scope : framework.EstablishedCompletenessScope) :
    framework.selectedSchwarzschildLinearModeStabilityModel
      |>.NonvacuousScopedSchwarzschildLinearModeStabilityAt :=
  framework.selectedSchwarzschildLinearModeStabilityContext
    |>.established_linear_mode_stability_exhibits_nonvacuous_scoped_schwarzschild_linear_mode_stability
      (framework.vishveshwara_routes_establish_shared_linear_mode_stability
        kruskal oddHigher oddDipole even realPackets scope)

/--
Vishveshwara's corrected odd master equation feeds a distinct outer-decay and
Kruskal-horizon divergence calculation. The odd-higher-mode regime is not
identified with the final completeness-scope regime.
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
      oddPerturbation = framework.oddHigherPerturbation ∧
        perturbationFamily = framework.perturbationFamily ∧
          parity = framework.oddParity ∧
            angularMode = framework.higherAngularMode ∧
              analyzedMode = framework.higherAngularMode ∧
                system = framework.system ∧
                  masterRegime = .oddHigherModes ∧
                    stabilityRegime = .completenessScope ∧
                      framework.tensorHarmonicParityModesAdoptedAt
                        oddPerturbation parity angularMode system
                          .kruskalLinearProblem
  masterEquationDrivesOddBoundaryCalculationAt :=
    fun equation masterVariable coordinate potential masterFrequency
        growingFrequency innerBoundary outerBoundary oddPerturbation system
        masterRegime stabilityRegime =>
      equation = framework.oddMasterEquation ∧
        masterVariable = framework.oddMasterVariable ∧
          coordinate = framework.tortoiseCoordinate ∧
            potential = framework.oddEffectivePotential ∧
              masterFrequency = framework.imaginaryFrequency ∧
                growingFrequency = framework.imaginaryFrequency ∧
                  innerBoundary = framework.horizonKruskalRegularity ∧
                    outerBoundary = framework.outerAsymptoticFlatness ∧
                      oddPerturbation = framework.oddHigherPerturbation ∧
                        system = framework.system ∧
                          masterRegime = .oddHigherModes ∧
                            stabilityRegime = .completenessScope ∧
                              framework.oddHigherMasterEquationUsedAt
                                  equation masterVariable oddPerturbation
                                    coordinate potential system
                                      .oddHigherModes ∧
                                framework.outerDecayingOddSolutionSelectedAt
                                    equation growingFrequency outerBoundary
                                      system .oddHigherModes ∧
                                  framework.oddOuterDecayForcesHorizonBranchAt
                                      equation growingFrequency system
                                        .oddHigherModes ∧
                                  framework.oddHorizonBranchDivergesInKruskalAt
                                      oddPerturbation
                                        framework.kruskalCoordinate
                                          framework.schwarzschildMetric system
                                            .oddHigherModes

/--
The source-local join retains adoption of earlier tensor/master machinery,
corrected radial equations, the printed odd formulas, genuine Kruskal horizon
regularity, odd horizon divergence, dipole gauge removal, even divergence,
and the explicit absence of both even completeness and a fully rigorous
arbitrary-perturbation or nonlinear stability theorem.
-/
def vishveshwaraMasterBoundaryHandoffDerivationObtains
    (framework : Framework T) :
    VishveshwaraMasterBoundaryHandoffDerivation -> Prop
  | .adoptedOddMasterCorrectedKruskalDivergenceAndIncompleteEvenScope =>
      framework.vishveshwaraAdoptedOddMasterSourceObtains
          .adoptedReggeWheelerModesCorrectedRadialAndPrintedOddEquations ∧
        framework.vishveshwaraGrowingModeExclusionDerivationObtains
            .kruskalRegularityOddDipoleGaugeAndEvenBoundaryDivergence ∧
          framework.correctedRadialEquationsUsedAt
              framework.linearizedEquation framework.perturbationFamily
                framework.system .kruskalLinearProblem ∧
            framework.kruskalCoordinateRegularAtHorizonAt
                framework.kruskalCoordinate framework.schwarzschildMetric
                  framework.system .kruskalLinearProblem ∧
              framework.PrintedOddMasterEquationsFourSixAThroughFourEightBAt ∧
                framework.oddHigherMasterEquationUsedAt
                    framework.oddMasterEquation framework.oddMasterVariable
                      framework.oddHigherPerturbation
                        framework.tortoiseCoordinate
                          framework.oddEffectivePotential framework.system
                            .oddHigherModes ∧
                  framework.outerDecayingOddSolutionSelectedAt
                      framework.oddMasterEquation framework.imaginaryFrequency
                        framework.outerAsymptoticFlatness framework.system
                          .oddHigherModes ∧
                    framework.oddOuterDecayForcesHorizonBranchAt
                        framework.oddMasterEquation framework.imaginaryFrequency
                          framework.system .oddHigherModes ∧
                      framework.oddHorizonBranchDivergesInKruskalAt
                          framework.oddHigherPerturbation
                            framework.kruskalCoordinate
                              framework.schwarzschildMetric framework.system
                                .oddHigherModes ∧
                        framework.oddDipoleRemovedByGaugeAt
                            framework.dipoleRemovingGauge
                              framework.oddDipolePerturbation framework.system
                                .oddDipoleGauge ∧
                          framework.evenAlternativeBranchDivergesInKruskalAt
                              framework.evenPerturbation
                                framework.kruskalCoordinate
                                  framework.schwarzschildMetric framework.system
                                    .evenModes ∧
                            framework.evenRealFrequencyCompletenessTheoremAbsentAt
                                framework.evenRadialEquation framework.system
                                  .completenessScope ∧
                              framework.rigorousArbitraryPerturbationStabilityProofAbsentAt
                                  framework.schwarzschildMetric framework.system
                                    .completenessScope ∧
                                framework.nonlinearStabilityNotClaimedAt
                                  framework.schwarzschildMetric framework.system
                                    .completenessScope

/--
Journal pp. 2874-2879 compose the printed odd master equation with the
source-specific outer-decay/Kruskal-divergence calculation and only the
qualified, explicitly incomplete linear-stability conclusion.
-/
theorem vishveshwara_master_boundary_route_realizes_composed_scoped_stability
    (framework : Framework T)
    (kruskal : framework.EstablishedKruskalProblem)
    (oddHigher : framework.EstablishedOddHigherModeStability)
    (oddDipole : framework.EstablishedOddDipoleGaugeRemoval)
    (even : framework.EstablishedEvenModeStability)
    (realPackets : framework.EstablishedRealFrequencyWavePackets)
    (scope : framework.EstablishedCompletenessScope) :
    framework.selectedOddMasterBoundaryHandoff
      |>.NonvacuousMasterGroundedScopedSchwarzschildLinearModeStabilityAt := by
  have master :=
    framework
      |>.vishveshwara_odd_result_realizes_shared_nonvacuous_master_equation_reduction
        oddHigher.1
  have stability :=
    framework
      |>.vishveshwara_routes_exhibit_nonvacuous_shared_linear_mode_stability
        kruskal oddHigher oddDipole even realPackets scope
  apply
    framework.selectedOddMasterBoundaryHandoff
      |>.master_reduction_handoff_and_scoped_stability_realize_composition
        master _ stability
  rcases kruskal.1 with
    ⟨_valid, _background, _collapsed, _small, _firstOrder, tensorOdd,
      _tensorEven, _canonical⟩
  rcases oddHigher with
    ⟨⟨_kruskal,
        ⟨_validOdd, _masterVariable, _tortoise, masterEquation,
          _positivePotential, _growth, _separateBoundary, _printed⟩⟩,
      _oddCalculation, outerDecay, horizonBranch, horizonDivergence,
      _noOdd⟩
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, tensorOdd⟩
  · exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        masterEquation, outerDecay, horizonBranch, horizonDivergence⟩

/--
The master equation is retained as an explicitly adopted and corrected prior
result rather than reclassified as a new independent derivation. The actual
new Kruskal boundary calculation, odd-dipole gauge argument, even divergence,
and unresolved even/arbitrary-data completeness all survive composition.
-/
theorem
    adopted_master_and_kruskal_boundary_realize_source_sensitive_scoped_stability
    (framework : Framework T)
    (kruskal : framework.EstablishedKruskalProblem)
    (oddHigher : framework.EstablishedOddHigherModeStability)
    (oddDipole : framework.EstablishedOddDipoleGaugeRemoval)
    (even : framework.EstablishedEvenModeStability)
    (realPackets : framework.EstablishedRealFrequencyWavePackets)
    (scope : framework.EstablishedCompletenessScope) :
    framework.selectedOddMasterBoundaryHandoff
      |>.SourceSensitiveMasterGroundedScopedSchwarzschildLinearModeStabilityAt
        framework.selectedSchwarzschildMasterEquationContext
        framework.selectedSchwarzschildLinearModeStabilityContext
        .adoptedPriorResult
        .adoptedReggeWheelerModesCorrectedRadialAndPrintedOddEquations
        framework.vishveshwaraAdoptedOddMasterSourceObtains
        framework.vishveshwaraIndependentOddMasterDerivationObtains
        .kruskalRegularityOddDipoleGaugeAndEvenBoundaryDivergence
        framework.vishveshwaraGrowingModeExclusionDerivationObtains
        .adoptedOddMasterCorrectedKruskalDivergenceAndIncompleteEvenScope
        framework.vishveshwaraMasterBoundaryHandoffDerivationObtains := by
  have ordinary :=
    framework.vishveshwara_master_boundary_route_realizes_composed_scoped_stability
      kruskal oddHigher oddDipole even realPackets scope
  have adoption :=
    framework.corrected_kruskal_odd_setup_realizes_adopted_master_source
      oddHigher.1
  have masterEvidence :
      framework.selectedOddMasterBoundaryHandoff
        |>.SelectedOddMasterSourceEvidenceAt
          framework.selectedSchwarzschildMasterEquationContext
          .adoptedPriorResult
          .adoptedReggeWheelerModesCorrectedRadialAndPrintedOddEquations
          framework.vishveshwaraAdoptedOddMasterSourceObtains
          framework.vishveshwaraIndependentOddMasterDerivationObtains :=
    ⟨framework.schwarzschild_master_equation_model_retains_paper_semantics,
      adoption, fun independent => independent⟩
  have scopeInputs := scope.1
  rcases scopeInputs with
    ⟨_oddHigher, _oddDipole, _even, _realPackets, _stationary, _complex,
      scopeSetup⟩
  have boundarySource :
      framework.vishveshwaraGrowingModeExclusionDerivationObtains
        .kruskalRegularityOddDipoleGaugeAndEvenBoundaryDivergence :=
    ⟨oddHigher, oddDipole, even, scopeSetup⟩
  have corrected := kruskal.2.2.1
  have horizonRegular := kruskal.2.2.2.1
  have oddDetails := oddHigher
  rcases oddDetails with
    ⟨oddSetup, _oddCalculation, outerDecay, horizonBranch,
      horizonDivergence, _noOdd⟩
  have printedEquations :=
    framework.odd_higher_setup_retains_printed_master_equations oddSetup
  have masterEquation := oddSetup.2.2.2.2.1
  have dipoleDetails := oddDipole
  rcases dipoleDetails with
    ⟨_dipoleSetup, _dipoleCalculation, _dipoleRelation, dipoleRemoved,
      _dipoleExcluded⟩
  have evenDetails := even
  rcases evenDetails with
    ⟨_evenSetup, _evenCalculation, _evenRadial, _evenAsymptotic,
      _evenPositive, _evenMismatch, evenDivergence, _evenDipole,
      _evenExcluded⟩
  rcases scope with
    ⟨_scopeSetup, _assessment, _oddComplete, evenIncomplete,
      _modeExclusion, arbitraryProofMissing, _formal, nonlinear⟩
  exact
    framework.selectedOddMasterBoundaryHandoff
      |>.master_source_and_boundary_explanation_realize_source_sensitive_stability_composition
        framework.selectedSchwarzschildMasterEquationContext
        framework.selectedSchwarzschildLinearModeStabilityContext
        .adoptedPriorResult
        VishveshwaraAdoptedOddMasterSource.adoptedReggeWheelerModesCorrectedRadialAndPrintedOddEquations
        framework.vishveshwaraAdoptedOddMasterSourceObtains
        framework.vishveshwaraIndependentOddMasterDerivationObtains
        VishveshwaraGrowingModeExclusionDerivation.kruskalRegularityOddDipoleGaugeAndEvenBoundaryDivergence
        framework.vishveshwaraGrowingModeExclusionDerivationObtains
        VishveshwaraMasterBoundaryHandoffDerivation.adoptedOddMasterCorrectedKruskalDivergenceAndIncompleteEvenScope
        framework.vishveshwaraMasterBoundaryHandoffDerivationObtains
        ordinary masterEvidence
        framework.schwarzschild_linear_mode_stability_model_retains_paper_semantics
        (framework.kruskal_boundary_inputs_realize_source_structural_growing_mode_exclusion
          oddHigher oddDipole even scopeSetup)
        ⟨adoption, boundarySource, corrected, horizonRegular,
          printedEquations, masterEquation, outerDecay, horizonBranch,
          horizonDivergence, dipoleRemoved, evenDivergence,
          evenIncomplete, arbitraryProofMissing, nonlinear⟩

theorem linear_mode_stability_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (kruskal : framework.EstablishedKruskalProblem)
    (oddSetup : framework.OddHigherModeSetup)
    (evenSetup : framework.EvenModeSetup)
    (scopeSetup : framework.CompletenessScopeLocalSetup)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.TheoryModelGroundingAt
        framework.selectedSchwarzschildLinearModeStabilityInterpretation
          .schwarzschildExteriorPerturbationTheory .collapsedSphericalExterior
            framework.selectedSchwarzschildLinearModeStabilityModel := by
  apply
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.theory_model_inputs_establish_grounding
        framework.selectedSchwarzschildLinearModeStabilityInterpretation
  · exact
      framework
        |>.vishveshwara_inputs_realize_selected_linear_mode_stability_setup
          kruskal oddSetup evenSetup scopeSetup
  · exact ⟨rfl, grounding.1⟩
  · exact ⟨rfl, grounding.2⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem vishveshwara_routes_establish_grounded_shared_linear_mode_stability
    (framework : Framework T)
    (kruskal : framework.EstablishedKruskalProblem)
    (oddHigher : framework.EstablishedOddHigherModeStability)
    (oddDipole : framework.EstablishedOddDipoleGaugeRemoval)
    (even : framework.EstablishedEvenModeStability)
    (realPackets : framework.EstablishedRealFrequencyWavePackets)
    (scope : framework.EstablishedCompletenessScope)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.TheoryModelGroundedSchwarzschildLinearModeStabilityAt
        framework.selectedSchwarzschildLinearModeStabilityInterpretation
          .schwarzschildExteriorPerturbationTheory .collapsedSphericalExterior
            framework.selectedSchwarzschildLinearModeStabilityModel := by
  have established :=
    framework.vishveshwara_routes_establish_shared_linear_mode_stability
      kruskal oddHigher oddDipole even realPackets scope
  have scopeLocal : framework.CompletenessScopeLocalSetup := by
    rcases scope.1 with
      ⟨_odd, _dipole, _even, _real, _stationary, _complex, localSetup⟩
    exact localSetup
  apply
    framework.selectedSchwarzschildLinearModeStabilityContext
      |>.established_linear_mode_stability_and_grounding_establish_grounded_result
        framework.selectedSchwarzschildLinearModeStabilityInterpretation
  · exact
      established
  · exact
      framework
        |>.linear_mode_stability_model_inputs_establish_theory_model_grounding
          kruskal oddHigher.1 even.1 scopeLocal grounding

theorem grounded_vishveshwara_linear_mode_stability_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.selectedSchwarzschildLinearModeStabilityContext
        |>.TheoryModelGroundedSchwarzschildLinearModeStabilityAt
          framework.selectedSchwarzschildLinearModeStabilityInterpretation
            .schwarzschildExteriorPerturbationTheory
              .collapsedSphericalExterior
                framework.selectedSchwarzschildLinearModeStabilityModel) :
    forall claim : SchwarzschildLinearModeStabilityClaim,
      ((framework.selectedSchwarzschildLinearModeStabilityContext
        |>.toTheoryModelContext
          framework.selectedSchwarzschildLinearModeStabilityInterpretation)
        |>.theoryEntails
          (SchwarzschildLinearModeStabilityContext.linearModeStabilityTheoryAt
            Theory.schwarzschildExteriorPerturbationTheory
              framework.selectedSchwarzschildLinearModeStabilityModel)
                claim ()) ∧
        ((framework.selectedSchwarzschildLinearModeStabilityContext
          |>.toTheoryModelContext
            framework.selectedSchwarzschildLinearModeStabilityInterpretation)
          |>.trueIn
            (SchwarzschildLinearModeStabilityContext.linearModeStabilityWorldAt
              World.collapsedSphericalExterior
                framework.selectedSchwarzschildLinearModeStabilityModel)
                  claim ()) :=
  framework.selectedSchwarzschildLinearModeStabilityContext
    |>.grounded_linear_mode_stability_transfers_all_claims_to_theory_and_world
      framework.selectedSchwarzschildLinearModeStabilityInterpretation grounded

namespace Countermodels

structure ReducedKruskalRegularityModel where
  backgroundMagnitudeValue : Real
  backgroundBoundValue : Real
  transformedPerturbationMagnitudeValue : Real
  perturbationBoundValue : Real

def HasRegularKruskalBackgroundAt
    (model : ReducedKruskalRegularityModel) : Prop :=
  |model.backgroundMagnitudeValue| ≤ model.backgroundBoundValue

def HasRegularTransformedPerturbationAt
    (model : ReducedKruskalRegularityModel) : Prop :=
  |model.transformedPerturbationMagnitudeValue| ≤
    model.perturbationBoundValue

def regularBackgroundWithDivergentPerturbation :
    ReducedKruskalRegularityModel where
  backgroundMagnitudeValue := 1
  backgroundBoundValue := 1
  transformedPerturbationMagnitudeValue := 2
  perturbationBoundValue := 1

theorem a_regular_background_does_not_make_the_perturbation_regular :
    HasRegularKruskalBackgroundAt
        regularBackgroundWithDivergentPerturbation ∧
      ¬HasRegularTransformedPerturbationAt
        regularBackgroundWithDivergentPerturbation := by
  norm_num [HasRegularKruskalBackgroundAt,
    HasRegularTransformedPerturbationAt,
    regularBackgroundWithDivergentPerturbation]

structure ReducedOddEvenModeExclusionModel where
  oddPotentialValue : Real
  evenGrowingModeCount : Nat

def HasPositiveOddPotentialAt
    (model : ReducedOddEvenModeExclusionModel) : Prop :=
  0 < model.oddPotentialValue

def ExcludesEveryEvenGrowingModeAt
    (model : ReducedOddEvenModeExclusionModel) : Prop :=
  model.evenGrowingModeCount = 0

def positiveOddPotentialWithEvenGrowingMode :
    ReducedOddEvenModeExclusionModel where
  oddPotentialValue := 1
  evenGrowingModeCount := 1

theorem odd_potential_positivity_does_not_supply_even_mode_stability :
    HasPositiveOddPotentialAt positiveOddPotentialWithEvenGrowingMode ∧
      ¬ExcludesEveryEvenGrowingModeAt
        positiveOddPotentialWithEvenGrowingMode := by
  norm_num [HasPositiveOddPotentialAt, ExcludesEveryEvenGrowingModeAt,
    positiveOddPotentialWithEvenGrowingMode]

noncomputable def vishveshwaraOddPotentialWithoutEvenExclusionReadout :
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
    positiveOddPotentialWithEvenGrowingMode.oddPotentialValue
  potentialFormulaResidualValue := 0
  masterAmplitudeValue := 1
  homogeneousResidualValue := 0
  boundaryCalculationCount := 0
  outerDecayResidualValue := 1
  innerRegularityResidualValue := 0
  admissibleGrowingModeCount :=
    positiveOddPotentialWithEvenGrowingMode.evenGrowingModeCount

/--
Vishveshwara's positive odd potential does not perform the separate even-mode
boundary calculation or exclude an admissible even growing mode.
-/
theorem vishveshwara_realizes_shared_master_stability_boundary :
    vishveshwaraOddPotentialWithoutEvenExclusionReadout.HasHomogeneousMasterEquationAt ∧
      HasPositiveOddPotentialAt positiveOddPotentialWithEvenGrowingMode ∧
        ¬vishveshwaraOddPotentialWithoutEvenExclusionReadout.HasGrowingModeBoundaryExclusionAt ∧
          ¬ExcludesEveryEvenGrowingModeAt
            positiveOddPotentialWithEvenGrowingMode := by
  refine ⟨?_,
    odd_potential_positivity_does_not_supply_even_mode_stability.1,
    ?_,
    odd_potential_positivity_does_not_supply_even_mode_stability.2⟩
  · norm_num [PhysicsLogic.Framework.SchwarzschildMasterStabilityBoundaryReadout.HasHomogeneousMasterEquationAt,
      PhysicsLogic.Framework.SchwarzschildMasterStabilityBoundaryReadout.HasCalculatedEffectivePotentialAt,
      vishveshwaraOddPotentialWithoutEvenExclusionReadout,
      positiveOddPotentialWithEvenGrowingMode]
  · norm_num [PhysicsLogic.Framework.SchwarzschildMasterStabilityBoundaryReadout.HasGrowingModeBoundaryExclusionAt,
      vishveshwaraOddPotentialWithoutEvenExclusionReadout,
      positiveOddPotentialWithEvenGrowingMode]

structure ReducedPrintedOddMasterEquationModel where
  mass : Real
  radius : Real
  ell : Real
  growth : Real
  frequency : Complex
  tortoise : Real
  masterValue : Complex
  radialMetricAmplitude : Complex
  temporalMetricAmplitude : Complex
  secondTortoiseDerivative : Complex
  weightedFirstTortoiseDerivative : Complex
  potential : Real

noncomputable def hasNamedOddMasterEquation
    (model : ReducedPrintedOddMasterEquationModel) : Prop :=
  0 < model.mass ∧
    2 * model.mass < model.radius ∧
      1 < model.ell ∧
        0 < model.growth ∧
          model.frequency = Complex.I * Complex.ofReal model.growth ∧
            model.tortoise =
                model.radius + 2 * model.mass *
                  Real.log (model.radius / (2 * model.mass) - 1) ∧
              model.masterValue =
                  Complex.ofReal
                      ((1 - 2 * model.mass / model.radius) /
                        model.radius) *
                    model.radialMetricAmplitude ∧
                model.potential =
                    (1 - 2 * model.mass / model.radius) *
                      (model.ell * (model.ell + 1) /
                          model.radius ^ 2 -
                        6 * model.mass / model.radius ^ 3) ∧
                  model.temporalMetricAmplitude =
                    (Complex.I / model.frequency) *
                      model.weightedFirstTortoiseDerivative

noncomputable def realizesPrintedOddMasterEquations
    (model : ReducedPrintedOddMasterEquationModel) : Prop :=
  0 < model.mass ∧
    2 * model.mass < model.radius ∧
      1 < model.ell ∧
        0 < model.growth ∧
          model.frequency = Complex.I * Complex.ofReal model.growth ∧
            model.tortoise =
                model.radius + 2 * model.mass *
                  Real.log (model.radius / (2 * model.mass) - 1) ∧
              model.secondTortoiseDerivative +
                  (model.frequency ^ 2 - Complex.ofReal model.potential) *
                    model.masterValue = 0 ∧
                model.masterValue =
                    Complex.ofReal
                        ((1 - 2 * model.mass / model.radius) /
                          model.radius) *
                      model.radialMetricAmplitude ∧
                  model.potential =
                      (1 - 2 * model.mass / model.radius) *
                        (model.ell * (model.ell + 1) /
                            model.radius ^ 2 -
                          6 * model.mass / model.radius ^ 3) ∧
                    model.temporalMetricAmplitude =
                        (Complex.I / model.frequency) *
                          model.weightedFirstTortoiseDerivative ∧
                      model.secondTortoiseDerivative =
                          Complex.ofReal
                              (model.growth ^ 2 + model.potential) *
                            model.masterValue ∧
                        model.temporalMetricAmplitude =
                          Complex.ofReal (1 / model.growth) *
                            model.weightedFirstTortoiseDerivative

noncomputable def wrongPrintedOddMasterEquationModel :
    ReducedPrintedOddMasterEquationModel where
  mass := 1
  radius := 3
  ell := 2
  growth := 1
  frequency := Complex.I
  tortoise := 3 + 2 * Real.log (1 / 2)
  masterValue := 1
  radialMetricAmplitude := 9
  temporalMetricAmplitude := 0
  secondTortoiseDerivative := 0
  weightedFirstTortoiseDerivative := 0
  potential := 4 / 27

noncomputable def physicalPrintedOddMasterEquationModel :
    ReducedPrintedOddMasterEquationModel where
  mass := 1
  radius := 3
  ell := 2
  growth := 1
  frequency := Complex.I
  tortoise := 3 + 2 * Real.log (1 / 2)
  masterValue := 1
  radialMetricAmplitude := 9
  temporalMetricAmplitude := 1
  secondTortoiseDerivative := 31 / 27
  weightedFirstTortoiseDerivative := 1
  potential := 4 / 27

theorem original_nonzero_odd_master_mode_realizes_all_printed_source_equations :
    realizesPrintedOddMasterEquations physicalPrintedOddMasterEquationModel := by
  norm_num [realizesPrintedOddMasterEquations,
    physicalPrintedOddMasterEquationModel, Complex.ext_iff]

noncomputable def selectedPrintedOddMasterEquationModelAt
    (framework : Framework T) (radius : Real) :
    ReducedPrintedOddMasterEquationModel where
  mass := framework.schwarzschildMassValueAt framework.schwarzschildMetric
  radius := radius
  ell := framework.angularMomentumNumberAt framework.higherAngularMode
  growth :=
    framework.imaginaryGrowthRateValueAt framework.imaginaryFrequency
  frequency := framework.frequencyValueAt framework.imaginaryFrequency
  tortoise :=
    framework.tortoiseCoordinateValueAt framework.tortoiseCoordinate radius
  masterValue :=
    framework.oddMasterVariableValueAt framework.oddMasterVariable
      (framework.tortoiseCoordinateValueAt
        framework.tortoiseCoordinate radius)
  radialMetricAmplitude :=
    framework.oddRadialMetricAmplitudeValueAt
      framework.oddHigherPerturbation radius
  temporalMetricAmplitude :=
    framework.oddTemporalMetricAmplitudeValueAt
      framework.oddHigherPerturbation radius
  secondTortoiseDerivative :=
    framework.oddMasterSecondTortoiseDerivativeValueAt
      framework.oddMasterVariable framework.tortoiseCoordinate radius
  weightedFirstTortoiseDerivative :=
    framework.radialWeightedMasterFirstTortoiseDerivativeValueAt
      framework.oddMasterVariable framework.tortoiseCoordinate radius
  potential :=
    framework.oddEffectivePotentialValueAt
      framework.oddEffectivePotential radius

theorem odd_higher_route_realizes_all_selected_printed_master_equations
    (framework : Framework T)
    (result : framework.EstablishedOddHigherModeStability)
    (radius : Real)
    (exterior :
      2 * framework.schwarzschildMassValueAt framework.schwarzschildMetric <
        radius) :
    realizesPrintedOddMasterEquations
      (selectedPrintedOddMasterEquationModelAt framework radius) := by
  obtain ⟨tortoise, master, growing⟩ :=
    framework.odd_higher_result_retains_printed_master_equations result
  obtain ⟨positiveMass, tortoiseFormula⟩ := tortoise
  obtain ⟨_masterMass, higherMode, _nonzero, masterFormula⟩ := master
  obtain ⟨_growingMass, positiveGrowth, imaginaryFrequency, growingFormula⟩ :=
    growing
  have sourceMaster := masterFormula radius exterior
  have sourceGrowing := growingFormula radius exterior
  dsimp [realizesPrintedOddMasterEquations,
    selectedPrintedOddMasterEquationModelAt]
  refine ⟨positiveMass, exterior, by exact_mod_cast higherMode,
    positiveGrowth, imaginaryFrequency, tortoiseFormula radius exterior,
    sourceMaster.1, sourceMaster.2.1, sourceMaster.2.2.1,
    sourceMaster.2.2.2, sourceGrowing.1, sourceGrowing.2⟩

/--
A named odd master equation does not supply Vishveshwara's printed
tortoise-coordinate, wave, effective-potential, reconstruction, or
imaginary-frequency growing-mode formulas.
-/
theorem named_odd_master_equation_does_not_supply_printed_formulas :
    hasNamedOddMasterEquation wrongPrintedOddMasterEquationModel ∧
      ¬realizesPrintedOddMasterEquations
        wrongPrintedOddMasterEquationModel := by
  norm_num [hasNamedOddMasterEquation, realizesPrintedOddMasterEquations,
    wrongPrintedOddMasterEquationModel]

/-- The infinity-decaying growing-frequency branch grows at the opposite horizon. -/
structure OddKruskalGrowingBranchReadout where
  growthRateValue : Real
  outerTortoiseCoordinateValue : Real
  innerTortoiseCoordinateValue : Real
  outerMasterAmplitudeValue : Real
  innerMasterAmplitudeValue : Real
  kruskalBackgroundMagnitudeValue : Real
  transformedPerturbationMagnitudeValue : Real
  acceptablePerturbationBoundValue : Real

def RetainsPrintedOuterDecayAndKruskalHorizonDivergence
    (readout : OddKruskalGrowingBranchReadout) : Prop :=
  0 < readout.growthRateValue /\
    0 < readout.outerTortoiseCoordinateValue /\
      readout.innerTortoiseCoordinateValue < 0 /\
        readout.outerMasterAmplitudeValue =
            Real.exp
              (-(readout.growthRateValue *
                readout.outerTortoiseCoordinateValue)) /\
          readout.innerMasterAmplitudeValue =
              Real.exp
                (-(readout.growthRateValue *
                  readout.innerTortoiseCoordinateValue)) /\
            readout.outerMasterAmplitudeValue < 1 /\
              1 < readout.innerMasterAmplitudeValue /\
                readout.kruskalBackgroundMagnitudeValue <=
                    readout.acceptablePerturbationBoundValue /\
                  readout.acceptablePerturbationBoundValue <
                    readout.transformedPerturbationMagnitudeValue

noncomputable def physicalOddHorizonGrowingBranch :
    OddKruskalGrowingBranchReadout where
  growthRateValue := 1
  outerTortoiseCoordinateValue := 2
  innerTortoiseCoordinateValue := -2
  outerMasterAmplitudeValue := Real.exp (-2)
  innerMasterAmplitudeValue := Real.exp 2
  kruskalBackgroundMagnitudeValue := 1
  transformedPerturbationMagnitudeValue := Real.exp 2
  acceptablePerturbationBoundValue := 1

theorem original_outer_decaying_odd_mode_grows_beyond_the_kruskal_bound :
    RetainsPrintedOuterDecayAndKruskalHorizonDivergence
      physicalOddHorizonGrowingBranch := by
  have outerDecay : Real.exp (-2 : Real) < 1 :=
    (Real.exp_lt_one_iff).2 (by norm_num)
  have innerGrowth : (1 : Real) < Real.exp 2 := by
    simpa only [Real.exp_zero] using
      (Real.exp_lt_exp.mpr (show (0 : Real) < 2 by norm_num))
  norm_num [RetainsPrintedOuterDecayAndKruskalHorizonDivergence,
    physicalOddHorizonGrowingBranch, outerDecay, innerGrowth]

/-- Nonstationary odd dipoles are gauge, while the zero-frequency dipole is rotation. -/
structure OddDipoleGaugeRotationReadout where
  higherAngularModeValue : Nat
  dipoleAngularModeValue : Nat
  nonstationaryDipoleFrequencyValue : Complex
  removableGaugeAmplitudeValue : Real
  physicalNonstationaryDipoleAmplitudeValue : Real
  stationaryDipoleFrequencyValue : Complex
  stationaryRotationAmplitudeValue : Real
  higherStationaryOddAmplitudeValue : Real
  higherStationaryEvenAmplitudeValue : Real

def RetainsPrintedDipoleGaugeAndStationaryRotation
    (readout : OddDipoleGaugeRotationReadout) : Prop :=
  1 < readout.higherAngularModeValue /\
    readout.dipoleAngularModeValue = 1 /\
      readout.nonstationaryDipoleFrequencyValue ≠ 0 /\
        0 < readout.removableGaugeAmplitudeValue /\
          readout.physicalNonstationaryDipoleAmplitudeValue = 0 /\
            readout.stationaryDipoleFrequencyValue = 0 /\
              0 < readout.stationaryRotationAmplitudeValue /\
                readout.higherStationaryOddAmplitudeValue = 0 /\
                  readout.higherStationaryEvenAmplitudeValue = 0

noncomputable def physicalOddDipoleGaugeAndStationaryRotation :
    OddDipoleGaugeRotationReadout where
  higherAngularModeValue := 2
  dipoleAngularModeValue := 1
  nonstationaryDipoleFrequencyValue := Complex.I
  removableGaugeAmplitudeValue := 1
  physicalNonstationaryDipoleAmplitudeValue := 0
  stationaryDipoleFrequencyValue := 0
  stationaryRotationAmplitudeValue := 1
  higherStationaryOddAmplitudeValue := 0
  higherStationaryEvenAmplitudeValue := 0

theorem original_nonstationary_dipole_is_gauge_but_stationary_rotation_remains :
    RetainsPrintedDipoleGaugeAndStationaryRotation
      physicalOddDipoleGaugeAndStationaryRotation := by
  norm_num [RetainsPrintedDipoleGaugeAndStationaryRotation,
    physicalOddDipoleGaugeAndStationaryRotation, Complex.ext_iff]

/-- The source's damped lower-half-plane pole does not close its completeness gap. -/
structure DampedResonanceCompletenessReadout where
  dampedFrequencyValue : Complex
  dampingTimeValue : Real
  initialAmplitudeValue : Real
  laterAmplitudeValue : Real
  outgoingInfinityAmplitudeValue : Real
  incomingHorizonAmplitudeValue : Real
  lowerHalfPlanePoleCount : Nat
  upperHalfPlanePoleCount : Nat
  analyzedOddRealModeCount : Nat
  totalOddRealModeCount : Nat
  analyzedEvenRealModeCount : Nat
  totalEvenRealModeCount : Nat
  nonlinearDeviationMagnitudeValue : Real
  allowedNonlinearDeviationMagnitudeValue : Real

def RetainsPrintedDampingResonanceAndOpenEvenCompleteness
    (readout : DampedResonanceCompletenessReadout) : Prop :=
  0 < readout.dampedFrequencyValue.re /\
    readout.dampedFrequencyValue.im < 0 /\
      0 < readout.dampingTimeValue /\
        0 < readout.initialAmplitudeValue /\
          readout.laterAmplitudeValue =
              readout.initialAmplitudeValue *
                Real.exp
                  (readout.dampedFrequencyValue.im *
                    readout.dampingTimeValue) /\
            readout.laterAmplitudeValue < readout.initialAmplitudeValue /\
              0 < readout.outgoingInfinityAmplitudeValue /\
                0 < readout.incomingHorizonAmplitudeValue /\
                  readout.lowerHalfPlanePoleCount = 1 /\
                    readout.upperHalfPlanePoleCount = 0 /\
                      0 < readout.analyzedOddRealModeCount /\
                        readout.analyzedOddRealModeCount =
                            readout.totalOddRealModeCount /\
                          readout.analyzedEvenRealModeCount <
                              readout.totalEvenRealModeCount /\
                            readout.allowedNonlinearDeviationMagnitudeValue <
                              readout.nonlinearDeviationMagnitudeValue

noncomputable def physicalDampedResonanceWithOpenEvenCompleteness :
    DampedResonanceCompletenessReadout where
  dampedFrequencyValue := 2 - Complex.I
  dampingTimeValue := 1
  initialAmplitudeValue := 1
  laterAmplitudeValue := Real.exp (-1)
  outgoingInfinityAmplitudeValue := 1
  incomingHorizonAmplitudeValue := 1
  lowerHalfPlanePoleCount := 1
  upperHalfPlanePoleCount := 0
  analyzedOddRealModeCount := 1
  totalOddRealModeCount := 1
  analyzedEvenRealModeCount := 1
  totalEvenRealModeCount := 2
  nonlinearDeviationMagnitudeValue := 2
  allowedNonlinearDeviationMagnitudeValue := 1

theorem original_damped_resonance_retains_the_missing_even_completeness_theorem :
    RetainsPrintedDampingResonanceAndOpenEvenCompleteness
      physicalDampedResonanceWithOpenEvenCompleteness := by
  have damping : Real.exp (-1 : Real) < 1 :=
    (Real.exp_lt_one_iff).2 (by norm_num)
  norm_num [RetainsPrintedDampingResonanceAndOpenEvenCompleteness,
    physicalDampedResonanceWithOpenEvenCompleteness, damping]

def HasPositiveSchwarzschildMassAt
    (model : ReducedPrintedOddMasterEquationModel) : Prop :=
  0 < model.mass

def HasExteriorSchwarzschildRadiusAt
    (model : ReducedPrintedOddMasterEquationModel) : Prop :=
  2 * model.mass < model.radius

def HasHigherOddAngularModeAt
    (model : ReducedPrintedOddMasterEquationModel) : Prop :=
  1 < model.ell

def HasPositiveImaginaryGrowthAt
    (model : ReducedPrintedOddMasterEquationModel) : Prop :=
  0 < model.growth /\
    model.frequency = Complex.I * Complex.ofReal model.growth

noncomputable def HasPrintedTortoiseCoordinateAt
    (model : ReducedPrintedOddMasterEquationModel) : Prop :=
  model.tortoise =
    model.radius + 2 * model.mass *
      Real.log (model.radius / (2 * model.mass) - 1)

def HasPrintedOddMasterAmplitudeAt
    (model : ReducedPrintedOddMasterEquationModel) : Prop :=
  model.masterValue =
    Complex.ofReal ((1 - 2 * model.mass / model.radius) / model.radius) *
      model.radialMetricAmplitude

def HasPrintedOddEffectivePotentialAt
    (model : ReducedPrintedOddMasterEquationModel) : Prop :=
  model.potential =
    (1 - 2 * model.mass / model.radius) *
      (model.ell * (model.ell + 1) / model.radius ^ 2 -
        6 * model.mass / model.radius ^ 3)

def HasPrintedOddWaveEquationAt
    (model : ReducedPrintedOddMasterEquationModel) : Prop :=
  model.secondTortoiseDerivative +
    (model.frequency ^ 2 - Complex.ofReal model.potential) *
      model.masterValue = 0

def HasPrintedTemporalReconstructionAt
    (model : ReducedPrintedOddMasterEquationModel) : Prop :=
  model.temporalMetricAmplitude =
    (Complex.I / model.frequency) * model.weightedFirstTortoiseDerivative

def HasPrintedGrowingRadialEquationAt
    (model : ReducedPrintedOddMasterEquationModel) : Prop :=
  model.secondTortoiseDerivative =
    Complex.ofReal (model.growth ^ 2 + model.potential) * model.masterValue

noncomputable def positiveMassAtNonExteriorRadius :
    ReducedPrintedOddMasterEquationModel :=
  { physicalPrintedOddMasterEquationModel with radius := 2 }

theorem positive_mass_does_not_select_an_exterior_schwarzschild_radius :
    HasPositiveSchwarzschildMassAt positiveMassAtNonExteriorRadius /\
      ¬HasExteriorSchwarzschildRadiusAt positiveMassAtNonExteriorRadius := by
  norm_num [HasPositiveSchwarzschildMassAt, HasExteriorSchwarzschildRadiusAt,
    positiveMassAtNonExteriorRadius, physicalPrintedOddMasterEquationModel]

noncomputable def exteriorRadiusWithOddDipole :
    ReducedPrintedOddMasterEquationModel :=
  { physicalPrintedOddMasterEquationModel with ell := 1 }

theorem an_exterior_radius_does_not_select_a_higher_odd_angular_mode :
    HasExteriorSchwarzschildRadiusAt exteriorRadiusWithOddDipole /\
      ¬HasHigherOddAngularModeAt exteriorRadiusWithOddDipole := by
  norm_num [HasExteriorSchwarzschildRadiusAt, HasHigherOddAngularModeAt,
    exteriorRadiusWithOddDipole, physicalPrintedOddMasterEquationModel]

noncomputable def higherOddModeWithoutImaginaryGrowth :
    ReducedPrintedOddMasterEquationModel :=
  { physicalPrintedOddMasterEquationModel with growth := 0 }

theorem a_higher_odd_mode_does_not_supply_positive_imaginary_growth :
    HasHigherOddAngularModeAt higherOddModeWithoutImaginaryGrowth /\
      ¬HasPositiveImaginaryGrowthAt higherOddModeWithoutImaginaryGrowth := by
  norm_num [HasHigherOddAngularModeAt, HasPositiveImaginaryGrowthAt,
    higherOddModeWithoutImaginaryGrowth, physicalPrintedOddMasterEquationModel]

noncomputable def imaginaryGrowthWithIncorrectTortoise :
    ReducedPrintedOddMasterEquationModel :=
  { physicalPrintedOddMasterEquationModel with
    tortoise := 4 + 2 * Real.log (1 / 2) }

theorem imaginary_growth_does_not_fix_the_printed_tortoise_coordinate :
    HasPositiveImaginaryGrowthAt imaginaryGrowthWithIncorrectTortoise /\
      ¬HasPrintedTortoiseCoordinateAt imaginaryGrowthWithIncorrectTortoise := by
  constructor
  · norm_num [HasPositiveImaginaryGrowthAt,
      imaginaryGrowthWithIncorrectTortoise,
      physicalPrintedOddMasterEquationModel]
  · intro printed
    dsimp [HasPrintedTortoiseCoordinateAt,
      imaginaryGrowthWithIncorrectTortoise,
      physicalPrintedOddMasterEquationModel] at printed
    norm_num at printed

noncomputable def printedTortoiseWithIncorrectMasterAmplitude :
    ReducedPrintedOddMasterEquationModel :=
  { physicalPrintedOddMasterEquationModel with radialMetricAmplitude := 18 }

theorem the_tortoise_formula_does_not_normalize_the_odd_master_variable :
    HasPrintedTortoiseCoordinateAt
        printedTortoiseWithIncorrectMasterAmplitude /\
      ¬HasPrintedOddMasterAmplitudeAt
        printedTortoiseWithIncorrectMasterAmplitude := by
  constructor
  · norm_num [HasPrintedTortoiseCoordinateAt,
      printedTortoiseWithIncorrectMasterAmplitude,
      physicalPrintedOddMasterEquationModel]
  · intro normalization
    have realParts := congrArg Complex.re normalization
    norm_num [HasPrintedOddMasterAmplitudeAt,
      printedTortoiseWithIncorrectMasterAmplitude,
      physicalPrintedOddMasterEquationModel] at realParts
    change (1 : Real) = 2 at realParts
    norm_num at realParts

noncomputable def normalizedMasterWithIncorrectEffectivePotential :
    ReducedPrintedOddMasterEquationModel :=
  { physicalPrintedOddMasterEquationModel with potential := 1 }

theorem master_normalization_does_not_calculate_the_effective_potential :
    HasPrintedOddMasterAmplitudeAt
        normalizedMasterWithIncorrectEffectivePotential /\
      ¬HasPrintedOddEffectivePotentialAt
        normalizedMasterWithIncorrectEffectivePotential := by
  norm_num [HasPrintedOddMasterAmplitudeAt, HasPrintedOddEffectivePotentialAt,
    normalizedMasterWithIncorrectEffectivePotential,
    physicalPrintedOddMasterEquationModel, Complex.ext_iff]

noncomputable def printedPotentialWithoutOddWaveEquation :
    ReducedPrintedOddMasterEquationModel :=
  { physicalPrintedOddMasterEquationModel with secondTortoiseDerivative := 0 }

theorem the_printed_effective_potential_does_not_supply_the_odd_wave_equation :
    HasPrintedOddEffectivePotentialAt
        printedPotentialWithoutOddWaveEquation /\
      ¬HasPrintedOddWaveEquationAt printedPotentialWithoutOddWaveEquation := by
  norm_num [HasPrintedOddEffectivePotentialAt, HasPrintedOddWaveEquationAt,
    printedPotentialWithoutOddWaveEquation,
    physicalPrintedOddMasterEquationModel, Complex.ext_iff]

noncomputable def oddWaveEquationWithoutTemporalReconstruction :
    ReducedPrintedOddMasterEquationModel :=
  { physicalPrintedOddMasterEquationModel with temporalMetricAmplitude := 0 }

theorem the_odd_wave_equation_does_not_reconstruct_the_temporal_metric_mode :
    HasPrintedOddWaveEquationAt
        oddWaveEquationWithoutTemporalReconstruction /\
      ¬HasPrintedTemporalReconstructionAt
        oddWaveEquationWithoutTemporalReconstruction := by
  norm_num [HasPrintedOddWaveEquationAt, HasPrintedTemporalReconstructionAt,
    oddWaveEquationWithoutTemporalReconstruction,
    physicalPrintedOddMasterEquationModel, Complex.ext_iff]

theorem the_growing_radial_equation_does_not_reconstruct_the_temporal_mode :
    HasPrintedGrowingRadialEquationAt
        oddWaveEquationWithoutTemporalReconstruction /\
      ¬HasPrintedTemporalReconstructionAt
        oddWaveEquationWithoutTemporalReconstruction := by
  norm_num [HasPrintedGrowingRadialEquationAt,
    HasPrintedTemporalReconstructionAt,
    oddWaveEquationWithoutTemporalReconstruction,
    physicalPrintedOddMasterEquationModel, Complex.ext_iff]

def HasOuterDecayingOddBranchAt
    (readout : OddKruskalGrowingBranchReadout) : Prop :=
  0 < readout.outerMasterAmplitudeValue /\
    readout.outerMasterAmplitudeValue < 1

def HasGrowingHorizonBranchAt
    (readout : OddKruskalGrowingBranchReadout) : Prop :=
  1 < readout.innerMasterAmplitudeValue

def HasRegularKruskalBranchPerturbationAt
    (readout : OddKruskalGrowingBranchReadout) : Prop :=
  readout.transformedPerturbationMagnitudeValue <=
    readout.acceptablePerturbationBoundValue

def HasBoundedKruskalBranchBackgroundAt
    (readout : OddKruskalGrowingBranchReadout) : Prop :=
  readout.kruskalBackgroundMagnitudeValue <=
    readout.acceptablePerturbationBoundValue

theorem the_outer_decaying_odd_branch_does_not_remain_kruskal_regular :
    HasOuterDecayingOddBranchAt physicalOddHorizonGrowingBranch /\
      ¬HasRegularKruskalBranchPerturbationAt
        physicalOddHorizonGrowingBranch := by
  have decay : Real.exp (-2 : Real) < 1 :=
    (Real.exp_lt_one_iff).2 (by norm_num)
  have growth : (1 : Real) < Real.exp 2 := by
    simpa only [Real.exp_zero] using
      (Real.exp_lt_exp.mpr (show (0 : Real) < 2 by norm_num))
  norm_num [HasOuterDecayingOddBranchAt,
    HasRegularKruskalBranchPerturbationAt, physicalOddHorizonGrowingBranch,
    Real.exp_pos, decay, growth]

noncomputable def outerDecayWithoutGrowingHorizonBranch :
    OddKruskalGrowingBranchReadout :=
  { physicalOddHorizonGrowingBranch with innerMasterAmplitudeValue := 1 }

theorem outer_decay_does_not_alone_force_the_growing_horizon_branch :
    HasOuterDecayingOddBranchAt outerDecayWithoutGrowingHorizonBranch /\
      ¬HasGrowingHorizonBranchAt outerDecayWithoutGrowingHorizonBranch := by
  have decay : Real.exp (-2 : Real) < 1 :=
    (Real.exp_lt_one_iff).2 (by norm_num)
  norm_num [HasOuterDecayingOddBranchAt, HasGrowingHorizonBranchAt,
    outerDecayWithoutGrowingHorizonBranch, physicalOddHorizonGrowingBranch,
    Real.exp_pos, decay]

theorem a_bounded_kruskal_background_does_not_regularize_the_forced_branch :
    HasBoundedKruskalBranchBackgroundAt physicalOddHorizonGrowingBranch /\
      ¬HasRegularKruskalBranchPerturbationAt
        physicalOddHorizonGrowingBranch := by
  have growth : (1 : Real) < Real.exp 2 := by
    simpa only [Real.exp_zero] using
      (Real.exp_lt_exp.mpr (show (0 : Real) < 2 by norm_num))
  norm_num [HasBoundedKruskalBranchBackgroundAt,
    HasRegularKruskalBranchPerturbationAt, physicalOddHorizonGrowingBranch,
    growth]

def HasOddDipoleAngularModeAt
    (readout : OddDipoleGaugeRotationReadout) : Prop :=
  readout.dipoleAngularModeValue = 1

def HasNonstationaryDipoleGaugeRemovalAt
    (readout : OddDipoleGaugeRotationReadout) : Prop :=
  readout.nonstationaryDipoleFrequencyValue ≠ 0 /\
    0 < readout.removableGaugeAmplitudeValue /\
      readout.physicalNonstationaryDipoleAmplitudeValue = 0

def HasStationaryRotationalDipoleAt
    (readout : OddDipoleGaugeRotationReadout) : Prop :=
  readout.stationaryDipoleFrequencyValue = 0 /\
    0 < readout.stationaryRotationAmplitudeValue

def HasErasedStationaryRotationAt
    (readout : OddDipoleGaugeRotationReadout) : Prop :=
  readout.stationaryRotationAmplitudeValue = 0

def HasHigherStationaryOddModeAt
    (readout : OddDipoleGaugeRotationReadout) : Prop :=
  0 < readout.higherStationaryOddAmplitudeValue

noncomputable def oddDipoleWithoutGaugeRemoval :
    OddDipoleGaugeRotationReadout :=
  { physicalOddDipoleGaugeAndStationaryRotation with
    physicalNonstationaryDipoleAmplitudeValue := 1 }

theorem angular_momentum_one_does_not_remove_the_nonstationary_dipole :
    HasOddDipoleAngularModeAt oddDipoleWithoutGaugeRemoval /\
      ¬HasNonstationaryDipoleGaugeRemovalAt oddDipoleWithoutGaugeRemoval := by
  norm_num [HasOddDipoleAngularModeAt, HasNonstationaryDipoleGaugeRemovalAt,
    oddDipoleWithoutGaugeRemoval, physicalOddDipoleGaugeAndStationaryRotation]

theorem nonstationary_gauge_removal_does_not_erase_stationary_source_rotation :
    HasNonstationaryDipoleGaugeRemovalAt
        physicalOddDipoleGaugeAndStationaryRotation /\
      ¬HasErasedStationaryRotationAt
        physicalOddDipoleGaugeAndStationaryRotation := by
  norm_num [HasNonstationaryDipoleGaugeRemovalAt,
    HasErasedStationaryRotationAt,
    physicalOddDipoleGaugeAndStationaryRotation, Complex.ext_iff]

theorem stationary_dipole_rotation_does_not_supply_a_higher_stationary_mode :
    HasStationaryRotationalDipoleAt
        physicalOddDipoleGaugeAndStationaryRotation /\
      ¬HasHigherStationaryOddModeAt
        physicalOddDipoleGaugeAndStationaryRotation := by
  norm_num [HasStationaryRotationalDipoleAt, HasHigherStationaryOddModeAt,
    physicalOddDipoleGaugeAndStationaryRotation]

def HasNegativeFrequencyImaginaryPartAt
    (readout : DampedResonanceCompletenessReadout) : Prop :=
  readout.dampedFrequencyValue.im < 0

def HasOutgoingInfinityBoundaryAt
    (readout : DampedResonanceCompletenessReadout) : Prop :=
  0 < readout.outgoingInfinityAmplitudeValue

def HasIncomingHorizonBoundaryAt
    (readout : DampedResonanceCompletenessReadout) : Prop :=
  0 < readout.incomingHorizonAmplitudeValue

def HasLowerHalfPlaneResonancePoleAt
    (readout : DampedResonanceCompletenessReadout) : Prop :=
  0 < readout.lowerHalfPlanePoleCount

def HasUpperHalfPlanePoleFreedomAt
    (readout : DampedResonanceCompletenessReadout) : Prop :=
  readout.upperHalfPlanePoleCount = 0

def HasCompleteOddExpansionAt
    (readout : DampedResonanceCompletenessReadout) : Prop :=
  0 < readout.analyzedOddRealModeCount /\
    readout.analyzedOddRealModeCount = readout.totalOddRealModeCount

def HasCompleteEvenExpansionAt
    (readout : DampedResonanceCompletenessReadout) : Prop :=
  readout.analyzedEvenRealModeCount = readout.totalEvenRealModeCount

def HasNonlinearStabilityClaimAt
    (readout : DampedResonanceCompletenessReadout) : Prop :=
  readout.nonlinearDeviationMagnitudeValue <=
    readout.allowedNonlinearDeviationMagnitudeValue

noncomputable def dampingWithoutOutgoingInfinityBoundary :
    DampedResonanceCompletenessReadout :=
  { physicalDampedResonanceWithOpenEvenCompleteness with
    outgoingInfinityAmplitudeValue := 0 }

theorem negative_frequency_imaginary_part_does_not_impose_outgoing_radiation :
    HasNegativeFrequencyImaginaryPartAt
        dampingWithoutOutgoingInfinityBoundary /\
      ¬HasOutgoingInfinityBoundaryAt
        dampingWithoutOutgoingInfinityBoundary := by
  norm_num [HasNegativeFrequencyImaginaryPartAt,
    HasOutgoingInfinityBoundaryAt, dampingWithoutOutgoingInfinityBoundary,
    physicalDampedResonanceWithOpenEvenCompleteness]

noncomputable def outgoingInfinityWithoutIncomingHorizonBoundary :
    DampedResonanceCompletenessReadout :=
  { physicalDampedResonanceWithOpenEvenCompleteness with
    incomingHorizonAmplitudeValue := 0 }

theorem outgoing_infinity_radiation_does_not_impose_the_ingoing_horizon_branch :
    HasOutgoingInfinityBoundaryAt
        outgoingInfinityWithoutIncomingHorizonBoundary /\
      ¬HasIncomingHorizonBoundaryAt
        outgoingInfinityWithoutIncomingHorizonBoundary := by
  norm_num [HasOutgoingInfinityBoundaryAt, HasIncomingHorizonBoundaryAt,
    outgoingInfinityWithoutIncomingHorizonBoundary,
    physicalDampedResonanceWithOpenEvenCompleteness]

noncomputable def lowerResonanceWithUpperHalfPlanePole :
    DampedResonanceCompletenessReadout :=
  { physicalDampedResonanceWithOpenEvenCompleteness with
    upperHalfPlanePoleCount := 1 }

theorem a_lower_half_plane_resonance_does_not_exclude_upper_half_plane_poles :
    HasLowerHalfPlaneResonancePoleAt lowerResonanceWithUpperHalfPlanePole /\
      ¬HasUpperHalfPlanePoleFreedomAt lowerResonanceWithUpperHalfPlanePole := by
  norm_num [HasLowerHalfPlaneResonancePoleAt, HasUpperHalfPlanePoleFreedomAt,
    lowerResonanceWithUpperHalfPlanePole,
    physicalDampedResonanceWithOpenEvenCompleteness]

theorem odd_sturm_liouville_completeness_does_not_supply_even_completeness :
    HasCompleteOddExpansionAt
        physicalDampedResonanceWithOpenEvenCompleteness /\
      ¬HasCompleteEvenExpansionAt
        physicalDampedResonanceWithOpenEvenCompleteness := by
  norm_num [HasCompleteOddExpansionAt, HasCompleteEvenExpansionAt,
    physicalDampedResonanceWithOpenEvenCompleteness]

theorem a_damped_lower_half_plane_resonance_does_not_prove_nonlinear_stability :
    HasLowerHalfPlaneResonancePoleAt
        physicalDampedResonanceWithOpenEvenCompleteness /\
      ¬HasNonlinearStabilityClaimAt
        physicalDampedResonanceWithOpenEvenCompleteness := by
  norm_num [HasLowerHalfPlaneResonancePoleAt, HasNonlinearStabilityClaimAt,
    physicalDampedResonanceWithOpenEvenCompleteness]

structure ReducedEvenCompletenessModel where
  analyzedEvenModeCount : Nat
  nonGrowingAnalyzedModeCount : Nat
  totalEvenModeCount : Nat

def HasOnlyNonGrowingAnalyzedModesAt
    (model : ReducedEvenCompletenessModel) : Prop :=
  0 < model.analyzedEvenModeCount ∧
    model.nonGrowingAnalyzedModeCount = model.analyzedEvenModeCount

def HasCompleteEvenModeExpansionAt
    (model : ReducedEvenCompletenessModel) : Prop :=
  model.analyzedEvenModeCount = model.totalEvenModeCount

def nonGrowingModesWithoutEvenCompleteness :
    ReducedEvenCompletenessModel where
  analyzedEvenModeCount := 1
  nonGrowingAnalyzedModeCount := 1
  totalEvenModeCount := 2

theorem mode_by_mode_exclusion_does_not_supply_even_completeness :
    HasOnlyNonGrowingAnalyzedModesAt
        nonGrowingModesWithoutEvenCompleteness ∧
      ¬HasCompleteEvenModeExpansionAt
        nonGrowingModesWithoutEvenCompleteness := by
  norm_num [HasOnlyNonGrowingAnalyzedModesAt,
    HasCompleteEvenModeExpansionAt, nonGrowingModesWithoutEvenCompleteness]

structure ReducedWavePacketStabilityModel where
  regularPacketCount : Nat
  packetAmplitudeValue : Real
  allowedPacketAmplitudeValue : Real
  nonlinearDeviationValue : Real
  allowedNonlinearDeviationValue : Real

def HasRegularLinearWavePacketsAt
    (model : ReducedWavePacketStabilityModel) : Prop :=
  0 < model.regularPacketCount ∧
    |model.packetAmplitudeValue| ≤ model.allowedPacketAmplitudeValue

def HasNonlinearStabilityAt
    (model : ReducedWavePacketStabilityModel) : Prop :=
  |model.nonlinearDeviationValue| ≤ model.allowedNonlinearDeviationValue

def regularPacketsWithNonlinearDeparture :
    ReducedWavePacketStabilityModel where
  regularPacketCount := 1
  packetAmplitudeValue := 1
  allowedPacketAmplitudeValue := 1
  nonlinearDeviationValue := 2
  allowedNonlinearDeviationValue := 1

theorem regular_linear_wave_packets_do_not_prove_nonlinear_stability :
    HasRegularLinearWavePacketsAt regularPacketsWithNonlinearDeparture ∧
      ¬HasNonlinearStabilityAt regularPacketsWithNonlinearDeparture := by
  norm_num [HasRegularLinearWavePacketsAt, HasNonlinearStabilityAt,
    regularPacketsWithNonlinearDeparture]

noncomputable def vishveshwaraIncompleteEvenAndNonlinearScopeReadout :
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
  analyzedEvenModeCount :=
    nonGrowingModesWithoutEvenCompleteness.analyzedEvenModeCount
  evenGrowingModeCount := 0
  totalEvenModeCount :=
    nonGrowingModesWithoutEvenCompleteness.totalEvenModeCount
  regularPacketCount := regularPacketsWithNonlinearDeparture.regularPacketCount
  packetAmplitudeValue :=
    regularPacketsWithNonlinearDeparture.packetAmplitudeValue
  allowedPacketAmplitudeValue :=
    regularPacketsWithNonlinearDeparture.allowedPacketAmplitudeValue
  nonlinearDeviationValue :=
    regularPacketsWithNonlinearDeparture.nonlinearDeviationValue
  allowedNonlinearDeviationValue :=
    regularPacketsWithNonlinearDeparture.allowedNonlinearDeviationValue

/--
Vishveshwara's excluded analyzed modes and regular packets leave the even
initial-data expansion incomplete and do not control nonlinear departure.
-/
theorem vishveshwara_realizes_shared_linear_stability_scope_boundary :
    vishveshwaraIncompleteEvenAndNonlinearScopeReadout.HasOddAndEvenModeExclusionAt ∧
      HasOnlyNonGrowingAnalyzedModesAt
          nonGrowingModesWithoutEvenCompleteness ∧
        vishveshwaraIncompleteEvenAndNonlinearScopeReadout.HasRegularLinearPacketsAt ∧
          HasRegularLinearWavePacketsAt
            regularPacketsWithNonlinearDeparture ∧
            ¬vishveshwaraIncompleteEvenAndNonlinearScopeReadout.HasArbitraryInitialDataExpansionAt ∧
              ¬HasCompleteEvenModeExpansionAt
                nonGrowingModesWithoutEvenCompleteness ∧
                ¬vishveshwaraIncompleteEvenAndNonlinearScopeReadout.HasNonlinearStabilityAt ∧
                  ¬HasNonlinearStabilityAt
                    regularPacketsWithNonlinearDeparture := by
  refine ⟨?_,
    mode_by_mode_exclusion_does_not_supply_even_completeness.1,
    ?_,
    regular_linear_wave_packets_do_not_prove_nonlinear_stability.1,
    ?_,
    mode_by_mode_exclusion_does_not_supply_even_completeness.2,
    ?_,
    regular_linear_wave_packets_do_not_prove_nonlinear_stability.2⟩
  · norm_num [PhysicsLogic.Framework.SchwarzschildStabilityScopeBoundaryReadout.HasOddAndEvenModeExclusionAt,
      vishveshwaraIncompleteEvenAndNonlinearScopeReadout,
      nonGrowingModesWithoutEvenCompleteness]
  · norm_num [PhysicsLogic.Framework.SchwarzschildStabilityScopeBoundaryReadout.HasRegularLinearPacketsAt,
      vishveshwaraIncompleteEvenAndNonlinearScopeReadout,
      regularPacketsWithNonlinearDeparture]
  · norm_num [PhysicsLogic.Framework.SchwarzschildStabilityScopeBoundaryReadout.HasArbitraryInitialDataExpansionAt,
      vishveshwaraIncompleteEvenAndNonlinearScopeReadout,
      nonGrowingModesWithoutEvenCompleteness]
  · norm_num [PhysicsLogic.Framework.SchwarzschildStabilityScopeBoundaryReadout.HasNonlinearStabilityAt,
      vishveshwaraIncompleteEvenAndNonlinearScopeReadout,
      regularPacketsWithNonlinearDeparture]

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

theorem odd_higher_stability_retains_complete_selected_printed_master_equations
    (framework : Framework T)
    (result : framework.EstablishedOddHigherModeStability)
    (radius : Real)
    (exterior :
      2 * framework.schwarzschildMassValueAt framework.schwarzschildMetric <
        radius) :
    Countermodels.realizesPrintedOddMasterEquations
      (Countermodels.selectedPrintedOddMasterEquationModelAt
        framework radius) :=
  Countermodels.odd_higher_route_realizes_all_selected_printed_master_equations
    framework result radius exterior

end Framework

end PhysicsLogic.Papers.Vishveshwara1970
