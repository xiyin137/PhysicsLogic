import PhysicsLogic.Framework.MemoryKernelReduction
import PhysicsLogic.Framework.StochasticStatePrediction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Formal Logic of Zwanzig 1973

This module parses the complete argument of Zwanzig's original nonlinear
generalized-Langevin paper. It keeps the generalized-dynamics formulation,
energy-conservation observation, shifted quadratic bath, exact bath trajectory,
exact history equation, conditional canonical noise calculation, concrete
particle example, continuum-bath approximation, slow-system Markov limit, and
scope assessment as distinct proposition-valued stages.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace PhysicsLogic.Papers.Zwanzig1973

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

universe
  uSystem uBath uVariables uSystemComponent uBathComponent uDynamics
  uHamiltonian uCoupling uEquation uKernel uForce uDistribution uTimeScale
  uMatrix uTrajectory uTemperature uFrequency

inductive Regime where
  | generalizedDynamics
  | quadraticBathConstruction
  | bathTrajectory
  | exactBathElimination
  | canonicalNoise
  | particleHamiltonianExample
  | continuumBath
  | markovApproximation
  | scopeAssessment
deriving DecidableEq, Repr

inductive Theory where
  | generalizedHamiltonianDynamics
deriving DecidableEq, Repr

inductive World where
  | selectedSystemWithHeatBath
deriving DecidableEq, Repr

/-- Source-native derivation selected from Zwanzig's exact bath argument. -/
inductive ZwanzigExactMemoryDerivation where
  | shiftedQuadraticBathEliminationAndCanonicalNoise
deriving DecidableEq, Repr

structure ZwanzigTypes where
  System : Type uSystem
  Bath : Type uBath
  Variables : Type uVariables
  SystemComponent : Type uSystemComponent
  BathComponent : Type uBathComponent
  Dynamics : Type uDynamics
  Hamiltonian : Type uHamiltonian
  Coupling : Type uCoupling
  Equation : Type uEquation
  Kernel : Type uKernel
  Force : Type uForce
  Distribution : Type uDistribution
  TimeScale : Type uTimeScale
  Matrix : Type uMatrix
  Trajectory : Type uTrajectory
  Temperature : Type uTemperature
  Frequency : Type uFrequency

namespace OscillatorSpectrum

structure Data where
  modeCount : Nat
  frequency : Fin modeCount → Real
  coupling : Fin modeCount → Real

def PhysicalDomain (spectrum : Data) : Prop :=
  0 < spectrum.modeCount ∧ ∀ mode, 0 < spectrum.frequency mode

/-- Original equation (23), before replacing the finite bath by a continuum. -/
noncomputable def discreteKernel (spectrum : Data) (time : Real) : Real :=
  ∑ mode, (spectrum.coupling mode / spectrum.frequency mode) ^ 2 *
    Real.cos (spectrum.frequency mode * time)

def unitOscillator : Data where
  modeCount := 1
  frequency := fun _ => 1
  coupling := fun _ => 1

theorem unit_oscillator_kernel (time : Real) :
    discreteKernel unitOscillator time = Real.cos time := by
  simp [discreteKernel, unitOscillator]

end OscillatorSpectrum

namespace DebyeSpectrum

/-- Equation (25) as printed. The source leaves the cutoff endpoint unspecified. -/
noncomputable def printedDensity (cutoff frequency : Real) : Real :=
  if 0 ≤ frequency ∧ frequency ≤ cutoff then (3 / cutoff ^ 2) * frequency ^ 2 else 0

/-- A separately named normalized frequency law; it is not silently substituted into the paper. -/
noncomputable def normalizedDensity (cutoff frequency : Real) : Real :=
  if 0 ≤ frequency ∧ frequency ≤ cutoff then (3 / cutoff ^ 3) * frequency ^ 2 else 0

/-- Equation (28), with its continuous value at zero supplied explicitly. -/
noncomputable def printedKernel (cutoff coupling time : Real) : Real :=
  if time = 0 then 3 * coupling ^ 2 / cutoff
  else (3 * coupling ^ 2 / cutoff ^ 2) * Real.sin (cutoff * time) / time

/-- The continuum integrand after the omega-squared density cancels the coupling denominator. -/
noncomputable def printedContinuumIntegrand
    (cutoff coupling time frequency : Real) : Real :=
  (3 * coupling ^ 2 / cutoff ^ 2) * Real.cos (frequency * time)

/-- The friction coefficient printed in equation (29). -/
noncomputable def printedFriction (cutoff coupling : Real) : Real :=
  3 * Real.pi * coupling ^ 2 / (2 * cutoff ^ 2)

/-- The source's two-sided delta kernel acts on test functions, not pointwise functions. -/
noncomputable def deltaKernelAction (friction : Real) (test : Real → Real) : Real :=
  2 * friction * test 0

/-- The symmetric endpoint prescription used when (29) is inserted into the causal integral. -/
noncomputable def symmetricCausalEndpointAction
    (friction : Real) (history : Real → Real) : Real :=
  friction * history 0

theorem two_sided_delta_action_is_twice_the_symmetric_causal_action
    (friction : Real) (test : Real → Real) :
    deltaKernelAction friction test = 2 * symmetricCausalEndpointAction friction test := by
  unfold deltaKernelAction symmetricCausalEndpointAction
  ring

theorem printed_density_band_weight (cutoff : Real) (positive : 0 < cutoff) :
    intervalIntegral (printedDensity cutoff) 0 cutoff MeasureTheory.volume = cutoff := by
  have band : intervalIntegral (printedDensity cutoff) 0 cutoff MeasureTheory.volume =
      intervalIntegral (fun frequency : Real => (3 / cutoff ^ 2) * frequency ^ 2)
        0 cutoff MeasureTheory.volume := by
    apply intervalIntegral.integral_congr
    intro frequency h
    simp only [Set.uIcc_of_le positive.le, Set.mem_Icc] at h
    simp [printedDensity, h.1, h.2]
  rw [band, intervalIntegral.integral_const_mul (3 / cutoff ^ 2)
    (fun frequency : Real => frequency ^ 2), integral_pow]
  field_simp [ne_of_gt positive]
  ring

theorem normalized_density_band_weight (cutoff : Real) (positive : 0 < cutoff) :
    intervalIntegral (normalizedDensity cutoff) 0 cutoff MeasureTheory.volume = 1 := by
  have band : intervalIntegral (normalizedDensity cutoff) 0 cutoff MeasureTheory.volume =
      intervalIntegral (fun frequency : Real => (3 / cutoff ^ 3) * frequency ^ 2)
        0 cutoff MeasureTheory.volume := by
    apply intervalIntegral.integral_congr
    intro frequency h
    simp only [Set.uIcc_of_le positive.le, Set.mem_Icc] at h
    simp [normalizedDensity, h.1, h.2]
  rw [band, intervalIntegral.integral_const_mul (3 / cutoff ^ 3)
    (fun frequency : Real => frequency ^ 2), integral_pow]
  field_simp [ne_of_gt positive]
  ring

theorem printed_density_supplies_the_continuum_integrand
    (cutoff coupling time frequency : Real)
    (positive : 0 < frequency) (inBand : frequency ≤ cutoff) :
    coupling ^ 2 * printedDensity cutoff frequency / frequency ^ 2 *
      Real.cos (frequency * time) =
        printedContinuumIntegrand cutoff coupling time frequency := by
  have cutoffPositive : 0 < cutoff := lt_of_lt_of_le positive inBand
  simp only [printedDensity, positive.le, inBand, and_self, if_true,
    printedContinuumIntegrand]
  field_simp [ne_of_gt positive, ne_of_gt cutoffPositive]

theorem continuum_integral_gives_the_printed_kernel
    (cutoff coupling time : Real) (positive : 0 < cutoff) :
    intervalIntegral (printedContinuumIntegrand cutoff coupling time)
      0 cutoff MeasureTheory.volume = printedKernel cutoff coupling time := by
  by_cases zero : time = 0
  · subst time
    have integrand : printedContinuumIntegrand cutoff coupling 0 =
        fun _ : Real => 3 * coupling ^ 2 / cutoff ^ 2 := by
      funext frequency
      simp [printedContinuumIntegrand]
    rw [integrand, show printedKernel cutoff coupling 0 =
      3 * coupling ^ 2 / cutoff by simp [printedKernel]]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [ne_of_gt positive]
  · rw [printedKernel, if_neg zero]
    unfold printedContinuumIntegrand
    rw [intervalIntegral.integral_const_mul (3 * coupling ^ 2 / cutoff ^ 2)
      (fun frequency : Real => Real.cos (frequency * time)),
      intervalIntegral.integral_comp_mul_right Real.cos zero, integral_cos]
    simp [smul_eq_mul, div_eq_mul_inv]
    ring

theorem printed_density_is_not_automatically_normalized :
    intervalIntegral (printedDensity 2) 0 2 MeasureTheory.volume = 2 ∧
      ¬intervalIntegral (printedDensity 2) 0 2 MeasureTheory.volume = 1 ∧
        intervalIntegral (normalizedDensity 2) 0 2 MeasureTheory.volume = 1 := by
  rw [printed_density_band_weight 2 (by norm_num),
    normalized_density_band_weight 2 (by norm_num)]
  norm_num

end DebyeSpectrum

/-- Physical data and proposition-valued relations used by Zwanzig's paper. -/
structure PaperFramework (T : ZwanzigTypes) where
  system : T.System
  harmonicBath : T.Bath
  systemVariables : T.Variables
  bathVariables : T.Variables
  generalizedDynamics : T.Dynamics
  totalHamiltonian : T.Hamiltonian
  systemHamiltonian : T.Hamiltonian
  bathHamiltonian : T.Hamiltonian
  systemStructureMatrix : T.Matrix
  bathStructureMatrix : T.Matrix
  bathQuadraticMatrix : T.Matrix
  shiftedQuadraticCoupling : T.Coupling
  solvedBathTrajectory : T.Trajectory
  integratedBathTrajectory : T.Trajectory
  exactGeneralizedLangevinEquation : T.Equation
  localLangevinEquation : T.Equation
  frictionKernel : T.Kernel
  noiseSource : T.Force
  conditionalCanonicalDistribution : T.Distribution
  debyeFrequencyDistribution : T.Distribution
  selectedTemperature : T.Temperature
  debyeCutoffFrequency : T.Frequency
  bathCorrelationTime : T.TimeScale
  systemEvolutionTime : T.TimeScale

  validity : ValidityContext T.System Regime

  selectedSystemComponents : Finset T.SystemComponent
  selectedBathComponents : Finset T.BathComponent
  bathQuadraticMatrixValueAt :
    T.Matrix -> T.BathComponent -> T.BathComponent -> Real
  inverseBathQuadraticMatrixValueAt :
    T.Matrix -> T.BathComponent -> T.BathComponent -> Real
  bathStructureMatrixValueAt :
    T.Matrix -> T.BathComponent -> T.BathComponent -> Real
  bathPropagatorValueAt :
    T.Dynamics -> T.BathComponent -> T.BathComponent -> Real -> Real
  initialBathVariableValueAt : T.Variables -> T.BathComponent -> Real
  initialBathShiftValueAt : T.Coupling -> T.Variables -> T.BathComponent -> Real
  conditionalDisplacementMeanValueAt : T.Distribution -> T.BathComponent -> Real
  conditionalDisplacementCovarianceValueAt :
    T.Distribution -> T.BathComponent -> T.BathComponent -> Real
  systemVariableValueAt :
    T.Variables -> T.SystemComponent -> Real -> Real
  systemDriftValueAt :
    T.Dynamics -> T.SystemComponent -> Real -> Real
  systemStructureMatrixValueAt :
    T.Matrix -> T.SystemComponent -> T.SystemComponent -> Real -> Real
  couplingGradientValueAt :
    T.Coupling -> T.SystemComponent -> T.BathComponent -> Real -> Real
  frictionKernelValueAt :
    T.Kernel -> T.BathComponent -> T.BathComponent -> Real -> Real
  noiseSourceValueAt :
    T.Force -> T.BathComponent -> Real -> Real
  noiseMeanValueAt :
    T.Force -> T.Distribution -> T.BathComponent -> Real -> Real
  noiseCorrelationValueAt :
    T.Force -> T.Distribution -> T.BathComponent -> T.BathComponent ->
      Real -> Real -> Real
  temperatureValueAt : T.Temperature -> Real
  boltzmannConstantValue : Real

  selectedOscillatorSpectrum : OscillatorSpectrum.Data
  particleMassValue : Real
  particlePotentialValueAt : Real -> Real
  particleCoordinateValueAt : Real -> Real
  particleMomentumValueAt : Real -> Real
  particleNoiseValueAt : Real -> Real
  particleNoiseMeanValueAt : Real -> Real
  particleNoiseCorrelationValueAt : Real -> Real -> Real
  discreteParticleFrictionValueAt : Real -> Real
  continuumParticleFrictionValueAt : Real -> Real
  debyeFrequencyDensityValueAt : T.Distribution -> Real -> Real
  cutoffFrequencyValueAt : T.Frequency -> Real
  scaledOscillatorCouplingValue : Real
  localFrictionCoefficientValue : Real
  markovKernelTestActionValueAt : (Real -> Real) -> Real
  localParticleCoordinateValueAt : Real -> Real
  localParticleMomentumValueAt : Real -> Real
  localParticleNoiseValueAt : Real -> Real

  systemBathVariablesSeparatedAt :
    T.Variables -> T.Variables -> T.System -> T.Bath -> Regime -> Prop
  totalHamiltonianDecomposesAt :
    T.Hamiltonian -> T.Hamiltonian -> T.Hamiltonian -> T.System -> T.Bath ->
      Regime -> Prop
  systemStructureMatrixAntisymmetricAt :
    T.Matrix -> T.System -> Regime -> Prop
  bathStructureMatrixAntisymmetricAt : T.Matrix -> T.Bath -> Regime -> Prop
  systemStructureMayDependOnStateAt :
    T.Matrix -> T.Variables -> T.System -> Regime -> Prop
  bathStructureMatrixConstantAt : T.Matrix -> T.Bath -> Regime -> Prop
  generalizedEquationsSelectedAt :
    T.Dynamics -> T.Matrix -> T.Matrix -> T.Hamiltonian -> T.System -> T.Bath ->
      Regime -> Prop
  totalHamiltonianConservationCalculatedAt :
    T.Dynamics -> T.Hamiltonian -> T.System -> T.Bath -> Regime -> Prop
  totalHamiltonianConservedAt :
    T.Hamiltonian -> T.Dynamics -> T.System -> T.Bath -> Regime -> Prop
  hamiltonianDynamicsEmbeddedAt :
    T.Dynamics -> T.System -> Regime -> Prop
  generalizedDynamicsMoreGeneralThanCanonicalHamiltonianAt :
    T.Dynamics -> T.System -> Regime -> Prop

  variablesSelectedAt : T.Variables -> T.System -> Regime -> Prop
  generalizedDynamicsDescribesAt :
    T.Dynamics -> T.System -> T.Bath -> Regime -> Prop
  systemHamiltonianArbitrarilyNonlinearAt :
    T.Hamiltonian -> T.System -> Regime -> Prop
  bathHamiltonianIsHarmonicAt :
    T.Hamiltonian -> T.Bath -> Regime -> Prop
  bathQuadraticMatrixSymmetricAt : T.Matrix -> T.Bath -> Regime -> Prop
  bathQuadraticMatrixNonsingularAt : T.Matrix -> T.Bath -> Regime -> Prop
  bathShiftFunctionArbitraryAt :
    T.Coupling -> T.Variables -> T.Bath -> Regime -> Prop
  bathHamiltonianIsShiftedQuadraticAt :
    T.Hamiltonian -> T.Matrix -> T.Coupling -> T.System -> T.Bath ->
      Regime -> Prop
  shiftedQuadraticCouplingSelectedAt :
    T.Coupling -> T.System -> T.Bath -> Regime -> Prop
  bathEquationLinearityCalculatedAt :
    T.Dynamics -> T.Hamiltonian -> T.Coupling -> T.Bath -> Regime -> Prop
  bathEquationIsLinearAt :
    T.Dynamics -> T.Bath -> T.Coupling -> Regime -> Prop

  systemHistoryTreatedAsKnownAt :
    T.Variables -> T.System -> Regime -> Prop
  linearBathTrajectorySolvedAt :
    T.Trajectory -> T.Dynamics -> T.Bath -> T.Coupling -> T.System ->
      Regime -> Prop
  bathTrajectoryCalculatedAt :
    T.Dynamics -> T.Bath -> T.Coupling -> T.System -> Regime -> Prop
  integrationByPartsTrajectoryCalculatedAt :
    T.Trajectory -> T.Trajectory -> T.System -> T.Bath -> Regime -> Prop
  integratedTrajectorySeparatesInitialBathAndSystemHistoryAt :
    T.Trajectory -> T.Variables -> T.System -> T.Bath -> Regime -> Prop

  harmonicEliminationRouteAppliesAt :
    T.System -> T.Bath -> Regime -> Prop
  exactEliminationScopeQualifiedAt : T.System -> T.Bath -> Regime -> Prop
  systemDriftAndCouplingGradientDefinedAt :
    T.Dynamics -> T.Coupling -> T.System -> Regime -> Prop
  systemEquationRewrittenAt :
    T.Dynamics -> T.Coupling -> T.System -> T.Bath -> Regime -> Prop
  bathTrajectorySubstitutedAt :
    T.Bath -> T.System -> T.Equation -> Regime -> Prop
  historyIntegralCalculatedAt :
    T.Equation -> T.Kernel -> T.System -> T.Bath -> Regime -> Prop
  noiseSourceDefinedFromInitialBathAt :
    T.Force -> T.Trajectory -> T.System -> T.Bath -> Regime -> Prop
  exactEliminationCalculatedAt :
    T.Variables -> T.Dynamics -> T.Equation -> T.Kernel -> T.Force ->
      T.System -> T.Bath -> Regime -> Prop
  exactEquationHoldsForVariablesAt :
    T.Equation -> T.Variables -> T.System -> Regime -> Prop
  memoryKernelRepresentsBathHistoryAt :
    T.Kernel -> T.Equation -> T.Bath -> T.System -> Regime -> Prop
  noiseDependsOnlyOnInitialBathAt :
    T.Force -> T.Variables -> T.System -> T.Bath -> Regime -> Prop

  conditionalCanonicalDistributionSelectedAt :
    T.Distribution -> T.Bath -> T.System -> Regime -> Prop
  initialSystemStateHeldFixedAt : T.Variables -> T.System -> Regime -> Prop
  canonicalDistributionUsesBathHamiltonianAt :
    T.Distribution -> T.Hamiltonian -> T.Temperature -> T.Bath -> T.System ->
      Regime -> Prop
  canonicalBathMeanCalculatedAt :
    T.Distribution -> T.Coupling -> T.Bath -> T.System -> Regime -> Prop
  canonicalBathCovarianceCalculatedAt :
    T.Distribution -> T.Matrix -> T.Temperature -> T.Bath -> T.System ->
      Regime -> Prop
  noiseIsGaussianAt : T.Force -> T.Distribution -> T.System -> Regime -> Prop
  noiseHasZeroMeanAt : T.Force -> T.Distribution -> T.System -> Regime -> Prop
  covarianceMatrixIdentityCalculatedAt :
    T.Matrix -> T.Dynamics -> T.Bath -> Regime -> Prop
  noiseCorrelationCalculatedAt :
    T.Force -> T.Kernel -> T.System -> T.Bath -> Regime -> Prop
  noiseCorrelationEqualsTemperatureKernelAt :
    T.Force -> T.Kernel -> T.System -> T.Bath -> Regime -> Prop
  noiseKernelRelationIdentifiedAsFluctuationDissipationAt :
    T.Force -> T.Kernel -> T.System -> Regime -> Prop

  particleInPotentialAt : T.System -> Regime -> Prop
  coordinateMomentumVariablesAt : T.Variables -> T.System -> Regime -> Prop
  kineticPlusPotentialHamiltonianAt :
    T.Hamiltonian -> T.System -> Regime -> Prop
  oscillatorBathCoordinatesAndFrequenciesAt : T.Bath -> Regime -> Prop
  oscillatorBathHasUnitMassesAt : T.Bath -> Regime -> Prop
  coordinateLinearOscillatorCouplingAt :
    T.Coupling -> T.System -> T.Bath -> Regime -> Prop
  particleCouplingShiftLinearInCoordinateAt :
    T.Coupling -> T.Variables -> T.System -> Regime -> Prop
  directHamiltonianDerivationAvailableAt :
    T.System -> T.Bath -> Regime -> Prop
  particleExactEquationCalculatedAt :
    T.Equation -> T.Variables -> T.System -> T.Bath -> Regime -> Prop
  discreteFrictionKernelCalculatedAt :
    T.Kernel -> T.Bath -> T.Coupling -> T.System -> Regime -> Prop
  frictionLinearInSystemMomentumAt :
    T.Kernel -> T.Variables -> T.System -> Regime -> Prop
  particleForceArbitrarilyNonlinearAt :
    T.Hamiltonian -> T.Equation -> T.System -> Regime -> Prop
  particleExactEquationIsNonMarkovianAt :
    T.Equation -> T.Kernel -> T.System -> Regime -> Prop
  particleNoiseMemoryRelationAt :
    T.Force -> T.Kernel -> T.System -> T.Bath -> Regime -> Prop

  manyBathOscillatorsAt : T.Bath -> T.System -> Regime -> Prop
  continuumBathApproximationAt :
    T.Bath -> T.Distribution -> T.System -> Regime -> Prop
  frequencyDistributionTreatedContinuouslyAt :
    T.Distribution -> T.Bath -> T.System -> Regime -> Prop
  debyeFrequencyDistributionSelectedAt :
    T.Distribution -> T.Bath -> T.System -> Regime -> Prop
  debyeCutoffSelectedAt :
    T.Frequency -> T.Distribution -> T.Bath -> Regime -> Prop
  oscillatorSumReplacedByContinuumIntegralAt :
    T.Distribution -> T.Bath -> T.System -> Regime -> Prop
  couplingScalingSelectedAt :
    T.Coupling -> T.Bath -> T.System -> Regime -> Prop
  equalScaledOscillatorCouplingsAt :
    T.Coupling -> T.Bath -> T.System -> Regime -> Prop
  sincFrictionKernelCalculatedAt :
    T.Kernel -> T.Distribution -> T.Coupling -> T.System -> Regime -> Prop
  continuumRemovesLongRecurrencesAt :
    T.Distribution -> T.Bath -> T.System -> Regime -> Prop
  continuumLimitIsApproximationAt :
    T.Distribution -> T.System -> Regime -> Prop

  systemSlowerThanBathAt :
    T.TimeScale -> T.TimeScale -> T.System -> Regime -> Prop
  timeScaleSeparatedAt :
    T.Kernel -> T.Variables -> T.System -> Regime -> Prop
  deltaKernelApproximationCalculatedAt :
    T.Kernel -> T.System -> Regime -> Prop
  localEquationHoldsForVariablesAt :
    T.Equation -> T.Variables -> T.System -> Regime -> Prop
  localApproximationQualifiedAt :
    T.Equation -> T.System -> Regime -> Prop
  markovEquationIsApproximateAt : T.Equation -> T.System -> Regime -> Prop
  localEquationRetainsNonlinearForceAt :
    T.Equation -> T.Hamiltonian -> T.System -> Regime -> Prop

  exactEquationNotRestrictedToNearEquilibriumAt :
    T.Equation -> T.System -> Regime -> Prop
  exactEquationRequiresSpecialBathAndCouplingAt :
    T.Equation -> T.Bath -> T.Coupling -> T.System -> Regime -> Prop
  moriSchemeCharacterizedAsLinearizedNearEquilibriumAt :
    T.System -> Regime -> Prop
  furtherQuarticPotentialCaseDeferredAt : T.System -> Regime -> Prop

  theoryUsesSystem : Theory -> T.System -> Prop
  systemRepresentsWorld : T.System -> World -> Prop

namespace PaperFramework

variable {T : ZwanzigTypes}

/-- The symmetric nonsingular K and constant antisymmetric B of (3)-(6). -/
def SelectedBathMatrixDomainAt (paper : PaperFramework T) : Prop := by
  classical
  exact ∀ row ∈ paper.selectedBathComponents, ∀ column ∈ paper.selectedBathComponents,
    paper.bathQuadraticMatrixValueAt paper.bathQuadraticMatrix row column =
      paper.bathQuadraticMatrixValueAt paper.bathQuadraticMatrix column row ∧
    paper.bathStructureMatrixValueAt paper.bathStructureMatrix row column =
      -paper.bathStructureMatrixValueAt paper.bathStructureMatrix column row ∧
    (Finset.sum paper.selectedBathComponents fun middle =>
      paper.bathQuadraticMatrixValueAt paper.bathQuadraticMatrix row middle *
        paper.inverseBathQuadraticMatrixValueAt paper.bathQuadraticMatrix middle column) =
        (if row = column then 1 else 0) ∧
    (Finset.sum paper.selectedBathComponents fun middle =>
      paper.inverseBathQuadraticMatrixValueAt paper.bathQuadraticMatrix row middle *
        paper.bathQuadraticMatrixValueAt paper.bathQuadraticMatrix middle column) =
        (if row = column then 1 else 0)

/-- Normalizability of the finite canonical Gaussian requires positive bath energy. -/
def PositiveCanonicalBathQuadraticFormAt (paper : PaperFramework T) : Prop :=
  ∀ displacement : T.BathComponent → Real,
    (∃ component ∈ paper.selectedBathComponents, displacement component ≠ 0) →
      0 < Finset.sum paper.selectedBathComponents (fun row =>
        Finset.sum paper.selectedBathComponents fun column =>
          displacement row *
            paper.bathQuadraticMatrixValueAt paper.bathQuadraticMatrix row column *
              displacement column)

/--
The exact vector equation has nonempty retained system and bath component
families. This prevents the finite matrix products below from becoming
vacuous on an empty selected domain.
-/
def SelectedExactMemoryFormulaDomainAt (paper : PaperFramework T) : Prop :=
  paper.selectedSystemComponents.Nonempty ∧
    paper.selectedBathComponents.Nonempty ∧ paper.SelectedBathMatrixDomainAt

/--
The conditional-canonical formula additionally keeps positive thermal scales
and the positive quadratic bath energy needed for a normalizable law explicit.
-/
def ConditionalNoiseFormulaDomainAt (paper : PaperFramework T) : Prop :=
  paper.SelectedExactMemoryFormulaDomainAt ∧
    0 < paper.boltzmannConstantValue ∧
      0 < paper.temperatureValueAt paper.selectedTemperature ∧
        paper.PositiveCanonicalBathQuadraticFormAt

/-- The initial-value characterization of exp(t B K) in equations (6)-(8). -/
def EquationSixHomogeneousBathPropagatorFormulaAt (paper : PaperFramework T) : Prop := by
  classical
  exact ∀ row ∈ paper.selectedBathComponents, ∀ column ∈ paper.selectedBathComponents,
    paper.bathPropagatorValueAt paper.generalizedDynamics row column 0 =
      (if row = column then 1 else 0) ∧
    ∀ time, HasDerivAt
      (paper.bathPropagatorValueAt paper.generalizedDynamics row column)
      (Finset.sum paper.selectedBathComponents fun left =>
        paper.bathStructureMatrixValueAt paper.bathStructureMatrix row left *
          Finset.sum paper.selectedBathComponents fun right =>
            paper.bathQuadraticMatrixValueAt paper.bathQuadraticMatrix left right *
              paper.bathPropagatorValueAt paper.generalizedDynamics right column time) time

/-- Equation (14): the force is fixed by the shifted initial bath coordinates. -/
def EquationFourteenInitialBathForceFormulaAt (paper : PaperFramework T) : Prop :=
  ∀ row time, paper.noiseSourceValueAt paper.noiseSource row time =
    -(Finset.sum paper.selectedBathComponents fun left =>
      paper.bathQuadraticMatrixValueAt paper.bathQuadraticMatrix row left *
        Finset.sum paper.selectedBathComponents fun right =>
          paper.bathPropagatorValueAt paper.generalizedDynamics left right time *
            (paper.initialBathVariableValueAt paper.bathVariables right -
              paper.initialBathShiftValueAt paper.shiftedQuadraticCoupling
                paper.systemVariables right))

/-- Equation (16), with X(0) fixed: centered displacement and covariance k T K^{-1}. -/
def EquationSixteenConditionalBathFormulaAt (paper : PaperFramework T) : Prop :=
  (∀ component,
    paper.conditionalDisplacementMeanValueAt paper.conditionalCanonicalDistribution component = 0) ∧
  ∀ row column,
    paper.conditionalDisplacementCovarianceValueAt paper.conditionalCanonicalDistribution
        row column = paper.boltzmannConstantValue *
      paper.temperatureValueAt paper.selectedTemperature *
        paper.inverseBathQuadraticMatrixValueAt paper.bathQuadraticMatrix row column

/-- The memory matrix in (17) is K exp(t B K), not an independently chosen kernel. -/
def EquationSeventeenMemoryKernelDefinitionAt (paper : PaperFramework T) : Prop :=
  ∀ row column time,
    paper.frictionKernelValueAt paper.frictionKernel row column time =
      Finset.sum paper.selectedBathComponents fun middle =>
        paper.bathQuadraticMatrixValueAt paper.bathQuadraticMatrix row middle *
          paper.bathPropagatorValueAt paper.generalizedDynamics middle column time

/-- Equation (18) is the matrix identity that transports the canonical covariance. -/
def EquationEighteenBathCovarianceIdentityAt (paper : PaperFramework T) : Prop :=
  ∀ row column time,
    (Finset.sum paper.selectedBathComponents fun middle =>
      paper.inverseBathQuadraticMatrixValueAt paper.bathQuadraticMatrix row middle *
        paper.bathPropagatorValueAt paper.generalizedDynamics column middle time) =
    Finset.sum paper.selectedBathComponents fun middle =>
      paper.bathPropagatorValueAt paper.generalizedDynamics row middle (-time) *
        paper.inverseBathQuadraticMatrixValueAt paper.bathQuadraticMatrix middle column

/-- Time derivative of one selected system-history component. -/
noncomputable def systemVelocityValueAt
    (paper : PaperFramework T) (component : T.SystemComponent)
    (time : Real) : Real :=
  deriv
    (fun time' =>
      paper.systemVariableValueAt paper.systemVariables component time')
    time

/--
The component integrand in Zwanzig's equation (19):
A(X_t) W(X_t) L(t') W(X_{t-t'})^T dX_{t-t'}/dt.
-/
noncomputable def equationNineteenHistoryIntegrandValueAt
    (paper : PaperFramework T) (row : T.SystemComponent)
    (time lag : Real) : Real :=
  Finset.sum paper.selectedSystemComponents fun systemLeft =>
    paper.systemStructureMatrixValueAt paper.systemStructureMatrix row
        systemLeft time *
      Finset.sum paper.selectedBathComponents fun bathLeft =>
        paper.couplingGradientValueAt paper.shiftedQuadraticCoupling
            systemLeft bathLeft time *
          Finset.sum paper.selectedBathComponents fun bathRight =>
            paper.frictionKernelValueAt paper.frictionKernel bathLeft
                bathRight lag *
              Finset.sum paper.selectedSystemComponents fun systemRight =>
                paper.couplingGradientValueAt paper.shiftedQuadraticCoupling
                    systemRight bathRight (time - lag) *
                  paper.systemVelocityValueAt systemRight (time - lag)

/--
The causal history integral in equation (19). Its interval-integrability
premise is retained separately below.
-/
noncomputable def equationNineteenHistoryMemoryValueAt
    (paper : PaperFramework T) (row : T.SystemComponent)
    (time : Real) : Real :=
  intervalIntegral
    (paper.equationNineteenHistoryIntegrandValueAt row time)
    0 time MeasureTheory.volume

/-- The A(X_t) W(X_t) F(t) noise term in equation (19). -/
noncomputable def equationNineteenNoiseActionValueAt
    (paper : PaperFramework T) (row : T.SystemComponent)
    (time : Real) : Real :=
  Finset.sum paper.selectedSystemComponents fun systemColumn =>
    paper.systemStructureMatrixValueAt paper.systemStructureMatrix row
        systemColumn time *
      Finset.sum paper.selectedBathComponents fun bathComponent =>
        paper.couplingGradientValueAt paper.shiftedQuadraticCoupling
            systemColumn bathComponent time *
          paper.noiseSourceValueAt paper.noiseSource bathComponent time

/--
Imported analysis needed for the literal history equation: the selected
history is differentiable and each causal memory integrand is interval
integrable on its source range.
-/
def EquationNineteenRegularityAt (paper : PaperFramework T) : Prop :=
  (forall component time,
    DifferentiableAt Real
      (fun time' =>
        paper.systemVariableValueAt paper.systemVariables component time')
      time) ∧
    forall row time,
      0 <= time ->
        IntervalIntegrable
          (paper.equationNineteenHistoryIntegrandValueAt row time)
          MeasureTheory.volume 0 time

/--
Original journal p. 218, equation (19): after eliminating the shifted
quadratic bath, the selected system history obeys an exact nonlinear
generalized Langevin equation with causal memory and initial-data noise.
-/
def EquationNineteenExactGeneralizedLangevinFormulaAt
    (paper : PaperFramework T) : Prop :=
  paper.SelectedExactMemoryFormulaDomainAt ∧
    paper.EquationNineteenRegularityAt ∧
      paper.EquationSixHomogeneousBathPropagatorFormulaAt ∧
        paper.EquationFourteenInitialBathForceFormulaAt ∧
          paper.EquationSeventeenMemoryKernelDefinitionAt ∧
      forall row time,
        0 <= time ->
          paper.systemVelocityValueAt row time =
            paper.systemDriftValueAt paper.generalizedDynamics row time +
              paper.equationNineteenHistoryMemoryValueAt row time +
                paper.equationNineteenNoiseActionValueAt row time

/--
Original journal p. 218, equation (17): under the conditional canonical bath
law, the noise has zero mean and its two-time covariance is k T L(t-t').
-/
def EquationSeventeenConditionalNoiseFormulaAt
    (paper : PaperFramework T) : Prop :=
  paper.ConditionalNoiseFormulaDomainAt ∧
    paper.EquationSixteenConditionalBathFormulaAt ∧
      paper.EquationEighteenBathCovarianceIdentityAt ∧
    (forall bathComponent time,
      paper.noiseMeanValueAt paper.noiseSource
          paper.conditionalCanonicalDistribution bathComponent time = 0) ∧
      forall row column firstTime secondTime,
        paper.noiseCorrelationValueAt paper.noiseSource
            paper.conditionalCanonicalDistribution row column firstTime
            secondTime =
          paper.boltzmannConstantValue *
            paper.temperatureValueAt paper.selectedTemperature *
              paper.frictionKernelValueAt paper.frictionKernel row column
                (firstTime - secondTime)

/-- Equations (17) and (19) retained together at the exact-memory boundary. -/
def EquationsSeventeenAndNineteenFormulaAt
    (paper : PaperFramework T) : Prop :=
  paper.EquationSeventeenConditionalNoiseFormulaAt ∧
    paper.EquationNineteenExactGeneralizedLangevinFormulaAt

/-! ## Generalized dynamics and the shifted quadratic bath -/

def GeneralizedDynamicsSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .generalizedDynamics ∧
    paper.systemBathVariablesSeparatedAt paper.systemVariables
        paper.bathVariables paper.system paper.harmonicBath
        .generalizedDynamics ∧
      paper.totalHamiltonianDecomposesAt paper.totalHamiltonian
          paper.systemHamiltonian paper.bathHamiltonian paper.system
          paper.harmonicBath .generalizedDynamics ∧
        paper.systemStructureMatrixAntisymmetricAt
            paper.systemStructureMatrix paper.system .generalizedDynamics ∧
          paper.bathStructureMatrixAntisymmetricAt paper.bathStructureMatrix
              paper.harmonicBath .generalizedDynamics ∧
            paper.systemStructureMayDependOnStateAt
                paper.systemStructureMatrix paper.systemVariables paper.system
                .generalizedDynamics ∧
              paper.bathStructureMatrixConstantAt paper.bathStructureMatrix
                  paper.harmonicBath .generalizedDynamics ∧
                paper.generalizedEquationsSelectedAt paper.generalizedDynamics
                    paper.systemStructureMatrix paper.bathStructureMatrix
                    paper.totalHamiltonian paper.system paper.harmonicBath
                    .generalizedDynamics

def ConservationResult (paper : PaperFramework T) : Prop :=
  paper.totalHamiltonianConservationCalculatedAt paper.generalizedDynamics
      paper.totalHamiltonian paper.system paper.harmonicBath
      .generalizedDynamics ∧
    paper.totalHamiltonianConservedAt paper.totalHamiltonian
      paper.generalizedDynamics paper.system paper.harmonicBath
      .generalizedDynamics

def ConservationCalculation (paper : PaperFramework T) : Prop :=
  paper.GeneralizedDynamicsSetup -> paper.ConservationResult

def HamiltonianEmbeddingResult (paper : PaperFramework T) : Prop :=
  paper.hamiltonianDynamicsEmbeddedAt paper.generalizedDynamics paper.system
      .generalizedDynamics ∧
    paper.generalizedDynamicsMoreGeneralThanCanonicalHamiltonianAt
      paper.generalizedDynamics paper.system .generalizedDynamics

def HamiltonianEmbeddingAssessment (paper : PaperFramework T) : Prop :=
  paper.GeneralizedDynamicsSetup -> paper.HamiltonianEmbeddingResult

def EstablishedGeneralizedDynamics (paper : PaperFramework T) : Prop :=
  paper.GeneralizedDynamicsSetup ∧
    paper.ConservationResult ∧
      paper.HamiltonianEmbeddingResult

theorem antisymmetric_generalized_dynamics_conserves_total_hamiltonian
    (paper : PaperFramework T)
    (setup : paper.GeneralizedDynamicsSetup)
    (conservation : paper.ConservationCalculation)
    (embedding : paper.HamiltonianEmbeddingAssessment) :
    paper.EstablishedGeneralizedDynamics :=
  ⟨setup, conservation setup, embedding setup⟩

def QuadraticBathLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .quadraticBathConstruction ∧
    paper.generalizedDynamicsDescribesAt paper.generalizedDynamics
        paper.system paper.harmonicBath .quadraticBathConstruction ∧
      paper.systemHamiltonianArbitrarilyNonlinearAt paper.systemHamiltonian
          paper.system .quadraticBathConstruction ∧
        paper.bathHamiltonianIsHarmonicAt paper.bathHamiltonian
            paper.harmonicBath .quadraticBathConstruction ∧
          paper.bathQuadraticMatrixSymmetricAt paper.bathQuadraticMatrix
              paper.harmonicBath .quadraticBathConstruction ∧
            paper.bathQuadraticMatrixNonsingularAt paper.bathQuadraticMatrix
                paper.harmonicBath .quadraticBathConstruction ∧
              paper.bathShiftFunctionArbitraryAt
                  paper.shiftedQuadraticCoupling paper.systemVariables
                  paper.harmonicBath .quadraticBathConstruction ∧
                paper.bathHamiltonianIsShiftedQuadraticAt
                    paper.bathHamiltonian paper.bathQuadraticMatrix
                    paper.shiftedQuadraticCoupling paper.system
                    paper.harmonicBath .quadraticBathConstruction ∧
                  paper.shiftedQuadraticCouplingSelectedAt
                      paper.shiftedQuadraticCoupling paper.system
                      paper.harmonicBath .quadraticBathConstruction ∧
                    paper.SelectedBathMatrixDomainAt

def QuadraticBathSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedGeneralizedDynamics ∧ paper.QuadraticBathLocalSetup

def BathLinearityResult (paper : PaperFramework T) : Prop :=
  paper.bathEquationLinearityCalculatedAt paper.generalizedDynamics
      paper.bathHamiltonian paper.shiftedQuadraticCoupling paper.harmonicBath
      .quadraticBathConstruction ∧
    paper.bathEquationIsLinearAt paper.generalizedDynamics paper.harmonicBath
      paper.shiftedQuadraticCoupling .quadraticBathConstruction

def BathLinearityCalculation (paper : PaperFramework T) : Prop :=
  paper.QuadraticBathSetup -> paper.BathLinearityResult

def EstablishedQuadraticBath (paper : PaperFramework T) : Prop :=
  paper.QuadraticBathSetup ∧
    paper.BathLinearityResult

theorem shifted_quadratic_bath_makes_bath_dynamics_linear
    (paper : PaperFramework T)
    (setup : paper.QuadraticBathSetup)
    (calculation : paper.BathLinearityCalculation) :
    paper.EstablishedQuadraticBath :=
  ⟨setup, calculation setup⟩

/-! ## Exact solution and elimination -/

def BathTrajectoryLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .bathTrajectory ∧
    paper.systemHistoryTreatedAsKnownAt paper.systemVariables paper.system
      .bathTrajectory

def BathTrajectorySetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedQuadraticBath ∧ paper.BathTrajectoryLocalSetup

def BathTrajectoryResult (paper : PaperFramework T) : Prop :=
  paper.linearBathTrajectorySolvedAt paper.solvedBathTrajectory
      paper.generalizedDynamics paper.harmonicBath
      paper.shiftedQuadraticCoupling paper.system .bathTrajectory ∧
    paper.bathTrajectoryCalculatedAt paper.generalizedDynamics
        paper.harmonicBath paper.shiftedQuadraticCoupling paper.system
        .bathTrajectory ∧
      paper.integrationByPartsTrajectoryCalculatedAt
          paper.solvedBathTrajectory paper.integratedBathTrajectory
          paper.system paper.harmonicBath .bathTrajectory ∧
        paper.integratedTrajectorySeparatesInitialBathAndSystemHistoryAt
          paper.integratedBathTrajectory paper.systemVariables paper.system
          paper.harmonicBath .bathTrajectory

def BathTrajectoryCalculation (paper : PaperFramework T) : Prop :=
  paper.BathTrajectorySetup -> paper.BathTrajectoryResult

def EstablishedBathTrajectory (paper : PaperFramework T) : Prop :=
  paper.BathTrajectorySetup ∧
    paper.BathTrajectoryResult

theorem solving_and_integrating_the_linear_bath_yields_history_trajectory
    (paper : PaperFramework T)
    (setup : paper.BathTrajectorySetup)
    (calculation : paper.BathTrajectoryCalculation) :
    paper.EstablishedBathTrajectory :=
  ⟨setup, calculation setup⟩

def ExactEliminationLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .exactBathElimination ∧
    paper.variablesSelectedAt paper.systemVariables paper.system
        .exactBathElimination ∧
      paper.generalizedDynamicsDescribesAt paper.generalizedDynamics
          paper.system paper.harmonicBath .exactBathElimination ∧
        paper.harmonicEliminationRouteAppliesAt paper.system
            paper.harmonicBath .exactBathElimination ∧
          paper.exactEliminationScopeQualifiedAt paper.system
              paper.harmonicBath .exactBathElimination ∧
            paper.systemDriftAndCouplingGradientDefinedAt
                paper.generalizedDynamics paper.shiftedQuadraticCoupling
                paper.system .exactBathElimination ∧
              paper.systemEquationRewrittenAt paper.generalizedDynamics
                paper.shiftedQuadraticCoupling paper.system
                paper.harmonicBath .exactBathElimination

def ExactEliminationSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedBathTrajectory ∧ paper.ExactEliminationLocalSetup

def ExactEliminationResult (paper : PaperFramework T) : Prop :=
  paper.bathTrajectorySubstitutedAt paper.harmonicBath paper.system
      paper.exactGeneralizedLangevinEquation .exactBathElimination ∧
    paper.historyIntegralCalculatedAt paper.exactGeneralizedLangevinEquation
        paper.frictionKernel paper.system paper.harmonicBath
        .exactBathElimination ∧
      paper.noiseSourceDefinedFromInitialBathAt paper.noiseSource
          paper.integratedBathTrajectory paper.system paper.harmonicBath
          .exactBathElimination ∧
        paper.exactEliminationCalculatedAt paper.systemVariables
            paper.generalizedDynamics paper.exactGeneralizedLangevinEquation
            paper.frictionKernel paper.noiseSource paper.system
            paper.harmonicBath .exactBathElimination ∧
          paper.exactEquationHoldsForVariablesAt
              paper.exactGeneralizedLangevinEquation paper.systemVariables
              paper.system .exactBathElimination ∧
            paper.memoryKernelRepresentsBathHistoryAt paper.frictionKernel
                paper.exactGeneralizedLangevinEquation paper.harmonicBath
                paper.system .exactBathElimination ∧
              paper.noiseDependsOnlyOnInitialBathAt paper.noiseSource
                paper.systemVariables paper.system paper.harmonicBath
                .exactBathElimination ∧
                paper.EquationNineteenExactGeneralizedLangevinFormulaAt

def ExactEliminationCalculation (paper : PaperFramework T) : Prop :=
  paper.ExactEliminationSetup -> paper.ExactEliminationResult

def EstablishedExactElimination (paper : PaperFramework T) : Prop :=
  paper.ExactEliminationSetup ∧
    paper.ExactEliminationResult

theorem solving_and_substituting_the_harmonic_bath_yields_exact_memory_dynamics
    (paper : PaperFramework T)
    (setup : paper.ExactEliminationSetup)
    (calculation : paper.ExactEliminationCalculation) :
    paper.EstablishedExactElimination :=
  ⟨setup, calculation setup⟩

/--
The exact bath-elimination result keeps equation (19) as a value-level
history equation before any conditional-canonical noise statistics are added.
-/
theorem established_exact_elimination_retains_equation_nineteen
    (paper : PaperFramework T)
    (result : paper.EstablishedExactElimination) :
    paper.EquationNineteenExactGeneralizedLangevinFormulaAt := by
  rcases result with
    ⟨_setup,
      ⟨_substituted, _historyIntegral, _noiseDefinition, _reduction,
        _exactEquation, _memory, _initialData, equationNineteen⟩⟩
  exact equationNineteen

/-! ## Conditional canonical noise -/

def CanonicalNoiseLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .canonicalNoise ∧
    paper.conditionalCanonicalDistributionSelectedAt
        paper.conditionalCanonicalDistribution paper.harmonicBath paper.system
        .canonicalNoise ∧
      paper.initialSystemStateHeldFixedAt paper.systemVariables paper.system
          .canonicalNoise ∧
        paper.canonicalDistributionUsesBathHamiltonianAt
          paper.conditionalCanonicalDistribution paper.bathHamiltonian
          paper.selectedTemperature paper.harmonicBath paper.system
          .canonicalNoise ∧
          paper.ConditionalNoiseFormulaDomainAt

def CanonicalNoiseSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedExactElimination ∧ paper.CanonicalNoiseLocalSetup

def CanonicalBathStatisticsResult (paper : PaperFramework T) : Prop :=
  paper.canonicalBathMeanCalculatedAt paper.conditionalCanonicalDistribution
      paper.shiftedQuadraticCoupling paper.harmonicBath paper.system
      .canonicalNoise ∧
    paper.canonicalBathCovarianceCalculatedAt
      paper.conditionalCanonicalDistribution paper.bathQuadraticMatrix
      paper.selectedTemperature paper.harmonicBath paper.system .canonicalNoise

def CanonicalBathStatisticsCalculation (paper : PaperFramework T) : Prop :=
  paper.CanonicalNoiseSetup -> paper.CanonicalBathStatisticsResult

def NoiseStatisticsResult (paper : PaperFramework T) : Prop :=
  paper.noiseIsGaussianAt paper.noiseSource
      paper.conditionalCanonicalDistribution paper.system .canonicalNoise ∧
    paper.noiseHasZeroMeanAt paper.noiseSource
        paper.conditionalCanonicalDistribution paper.system .canonicalNoise ∧
      paper.covarianceMatrixIdentityCalculatedAt paper.bathQuadraticMatrix
          paper.generalizedDynamics paper.harmonicBath .canonicalNoise ∧
        paper.noiseCorrelationCalculatedAt paper.noiseSource
            paper.frictionKernel paper.system paper.harmonicBath
            .canonicalNoise ∧
          paper.noiseCorrelationEqualsTemperatureKernelAt paper.noiseSource
              paper.frictionKernel paper.system paper.harmonicBath
              .canonicalNoise ∧
            paper.noiseKernelRelationIdentifiedAsFluctuationDissipationAt
              paper.noiseSource paper.frictionKernel paper.system
              .canonicalNoise ∧
            paper.EquationSeventeenConditionalNoiseFormulaAt

def NoiseStatisticsCalculation (paper : PaperFramework T) : Prop :=
  paper.CanonicalNoiseSetup ->
    paper.CanonicalBathStatisticsResult -> paper.NoiseStatisticsResult

def CanonicalNoiseCalculation (paper : PaperFramework T) : Prop :=
  paper.CanonicalBathStatisticsCalculation ∧ paper.NoiseStatisticsCalculation

/-- Raw source premises constituting Zwanzig's exact-memory derivation. -/
def ZwanzigExactMemoryDerivationObtains (paper : PaperFramework T) :
    ZwanzigExactMemoryDerivation -> Prop
  | .shiftedQuadraticBathEliminationAndCanonicalNoise =>
      paper.ExactEliminationSetup ∧
        paper.ExactEliminationCalculation ∧
          paper.CanonicalNoiseLocalSetup ∧
            paper.CanonicalNoiseCalculation

def EstablishedCanonicalNoiseRelation (paper : PaperFramework T) : Prop :=
  paper.CanonicalNoiseSetup ∧
    paper.CanonicalBathStatisticsResult ∧ paper.NoiseStatisticsResult

theorem conditional_canonical_bath_yields_noise_memory_relation
    (paper : PaperFramework T)
    (setup : paper.CanonicalNoiseSetup)
    (calculation : paper.CanonicalNoiseCalculation) :
    paper.EstablishedCanonicalNoiseRelation := by
  rcases calculation with ⟨bathCalculation, noiseCalculation⟩
  have bathResult := bathCalculation setup
  have noiseResult := noiseCalculation setup bathResult
  exact ⟨setup, bathResult, noiseResult⟩

/--
The completed exact-memory route keeps the literal source equations instead
of only the names of an exact equation and a force-kernel relation.
-/
theorem established_canonical_noise_retains_equations_seventeen_and_nineteen
    (paper : PaperFramework T)
    (result : paper.EstablishedCanonicalNoiseRelation) :
    paper.EquationsSeventeenAndNineteenFormulaAt := by
  rcases result with
    ⟨⟨elimination, _canonicalLocalSetup⟩, _bathStatistics,
      ⟨_gaussian, _zeroMean, _matrixIdentity, _correlation, _relation,
        _fdtIdentification, equationSeventeen⟩⟩
  have equationNineteen :=
    paper.established_exact_elimination_retains_equation_nineteen elimination
  exact ⟨equationSeventeen, equationNineteen⟩

/-- The completed route keeps the common bath construction behind both exact formulas. -/
theorem established_canonical_noise_retains_the_matrix_covariance_derivation
    (paper : PaperFramework T)
    (result : paper.EstablishedCanonicalNoiseRelation) :
    paper.PositiveCanonicalBathQuadraticFormAt ∧
      paper.EquationSixHomogeneousBathPropagatorFormulaAt ∧
        paper.EquationFourteenInitialBathForceFormulaAt ∧
          paper.EquationSixteenConditionalBathFormulaAt ∧
            paper.EquationSeventeenMemoryKernelDefinitionAt ∧
              paper.EquationEighteenBathCovarianceIdentityAt := by
  rcases paper.established_canonical_noise_retains_equations_seventeen_and_nineteen result with
    ⟨⟨domain, bathStatistics, identity, _mean, _correlation⟩,
      _exactDomain, _regularity, propagator, initialForce, kernel, _equation⟩
  exact ⟨domain.2.2.2, propagator, initialForce, bathStatistics, kernel, identity⟩

/-! ## Concrete particle Hamiltonian -/

/-- Equation (23) keeps the actual finite oscillator spectrum. -/
def EquationTwentyThreeDiscreteFrictionFormulaAt (paper : PaperFramework T) : Prop :=
  OscillatorSpectrum.PhysicalDomain paper.selectedOscillatorSpectrum ∧
    ∀ time, paper.discreteParticleFrictionValueAt time =
      OscillatorSpectrum.discreteKernel paper.selectedOscillatorSpectrum time

noncomputable def particleHistoryIntegrandValueAt (paper : PaperFramework T)
    (time lag : Real) : Real :=
  paper.discreteParticleFrictionValueAt lag *
    paper.particleMomentumValueAt (time - lag) / paper.particleMassValue

/-- Equation (22) retains the arbitrary potential, causal convolution, and initial-data noise. -/
def EquationTwentyTwoParticleDynamicsFormulaAt (paper : PaperFramework T) : Prop :=
  0 < paper.particleMassValue ∧
    ∀ time, 0 ≤ time →
      DifferentiableAt Real paper.particlePotentialValueAt
        (paper.particleCoordinateValueAt time) ∧
      HasDerivAt paper.particleCoordinateValueAt
        (paper.particleMomentumValueAt time / paper.particleMassValue) time ∧
      IntervalIntegrable (paper.particleHistoryIntegrandValueAt time)
        MeasureTheory.volume 0 time ∧
      HasDerivAt paper.particleMomentumValueAt
        (-deriv paper.particlePotentialValueAt (paper.particleCoordinateValueAt time) -
          intervalIntegral (paper.particleHistoryIntegrandValueAt time)
            0 time MeasureTheory.volume + paper.particleNoiseValueAt time) time

/-- Equation (24) uses the very same discrete kernel as the particle equation. -/
def EquationTwentyFourParticleNoiseFormulaAt (paper : PaperFramework T) : Prop :=
  (∀ time, paper.particleNoiseMeanValueAt time = 0) ∧
    ∀ first second, paper.particleNoiseCorrelationValueAt first second =
      paper.boltzmannConstantValue * paper.temperatureValueAt paper.selectedTemperature *
        paper.discreteParticleFrictionValueAt (first - second)

def ParticleHamiltonianExampleLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .particleHamiltonianExample ∧
    paper.particleInPotentialAt paper.system .particleHamiltonianExample ∧
      paper.coordinateMomentumVariablesAt paper.systemVariables paper.system
          .particleHamiltonianExample ∧
        paper.kineticPlusPotentialHamiltonianAt paper.systemHamiltonian
            paper.system .particleHamiltonianExample ∧
          paper.oscillatorBathCoordinatesAndFrequenciesAt paper.harmonicBath
              .particleHamiltonianExample ∧
            paper.oscillatorBathHasUnitMassesAt paper.harmonicBath
                .particleHamiltonianExample ∧
              paper.coordinateLinearOscillatorCouplingAt
                  paper.shiftedQuadraticCoupling paper.system
                  paper.harmonicBath .particleHamiltonianExample ∧
                paper.particleCouplingShiftLinearInCoordinateAt
                    paper.shiftedQuadraticCoupling paper.systemVariables
                    paper.system .particleHamiltonianExample ∧
                  paper.directHamiltonianDerivationAvailableAt paper.system
                    paper.harmonicBath .particleHamiltonianExample

def ParticleHamiltonianExampleSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedCanonicalNoiseRelation ∧
    paper.ParticleHamiltonianExampleLocalSetup

def ParticleEquationResult (paper : PaperFramework T) : Prop :=
  paper.particleExactEquationCalculatedAt
      paper.exactGeneralizedLangevinEquation paper.systemVariables
      paper.system paper.harmonicBath .particleHamiltonianExample ∧
    paper.discreteFrictionKernelCalculatedAt paper.frictionKernel
        paper.harmonicBath paper.shiftedQuadraticCoupling paper.system
        .particleHamiltonianExample ∧
      paper.frictionLinearInSystemMomentumAt paper.frictionKernel
          paper.systemVariables paper.system .particleHamiltonianExample ∧
        paper.particleForceArbitrarilyNonlinearAt paper.systemHamiltonian
            paper.exactGeneralizedLangevinEquation paper.system
            .particleHamiltonianExample ∧
          paper.particleExactEquationIsNonMarkovianAt
            paper.exactGeneralizedLangevinEquation paper.frictionKernel
            paper.system .particleHamiltonianExample ∧
            paper.EquationTwentyTwoParticleDynamicsFormulaAt ∧
              paper.EquationTwentyThreeDiscreteFrictionFormulaAt

def ParticleEquationCalculation (paper : PaperFramework T) : Prop :=
  paper.ParticleHamiltonianExampleSetup -> paper.ParticleEquationResult

def ParticleNoiseResult (paper : PaperFramework T) : Prop :=
  paper.particleNoiseMemoryRelationAt paper.noiseSource paper.frictionKernel
    paper.system paper.harmonicBath .particleHamiltonianExample ∧
      paper.EquationTwentyFourParticleNoiseFormulaAt

def ParticleNoiseCalculation (paper : PaperFramework T) : Prop :=
  paper.ParticleHamiltonianExampleSetup ->
    paper.ParticleEquationResult -> paper.ParticleNoiseResult

def ParticleHamiltonianExampleCalculation
    (paper : PaperFramework T) : Prop :=
  paper.ParticleEquationCalculation ∧ paper.ParticleNoiseCalculation

def EstablishedParticleHamiltonianExample
    (paper : PaperFramework T) : Prop :=
  paper.ParticleHamiltonianExampleSetup ∧
    paper.ParticleEquationResult ∧ paper.ParticleNoiseResult

theorem particle_hamiltonian_example_retains_exact_nonlinear_langevin_data
    (paper : PaperFramework T)
    (setup : paper.ParticleHamiltonianExampleSetup)
    (calculation : paper.ParticleHamiltonianExampleCalculation) :
    paper.EstablishedParticleHamiltonianExample := by
  rcases calculation with ⟨equationCalculation, noiseCalculation⟩
  have equationResult := equationCalculation setup
  have noiseResult := noiseCalculation setup equationResult
  exact ⟨setup, equationResult, noiseResult⟩

/-! ## Continuum bath and slow-system localization -/

/-- Equation (26) applied to (23) with the selected density and scaled couplings. -/
def EquationTwentySixContinuumReplacementAt (paper : PaperFramework T) : Prop :=
  ∀ time, paper.continuumParticleFrictionValueAt time =
    intervalIntegral
      (DebyeSpectrum.printedContinuumIntegrand
        (paper.cutoffFrequencyValueAt paper.debyeCutoffFrequency)
          paper.scaledOscillatorCouplingValue time)
      0 (paper.cutoffFrequencyValueAt paper.debyeCutoffFrequency) MeasureTheory.volume

/-- Equations (25), (27), and (28) retain the original printed cutoff convention. -/
def EquationsTwentyFiveThroughTwentyEightFormulaAt (paper : PaperFramework T) : Prop :=
  0 < paper.cutoffFrequencyValueAt paper.debyeCutoffFrequency ∧
    0 < paper.selectedOscillatorSpectrum.modeCount ∧
    (∀ mode, paper.selectedOscillatorSpectrum.coupling mode =
      paper.scaledOscillatorCouplingValue /
        Real.sqrt paper.selectedOscillatorSpectrum.modeCount) ∧
    (∀ frequency,
      paper.debyeFrequencyDensityValueAt paper.debyeFrequencyDistribution frequency =
        DebyeSpectrum.printedDensity
          (paper.cutoffFrequencyValueAt paper.debyeCutoffFrequency) frequency) ∧
    paper.EquationTwentySixContinuumReplacementAt ∧
    ∀ time, paper.continuumParticleFrictionValueAt time =
      DebyeSpectrum.printedKernel
        (paper.cutoffFrequencyValueAt paper.debyeCutoffFrequency)
          paper.scaledOscillatorCouplingValue time

theorem continuum_replacement_supplies_the_printed_sinc_formula
    (paper : PaperFramework T)
    (positive : 0 < paper.cutoffFrequencyValueAt paper.debyeCutoffFrequency)
    (replacement : paper.EquationTwentySixContinuumReplacementAt) (time : Real) :
    paper.continuumParticleFrictionValueAt time =
      DebyeSpectrum.printedKernel
        (paper.cutoffFrequencyValueAt paper.debyeCutoffFrequency)
          paper.scaledOscillatorCouplingValue time := by
  rw [replacement time, DebyeSpectrum.continuum_integral_gives_the_printed_kernel
    _ _ _ positive]

/-- Equations (29)-(30) describe a distinct approximate, local dynamical model. -/
def EquationsTwentyNineAndThirtyFormulaAt (paper : PaperFramework T) : Prop :=
  paper.localFrictionCoefficientValue =
    DebyeSpectrum.printedFriction
      (paper.cutoffFrequencyValueAt paper.debyeCutoffFrequency)
        paper.scaledOscillatorCouplingValue ∧
    (∀ test : Real → Real, ContDiff Real ⊤ test → HasCompactSupport test →
      paper.markovKernelTestActionValueAt test =
        DebyeSpectrum.deltaKernelAction paper.localFrictionCoefficientValue test) ∧
    0 < paper.particleMassValue ∧
    ∀ time, 0 ≤ time →
      DifferentiableAt Real paper.particlePotentialValueAt
        (paper.localParticleCoordinateValueAt time) ∧
      HasDerivAt paper.localParticleCoordinateValueAt
        (paper.localParticleMomentumValueAt time / paper.particleMassValue) time ∧
      HasDerivAt paper.localParticleMomentumValueAt
        (-deriv paper.particlePotentialValueAt (paper.localParticleCoordinateValueAt time) -
          paper.localFrictionCoefficientValue *
            paper.localParticleMomentumValueAt time / paper.particleMassValue +
              paper.localParticleNoiseValueAt time) time

theorem symmetric_endpoint_prescription_recovers_the_local_friction
    (paper : PaperFramework T) (time : Real) :
    DebyeSpectrum.symmetricCausalEndpointAction paper.localFrictionCoefficientValue
      (fun lag => paper.localParticleMomentumValueAt (time - lag) / paper.particleMassValue) =
        paper.localFrictionCoefficientValue *
          paper.localParticleMomentumValueAt time / paper.particleMassValue := by
  simp [DebyeSpectrum.symmetricCausalEndpointAction, mul_div_assoc]

def ContinuumBathLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .continuumBath ∧
    paper.manyBathOscillatorsAt paper.harmonicBath paper.system
        .continuumBath ∧
      paper.continuumBathApproximationAt paper.harmonicBath
          paper.debyeFrequencyDistribution paper.system .continuumBath ∧
        paper.frequencyDistributionTreatedContinuouslyAt
            paper.debyeFrequencyDistribution paper.harmonicBath paper.system
            .continuumBath ∧
          paper.debyeFrequencyDistributionSelectedAt
              paper.debyeFrequencyDistribution paper.harmonicBath
              paper.system .continuumBath ∧
            paper.debyeCutoffSelectedAt paper.debyeCutoffFrequency
                paper.debyeFrequencyDistribution paper.harmonicBath
                .continuumBath ∧
              paper.couplingScalingSelectedAt paper.shiftedQuadraticCoupling
                  paper.harmonicBath paper.system .continuumBath ∧
                paper.equalScaledOscillatorCouplingsAt
                  paper.shiftedQuadraticCoupling paper.harmonicBath
                  paper.system .continuumBath

def ContinuumBathSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedParticleHamiltonianExample ∧ paper.ContinuumBathLocalSetup

def ContinuumKernelResult (paper : PaperFramework T) : Prop :=
  paper.oscillatorSumReplacedByContinuumIntegralAt
      paper.debyeFrequencyDistribution paper.harmonicBath paper.system
      .continuumBath ∧
    paper.sincFrictionKernelCalculatedAt paper.frictionKernel
      paper.debyeFrequencyDistribution paper.shiftedQuadraticCoupling
      paper.system .continuumBath ∧
        paper.EquationsTwentyFiveThroughTwentyEightFormulaAt

def ContinuumKernelCalculation (paper : PaperFramework T) : Prop :=
  paper.ContinuumBathSetup -> paper.ContinuumKernelResult

def ContinuumRecurrenceResult (paper : PaperFramework T) : Prop :=
  paper.continuumRemovesLongRecurrencesAt
      paper.debyeFrequencyDistribution paper.harmonicBath paper.system
      .continuumBath ∧
    paper.continuumLimitIsApproximationAt paper.debyeFrequencyDistribution
      paper.system .continuumBath

def ContinuumRecurrenceAssessment (paper : PaperFramework T) : Prop :=
  paper.ContinuumBathSetup -> paper.ContinuumRecurrenceResult

def EstablishedContinuumBath (paper : PaperFramework T) : Prop :=
  paper.ContinuumBathSetup ∧
    paper.ContinuumKernelResult ∧ paper.ContinuumRecurrenceResult

theorem debye_continuum_and_scaled_couplings_yield_sinc_memory_kernel
    (paper : PaperFramework T)
    (setup : paper.ContinuumBathSetup)
    (kernelCalculation : paper.ContinuumKernelCalculation)
    (recurrenceAssessment : paper.ContinuumRecurrenceAssessment) :
    paper.EstablishedContinuumBath :=
  ⟨setup, kernelCalculation setup, recurrenceAssessment setup⟩

def MarkovApproximationLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .markovApproximation ∧
    paper.systemSlowerThanBathAt paper.systemEvolutionTime
        paper.bathCorrelationTime paper.system .markovApproximation ∧
      paper.timeScaleSeparatedAt paper.frictionKernel paper.systemVariables
        paper.system .markovApproximation

def MarkovApproximationSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedContinuumBath ∧ paper.MarkovApproximationLocalSetup

def MarkovApproximationResult (paper : PaperFramework T) : Prop :=
  paper.deltaKernelApproximationCalculatedAt paper.frictionKernel
      paper.system .markovApproximation ∧
    paper.localEquationHoldsForVariablesAt paper.localLangevinEquation
        paper.systemVariables paper.system .markovApproximation ∧
      paper.localApproximationQualifiedAt paper.localLangevinEquation
          paper.system .markovApproximation ∧
        paper.markovEquationIsApproximateAt paper.localLangevinEquation
            paper.system .markovApproximation ∧
          paper.localEquationRetainsNonlinearForceAt paper.localLangevinEquation
            paper.systemHamiltonian paper.system .markovApproximation ∧
            paper.EquationsTwentyNineAndThirtyFormulaAt

def MarkovApproximationCalculation (paper : PaperFramework T) : Prop :=
  paper.MarkovApproximationSetup -> paper.MarkovApproximationResult

def EstablishedMarkovApproximation (paper : PaperFramework T) : Prop :=
  paper.MarkovApproximationSetup ∧
    paper.MarkovApproximationResult

theorem continuum_bath_and_slow_system_yield_qualified_markov_approximation
    (paper : PaperFramework T)
    (setup : paper.MarkovApproximationSetup)
    (calculation : paper.MarkovApproximationCalculation) :
    paper.EstablishedMarkovApproximation :=
  ⟨setup, calculation setup⟩

/-- A completed Markov route retains all three levels without identifying their kernels. -/
theorem established_markov_approximation_retains_the_particle_and_spectral_formulas
    (paper : PaperFramework T) (result : paper.EstablishedMarkovApproximation) :
    paper.EquationTwentyTwoParticleDynamicsFormulaAt ∧
      paper.EquationTwentyThreeDiscreteFrictionFormulaAt ∧
        paper.EquationTwentyFourParticleNoiseFormulaAt ∧
          paper.EquationsTwentyFiveThroughTwentyEightFormulaAt ∧
            paper.EquationsTwentyNineAndThirtyFormulaAt := by
  rcases result with ⟨⟨⟨⟨particle, _continuumSetup⟩, kernel, _recurrence⟩,
    _slowSetup⟩, localResult⟩
  rcases particle with ⟨_particleSetup,
    ⟨_equation, _discrete, _linearFriction, _nonlinearForce, _memory,
      particleEquation, discreteKernel⟩, _noiseRelation, noiseFormula⟩
  exact ⟨particleEquation, discreteKernel, noiseFormula, kernel.2.2,
    localResult.2.2.2.2.2⟩

/-! ## Scope and complete paper result -/

def ScopeLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .scopeAssessment

def ScopeSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedExactElimination ∧
    paper.EstablishedCanonicalNoiseRelation ∧
      paper.EstablishedParticleHamiltonianExample ∧
        paper.EstablishedContinuumBath ∧
          paper.EstablishedMarkovApproximation ∧ paper.ScopeLocalSetup

def ScopeResult (paper : PaperFramework T) : Prop :=
  paper.exactEquationNotRestrictedToNearEquilibriumAt
      paper.exactGeneralizedLangevinEquation paper.system .scopeAssessment ∧
    paper.exactEquationRequiresSpecialBathAndCouplingAt
        paper.exactGeneralizedLangevinEquation paper.harmonicBath
        paper.shiftedQuadraticCoupling paper.system .scopeAssessment ∧
      paper.particleExactEquationIsNonMarkovianAt
          paper.exactGeneralizedLangevinEquation paper.frictionKernel
          paper.system .scopeAssessment ∧
        paper.continuumLimitIsApproximationAt
            paper.debyeFrequencyDistribution paper.system .scopeAssessment ∧
          paper.markovEquationIsApproximateAt paper.localLangevinEquation
              paper.system .scopeAssessment ∧
            paper.localEquationRetainsNonlinearForceAt
                paper.localLangevinEquation paper.systemHamiltonian
                paper.system .scopeAssessment ∧
              paper.moriSchemeCharacterizedAsLinearizedNearEquilibriumAt
                  paper.system .scopeAssessment ∧
                paper.furtherQuarticPotentialCaseDeferredAt paper.system
                  .scopeAssessment

def ScopeAssessment (paper : PaperFramework T) : Prop :=
  paper.ScopeSetup -> paper.ScopeResult

def EstablishedScope (paper : PaperFramework T) : Prop :=
  paper.ScopeSetup ∧ paper.ScopeResult

theorem scope_separates_exact_nonlinear_identity_from_bath_and_markov_limits
    (paper : PaperFramework T)
    (setup : paper.ScopeSetup)
    (assessment : paper.ScopeAssessment) :
    paper.EstablishedScope :=
  ⟨setup, assessment setup⟩

def CompleteResult (paper : PaperFramework T) : Prop :=
  paper.EstablishedGeneralizedDynamics ∧
    paper.EstablishedQuadraticBath ∧
      paper.EstablishedBathTrajectory ∧
        paper.EstablishedExactElimination ∧
          paper.EstablishedCanonicalNoiseRelation ∧
            paper.EstablishedParticleHamiltonianExample ∧
              paper.EstablishedContinuumBath ∧
                paper.EstablishedMarkovApproximation ∧ paper.EstablishedScope

theorem complete_zwanzig_1973_logic
    (paper : PaperFramework T)
    (generalized : paper.EstablishedGeneralizedDynamics)
    (quadraticBath : paper.EstablishedQuadraticBath)
    (trajectory : paper.EstablishedBathTrajectory)
    (exactElimination : paper.EstablishedExactElimination)
    (noiseRelation : paper.EstablishedCanonicalNoiseRelation)
    (particleExample : paper.EstablishedParticleHamiltonianExample)
    (continuum : paper.EstablishedContinuumBath)
    (markovApproximation : paper.EstablishedMarkovApproximation)
    (scope : paper.EstablishedScope) :
    paper.CompleteResult :=
  ⟨generalized, quadraticBath, trajectory, exactElimination, noiseRelation,
    particleExample, continuum, markovApproximation, scope⟩

/-! ## Shared exact memory-kernel adapter -/

def selectedMemoryKernelContext (paper : PaperFramework T) :
    MemoryKernelReductionContext
      T.System T.Bath T.Coupling T.Variables T.Dynamics T.Equation T.Kernel T.Force
        Regime where
  selectedSystem := paper.system
  selectedEnvironment := paper.harmonicBath
  selectedConstruction := paper.shiftedQuadraticCoupling
  selectedVariables := paper.systemVariables
  selectedFullDynamics := paper.generalizedDynamics
  selectedExactEquation := paper.exactGeneralizedLangevinEquation
  selectedLocalEquation := paper.localLangevinEquation
  selectedMemoryKernel := paper.frictionKernel
  selectedResidualForce := paper.noiseSource
  selectedExactRegime := .exactBathElimination
  selectedLocalRegime := .markovApproximation
  validity := paper.validity
  fullDynamicsDescribesAt := paper.generalizedDynamicsDescribesAt
  selectedVariablesAt := paper.variablesSelectedAt
  constructionAppliesAt := fun coupling system bath regime =>
    coupling = paper.shiftedQuadraticCoupling ∧
      paper.harmonicEliminationRouteAppliesAt system bath regime
  exactReductionCalculatedAt :=
    fun selectedVars dynamics equation kernel force coupling system bath regime =>
      coupling = paper.shiftedQuadraticCoupling ∧
        paper.exactEliminationCalculatedAt selectedVars dynamics equation kernel
          force system bath regime
  exactEquationHoldsAt := paper.exactEquationHoldsForVariablesAt
  memoryRepresentsEliminatedInfluenceAt :=
    paper.memoryKernelRepresentsBathHistoryAt
  residualForceConditionAt := paper.noiseDependsOnlyOnInitialBathAt
  forceCorrelationCalculatedAt := fun force kernel system bath _ =>
    paper.noiseCorrelationCalculatedAt force kernel system bath .canonicalNoise
  noiseMemoryRelationAt := fun force kernel system bath _ =>
    paper.noiseCorrelationEqualsTemperatureKernelAt force kernel system bath
      .canonicalNoise
  exactScopeQualifiedAt := fun coupling system bath regime =>
    coupling = paper.shiftedQuadraticCoupling ∧
      paper.exactEliminationScopeQualifiedAt system bath regime
  timeScaleSeparatedAt := paper.timeScaleSeparatedAt
  memoryLocalizationCalculatedAt := paper.deltaKernelApproximationCalculatedAt
  localEquationHoldsAt := paper.localEquationHoldsForVariablesAt
  localApproximationQualifiedAt := fun equation coupling system regime =>
    coupling = paper.shiftedQuadraticCoupling ∧
      paper.localApproximationQualifiedAt equation system regime

def selectedMemoryKernelModel (paper : PaperFramework T) :
    MemoryKernelReductionModel
      T.System T.Bath T.Coupling T.Variables T.Dynamics T.Equation T.Kernel T.Force
        Regime :=
  paper.selectedMemoryKernelContext.modelAt

theorem memory_kernel_model_retains_zwanzig_semantics
    (paper : PaperFramework T) :
    paper.selectedMemoryKernelContext.SelectedMemoryKernelSemanticsAt
      paper.selectedMemoryKernelModel :=
  rfl

def selectedMemoryKernelInterpretation (paper : PaperFramework T) :
    MemoryKernelReductionInterpretation
      Theory World T.System T.Bath T.Coupling T.Variables T.Dynamics T.Equation T.Kernel
        T.Force Regime where
  theoryUsesMemoryKernelModel := fun theory model =>
    paper.theoryUsesSystem theory model.system
  memoryKernelModelRepresentsWorld := fun model world =>
    paper.systemRepresentsWorld model.system world
  theoryClaim := fun theory model claim =>
    paper.theoryUsesSystem theory model.system ∧
      paper.selectedMemoryKernelContext.SharedClaimHoldsAt model claim
  physicalClaim := fun world model claim =>
    paper.systemRepresentsWorld model.system world ∧
      paper.selectedMemoryKernelContext.SharedClaimHoldsAt model claim

theorem zwanzig_setups_realize_shared_selected_memory_kernel_setup
    (paper : PaperFramework T)
    (exactSetup : paper.ExactEliminationLocalSetup)
    (localSetup : paper.MarkovApproximationLocalSetup) :
    paper.selectedMemoryKernelContext.SelectedMemoryKernelSetupAt
      paper.selectedMemoryKernelModel := by
  rcases exactSetup with
    ⟨valid, selectedVars, dynamics, routeMode, exactScope,
      _driftDefinitions, _rewrittenEquation⟩
  rcases localSetup with ⟨validLocal, _slow, separated⟩
  exact
    ⟨⟨paper.memory_kernel_model_retains_zwanzig_semantics,
        valid, dynamics, selectedVars, ⟨rfl, routeMode⟩,
        ⟨rfl, exactScope⟩⟩,
      validLocal, separated⟩

/--
Zwanzig's exact-elimination premises realize the shared exact setup without
assuming a continuum bath or Markov localization.
-/
theorem zwanzig_elimination_setup_realizes_shared_selected_exact_memory_setup
    (paper : PaperFramework T)
    (exactSetup : paper.ExactEliminationLocalSetup) :
    paper.selectedMemoryKernelContext.SelectedExactReductionSetupAt
      paper.selectedMemoryKernelModel := by
  rcases exactSetup with
    ⟨valid, selectedVars, dynamics, routeMode, exactScope,
      _driftDefinitions, _rewrittenEquation⟩
  exact
    ⟨paper.memory_kernel_model_retains_zwanzig_semantics,
      valid, dynamics, selectedVars, ⟨rfl, routeMode⟩, ⟨rfl, exactScope⟩⟩

/--
Original pp. 217-218: solving and substituting the shifted quadratic bath,
then evaluating its conditionally canonical initial data, makes the shared
exact memory route applicable before a completed canonical-noise result is
packaged.
-/
theorem zwanzig_source_inputs_make_shared_exact_memory_route_applicable
    (paper : PaperFramework T)
    (exactSetup : paper.ExactEliminationSetup)
    (exactCalculation : paper.ExactEliminationCalculation)
    (canonicalLocalSetup : paper.CanonicalNoiseLocalSetup)
    (canonicalCalculation : paper.CanonicalNoiseCalculation) :
    paper.selectedMemoryKernelContext.ExactMemoryKernelRouteApplicableAt
      paper.selectedMemoryKernelModel := by
  have exactResult := exactCalculation exactSetup
  have exactElimination : paper.EstablishedExactElimination :=
    ⟨exactSetup, exactResult⟩
  have canonicalSetup : paper.CanonicalNoiseSetup :=
    ⟨exactElimination, canonicalLocalSetup⟩
  rcases canonicalCalculation with ⟨bathCalculation, noiseCalculation⟩
  have bathStatistics := bathCalculation canonicalSetup
  have noiseStatistics := noiseCalculation canonicalSetup bathStatistics
  rcases exactSetup with ⟨_trajectory, exactLocalSetup⟩
  rcases exactResult with
    ⟨_substituted, _historyIntegral, _noiseDefinition, reduction,
      exactEquation, memory, initialData, _equationNineteen⟩
  rcases noiseStatistics with
    ⟨_gaussian, _zeroMean, _matrixIdentity, correlation, relation,
      _fdtIdentification, _equationSeventeen⟩
  have sharedSetup :=
    paper
      |>.zwanzig_elimination_setup_realizes_shared_selected_exact_memory_setup
        exactLocalSetup
  have sharedReduction :
      paper.selectedMemoryKernelContext.ExactReductionCalculationAt
        paper.selectedMemoryKernelModel :=
    fun _setup =>
      ⟨⟨rfl, reduction⟩, exactEquation, memory, initialData⟩
  have sharedCorrelation :
      paper.selectedMemoryKernelContext.ForceCorrelationCalculationAt
        paper.selectedMemoryKernelModel :=
    fun _setup => ⟨correlation, relation⟩
  exact
    paper.selectedMemoryKernelContext
      |>.setup_and_calculations_make_exact_route_applicable
        sharedSetup sharedReduction sharedCorrelation

/--
Zwanzig's source calculations realize exact memory-kernel derivational
reduction without consuming `EstablishedCanonicalNoiseRelation` or the shared
established endpoint. The Debye and Markov approximations remain absent.
-/
theorem zwanzig_source_inputs_realize_exact_memory_derivational_reduction
    (paper : PaperFramework T)
    (exactSetup : paper.ExactEliminationSetup)
    (exactCalculation : paper.ExactEliminationCalculation)
    (canonicalLocalSetup : paper.CanonicalNoiseLocalSetup)
    (canonicalCalculation : paper.CanonicalNoiseCalculation) :
    paper.selectedMemoryKernelModel.DirectExactMemoryDerivationalReductionAt :=
  paper.selectedMemoryKernelContext
    |>.applicable_exact_route_realizes_exact_memory_derivational_reduction
      (paper.zwanzig_source_inputs_make_shared_exact_memory_route_applicable
        exactSetup exactCalculation canonicalLocalSetup canonicalCalculation)

/--
Zwanzig's raw bath-elimination inputs realize the source-sensitive exact-memory
derivational reduction without identifying this shifted-quadratic-bath route
with Mori's orthogonal projection.

Primary-source anchors: original paper OCR lines 84-130 for the quadratic bath
and exact elimination, and lines 133-172 for the noise definition, canonical
statistics, friction kernel, generalized Langevin equation, and
fluctuation-dissipation relation.
-/
theorem
    zwanzig_source_inputs_realize_source_exact_memory_derivational_reduction
    (paper : PaperFramework T)
    (exactSetup : paper.ExactEliminationSetup)
    (exactCalculation : paper.ExactEliminationCalculation)
    (canonicalLocalSetup : paper.CanonicalNoiseLocalSetup)
    (canonicalCalculation : paper.CanonicalNoiseCalculation) :
    paper.selectedMemoryKernelModel
      |>.DirectSourceExactMemoryDerivationalReductionAt
        .shiftedQuadraticBathEliminationAndCanonicalNoise
        paper.ZwanzigExactMemoryDerivationObtains := by
  have route :=
    paper.zwanzig_source_inputs_make_shared_exact_memory_route_applicable
      exactSetup exactCalculation canonicalLocalSetup canonicalCalculation
  exact
    paper.selectedMemoryKernelContext
      |>.source_derivation_and_applicable_exact_route_realize_source_exact_memory_derivational_reduction
        .shiftedQuadraticBathEliminationAndCanonicalNoise
        paper.ZwanzigExactMemoryDerivationObtains
        ⟨exactSetup, exactCalculation, canonicalLocalSetup,
          canonicalCalculation⟩ route

/--
Zwanzig's exact bath elimination and conditional-noise calculations
source-sensitively explain the selected exact memory-kernel phenomenon.
-/
theorem
    zwanzig_source_inputs_realize_structural_exact_memory_kernel_explanation
    (paper : PaperFramework T)
    (exactSetup : paper.ExactEliminationSetup)
    (exactCalculation : paper.ExactEliminationCalculation)
    (canonicalLocalSetup : paper.CanonicalNoiseLocalSetup)
    (canonicalCalculation : paper.CanonicalNoiseCalculation) :
    paper.selectedMemoryKernelContext
      |>.DirectSourceStructuralExactMemoryKernelExplanationAt
        paper.selectedMemoryKernelModel
        .shiftedQuadraticBathEliminationAndCanonicalNoise
        paper.ZwanzigExactMemoryDerivationObtains := by
  have route :=
    paper.zwanzig_source_inputs_make_shared_exact_memory_route_applicable
      exactSetup exactCalculation canonicalLocalSetup canonicalCalculation
  exact
    paper.selectedMemoryKernelContext
      |>.source_derivation_and_applicable_exact_route_realize_structural_memory_kernel_explanation
        paper.selectedMemoryKernelModel
        ZwanzigExactMemoryDerivation.shiftedQuadraticBathEliminationAndCanonicalNoise
        paper.ZwanzigExactMemoryDerivationObtains
        ⟨exactSetup, exactCalculation, canonicalLocalSetup,
          canonicalCalculation⟩ route

theorem zwanzig_noise_relation_realizes_shared_nonvacuous_exact_reduction
    (paper : PaperFramework T)
    (noiseRelation : paper.EstablishedCanonicalNoiseRelation) :
    paper.selectedMemoryKernelModel
      |>.NonvacuousExactMemoryKernelReductionAt := by
  rcases noiseRelation with
    ⟨⟨elimination, _noiseLocalSetup⟩, _bathStatistics,
      ⟨_gaussian, _zeroMean, _matrixIdentity, correlation, relation,
        _fdtIdentification, _equationSeventeen⟩⟩
  rcases elimination with
    ⟨⟨_trajectory,
        ⟨valid, selectedVars, dynamics, routeMode, exactScope,
          _driftDefinitions, _rewrittenEquation⟩⟩,
      ⟨_substituted, _historyIntegral, _noiseDefinition, reduction,
        equation, memory, initialData, _equationNineteen⟩⟩
  exact
    ⟨⟨valid, dynamics, selectedVars, ⟨rfl, routeMode⟩, ⟨rfl, exactScope⟩⟩,
      ⟨rfl, reduction⟩, equation, memory, initialData, correlation, relation⟩

theorem zwanzig_routes_make_shared_exact_route_applicable
    (paper : PaperFramework T)
    (noiseRelation : paper.EstablishedCanonicalNoiseRelation) :
    paper.selectedMemoryKernelContext.ExactMemoryKernelRouteApplicableAt
      paper.selectedMemoryKernelModel :=
  paper.selectedMemoryKernelContext
    |>.established_exact_reduction_exposes_complete_route
      ⟨paper.memory_kernel_model_retains_zwanzig_semantics,
        paper
          |>.zwanzig_noise_relation_realizes_shared_nonvacuous_exact_reduction
            noiseRelation⟩

theorem zwanzig_routes_establish_shared_exact_memory_kernel_reduction
    (paper : PaperFramework T)
    (noiseRelation : paper.EstablishedCanonicalNoiseRelation) :
    paper.selectedMemoryKernelContext.EstablishedExactMemoryKernelReductionAt
      paper.selectedMemoryKernelModel :=
  ⟨paper.memory_kernel_model_retains_zwanzig_semantics,
    paper
      |>.zwanzig_noise_relation_realizes_shared_nonvacuous_exact_reduction
        noiseRelation⟩

/--
Zwanzig's exact elimination route gives a derivational bridge from the
system-plus-bath dynamics to the reduced generalized Langevin equation. This
claim is independent of the later continuum and Markov approximations.
-/
theorem zwanzig_exact_reduction_realizes_derivational_reduction
    (paper : PaperFramework T)
    (noiseRelation : paper.EstablishedCanonicalNoiseRelation) :
    paper.selectedMemoryKernelModel.DirectExactMemoryDerivationalReductionAt :=
  paper.selectedMemoryKernelContext
    |>.established_exact_memory_kernel_reduction_realizes_derivational_reduction
      (paper.zwanzig_routes_establish_shared_exact_memory_kernel_reduction
        noiseRelation)

theorem zwanzig_routes_make_shared_local_route_applicable
    (paper : PaperFramework T)
    (markovApproximation : paper.EstablishedMarkovApproximation) :
    paper.selectedMemoryKernelContext
      |>.LocalMemoryApproximationRouteApplicableAt
        paper.selectedMemoryKernelModel := by
  rcases markovApproximation with
    ⟨⟨continuum, ⟨valid, _slow, separated⟩⟩,
      ⟨localization, equation, qualified, _markovApproximate,
        _nonlinearForce⟩⟩
  have noiseRelation : paper.EstablishedCanonicalNoiseRelation :=
    continuum.1.1.1.1
  apply
    paper.selectedMemoryKernelContext
      |>.exact_result_and_local_inputs_make_local_route_applicable
  · exact
      ⟨paper.zwanzig_routes_establish_shared_exact_memory_kernel_reduction
          noiseRelation,
        valid, separated⟩
  · intro _
    exact ⟨localization, equation, ⟨rfl, qualified⟩⟩

theorem zwanzig_markov_result_realizes_shared_nonvacuous_reduction
    (paper : PaperFramework T)
    (markovApproximation : paper.EstablishedMarkovApproximation) :
    paper.selectedMemoryKernelModel
      |>.NonvacuousMemoryKernelReductionAt := by
  have noiseRelation : paper.EstablishedCanonicalNoiseRelation :=
    markovApproximation.1.1.1.1.1.1
  rcases markovApproximation with
    ⟨⟨_continuum, ⟨valid, _slow, separated⟩⟩,
      ⟨localization, equation, qualified, _markovApproximate,
        _nonlinearForce⟩⟩
  exact
    ⟨paper
        |>.zwanzig_noise_relation_realizes_shared_nonvacuous_exact_reduction
          noiseRelation,
      ⟨valid, separated⟩, localization, equation, ⟨rfl, qualified⟩⟩

theorem zwanzig_routes_establish_shared_memory_kernel_reduction
    (paper : PaperFramework T)
    (markovApproximation : paper.EstablishedMarkovApproximation) :
    paper.selectedMemoryKernelContext.EstablishedMemoryKernelReductionAt
      paper.selectedMemoryKernelModel :=
  ⟨paper.memory_kernel_model_retains_zwanzig_semantics,
    paper.zwanzig_markov_result_realizes_shared_nonvacuous_reduction
      markovApproximation⟩

/--
Zwanzig's exact bath elimination, canonical noise relation, concrete particle
example, and controlled Markov approximation realize the direct shared result
rather than only implication-valued calculation contracts.

Primary-source anchors: journal pp. 217-218 for exact bath elimination and
the noise-memory relation, and pp. 219-220 for the qualified Markov
approximation.
-/
theorem
    zwanzig_routes_exhibit_nonvacuous_shared_memory_kernel_reduction
    (paper : PaperFramework T)
    (markovApproximation : paper.EstablishedMarkovApproximation) :
    paper.selectedMemoryKernelModel
      |>.NonvacuousMemoryKernelReductionAt :=
  paper.zwanzig_markov_result_realizes_shared_nonvacuous_reduction
    markovApproximation

theorem memory_kernel_model_inputs_establish_theory_model_grounding
    (paper : PaperFramework T)
    (exactSetup : paper.ExactEliminationLocalSetup)
    (localSetup : paper.MarkovApproximationLocalSetup)
    (theoryUse :
      paper.theoryUsesSystem .generalizedHamiltonianDynamics paper.system)
    (worldRepresentation :
      paper.systemRepresentsWorld paper.system .selectedSystemWithHeatBath) :
    paper.selectedMemoryKernelContext.TheoryModelGroundingAt
      paper.selectedMemoryKernelInterpretation
      .generalizedHamiltonianDynamics .selectedSystemWithHeatBath
      paper.selectedMemoryKernelModel := by
  apply
    paper.selectedMemoryKernelContext
      |>.theory_model_inputs_establish_grounding
        paper.selectedMemoryKernelInterpretation
        (paper.zwanzig_setups_realize_shared_selected_memory_kernel_setup
          exactSetup localSetup)
        theoryUse worldRepresentation
  · intro claim shared
    exact ⟨theoryUse, shared⟩
  · intro claim shared
    exact ⟨worldRepresentation, shared⟩

theorem zwanzig_routes_establish_grounded_shared_reduction
    (paper : PaperFramework T)
    (markovApproximation : paper.EstablishedMarkovApproximation)
    (theoryUse :
      paper.theoryUsesSystem .generalizedHamiltonianDynamics paper.system)
    (worldRepresentation :
      paper.systemRepresentsWorld paper.system .selectedSystemWithHeatBath) :
    paper.selectedMemoryKernelContext
      |>.TheoryModelGroundedMemoryKernelReductionAt
        paper.selectedMemoryKernelInterpretation
        .generalizedHamiltonianDynamics .selectedSystemWithHeatBath
      paper.selectedMemoryKernelModel := by
  have groundingSetups :
      paper.ExactEliminationLocalSetup ∧
        paper.MarkovApproximationLocalSetup := by
    rcases markovApproximation with
      ⟨⟨continuum, markovLocal⟩, _markovResult⟩
    rcases continuum with
      ⟨⟨particle, _continuumLocal⟩, _continuumKernel, _recurrence⟩
    rcases particle with
      ⟨⟨noise, _particleLocal⟩, _particleEquation, _particleNoise⟩
    rcases noise with
      ⟨⟨exactElimination, _noiseLocal⟩, _bathStatistics, _noiseStatistics⟩
    exact ⟨exactElimination.1.2, markovLocal⟩
  exact
    paper.selectedMemoryKernelContext
      |>.established_result_and_grounding_establish_grounded_result
        paper.selectedMemoryKernelInterpretation
        (paper.zwanzig_routes_establish_shared_memory_kernel_reduction
          markovApproximation)
        (paper.memory_kernel_model_inputs_establish_theory_model_grounding
          groundingSetups.1 groundingSetups.2 theoryUse worldRepresentation)

theorem grounded_zwanzig_reduction_transfers_every_shared_claim
    (paper : PaperFramework T)
    (markovApproximation : paper.EstablishedMarkovApproximation)
    (theoryUse :
      paper.theoryUsesSystem .generalizedHamiltonianDynamics paper.system)
    (worldRepresentation :
      paper.systemRepresentsWorld paper.system .selectedSystemWithHeatBath) :
    ∀ claim,
      (paper.selectedMemoryKernelContext.toTheoryModelContext
          paper.selectedMemoryKernelInterpretation).theoryEntails
          (MemoryKernelReductionContext.memoryKernelTheoryAt
            .generalizedHamiltonianDynamics
            paper.selectedMemoryKernelModel) claim () ∧
        (paper.selectedMemoryKernelContext.toTheoryModelContext
          paper.selectedMemoryKernelInterpretation).trueIn
          (MemoryKernelReductionContext.memoryKernelWorldAt
            .selectedSystemWithHeatBath
            paper.selectedMemoryKernelModel) claim () :=
  paper.selectedMemoryKernelContext
    |>.grounded_memory_kernel_reduction_transfers_all_claims
      paper.selectedMemoryKernelInterpretation
      (paper.zwanzig_routes_establish_grounded_shared_reduction
        markovApproximation theoryUse worldRepresentation)

namespace Countermodels

/-!
The paper allows arbitrary system nonlinearity only because the environment
is specially harmonic and shifted quadratic. Arbitrary system dynamics alone
does not supply the bath condition needed for exact elimination.
-/

structure ReducedBathEliminationModel where
  bathModeCount : Nat
  quadraticCurvatureValue : Real
  anharmonicResidualValue : Real

def IsExactlyEliminableAt (model : ReducedBathEliminationModel) : Prop :=
  0 < model.bathModeCount ∧
    0 < model.quadraticCurvatureValue ∧
      model.anharmonicResidualValue = 0

def shiftedHarmonicBath : ReducedBathEliminationModel where
  bathModeCount := 2
  quadraticCurvatureValue := 1
  anharmonicResidualValue := 0

def genericNonlinearBath : ReducedBathEliminationModel where
  bathModeCount := 2
  quadraticCurvatureValue := 1
  anharmonicResidualValue := 1

theorem arbitrary_system_nonlinearity_does_not_remove_special_bath_requirement :
    IsExactlyEliminableAt shiftedHarmonicBath ∧
      ¬IsExactlyEliminableAt genericNonlinearBath := by
  norm_num [IsExactlyEliminableAt, shiftedHarmonicBath,
    genericNonlinearBath]

/-!
The canonical law on initial bath coordinates and the Debye law on oscillator
frequencies have different roles even though both are represented by the
paper's distribution type.
-/

structure ReducedDistributionRoleModel where
  initialCovarianceResidualValue : Real
  frequencyNormalizationResidualValue : Real
  frequencyCutoffValue : Real

def FixesInitialBathStatisticsAt
    (model : ReducedDistributionRoleModel) : Prop :=
  model.initialCovarianceResidualValue = 0

def SelectsFrequencySpectrumAt
    (model : ReducedDistributionRoleModel) : Prop :=
  0 < model.frequencyCutoffValue ∧
    model.frequencyNormalizationResidualValue = 0

def conditionalCanonicalLaw : ReducedDistributionRoleModel where
  initialCovarianceResidualValue := 0
  frequencyNormalizationResidualValue := 1
  frequencyCutoffValue := 0

def debyeFrequencyLaw : ReducedDistributionRoleModel where
  initialCovarianceResidualValue := 1
  frequencyNormalizationResidualValue := 0
  frequencyCutoffValue := 1

theorem canonical_initial_data_and_debye_frequency_laws_are_not_identical :
    FixesInitialBathStatisticsAt conditionalCanonicalLaw ∧
      SelectsFrequencySpectrumAt debyeFrequencyLaw ∧
        ¬FixesInitialBathStatisticsAt debyeFrequencyLaw ∧
          ¬SelectsFrequencySpectrumAt conditionalCanonicalLaw := by
  norm_num [FixesInitialBathStatisticsAt, SelectsFrequencySpectrumAt,
    conditionalCanonicalLaw, debyeFrequencyLaw]

/-!
Taking many oscillator frequencies to a continuum removes long recurrences
and produces a sinc kernel, but the delta-memory equation still needs slow
system momentum.
-/

structure ReducedContinuumMarkovModel where
  oscillatorModeCount : Nat
  frequencyCutoffValue : Real
  bathMemoryTimeValue : Real
  systemMotionTimeValue : Real

def HasContinuumKernelAt (model : ReducedContinuumMarkovModel) : Prop :=
  1 < model.oscillatorModeCount ∧
    0 < model.frequencyCutoffValue ∧
      0 < model.bathMemoryTimeValue

def HasLicensedMarkovLocalizationAt
    (model : ReducedContinuumMarkovModel) : Prop :=
  HasContinuumKernelAt model ∧
    model.bathMemoryTimeValue < model.systemMotionTimeValue

def continuumWithoutSlowMotion : ReducedContinuumMarkovModel where
  oscillatorModeCount := 1024
  frequencyCutoffValue := 1
  bathMemoryTimeValue := 1
  systemMotionTimeValue := 1

theorem continuum_bath_does_not_supply_markov_localization_without_slow_motion :
    HasContinuumKernelAt continuumWithoutSlowMotion ∧
      ¬HasLicensedMarkovLocalizationAt continuumWithoutSlowMotion := by
  norm_num [HasContinuumKernelAt, HasLicensedMarkovLocalizationAt,
    continuumWithoutSlowMotion]

structure ReducedMemoryEquationModel where
  memoryConvolutionWeightValue : Real
  localDampingWeightValue : Real
  localizationResidualValue : Real

def IsExactNonmarkovianEquationAt
    (model : ReducedMemoryEquationModel) : Prop :=
  0 < model.memoryConvolutionWeightValue ∧
    model.localDampingWeightValue = 0

def IsLocalMarkovEquationAt
    (model : ReducedMemoryEquationModel) : Prop :=
  model.memoryConvolutionWeightValue = 0 ∧
    0 < model.localDampingWeightValue ∧
      model.localizationResidualValue = 0

def exactMemoryEquation : ReducedMemoryEquationModel where
  memoryConvolutionWeightValue := 1
  localDampingWeightValue := 0
  localizationResidualValue := 1

def localMarkovEquation : ReducedMemoryEquationModel where
  memoryConvolutionWeightValue := 0
  localDampingWeightValue := 1
  localizationResidualValue := 0

theorem exact_nonmarkovian_and_local_markov_equations_remain_distinct :
    IsExactNonmarkovianEquationAt exactMemoryEquation ∧
      IsLocalMarkovEquationAt localMarkovEquation ∧
        exactMemoryEquation ≠ localMarkovEquation := by
  constructor
  · norm_num [IsExactNonmarkovianEquationAt, exactMemoryEquation]
  constructor
  · norm_num [IsLocalMarkovEquationAt, localMarkovEquation]
  · intro equality
    have weight :=
      congrArg ReducedMemoryEquationModel.memoryConvolutionWeightValue equality
    norm_num [exactMemoryEquation, localMarkovEquation] at weight

/-!
An absent generalized-dynamics setup makes every implication-valued
calculation in the exact-elimination chain vacuously true. Even after the
local bath and trajectory setups are declared available, none of the direct
physical outputs is established. This mirrors the source order through
equations (1)-(13) and blocks reuse of calculation contracts as result data.
-/

structure ReducedHarmonicBathRouteModel where
  systemComponentCount : Nat
  bathComponentCount : Nat
  systemAntisymmetryResidualValue : Real
  bathAntisymmetryResidualValue : Real
  energyDriftValue : Real
  hamiltonianEmbeddingResidualValue : Real
  quadraticCurvatureValue : Real
  bathLinearityResidualValue : Real
  bathFrequencyValue : Real
  bathTrajectoryResidualValue : Real
  memoryKernelWeightValue : Real
  eliminationEquationResidualValue : Real
  initialBathForceResidualValue : Real

def HasGeneralizedDynamicsSetupAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  0 < model.systemComponentCount ∧
    0 < model.bathComponentCount ∧
      model.systemAntisymmetryResidualValue = 0 ∧
        model.bathAntisymmetryResidualValue = 0

def HasConservationResultAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  model.energyDriftValue = 0

def HasHamiltonianEmbeddingResultAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  model.hamiltonianEmbeddingResidualValue = 0

def ConservationCalculationAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  HasGeneralizedDynamicsSetupAt model -> HasConservationResultAt model

def HamiltonianEmbeddingAssessmentAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  HasGeneralizedDynamicsSetupAt model ->
    HasHamiltonianEmbeddingResultAt model

def HasEstablishedGeneralizedDynamicsAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  HasGeneralizedDynamicsSetupAt model ∧
    HasConservationResultAt model ∧
      HasHamiltonianEmbeddingResultAt model

def HasQuadraticBathLocalSetupAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  0 < model.bathComponentCount ∧ 0 < model.quadraticCurvatureValue

def HasQuadraticBathSetupAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  HasEstablishedGeneralizedDynamicsAt model ∧
    HasQuadraticBathLocalSetupAt model

def HasBathLinearityResultAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  model.bathLinearityResidualValue = 0

def BathLinearityCalculationAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  HasQuadraticBathSetupAt model -> HasBathLinearityResultAt model

def HasEstablishedQuadraticBathAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  HasQuadraticBathSetupAt model ∧ HasBathLinearityResultAt model

def HasBathTrajectoryLocalSetupAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  0 < model.bathFrequencyValue

def HasBathTrajectorySetupAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  HasEstablishedQuadraticBathAt model ∧
    HasBathTrajectoryLocalSetupAt model

def HasBathTrajectoryResultAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  model.bathTrajectoryResidualValue = 0

def BathTrajectoryCalculationAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  HasBathTrajectorySetupAt model -> HasBathTrajectoryResultAt model

def HasEstablishedBathTrajectoryAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  HasBathTrajectorySetupAt model ∧ HasBathTrajectoryResultAt model

def HasExactEliminationLocalSetupAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  0 < model.memoryKernelWeightValue

def HasExactEliminationSetupAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  HasEstablishedBathTrajectoryAt model ∧
    HasExactEliminationLocalSetupAt model

def HasExactEliminationResultAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  model.eliminationEquationResidualValue = 0 ∧
    model.initialBathForceResidualValue = 0

def ExactEliminationCalculationAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  HasExactEliminationSetupAt model -> HasExactEliminationResultAt model

def HasEstablishedExactEliminationAt
    (model : ReducedHarmonicBathRouteModel) : Prop :=
  HasExactEliminationSetupAt model ∧ HasExactEliminationResultAt model

def missingHarmonicBathRoute : ReducedHarmonicBathRouteModel where
  systemComponentCount := 0
  bathComponentCount := 2
  systemAntisymmetryResidualValue := 1
  bathAntisymmetryResidualValue := 1
  energyDriftValue := 1
  hamiltonianEmbeddingResidualValue := 1
  quadraticCurvatureValue := 1
  bathLinearityResidualValue := 1
  bathFrequencyValue := 1
  bathTrajectoryResidualValue := 1
  memoryKernelWeightValue := 1
  eliminationEquationResidualValue := 1
  initialBathForceResidualValue := 1

theorem
    vacuous_harmonic_bath_calculations_do_not_establish_exact_elimination :
    ConservationCalculationAt missingHarmonicBathRoute ∧
      HamiltonianEmbeddingAssessmentAt missingHarmonicBathRoute ∧
        BathLinearityCalculationAt missingHarmonicBathRoute ∧
          BathTrajectoryCalculationAt missingHarmonicBathRoute ∧
            ExactEliminationCalculationAt missingHarmonicBathRoute ∧
              HasQuadraticBathLocalSetupAt missingHarmonicBathRoute ∧
                HasBathTrajectoryLocalSetupAt missingHarmonicBathRoute ∧
                  HasExactEliminationLocalSetupAt missingHarmonicBathRoute ∧
                    ¬HasGeneralizedDynamicsSetupAt
                        missingHarmonicBathRoute ∧
                      ¬HasConservationResultAt missingHarmonicBathRoute ∧
                        ¬HasHamiltonianEmbeddingResultAt
                            missingHarmonicBathRoute ∧
                          ¬HasBathLinearityResultAt
                              missingHarmonicBathRoute ∧
                            ¬HasBathTrajectoryResultAt
                                missingHarmonicBathRoute ∧
                              ¬HasExactEliminationResultAt
                                  missingHarmonicBathRoute ∧
                                ¬HasEstablishedExactEliminationAt
                                    missingHarmonicBathRoute := by
  norm_num [ConservationCalculationAt,
    HamiltonianEmbeddingAssessmentAt, BathLinearityCalculationAt,
    BathTrajectoryCalculationAt, ExactEliminationCalculationAt,
    HasGeneralizedDynamicsSetupAt, HasConservationResultAt,
    HasHamiltonianEmbeddingResultAt, HasEstablishedGeneralizedDynamicsAt,
    HasQuadraticBathLocalSetupAt, HasQuadraticBathSetupAt,
    HasBathLinearityResultAt, HasEstablishedQuadraticBathAt,
    HasBathTrajectoryLocalSetupAt, HasBathTrajectorySetupAt,
    HasBathTrajectoryResultAt, HasEstablishedBathTrajectoryAt,
    HasExactEliminationLocalSetupAt, HasExactEliminationSetupAt,
    HasExactEliminationResultAt, HasEstablishedExactEliminationAt,
    missingHarmonicBathRoute]

/-!
An implication-valued calculation contract can hold vacuously when its setup
is absent. It is therefore an independent hypothesis, not a calculated
result that a source-map setup step may manufacture.
-/

structure ReducedCalculationContractModel where
  selectedComponentCount : Nat
  equationResidualValue : Real

def HasCalculationSetupAt
    (model : ReducedCalculationContractModel) : Prop :=
  0 < model.selectedComponentCount

def HasDirectCalculationResultAt
    (model : ReducedCalculationContractModel) : Prop :=
  model.equationResidualValue = 0

def CalculationContractAt
    (model : ReducedCalculationContractModel) : Prop :=
  HasCalculationSetupAt model -> HasDirectCalculationResultAt model

def missingCalculationSetup : ReducedCalculationContractModel where
  selectedComponentCount := 0
  equationResidualValue := 1

theorem implication_valued_calculation_without_setup_is_not_a_direct_result :
    CalculationContractAt missingCalculationSetup ∧
      ¬HasCalculationSetupAt missingCalculationSetup ∧
        ¬HasDirectCalculationResultAt missingCalculationSetup := by
  norm_num [CalculationContractAt, HasCalculationSetupAt,
    HasDirectCalculationResultAt, missingCalculationSetup]

/-!
Energy conservation follows from the antisymmetric generalized equations, but
it neither selects a canonical ensemble nor establishes Gaussian noise.
-/

structure ReducedConservationNoiseModel where
  energyDriftValue : Real
  covarianceResidualValue : Real
  gaussianCumulantResidualValue : Real

def ConservesEnergyAt (model : ReducedConservationNoiseModel) : Prop :=
  model.energyDriftValue = 0

def HasCanonicalGaussianNoiseAt
    (model : ReducedConservationNoiseModel) : Prop :=
  model.covarianceResidualValue = 0 ∧
    model.gaussianCumulantResidualValue = 0

def conservedDynamicsWithoutNoise : ReducedConservationNoiseModel where
  energyDriftValue := 0
  covarianceResidualValue := 1
  gaussianCumulantResidualValue := 1

def canonicalNoiseDynamics : ReducedConservationNoiseModel where
  energyDriftValue := 0
  covarianceResidualValue := 0
  gaussianCumulantResidualValue := 0

theorem conserved_generalized_dynamics_does_not_supply_canonical_noise :
    ConservesEnergyAt conservedDynamicsWithoutNoise ∧
      ¬HasCanonicalGaussianNoiseAt conservedDynamicsWithoutNoise ∧
        HasCanonicalGaussianNoiseAt canonicalNoiseDynamics := by
  norm_num [ConservesEnergyAt, HasCanonicalGaussianNoiseAt,
    conservedDynamicsWithoutNoise, canonicalNoiseDynamics]

end Countermodels

end PaperFramework

/-! A finite, actual-matrix realization of source equations (5)-(6) and (14)-(18). -/
namespace FiniteQuadraticBath

open PhysicsLogic.Framework.FiniteResidualCovariance

structure Model (dimension : Nat) where
  stiffness : RealMatrix dimension dimension
  structureMatrix : RealMatrix dimension dimension
  propagator : Real → RealMatrix dimension dimension

namespace Model

variable {dimension : Nat}

def AlgebraicBathDomain (model : Model dimension) : Prop :=
  0 < dimension ∧ model.stiffness.transpose = model.stiffness ∧
    IsUnit model.stiffness ∧ model.structureMatrix.transpose = -model.structureMatrix

def CanonicalBathDomain (model : Model dimension) (thermalEnergy : Real) : Prop :=
  model.AlgebraicBathDomain ∧ 0 < thermalEnergy ∧ model.stiffness.PosDef

/-- Equation (6)'s homogeneous initial-value problem, whose solution is exp(t B K). -/
def PropagatorDynamics (model : Model dimension) : Prop :=
  model.propagator 0 = 1 ∧
    ∀ row column time,
      HasDerivAt (fun t => model.propagator t row column)
        ((model.structureMatrix * model.stiffness * model.propagator time) row column) time

def PropagatorGroup (model : Model dimension) : Prop :=
  ∀ first second,
    model.propagator first * model.propagator second = model.propagator (first + second)

def EquationEighteen (model : Model dimension) : Prop :=
  ∀ time, model.stiffness⁻¹ * (model.propagator time).transpose =
    model.propagator (-time) * model.stiffness⁻¹

noncomputable def residualModel (model : Model dimension) (thermalEnergy : Real) :
    LinearResidualModel dimension dimension where
  initialCovariance := thermalEnergy • model.stiffness⁻¹
  forceReadout := -model.stiffness
  propagator := model.propagator

def memoryKernel (model : Model dimension) (time : Real) : RealMatrix dimension dimension :=
  model.stiffness * model.propagator time

theorem equation_fourteen_fixes_force_from_initial_displacement
    (model : Model dimension) (thermalEnergy time : Real)
    (initialDisplacement : Fin dimension → Real) :
    (model.residualModel thermalEnergy).force initialDisplacement time =
      (-model.stiffness * model.propagator time).mulVec initialDisplacement := rfl

theorem positive_canonical_bath_has_physical_initial_covariance
    (model : Model dimension) (thermalEnergy : Real)
    (physical : model.CanonicalBathDomain thermalEnergy) :
    (model.residualModel thermalEnergy).initialCovariance.PosSemidef :=
  physical.2.2.inv.posSemidef.smul physical.2.1.le

theorem equation_eighteen_makes_initial_covariance_stationary
    (model : Model dimension) (thermalEnergy : Real)
    (group : model.PropagatorGroup) (identity : model.EquationEighteen) :
    (model.residualModel thermalEnergy).StationaryPropagation := by
  intro first second
  change model.propagator first * (thermalEnergy • model.stiffness⁻¹) *
      (model.propagator second).transpose =
    model.propagator (first - second) * (thermalEnergy • model.stiffness⁻¹)
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc
    _ = model.propagator first *
        (model.stiffness⁻¹ * (model.propagator second).transpose) :=
      Matrix.mul_assoc _ _ _
    _ = model.propagator first *
        (model.propagator (-second) * model.stiffness⁻¹) := by rw [identity second]
    _ = _ := by rw [← Matrix.mul_assoc, group first (-second), sub_eq_add_neg]

/-- Equation (17) follows from the same K, propagator, and covariance in (14)-(18). -/
theorem canonical_initial_covariance_and_equation_eighteen_give_noise_memory_relation
    (model : Model dimension) (thermalEnergy first second : Real)
    (domain : model.AlgebraicBathDomain)
    (group : model.PropagatorGroup) (identity : model.EquationEighteen) :
    (model.residualModel thermalEnergy).twoTimeCovariance first second =
      thermalEnergy • model.memoryKernel (first - second) := by
  rw [(model.residualModel thermalEnergy).stationary_propagation_gives_force_memory_covariance
    (model.equation_eighteen_makes_initial_covariance_stationary thermalEnergy group identity)]
  have inverse : model.stiffness⁻¹ * model.stiffness = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp domain.2.2.1)
  simp only [LinearResidualModel.lagCovariance, residualModel, memoryKernel,
    Matrix.transpose_neg, domain.2.1, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.mul_smul, Matrix.smul_mul, smul_neg, Matrix.mul_assoc, inverse, Matrix.mul_one]

end Model

def oscillatorStructureMatrix : RealMatrix 2 2 := !![0, 1; -1, 0]

noncomputable def unitOscillatorBath : Model 2 where
  stiffness := 1
  structureMatrix := oscillatorStructureMatrix
  propagator := rotation

theorem unit_oscillator_algebraic_domain : unitOscillatorBath.AlgebraicBathDomain := by
  refine ⟨by decide, by simp [unitOscillatorBath], isUnit_one, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [unitOscillatorBath, oscillatorStructureMatrix]

theorem unit_oscillator_canonical_domain : unitOscillatorBath.CanonicalBathDomain 1 :=
  ⟨unit_oscillator_algebraic_domain, by norm_num, Matrix.PosDef.one⟩

theorem unit_oscillator_propagator_solves_bath_dynamics :
    unitOscillatorBath.PropagatorDynamics := by
  refine ⟨rotation_zero, ?_⟩
  intro row column time
  fin_cases row <;> fin_cases column <;>
    first
    | simpa [unitOscillatorBath, oscillatorStructureMatrix, rotation,
        Matrix.mul_apply, Fin.sum_univ_two] using (Real.hasDerivAt_cos time)
    | simpa [unitOscillatorBath, oscillatorStructureMatrix, rotation,
        Matrix.mul_apply, Fin.sum_univ_two] using (Real.hasDerivAt_sin time)
    | simpa [unitOscillatorBath, oscillatorStructureMatrix, rotation,
        Matrix.mul_apply, Fin.sum_univ_two] using (Real.hasDerivAt_sin time).neg

theorem unit_oscillator_propagator_group : unitOscillatorBath.PropagatorGroup := rotation_add

theorem unit_oscillator_equation_eighteen : unitOscillatorBath.EquationEighteen := by
  intro time
  simpa [unitOscillatorBath] using rotation_transpose time

theorem unit_oscillator_noise_covariance (first second : Real) :
    (unitOscillatorBath.residualModel 1).twoTimeCovariance first second =
      rotation (first - second) := by
  rw [unitOscillatorBath.canonical_initial_covariance_and_equation_eighteen_give_noise_memory_relation
    1 first second unit_oscillator_algebraic_domain unit_oscillator_propagator_group
    unit_oscillator_equation_eighteen]
  simp [Model.memoryKernel, unitOscillatorBath]

theorem particle_cosine_kernel_agrees_with_actual_bath_covariance (first second : Real) :
    (unitOscillatorBath.residualModel 1).twoTimeCovariance first second 0 0 =
      OscillatorSpectrum.discreteKernel OscillatorSpectrum.unitOscillator (first - second) := by
  rw [unit_oscillator_noise_covariance, OscillatorSpectrum.unit_oscillator_kernel]
  rfl

theorem finite_bath_realizes_shared_residual_covariance :
    (unitOscillatorBath.residualModel 1).NonvacuousStationaryResidualCovariance := by
  refine ⟨by decide, by decide,
    unitOscillatorBath.positive_canonical_bath_has_physical_initial_covariance
      1 unit_oscillator_canonical_domain,
    unitOscillatorBath.equation_eighteen_makes_initial_covariance_stationary
      1 unit_oscillator_propagator_group unit_oscillator_equation_eighteen, 0, ?_⟩
  rw [unit_oscillator_noise_covariance]
  simp [rotation]

theorem finite_oscillator_bath_is_not_white_noise :
    (unitOscillatorBath.CanonicalBathDomain 1 ∧ unitOscillatorBath.PropagatorDynamics ∧
      (unitOscillatorBath.residualModel 1).NonvacuousStationaryResidualCovariance) ∧
      ¬(∀ first second, first ≠ second →
        (unitOscillatorBath.residualModel 1).twoTimeCovariance first second = 0) := by
  refine ⟨⟨unit_oscillator_canonical_domain,
    unit_oscillator_propagator_solves_bath_dynamics,
    finite_bath_realizes_shared_residual_covariance⟩, ?_⟩
  intro white
  have h := congrArg (fun matrix => matrix 0 0)
    (white (2 * Real.pi) 0 (ne_of_gt (mul_pos (by norm_num) Real.pi_pos)))
  change (unitOscillatorBath.residualModel 1).twoTimeCovariance
    (2 * Real.pi) 0 0 0 = 0 at h
  rw [unit_oscillator_noise_covariance] at h
  norm_num [rotation] at h

/-- An invertible negative bath energy still has exact linear dynamics. -/
noncomputable def negativeEnergyBath : Model 2 where
  stiffness := -1
  structureMatrix := oscillatorStructureMatrix
  propagator := fun time => rotation (-time)

theorem negative_bath_algebraic_domain : negativeEnergyBath.AlgebraicBathDomain := by
  refine ⟨by decide, by simp [negativeEnergyBath], ?_, ?_⟩
  · exact isUnit_one.neg
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [negativeEnergyBath, oscillatorStructureMatrix]

theorem negative_bath_propagator_solves_bath_dynamics :
    negativeEnergyBath.PropagatorDynamics := by
  refine ⟨by simpa [negativeEnergyBath] using rotation_zero, ?_⟩
  intro row column time
  fin_cases row <;> fin_cases column <;>
    first
    | simpa [negativeEnergyBath, oscillatorStructureMatrix, rotation,
        Matrix.mul_apply, Fin.sum_univ_two] using (Real.hasDerivAt_cos time)
    | simpa [negativeEnergyBath, oscillatorStructureMatrix, rotation,
        Matrix.mul_apply, Fin.sum_univ_two] using (Real.hasDerivAt_sin time).neg
    | simpa [negativeEnergyBath, oscillatorStructureMatrix, rotation,
        Matrix.mul_apply, Fin.sum_univ_two] using (Real.hasDerivAt_sin time)

theorem nonsingular_quadratic_bath_does_not_supply_physical_canonical_covariance :
    negativeEnergyBath.AlgebraicBathDomain ∧ negativeEnergyBath.PropagatorDynamics ∧
      ¬(negativeEnergyBath.residualModel 1).initialCovariance.PosSemidef := by
  refine ⟨negative_bath_algebraic_domain,
    negative_bath_propagator_solves_bath_dynamics, ?_⟩
  have inverse : (-1 : RealMatrix 2 2)⁻¹ = -1 :=
    Matrix.inv_eq_left_inv (by simp)
  intro physical
  have variance := physical.diag_nonneg (i := (0 : Fin 2))
  norm_num [Model.residualModel, negativeEnergyBath, inverse] at variance

end FiniteQuadraticBath

end PhysicsLogic.Papers.Zwanzig1973

/-!
## Nonlinear History and Two Distinct Local Approximations

Original pp. 217-220, equations (19), (22)-(23), and (26)-(30): the memory
uses both coupling gradients and the actual past system velocity. Replacing
a finite bath by the Debye continuum is distinct from localizing that
continuum memory. The printed Debye normalization is retained. Its oscillatory
kernel is handled through its finite primitive, with the Dirichlet limit an
explicit mathematical input and quantitative error budgets supplied separately.
These are bounds on an equation residual along a supplied exact history, not
a global trajectory comparison or a derivation of white-noise statistics.
-/

namespace PhysicsLogic.Papers.Zwanzig1973.NonlinearMemory

open MeasureTheory Set
open PhysicsLogic.Framework.CausalMemoryLocalization

noncomputable section

section CoupledHistory

variable {X B : Type*} [NormedAddCommGroup X] [NormedSpace Real X]
  [NormedAddCommGroup B] [NormedSpace Real B]

def coupledDrive (coupling : X → B) (history : Real → X) (time : Real) : B :=
  fderiv Real coupling (history time) (deriv history time)

def CoupledHistoryRegularOn (coupling : X → B) (history : Real → X) (time : Real) : Prop :=
  ∀ sourceTime ∈ uIcc 0 time,
    DifferentiableAt Real history sourceTime ∧ DifferentiableAt Real coupling (history sourceTime)

def ActualCoupledDriveOn (coupling : X → B) (history : Real → X) (time : Real) : Prop :=
  ∀ sourceTime ∈ uIcc 0 time,
    HasDerivAt (coupling ∘ history) (coupledDrive coupling history sourceTime) sourceTime

theorem the_past_history_factor_is_the_derivative_of_the_actual_coupling
    (coupling : X → B) (history : Real → X) (time : Real)
    (couplingDifferentiable : DifferentiableAt Real coupling (history time))
    (historyDifferentiable : DifferentiableAt Real history time) :
    coupledDrive coupling history time = deriv (coupling ∘ history) time :=
  (fderiv_comp_deriv time couplingDifferentiable historyDifferentiable).symm

theorem regular_coupled_history_realizes_the_actual_coupling_derivative
    (coupling : X → B) (history : Real → X) (time : Real)
    (regular : CoupledHistoryRegularOn coupling history time) :
    ActualCoupledDriveOn coupling history time := by
  intro sourceTime inside
  have domain := regular sourceTime inside
  rw [the_past_history_factor_is_the_derivative_of_the_actual_coupling
    coupling history sourceTime domain.2 domain.1]
  exact (domain.2.comp sourceTime domain.1).hasDerivAt

end CoupledHistory

abbrev Coordinates (dimension : Nat) := Fin dimension → Real

def couplingGradient {system bath : Nat}
    (coupling : Coordinates system → Coordinates bath) (point : Coordinates system) :
    Matrix (Fin system) (Fin bath) Real :=
  (LinearMap.toMatrix' (fderiv Real coupling point).toLinearMap).transpose

def currentVertex {system bath : Nat}
    (structureMatrix : Coordinates system → Matrix (Fin system) (Fin system) Real)
    (coupling : Coordinates system → Coordinates bath)
    (history : Real → Coordinates system) (time : Real) :
    Coordinates bath →L[Real] Coordinates system :=
  matrixOperator (structureMatrix (history time) * couplingGradient coupling (history time))

def forceKernel {system bath : Nat}
    (structureMatrix : Coordinates system → Matrix (Fin system) (Fin system) Real)
    (coupling : Coordinates system → Coordinates bath)
    (kernel : Real → Matrix (Fin bath) (Fin bath) Real)
    (history : Real → Coordinates system) (time lag : Real) :
    Coordinates bath →L[Real] Coordinates system :=
  (currentVertex structureMatrix coupling history time).comp (matrixOperator (kernel lag))

theorem the_transposed_gradient_is_the_actual_directional_coupling_derivative
    {system bath : Nat} (coupling : Coordinates system → Coordinates bath)
    (point velocity : Coordinates system) :
    matrixOperator (couplingGradient coupling point).transpose velocity =
      fderiv Real coupling point velocity := by
  simp only [couplingGradient, Matrix.transpose_transpose,
    matrix_operator_applies_the_actual_coordinate_matrix, LinearMap.toMatrix'_mulVec,
    ContinuousLinearMap.coe_coe]

theorem equation_nineteen_keeps_both_coupling_gradients_and_the_matrix_order
    {system bath : Nat}
    (structureMatrix : Coordinates system → Matrix (Fin system) (Fin system) Real)
    (coupling : Coordinates system → Coordinates bath)
    (kernel : Real → Matrix (Fin bath) (Fin bath) Real)
    (history : Real → Coordinates system) (time lag : Real) :
    forceKernel structureMatrix coupling kernel history time lag
      (coupledDrive coupling history (time - lag)) =
      (structureMatrix (history time) * couplingGradient coupling (history time) * kernel lag *
        (couplingGradient coupling (history (time - lag))).transpose).mulVec
          (deriv history (time - lag)) := by
  unfold forceKernel currentVertex coupledDrive
  rw [← the_transposed_gradient_is_the_actual_directional_coupling_derivative
    coupling (history (time - lag)) (deriv history (time - lag))]
  simp only [ContinuousLinearMap.comp_apply, matrix_operator_applies_the_actual_coordinate_matrix,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Formula (19); the exact bath construction and conditional statistics remain separate inputs. -/
def EquationNineteenAt {system bath : Nat}
    (structureMatrix : Coordinates system → Matrix (Fin system) (Fin system) Real)
    (coupling : Coordinates system → Coordinates bath)
    (kernel : Real → Matrix (Fin bath) (Fin bath) Real)
    (history : Real → Coordinates system) (drift : Coordinates system → Coordinates system)
    (noise : Real → Coordinates bath) (time : Real) : Prop :=
  CoupledHistoryRegularOn coupling history time ∧
  IntervalIntegrable (historyIntegrand (forceKernel structureMatrix coupling kernel history time)
    (coupledDrive coupling history) time) volume 0 time ∧
  HasDerivAt history (drift (history time) +
    currentVertex structureMatrix coupling history time (noise time) +
      memory (forceKernel structureMatrix coupling kernel history time)
        (coupledDrive coupling history) time) time

theorem slow_coupled_history_and_coefficient_control_resolve_an_actual_system_force
    {system bath : Nat}
    (structureMatrix : Coordinates system → Matrix (Fin system) (Fin system) Real)
    (coupling : Coordinates system → Coordinates bath)
    (kernel : Real → Matrix (Fin bath) (Fin bath) Real)
    (history : Real → Coordinates system)
    (localCoefficient : Coordinates bath →L[Real] Coordinates system)
    (time variationError coefficientError : Real) (timePositive : 0 < time)
    (couplingRegular : CoupledHistoryRegularOn coupling history time)
    (regular : HistoryRegularityAt (forceKernel structureMatrix coupling kernel history time)
      (fun _ => ContinuousLinearMap.id Real (Coordinates bath)) (coupledDrive coupling history) time)
    (variationBound : (∫ lag in 0..time, weightedVariation
      (forceKernel structureMatrix coupling kernel history time)
      (fun _ => ContinuousLinearMap.id Real (Coordinates bath)) (coupledDrive coupling history)
        time lag) ≤ variationError)
    (coefficientBound : CoefficientErrorAt (forceKernel structureMatrix coupling kernel history time)
      (fun _ => ContinuousLinearMap.id Real (Coordinates bath)) localCoefficient time coefficientError)
    (resolved : variationError + coefficientError * ‖coupledDrive coupling history time‖ <
      ‖localCoefficient (coupledDrive coupling history time)‖) :
    ActualCoupledDriveOn coupling history time ∧
    NonvacuousLocalizationAt (forceKernel structureMatrix coupling kernel history time)
      (coupledDrive coupling history) localCoefficient time
        (variationError + coefficientError * ‖coupledDrive coupling history time‖) :=
  ⟨regular_coupled_history_realizes_the_actual_coupling_derivative coupling history time couplingRegular,
    a_resolved_signal_gives_nonvacuous_localization
    (forceKernel structureMatrix coupling kernel history time)
    (fun _ => ContinuousLinearMap.id Real (Coordinates bath)) (coupledDrive coupling history)
    localCoefficient time variationError coefficientError timePositive regular variationBound
    coefficientBound resolved⟩

theorem the_exact_vector_equation_yields_a_qualified_local_equation_residual
    {system bath : Nat}
    (structureMatrix : Coordinates system → Matrix (Fin system) (Fin system) Real)
    (coupling : Coordinates system → Coordinates bath)
    (kernel : Real → Matrix (Fin bath) (Fin bath) Real)
    (history : Real → Coordinates system) (drift : Coordinates system → Coordinates system)
    (noise : Real → Coordinates bath)
    (localCoefficient : Coordinates bath →L[Real] Coordinates system) (time error : Real)
    (equation : EquationNineteenAt structureMatrix coupling kernel history drift noise time)
    (localization : NonvacuousLocalizationAt (forceKernel structureMatrix coupling kernel history time)
      (coupledDrive coupling history) localCoefficient time error) :
    ‖deriv history time - (drift (history time) +
      currentVertex structureMatrix coupling history time (noise time) +
        localCoefficient (coupledDrive coupling history time))‖ ≤ error := by
  rw [equation.2.2.deriv]
  simpa only [add_sub_add_left_eq_sub] using localization.2.2.2

def coupledLagProfile {X B : Type*} [NormedAddCommGroup X] [NormedSpace Real X]
    [NormedAddCommGroup B] [NormedSpace Real B]
    (coupling : X → B) (history : Real → X) (time lag : Real) : B :=
  coupledDrive coupling history (time - lag)

theorem a_primitive_bound_retains_cancellation_in_the_nonlinear_memory
    {system bath : Nat}
    (structureMatrix : Coordinates system → Matrix (Fin system) (Fin system) Real)
    (coupling : Coordinates system → Coordinates bath)
    (kernel : Real → Matrix (Fin bath) (Fin bath) Real)
    (history : Real → Coordinates system)
    (primitive : Real → Coordinates bath →L[Real] Coordinates system)
    (profileDerivative : Real → Coordinates bath)
    (localCoefficient : Coordinates bath →L[Real] Coordinates system)
    (time rate endpointError integratedError : Real)
    (timeNonnegative : 0 ≤ time) (rateNonnegative : 0 ≤ rate)
    (couplingRegular : CoupledHistoryRegularOn coupling history time)
    (primitiveDynamics : KernelPrimitiveOn
      (forceKernel structureMatrix coupling kernel history time) primitive time)
    (profileDynamics : ∀ lag ∈ uIcc 0 time,
      HasDerivAt (coupledLagProfile coupling history time) (profileDerivative lag) lag)
    (memoryRegular : IntervalIntegrable (historyIntegrand
      (forceKernel structureMatrix coupling kernel history time) (coupledDrive coupling history) time)
        volume 0 time)
    (errorRegular : IntervalIntegrable
      (fun lag => (primitive lag - localCoefficient) (profileDerivative lag)) volume 0 time)
    (weightedRegular : IntervalIntegrable
      (fun lag => ‖primitive lag - localCoefficient‖ * ‖profileDerivative lag‖) volume 0 time)
    (coefficientRegular : IntervalIntegrable
      (fun lag => ‖primitive lag - localCoefficient‖) volume 0 time)
    (slowProfile : ∀ lag ∈ Icc 0 time, ‖profileDerivative lag‖ ≤ rate)
    (endpointBound : ‖primitive time - localCoefficient‖ ≤ endpointError)
    (integratedBound : (∫ lag in 0..time, ‖primitive lag - localCoefficient‖) ≤ integratedError) :
    ActualCoupledDriveOn coupling history time ∧
    ‖memory (forceKernel structureMatrix coupling kernel history time) (coupledDrive coupling history)
      time - localCoefficient (coupledDrive coupling history time)‖ ≤
        endpointError * ‖coupledDrive coupling history 0‖ + rate * integratedError := by
  refine ⟨regular_coupled_history_realizes_the_actual_coupling_derivative
    coupling history time couplingRegular, ?_⟩
  simpa only [memory, historyIntegrand, coupledLagProfile, sub_zero, sub_self] using
    a_slow_profile_and_primitive_budget_control_the_local_readout
      (forceKernel structureMatrix coupling kernel history time) primitive
      (coupledLagProfile coupling history time) profileDerivative localCoefficient
      time rate endpointError integratedError timeNonnegative rateNonnegative
      primitiveDynamics profileDynamics memoryRegular errorRegular weightedRegular
      coefficientRegular slowProfile endpointBound integratedBound

end

end PhysicsLogic.Papers.Zwanzig1973.NonlinearMemory

namespace PhysicsLogic.Papers.Zwanzig1973.DebyeMemory

open Filter MeasureTheory Set
open PhysicsLogic.Framework.CausalMemoryLocalization

noncomputable section

def sineIntegral (upper : Real) : Real := ∫ argument in 0..upper, Real.sinc argument

/-- Imported mathematical input, not an assertion of half-line Bochner integrability. -/
def DirichletSineIntegralLimit : Prop := Tendsto sineIntegral atTop (nhds (Real.pi / 2))

def particleCoefficient (cutoff coupling time : Real) : Real :=
  ∫ lag in 0..time, DebyeSpectrum.printedKernel cutoff coupling lag

theorem the_printed_kernel_is_a_continuous_sinc_profile
    (cutoff coupling time : Real) (positive : 0 < cutoff) :
    DebyeSpectrum.printedKernel cutoff coupling time =
      (3 * coupling ^ 2 / cutoff) * Real.sinc (cutoff * time) := by
  by_cases zero : time = 0
  · subst time
    simp [DebyeSpectrum.printedKernel]
  · rw [DebyeSpectrum.printedKernel, if_neg zero,
      Real.sinc_of_ne_zero (mul_ne_zero (ne_of_gt positive) zero)]
    field_simp

theorem the_debye_memory_is_continuous_at_the_initial_endpoint
    (cutoff coupling : Real) (positive : 0 < cutoff) :
    Continuous (DebyeSpectrum.printedKernel cutoff coupling) := by
  have same : DebyeSpectrum.printedKernel cutoff coupling =
      fun time => (3 * coupling ^ 2 / cutoff) * Real.sinc (cutoff * time) := by
    funext time
    exact the_printed_kernel_is_a_continuous_sinc_profile cutoff coupling time positive
  rw [same]
  exact continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))

set_option backward.isDefEq.respectTransparency false in
theorem the_finite_coefficient_keeps_the_printed_cutoff_normalization
    (cutoff coupling time : Real) (positive : 0 < cutoff) :
    particleCoefficient cutoff coupling time =
      (3 * coupling ^ 2 / cutoff ^ 2) * sineIntegral (cutoff * time) := by
  unfold particleCoefficient
  simp_rw [the_printed_kernel_is_a_continuous_sinc_profile cutoff coupling _ positive]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.sinc (ne_of_gt positive)]
  simp only [mul_zero, smul_eq_mul, sineIntegral]
  field_simp

theorem the_particle_coefficient_is_the_shared_finite_operator
    (cutoff coupling time : Real) :
    finiteCoefficient (fun lag => scalarOperator (DebyeSpectrum.printedKernel cutoff coupling lag))
      (fun _ => ContinuousLinearMap.id Real Real) time =
      scalarOperator (particleCoefficient cutoff coupling time) := by
  simp only [finiteCoefficient, ContinuousLinearMap.comp_id, scalarOperator,
    intervalIntegral.integral_smul_const, particleCoefficient]

theorem the_debye_primitive_is_tied_to_the_actual_memory_kernel
    (cutoff coupling time : Real) (positive : 0 < cutoff) :
    KernelPrimitiveOn (fun lag => scalarOperator (DebyeSpectrum.printedKernel cutoff coupling lag))
      (fun lag => scalarOperator (particleCoefficient cutoff coupling lag)) time := by
  have continuous : Continuous
      (fun lag => scalarOperator (DebyeSpectrum.printedKernel cutoff coupling lag)) :=
    (the_debye_memory_is_continuous_at_the_initial_endpoint cutoff coupling positive).smul
      continuous_const
  have same : finiteCoefficient
      (fun lag => scalarOperator (DebyeSpectrum.printedKernel cutoff coupling lag))
      (fun _ => ContinuousLinearMap.id Real Real) =
      fun lag => scalarOperator (particleCoefficient cutoff coupling lag) :=
    funext (the_particle_coefficient_is_the_shared_finite_operator cutoff coupling)
  rw [← same]
  exact a_continuous_kernel_has_its_actual_finite_coefficient_as_primitive
    (fun lag => scalarOperator (DebyeSpectrum.printedKernel cutoff coupling lag)) time continuous

theorem the_sine_integral_limit_gives_the_printed_friction_coefficient
    (cutoff coupling : Real) (positive : 0 < cutoff)
    (mathematics : DirichletSineIntegralLimit) :
    ImproperCoefficientLimit
      (fun lag => scalarOperator (DebyeSpectrum.printedKernel cutoff coupling lag))
      (fun _ => ContinuousLinearMap.id Real Real)
      (scalarOperator (DebyeSpectrum.printedFriction cutoff coupling)) := by
  constructor
  · intro time _timeNonnegative
    simp only [ContinuousLinearMap.comp_id]
    exact ((the_debye_memory_is_continuous_at_the_initial_endpoint cutoff coupling positive).smul
      continuous_const).intervalIntegrable 0 time
  · have scale : Tendsto (fun time : Real => cutoff * time) atTop atTop :=
      (tendsto_id : Tendsto (fun time : Real => time) atTop atTop).const_mul_atTop positive
    have realLimit : Tendsto (particleCoefficient cutoff coupling) atTop
        (nhds (DebyeSpectrum.printedFriction cutoff coupling)) := by
      have normalized : (3 * coupling ^ 2 / cutoff ^ 2) * (Real.pi / 2) =
          DebyeSpectrum.printedFriction cutoff coupling := by
        unfold DebyeSpectrum.printedFriction
        ring
      have computed := (mathematics.comp scale).const_mul (3 * coupling ^ 2 / cutoff ^ 2)
      simpa only [Function.comp_apply, ← the_finite_coefficient_keeps_the_printed_cutoff_normalization
        cutoff coupling _ positive, normalized] using computed
    have same : finiteCoefficient
        (fun lag => scalarOperator (DebyeSpectrum.printedKernel cutoff coupling lag))
        (fun _ => ContinuousLinearMap.id Real Real) =
        fun lag => scalarOperator (particleCoefficient cutoff coupling lag) :=
      funext (the_particle_coefficient_is_the_shared_finite_operator cutoff coupling)
    rw [same]
    exact realLimit.smul_const (ContinuousLinearMap.id Real Real)

theorem a_finite_sine_integral_error_controls_the_actual_friction_error
    (cutoff coupling time budget : Real) (positive : 0 < cutoff)
    (sineError : |sineIntegral (cutoff * time) - Real.pi / 2| ≤ budget) :
    |particleCoefficient cutoff coupling time - DebyeSpectrum.printedFriction cutoff coupling| ≤
      (3 * coupling ^ 2 / cutoff ^ 2) * budget := by
  have scaleNonnegative : 0 ≤ 3 * coupling ^ 2 / cutoff ^ 2 := by positivity
  have same : particleCoefficient cutoff coupling time - DebyeSpectrum.printedFriction cutoff coupling =
      (3 * coupling ^ 2 / cutoff ^ 2) * (sineIntegral (cutoff * time) - Real.pi / 2) := by
    rw [the_finite_coefficient_keeps_the_printed_cutoff_normalization cutoff coupling time positive]
    unfold DebyeSpectrum.printedFriction
    ring
  rw [same, abs_mul, abs_of_nonneg scaleNonnegative]
  exact mul_le_mul_of_nonneg_left sineError scaleNonnegative

namespace Countermodels

theorem frozen_velocity_and_nonzero_friction_do_not_remove_the_initial_residual :
    DebyeSpectrum.printedKernel 2 1 0 = 3 / 2 ∧
    DebyeSpectrum.printedFriction 2 1 * 3 = 9 * Real.pi / 8 ∧
    memory (fun lag => scalarOperator (DebyeSpectrum.printedKernel 2 1 lag))
      (fun _ => (3 : Real)) 0 = 0 ∧
    memory (fun lag => scalarOperator (DebyeSpectrum.printedKernel 2 1 lag))
      (fun _ => (3 : Real)) 0 ≠ DebyeSpectrum.printedFriction 2 1 * 3 := by
  refine ⟨by norm_num [DebyeSpectrum.printedKernel],
    by norm_num [DebyeSpectrum.printedFriction]; ring,
    finite_history_memory_vanishes_at_the_initial_time _ _, ?_⟩
  change memory _ _ 0 ≠ scalarOperator (DebyeSpectrum.printedFriction 2 1) (3 : Real)
  apply nonzero_local_drag_cannot_be_exact_at_the_initial_time
  change DebyeSpectrum.printedFriction 2 1 * 3 ≠ 0
  unfold DebyeSpectrum.printedFriction
  positivity

end Countermodels

end

end PhysicsLogic.Papers.Zwanzig1973.DebyeMemory

namespace PhysicsLogic.Papers.Zwanzig1973.DebyeMemory

open MeasureTheory Set
open PhysicsLogic.Framework.CausalMemoryLocalization

noncomputable section

def particleVelocity (momentum : Real → Real) (mass time : Real) : Real := momentum time / mass

def finiteParticleMemory (spectrum : OscillatorSpectrum.Data)
    (momentum : Real → Real) (mass time : Real) : Real :=
  memory (fun lag => scalarOperator (OscillatorSpectrum.discreteKernel spectrum lag))
    (particleVelocity momentum mass) time

def debyeParticleMemory (cutoff coupling : Real) (momentum : Real → Real) (mass time : Real) : Real :=
  memory (fun lag => scalarOperator (DebyeSpectrum.printedKernel cutoff coupling lag))
    (particleVelocity momentum mass) time

def continuumReplacementResidual (spectrum : OscillatorSpectrum.Data)
    (cutoff coupling : Real) (momentum : Real → Real) (mass time : Real) : Real :=
  debyeParticleMemory cutoff coupling momentum mass time - finiteParticleMemory spectrum momentum mass time

def FiniteParticleEquationAt (spectrum : OscillatorSpectrum.Data) (mass : Real)
    (potential coordinate momentum noise : Real → Real) (time : Real) : Prop :=
  0 < mass ∧ OscillatorSpectrum.PhysicalDomain spectrum ∧
    DifferentiableAt Real potential (coordinate time) ∧
    HasDerivAt coordinate (particleVelocity momentum mass time) time ∧
    HasDerivAt momentum (-deriv potential (coordinate time) -
      finiteParticleMemory spectrum momentum mass time + noise time) time ∧
    IntervalIntegrable (historyIntegrand
      (fun lag => scalarOperator (OscillatorSpectrum.discreteKernel spectrum lag))
      (particleVelocity momentum mass) time) volume 0 time

def localMomentumResidual (cutoff coupling mass : Real)
    (potential coordinate momentum noise : Real → Real) (time : Real) : Real :=
  deriv momentum time - (-deriv potential (coordinate time) -
    DebyeSpectrum.printedFriction cutoff coupling * particleVelocity momentum mass time + noise time)

theorem replacing_the_finite_bath_retains_its_actual_memory_residual
    (spectrum : OscillatorSpectrum.Data) (cutoff coupling mass : Real)
    (potential coordinate momentum noise : Real → Real) (time : Real)
    (equation : FiniteParticleEquationAt spectrum mass potential coordinate momentum noise time) :
    HasDerivAt momentum (-deriv potential (coordinate time) -
      debyeParticleMemory cutoff coupling momentum mass time + noise time +
        continuumReplacementResidual spectrum cutoff coupling momentum mass time) time := by
  convert equation.2.2.2.2.1 using 1
  unfold continuumReplacementResidual
  ring

theorem the_local_residual_keeps_continuum_replacement_and_memory_localization_separate
    (spectrum : OscillatorSpectrum.Data) (cutoff coupling mass : Real)
    (potential coordinate momentum noise : Real → Real) (time : Real)
    (equation : FiniteParticleEquationAt spectrum mass potential coordinate momentum noise time) :
    localMomentumResidual cutoff coupling mass potential coordinate momentum noise time =
      continuumReplacementResidual spectrum cutoff coupling momentum mass time -
        (debyeParticleMemory cutoff coupling momentum mass time -
          DebyeSpectrum.printedFriction cutoff coupling * particleVelocity momentum mass time) := by
  unfold localMomentumResidual
  rw [equation.2.2.2.2.1.deriv]
  unfold continuumReplacementResidual
  ring

theorem the_two_approximation_errors_bound_the_actual_particle_equation_residual
    (spectrum : OscillatorSpectrum.Data) (cutoff coupling mass : Real)
    (potential coordinate momentum noise : Real → Real) (time bathError localizationError : Real)
    (equation : FiniteParticleEquationAt spectrum mass potential coordinate momentum noise time)
    (bathBound : |continuumReplacementResidual spectrum cutoff coupling momentum mass time| ≤ bathError)
    (localBound : |debyeParticleMemory cutoff coupling momentum mass time -
      DebyeSpectrum.printedFriction cutoff coupling * particleVelocity momentum mass time| ≤
      localizationError) :
    HasDerivAt coordinate (particleVelocity momentum mass time) time ∧
      |localMomentumResidual cutoff coupling mass potential coordinate momentum noise time| ≤
        bathError + localizationError := by
  refine ⟨equation.2.2.2.1, ?_⟩
  rw [the_local_residual_keeps_continuum_replacement_and_memory_localization_separate
    spectrum cutoff coupling mass potential coordinate momentum noise time equation]
  have bound := (norm_sub_le
    (continuumReplacementResidual spectrum cutoff coupling momentum mass time)
    (debyeParticleMemory cutoff coupling momentum mass time -
      DebyeSpectrum.printedFriction cutoff coupling * particleVelocity momentum mass time))
  simpa only [Real.norm_eq_abs] using bound.trans (add_le_add bathBound localBound)

def velocityLagProfile (momentum : Real → Real) (mass time lag : Real) : Real :=
  particleVelocity momentum mass (time - lag)

def velocityLagDerivative (momentum : Real → Real) (mass time lag : Real) : Real :=
  -deriv momentum (time - lag) / mass

def primitiveErrorOperator (cutoff coupling lag : Real) : Real →L[Real] Real :=
  scalarOperator (particleCoefficient cutoff coupling lag) -
    scalarOperator (DebyeSpectrum.printedFriction cutoff coupling)

def ParticlePrimitiveControlAt (cutoff coupling mass : Real) (momentum : Real → Real)
    (time rate endpointError integratedError : Real) : Prop :=
  0 ≤ rate ∧
  (∀ lag ∈ uIcc 0 time,
    HasDerivAt (velocityLagProfile momentum mass time) (velocityLagDerivative momentum mass time lag) lag) ∧
  IntervalIntegrable (historyIntegrand
    (fun lag => scalarOperator (DebyeSpectrum.printedKernel cutoff coupling lag))
    (particleVelocity momentum mass) time) volume 0 time ∧
  IntervalIntegrable (fun lag => primitiveErrorOperator cutoff coupling lag
    (velocityLagDerivative momentum mass time lag)) volume 0 time ∧
  IntervalIntegrable (fun lag => ‖primitiveErrorOperator cutoff coupling lag‖ *
    ‖velocityLagDerivative momentum mass time lag‖) volume 0 time ∧
  IntervalIntegrable (fun lag => ‖primitiveErrorOperator cutoff coupling lag‖) volume 0 time ∧
  (∀ lag ∈ Icc 0 time, ‖velocityLagDerivative momentum mass time lag‖ ≤ rate) ∧
  ‖primitiveErrorOperator cutoff coupling time‖ ≤ endpointError ∧
  (∫ lag in 0..time, ‖primitiveErrorOperator cutoff coupling lag‖) ≤ integratedError

theorem the_lag_derivative_uses_the_actual_momentum_derivative
    (momentum : Real → Real) (mass time lag : Real)
    (differentiable : DifferentiableAt Real momentum (time - lag)) :
    HasDerivAt (velocityLagProfile momentum mass time)
      (velocityLagDerivative momentum mass time lag) lag := by
  simpa [velocityLagProfile, velocityLagDerivative, particleVelocity, Function.comp_def] using
    (differentiable.hasDerivAt.comp lag ((hasDerivAt_id lag).const_sub time)).div_const mass

set_option backward.isDefEq.respectTransparency false in
theorem the_actual_debye_primitive_controls_the_continuum_memory_error
    (cutoff coupling mass : Real) (momentum : Real → Real)
    (time rate endpointError integratedError : Real) (cutoffPositive : 0 < cutoff)
    (timeNonnegative : 0 ≤ time)
    (control : ParticlePrimitiveControlAt cutoff coupling mass momentum time rate endpointError integratedError) :
    |debyeParticleMemory cutoff coupling momentum mass time -
      DebyeSpectrum.printedFriction cutoff coupling * particleVelocity momentum mass time| ≤
      endpointError * |particleVelocity momentum mass 0| + rate * integratedError := by
  rcases control with ⟨rateNonnegative, profileDynamics, memoryRegular, errorRegular,
    weightedRegular, coefficientRegular, slowProfile, endpointBound, integratedBound⟩
  have bound := a_slow_profile_and_primitive_budget_control_the_local_readout
    (fun lag => scalarOperator (DebyeSpectrum.printedKernel cutoff coupling lag))
    (fun lag => scalarOperator (particleCoefficient cutoff coupling lag))
    (velocityLagProfile momentum mass time) (velocityLagDerivative momentum mass time)
    (scalarOperator (DebyeSpectrum.printedFriction cutoff coupling))
    time rate endpointError integratedError timeNonnegative rateNonnegative
    (the_debye_primitive_is_tied_to_the_actual_memory_kernel cutoff coupling time cutoffPositive)
    profileDynamics memoryRegular errorRegular weightedRegular coefficientRegular
    slowProfile endpointBound integratedBound
  simpa only [velocityLagProfile, sub_zero, sub_self, debyeParticleMemory, memory, historyIntegrand,
    scalar_operator_acts_by_actual_multiplication, Real.norm_eq_abs] using bound

set_option backward.isDefEq.respectTransparency false in
theorem the_finite_bath_to_local_particle_route_retains_both_error_budgets
    (spectrum : OscillatorSpectrum.Data) (cutoff coupling mass : Real)
    (potential coordinate momentum noise : Real → Real)
    (time rate endpointError integratedError bathError : Real)
    (cutoffPositive : 0 < cutoff) (timePositive : 0 < time)
    (mathematics : DirichletSineIntegralLimit)
    (equation : FiniteParticleEquationAt spectrum mass potential coordinate momentum noise time)
    (control : ParticlePrimitiveControlAt cutoff coupling mass momentum time rate endpointError integratedError)
    (bathBound : |continuumReplacementResidual spectrum cutoff coupling momentum mass time| ≤ bathError)
    (resolved : bathError + (endpointError * |particleVelocity momentum mass 0| + rate * integratedError) <
      |DebyeSpectrum.printedFriction cutoff coupling * particleVelocity momentum mass time|) :
    ImproperCoefficientLimit
      (fun lag => scalarOperator (DebyeSpectrum.printedKernel cutoff coupling lag))
      (fun _ => ContinuousLinearMap.id Real Real)
      (scalarOperator (DebyeSpectrum.printedFriction cutoff coupling)) ∧
    HasDerivAt coordinate (particleVelocity momentum mass time) time ∧
    NonvacuousLocalizationAt
      (fun lag => scalarOperator (OscillatorSpectrum.discreteKernel spectrum lag))
      (particleVelocity momentum mass) (scalarOperator (DebyeSpectrum.printedFriction cutoff coupling))
      time (bathError + (endpointError * |particleVelocity momentum mass 0| + rate * integratedError)) ∧
    |localMomentumResidual cutoff coupling mass potential coordinate momentum noise time| ≤
      bathError + (endpointError * |particleVelocity momentum mass 0| + rate * integratedError) := by
  have localBound := the_actual_debye_primitive_controls_the_continuum_memory_error
    cutoff coupling mass momentum time rate endpointError integratedError cutoffPositive timePositive.le control
  have equationBound := the_two_approximation_errors_bound_the_actual_particle_equation_residual
    spectrum cutoff coupling mass potential coordinate momentum noise time bathError
    (endpointError * |particleVelocity momentum mass 0| + rate * integratedError)
    equation bathBound localBound
  have discreteBound : |finiteParticleMemory spectrum momentum mass time -
      DebyeSpectrum.printedFriction cutoff coupling * particleVelocity momentum mass time| ≤
      bathError + (endpointError * |particleVelocity momentum mass 0| + rate * integratedError) := by
    have triangle := norm_sub_le_norm_sub_add_norm_sub (finiteParticleMemory spectrum momentum mass time)
      (debyeParticleMemory cutoff coupling momentum mass time)
      (DebyeSpectrum.printedFriction cutoff coupling * particleVelocity momentum mass time)
    have bathNorm : ‖finiteParticleMemory spectrum momentum mass time -
        debyeParticleMemory cutoff coupling momentum mass time‖ ≤ bathError := by
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact bathBound
    have localNorm : ‖debyeParticleMemory cutoff coupling momentum mass time -
        DebyeSpectrum.printedFriction cutoff coupling * particleVelocity momentum mass time‖ ≤
        endpointError * |particleVelocity momentum mass 0| + rate * integratedError := by
      simpa only [Real.norm_eq_abs] using localBound
    simpa only [Real.norm_eq_abs] using triangle.trans (add_le_add bathNorm localNorm)
  refine ⟨the_sine_integral_limit_gives_the_printed_friction_coefficient
    cutoff coupling cutoffPositive mathematics, equationBound.1, ?_, equationBound.2⟩
  apply a_local_signal_above_the_error_resolves_actual_memory _ _ _ _ _ timePositive
  · simpa only [finiteParticleMemory, scalar_operator_acts_by_actual_multiplication, Real.norm_eq_abs] using
      discreteBound
  · simpa only [scalar_operator_acts_by_actual_multiplication, Real.norm_eq_abs] using resolved

end

end PhysicsLogic.Papers.Zwanzig1973.DebyeMemory

namespace PhysicsLogic.Papers.Zwanzig1973.NonlinearMemory

open MeasureTheory Set
open PhysicsLogic.Framework.CausalMemoryLocalization

noncomputable section

def squareCoupling (coordinate : Real) : Real := coordinate ^ 2

def affineCoordinate (offset speed time : Real) : Real := offset + speed * time

theorem the_affine_coordinate_has_its_actual_constant_velocity (offset speed time : Real) :
    HasDerivAt (affineCoordinate offset speed) speed time := by
  simpa only [affineCoordinate, mul_one] using
    ((hasDerivAt_id time).const_mul speed).const_add offset

theorem squared_affine_coupling_has_a_regular_entire_selected_history (offset speed time : Real) :
    CoupledHistoryRegularOn squareCoupling (affineCoordinate offset speed) time := by
  intro sourceTime _inside
  refine ⟨(the_affine_coordinate_has_its_actual_constant_velocity offset speed sourceTime).differentiableAt, ?_⟩
  exact (differentiableAt_id.pow 2)

theorem the_scalar_coupled_drive_uses_the_actual_coupling_derivative
    (coupling history : Real → Real) (time : Real) :
    coupledDrive coupling history time = deriv coupling (history time) * deriv history time :=
  fderiv_eq_deriv_mul

set_option backward.isDefEq.respectTransparency false in
theorem square_coupling_has_a_position_dependent_gradient (coordinate : Real) :
    deriv squareCoupling coordinate = 2 * coordinate := by
  have derivative : HasDerivAt squareCoupling (2 * coordinate) coordinate := by
    convert (hasDerivAt_id coordinate).pow 2 using 1
    norm_num [squareCoupling, Pi.pow_apply]
  exact derivative.deriv

theorem a_constant_velocity_can_have_a_nonconstant_coupled_drive (offset speed time : Real) :
    coupledDrive squareCoupling (affineCoordinate offset speed) time =
      2 * (offset + speed * time) * speed := by
  rw [the_scalar_coupled_drive_uses_the_actual_coupling_derivative,
    square_coupling_has_a_position_dependent_gradient,
    (the_affine_coordinate_has_its_actual_constant_velocity offset speed time).deriv]
  rfl

theorem the_constant_kernel_integrates_the_actual_nonlinear_coupled_history
    (offset speed time : Real) :
    memory (fun _ => scalarOperator (1 : Real))
      (coupledDrive squareCoupling (affineCoordinate offset speed)) time =
      (offset + speed * time) ^ 2 - offset ^ 2 := by
  unfold memory historyIntegrand
  simp only [scalar_operator_acts_by_actual_multiplication, one_mul]
  rw [intervalIntegral.integral_comp_sub_left
    (coupledDrive squareCoupling (affineCoordinate offset speed)) time]
  simp only [sub_self, sub_zero]
  simp_rw [a_constant_velocity_can_have_a_nonconstant_coupled_drive]
  have derivative : ∀ sourceTime : Real,
      HasDerivAt (fun s => (offset + speed * s) ^ 2)
        (2 * (offset + speed * sourceTime) * speed) sourceTime := by
    intro sourceTime
    simpa [affineCoordinate, Pi.pow_apply] using
      (the_affine_coordinate_has_its_actual_constant_velocity offset speed sourceTime).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => derivative s)
    ((by fun_prop : Continuous (fun s : Real => 2 * (offset + speed * s) * speed)).intervalIntegrable 0 time)]
  simp

def scalarCouplingForce (kernel coupling history : Real → Real) (time : Real) : Real :=
  -deriv coupling (history time) *
    memory (fun lag => scalarOperator (kernel lag)) (coupledDrive coupling history) time

theorem the_canonical_structure_maps_a_coupling_gradient_to_momentum_force
    (gradient bathForce : Real) :
    matrixOperator (!![(0 : Real), 1; -1, 0] * !![gradient; 0])
      (fun _ : Fin 1 => bathForce) = ![0, -gradient * bathForce] := by
  ext component
  fin_cases component <;>
    simp [matrix_operator_applies_the_actual_coordinate_matrix, Matrix.mulVec, dotProduct]

namespace Countermodels

theorem frozen_velocity_does_not_freeze_the_nonlinear_memory :
    (∀ time, HasDerivAt (affineCoordinate 0 1) 1 time) ∧
    memory (fun _ => scalarOperator (1 : Real))
      (coupledDrive squareCoupling (affineCoordinate 0 1)) 1 = 1 ∧
    memory (fun _ => scalarOperator (1 : Real))
      (fun _ => coupledDrive squareCoupling (affineCoordinate 0 1) 1) 1 = 2 ∧
    memory (fun _ => scalarOperator (1 : Real))
      (coupledDrive squareCoupling (affineCoordinate 0 1)) 1 ≠
    memory (fun _ => scalarOperator (1 : Real))
      (fun _ => coupledDrive squareCoupling (affineCoordinate 0 1) 1) 1 := by
  have actual : memory (fun _ => scalarOperator (1 : Real))
      (coupledDrive squareCoupling (affineCoordinate 0 1)) 1 = 1 := by
    rw [the_constant_kernel_integrates_the_actual_nonlinear_coupled_history]
    norm_num
  have frozen : memory (fun _ => scalarOperator (1 : Real))
      (fun _ => coupledDrive squareCoupling (affineCoordinate 0 1) 1) 1 = 2 := by
    simp [memory, historyIntegrand, scalar_operator_acts_by_actual_multiplication,
      a_constant_velocity_can_have_a_nonconstant_coupled_drive]
  refine ⟨the_affine_coordinate_has_its_actual_constant_velocity 0 1, actual, frozen, ?_⟩
  rw [actual, frozen]
  norm_num

set_option backward.isDefEq.respectTransparency false in
theorem a_nonzero_bath_memory_can_have_zero_actual_system_force :
    memory (fun _ => scalarOperator (1 : Real))
      (coupledDrive squareCoupling (affineCoordinate 1 (-1))) 1 = -1 ∧
    deriv squareCoupling (affineCoordinate 1 (-1) 1) = 0 ∧
    scalarCouplingForce (fun _ => 1) squareCoupling (affineCoordinate 1 (-1)) 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [the_constant_kernel_integrates_the_actual_nonlinear_coupled_history]
    norm_num
  · rw [square_coupling_has_a_position_dependent_gradient]
    norm_num [affineCoordinate]
  · simp [scalarCouplingForce, square_coupling_has_a_position_dependent_gradient, affineCoordinate]

end Countermodels

end

end PhysicsLogic.Papers.Zwanzig1973.NonlinearMemory

/-!
## Conditional Canonical Preparation and Multi-Time Noise

Original p. 218, equations (14)-(18), fixes X0 and samples Y0 conditionally.
The Boltzmann density and its finite positive normalization are explicit;
the multidimensional Gaussian integration remains a named mathematical
input. All force times use the same Y0 - a(X0), and their actual moments and
joint Gaussian laws follow through the shared initial-ensemble interface.
Fixed preparation is represented by a Dirac system marginal, not by silently
conditioning an arbitrary prior on a probability-zero event. Neither
Gaussianity nor covariance stationarity supplies independent time samples.
The noncanonical four-phase control preserves the thermal two-point relation
while violating stationarity of the actual probability laws.
-/

namespace PhysicsLogic.Papers.Zwanzig1973.CanonicalEnsemble

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open PhysicsLogic.Framework.FiniteResidualCovariance
open PhysicsLogic.Papers.Zwanzig1973.FiniteQuadraticBath

variable {dimension : Nat}

def displacementLaw (bathLaw : Measure (Fin dimension -> Real)) (shift : Fin dimension -> Real) :
    Measure (Fin dimension -> Real) :=
  bathLaw.map (fun bath => bath - shift)

def preparedBathLaw (centeredLaw : Measure (Fin dimension -> Real)) (shift : Fin dimension -> Real) :
    Measure (Fin dimension -> Real) :=
  centeredLaw.map (fun displacement => displacement + shift)

def conditionedInitialLaw {systemDimension : Nat}
    (coupling : (Fin systemDimension -> Real) -> Fin dimension -> Real)
    (centeredLaw : Measure (Fin dimension -> Real)) (initialSystem : Fin systemDimension -> Real) :
    Measure ((Fin systemDimension -> Real) × (Fin dimension -> Real)) :=
  (Measure.dirac initialSystem).prod (preparedBathLaw centeredLaw (coupling initialSystem))

def bathEnergy (model : Model dimension) (shift bath : Fin dimension -> Real) : Real :=
  dotProduct (bath - shift) (model.stiffness.mulVec (bath - shift)) / 2

def canonicalWeight (model : Model dimension) (thermalEnergy : Real)
    (shift bath : Fin dimension -> Real) : ENNReal :=
  ENNReal.ofReal (Real.exp (-bathEnergy model shift bath / thermalEnergy))

def partition (model : Model dimension) (thermalEnergy : Real) (shift : Fin dimension -> Real) :
    ENNReal := ∫⁻ bath, canonicalWeight model thermalEnergy shift bath

def canonicalBathLaw (model : Model dimension) (thermalEnergy : Real)
    (shift : Fin dimension -> Real) : Measure (Fin dimension -> Real) :=
  (partition model thermalEnergy shift)⁻¹ •
    volume.withDensity (canonicalWeight model thermalEnergy shift)

def NormalizablePreparation (model : Model dimension) (thermalEnergy : Real)
    (shift : Fin dimension -> Real) : Prop :=
  0 < partition model thermalEnergy shift ∧ partition model thermalEnergy shift < ⊤

/-- The Gaussian integration in (15)-(16), left as an explicit mathematical input. -/
def CanonicalGaussianIntegralCalculation (model : Model dimension) (thermalEnergy : Real)
    (shift : Fin dimension -> Real) : Prop :=
  NormalizablePreparation model thermalEnergy shift ∧
    IsGaussian (displacementLaw (canonicalBathLaw model thermalEnergy shift) shift) ∧
    InitialMoments (displacementLaw (canonicalBathLaw model thermalEnergy shift) shift)
      (thermalEnergy • model.stiffness⁻¹)

def forceFromBath (model : Model dimension) (thermalEnergy : Real)
    (shift : Fin dimension -> Real) (time : Real) (bath : Fin dimension -> Real) : Fin dimension -> Real :=
  (model.residualModel thermalEnergy).process time (bath - shift)

theorem a_finite_positive_partition_normalizes_the_actual_canonical_density
    (model : Model dimension) (thermalEnergy : Real) (shift : Fin dimension -> Real)
    (normalizable : NormalizablePreparation model thermalEnergy shift) :
    IsProbabilityMeasure (canonicalBathLaw model thermalEnergy shift) := by
  constructor
  change (partition model thermalEnergy shift)⁻¹ *
    (volume.withDensity (canonicalWeight model thermalEnergy shift)) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel (ne_of_gt normalizable.1) (ne_of_lt normalizable.2)

theorem recentering_the_prepared_bath_recovers_the_same_initial_law
    (centeredLaw : Measure (Fin dimension -> Real)) (shift : Fin dimension -> Real) :
    displacementLaw (preparedBathLaw centeredLaw shift) shift = centeredLaw := by
  rw [displacementLaw, preparedBathLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, add_sub_cancel_right] using (Measure.map_id (μ := centeredLaw))

theorem equation_fourteen_uses_the_actual_shifted_initial_bath
    (model : Model dimension) (thermalEnergy : Real) (shift bath : Fin dimension -> Real) (time : Real) :
    forceFromBath model thermalEnergy shift time bath =
      (-model.stiffness * model.propagator time).mulVec (bath - shift) := rfl

theorem the_joint_force_law_uses_one_common_initial_bath
    {Index : Type*} [Fintype Index] (model : Model dimension) (thermalEnergy : Real)
    (bathLaw : Measure (Fin dimension -> Real)) (shift : Fin dimension -> Real) (times : Index -> Real) :
    (model.residualModel thermalEnergy).jointLaw (displacementLaw bathLaw shift) times =
      bathLaw.map (fun bath index => forceFromBath model thermalEnergy shift (times index) bath) :=
  Measure.map_map ((model.residualModel thermalEnergy).jointReadout times).measurable (by fun_prop)

theorem matching_conditional_recentering_preserves_every_joint_force_law
    {Index : Type*} [Fintype Index] (model : Model dimension) (thermalEnergy : Real)
    (centeredLaw : Measure (Fin dimension -> Real)) (shift : Fin dimension -> Real) (times : Index -> Real) :
    (model.residualModel thermalEnergy).jointLaw
      (displacementLaw (preparedBathLaw centeredLaw shift) shift) times =
      (model.residualModel thermalEnergy).jointLaw centeredLaw times := by
  rw [recentering_the_prepared_bath_recovers_the_same_initial_law]

theorem the_preparation_really_fixes_the_initial_system_state
    {systemDimension : Nat} (coupling : (Fin systemDimension -> Real) -> Fin dimension -> Real)
    (centeredLaw : Measure (Fin dimension -> Real)) (normalized : IsProbabilityMeasure centeredLaw)
    (initialSystem : Fin systemDimension -> Real) :
    IsProbabilityMeasure (conditionedInitialLaw coupling centeredLaw initialSystem) ∧
      (conditionedInitialLaw coupling centeredLaw initialSystem).map Prod.fst =
        Measure.dirac initialSystem := by
  letI := normalized
  letI : IsProbabilityMeasure (preparedBathLaw centeredLaw (coupling initialSystem)) :=
    Measure.isProbabilityMeasure_map (measurable_id.add_const _).aemeasurable
  exact ⟨inferInstanceAs (IsProbabilityMeasure
    ((Measure.dirac initialSystem).prod (preparedBathLaw centeredLaw (coupling initialSystem)))),
    by simp [conditionedInitialLaw]⟩

theorem the_conditioned_initial_displacement_has_the_specified_law
    {systemDimension : Nat} (coupling : (Fin systemDimension -> Real) -> Fin dimension -> Real)
    (measurableCoupling : Measurable coupling) (centeredLaw : Measure (Fin dimension -> Real))
    (normalized : IsProbabilityMeasure centeredLaw) (initialSystem : Fin systemDimension -> Real) :
    (conditionedInitialLaw coupling centeredLaw initialSystem).map
      (fun initial => initial.2 - coupling initial.1) = centeredLaw := by
  letI := normalized
  letI : IsProbabilityMeasure (preparedBathLaw centeredLaw (coupling initialSystem)) :=
    Measure.isProbabilityMeasure_map (measurable_id.add_const _).aemeasurable
  rw [conditionedInitialLaw, Measure.dirac_prod]
  exact (Measure.map_map (measurable_snd.sub (measurableCoupling.comp measurable_fst))
    measurable_prodMk_left).trans
      (recentering_the_prepared_bath_recovers_the_same_initial_law centeredLaw (coupling initialSystem))

theorem all_conditioned_force_times_share_the_same_initial_displacement
    {systemDimension : Nat} {Index : Type*} [Fintype Index]
    (model : Model dimension) (thermalEnergy : Real)
    (coupling : (Fin systemDimension -> Real) -> Fin dimension -> Real)
    (measurableCoupling : Measurable coupling) (centeredLaw : Measure (Fin dimension -> Real))
    (normalized : IsProbabilityMeasure centeredLaw) (initialSystem : Fin systemDimension -> Real)
    (times : Index -> Real) :
    (conditionedInitialLaw coupling centeredLaw initialSystem).map
      (fun initial index => (model.residualModel thermalEnergy).process (times index)
        (initial.2 - coupling initial.1)) =
      (model.residualModel thermalEnergy).jointLaw centeredLaw times := by
  calc
    _ = ((conditionedInitialLaw coupling centeredLaw initialSystem).map
        (fun initial => initial.2 - coupling initial.1)).map
          ((model.residualModel thermalEnergy).jointReadout times) :=
      (Measure.map_map ((model.residualModel thermalEnergy).jointReadout times).measurable
        (measurable_snd.sub (measurableCoupling.comp measurable_fst))).symm
    _ = _ := by rw [the_conditioned_initial_displacement_has_the_specified_law
      coupling measurableCoupling centeredLaw normalized initialSystem]; rfl

theorem a_centered_preparation_has_the_source_bath_mean
    (centeredLaw : Measure (Fin dimension -> Real)) (covariance : RealMatrix dimension dimension)
    (moments : InitialMoments centeredLaw covariance) (shift : Fin dimension -> Real) (row : Fin dimension) :
    (∫ bath, bath row ∂preparedBathLaw centeredLaw shift) = shift row := by
  letI := moments.1
  calc
    _ = ∫ initial, initial row + shift row ∂centeredLaw :=
      integral_map (measurable_id.add_const shift).aemeasurable
        (measurable_pi_apply row).aestronglyMeasurable
    _ = shift row := by
      rw [integral_add ((moments.2.1 row).integrable (by norm_num)) (integrable_const _),
        moments.2.2.1]
      simp

theorem gaussian_preparation_makes_all_force_times_jointly_gaussian
    (model : Model dimension) (thermalEnergy : Real) (bathLaw : Measure (Fin dimension -> Real))
    (shift : Fin dimension -> Real) (gaussian : IsGaussian (displacementLaw bathLaw shift)) :
    IsGaussianProcess (forceFromBath model thermalEnergy shift) bathLaw := by
  have initialGaussian : HasGaussianLaw (fun bath => bath - shift) bathLaw := ⟨gaussian⟩
  refine ⟨fun times => ?_⟩
  exact initialGaussian.map
    ((model.residualModel thermalEnergy).jointReadout (fun time : times => time.1))

theorem the_canonical_force_mean_is_an_actual_initial_ensemble_integral
    (model : Model dimension) (thermalEnergy : Real) (bathLaw : Measure (Fin dimension -> Real))
    (shift : Fin dimension -> Real)
    (moments : InitialMoments (displacementLaw bathLaw shift) (thermalEnergy • model.stiffness⁻¹))
    (time : Real) (row : Fin dimension) :
    (∫ bath, forceFromBath model thermalEnergy shift time bath row ∂bathLaw) = 0 := by
  have centered := (model.residualModel thermalEnergy).actual_centered_initial_sampling_gives_zero_mean_force
    (displacementLaw bathLaw shift) moments time row
  rw [displacementLaw, integral_map (by fun_prop) (by
    change AEStronglyMeasurable
      (fun initial => ((model.residualModel thermalEnergy).forceMap time).mulVec initial row) _
    fun_prop)] at centered
  exact centered

theorem equation_seventeen_is_the_actual_two_time_force_moment
    (model : Model dimension) (thermalEnergy : Real) (bathLaw : Measure (Fin dimension -> Real))
    (shift : Fin dimension -> Real)
    (moments : InitialMoments (displacementLaw bathLaw shift) (thermalEnergy • model.stiffness⁻¹))
    (domain : model.AlgebraicBathDomain) (group : model.PropagatorGroup) (identity : model.EquationEighteen)
    (first second : Real) (row column : Fin dimension) :
    (∫ bath, forceFromBath model thermalEnergy shift first bath row *
      forceFromBath model thermalEnergy shift second bath column ∂bathLaw) =
      thermalEnergy * model.memoryKernel (first - second) row column := by
  have centered := (model.residualModel thermalEnergy).the_force_second_moment_is_the_actual_two_time_matrix
    (displacementLaw bathLaw shift) moments first second row column
  rw [model.canonical_initial_covariance_and_equation_eighteen_give_noise_memory_relation
    thermalEnergy first second domain group identity] at centered
  rw [displacementLaw, integral_map (by fun_prop) (by
    change AEStronglyMeasurable
      (fun initial => ((model.residualModel thermalEnergy).forceMap first).mulVec initial row *
        ((model.residualModel thermalEnergy).forceMap second).mulVec initial column) _
    fun_prop)] at centered
  exact centered

theorem physical_canonical_moments_realize_nonvacuous_residual_noise
    (model : Model dimension) (thermalEnergy : Real) (law : Measure (Fin dimension -> Real))
    (moments : InitialMoments law (thermalEnergy • model.stiffness⁻¹))
    (domain : model.CanonicalBathDomain thermalEnergy) (initialPropagation : model.propagator 0 = 1)
    (group : model.PropagatorGroup) (identity : model.EquationEighteen) :
    (model.residualModel thermalEnergy).NonvacuousEnsembleResidual law := by
  apply (model.residualModel thermalEnergy).a_realized_initial_law_and_stationary_covariance_give_an_actual_noise_process
    law moments
      ((model.residualModel thermalEnergy).stationary_propagation_gives_force_memory_covariance
        (model.equation_eighteen_makes_initial_covariance_stationary thermalEnergy group identity))
  refine ⟨⟨0, domain.1.1⟩, ?_⟩
  rw [model.canonical_initial_covariance_and_equation_eighteen_give_noise_memory_relation
    thermalEnergy 0 0 domain.1 group identity]
  simp only [Model.memoryKernel, sub_self, initialPropagation,
    Matrix.mul_one]
  exact mul_pos domain.2.1 domain.2.2.diag_pos

theorem the_canonical_gaussian_calculation_gives_the_source_noise_law
    (model : Model dimension) (thermalEnergy : Real) (shift : Fin dimension -> Real)
    (domain : model.CanonicalBathDomain thermalEnergy)
    (dynamics : model.PropagatorDynamics)
    (group : model.PropagatorGroup) (identity : model.EquationEighteen)
    (calculation : CanonicalGaussianIntegralCalculation model thermalEnergy shift) :
    IsProbabilityMeasure (canonicalBathLaw model thermalEnergy shift) ∧
      IsGaussianProcess (forceFromBath model thermalEnergy shift) (canonicalBathLaw model thermalEnergy shift) ∧
      (∀ time row, (∫ bath, forceFromBath model thermalEnergy shift time bath row
        ∂canonicalBathLaw model thermalEnergy shift) = 0) ∧
      (∀ first second row column,
        (∫ bath, forceFromBath model thermalEnergy shift first bath row *
          forceFromBath model thermalEnergy shift second bath column ∂canonicalBathLaw model thermalEnergy shift) =
          thermalEnergy * model.memoryKernel (first - second) row column) ∧
      (model.residualModel thermalEnergy).StationaryJointLaws
        (displacementLaw (canonicalBathLaw model thermalEnergy shift) shift) ∧
      (model.residualModel thermalEnergy).NonvacuousEnsembleResidual
        (displacementLaw (canonicalBathLaw model thermalEnergy shift) shift) := by
  refine ⟨a_finite_positive_partition_normalizes_the_actual_canonical_density
    model thermalEnergy shift calculation.1,
    gaussian_preparation_makes_all_force_times_jointly_gaussian model thermalEnergy
      (canonicalBathLaw model thermalEnergy shift) shift calculation.2.1,
    the_canonical_force_mean_is_an_actual_initial_ensemble_integral model thermalEnergy
      (canonicalBathLaw model thermalEnergy shift) shift calculation.2.2,
    equation_seventeen_is_the_actual_two_time_force_moment model thermalEnergy
      (canonicalBathLaw model thermalEnergy shift) shift calculation.2.2 domain.1 group identity, ?_, ?_⟩
  · exact (model.residualModel thermalEnergy).gaussian_covariance_stationarity_preserves_every_joint_force_law
      _ calculation.2.2 calculation.2.1
      ((model.residualModel thermalEnergy).stationary_propagation_gives_force_memory_covariance
        (model.equation_eighteen_makes_initial_covariance_stationary thermalEnergy group identity))
  · exact physical_canonical_moments_realize_nonvacuous_residual_noise model thermalEnergy
      _ calculation.2.2 domain dynamics.1 group identity

theorem the_unit_oscillator_has_actual_gaussian_initial_moments :
    InitialMoments (standardInitialLaw 2) (unitOscillatorBath.residualModel 1).initialCovariance := by
  simpa [Model.residualModel, unitOscillatorBath] using
    the_standard_initial_law_realizes_identity_covariance 2

set_option backward.isDefEq.respectTransparency false in
theorem the_unit_gaussian_bath_realizes_an_actual_residual_process :
    (unitOscillatorBath.residualModel 1).NonvacuousEnsembleResidual (standardInitialLaw 2) := by
  apply (unitOscillatorBath.residualModel 1).a_realized_initial_law_and_stationary_covariance_give_an_actual_noise_process
    (standardInitialLaw 2) the_unit_oscillator_has_actual_gaussian_initial_moments
    ((unitOscillatorBath.residualModel 1).stationary_propagation_gives_force_memory_covariance
      (unitOscillatorBath.equation_eighteen_makes_initial_covariance_stationary 1
        unit_oscillator_propagator_group unit_oscillator_equation_eighteen))
  refine ⟨0, ?_⟩
  rw [unit_oscillator_noise_covariance]
  change (0 : Real) < Real.cos ((0 : Real) - 0)
  norm_num

theorem the_unit_bath_force_has_stationary_gaussian_joint_laws :
    IsGaussianProcess (unitOscillatorBath.residualModel 1).process (standardInitialLaw 2) ∧
      (unitOscillatorBath.residualModel 1).StationaryJointLaws (standardInitialLaw 2) :=
  ⟨(unitOscillatorBath.residualModel 1).gaussian_initial_sampling_gives_jointly_gaussian_forces
      (standardInitialLaw 2) (the_standard_initial_law_is_jointly_gaussian 2),
    (unitOscillatorBath.residualModel 1).gaussian_covariance_stationarity_preserves_every_joint_force_law
      (standardInitialLaw 2) the_unit_oscillator_has_actual_gaussian_initial_moments
      (the_standard_initial_law_is_jointly_gaussian 2)
      ((unitOscillatorBath.residualModel 1).stationary_propagation_gives_force_memory_covariance
        (unitOscillatorBath.equation_eighteen_makes_initial_covariance_stationary 1
          unit_oscillator_propagator_group unit_oscillator_equation_eighteen))⟩

theorem the_actual_unit_bath_force_retains_its_cosine_covariance (first second : Real) :
    cov[fun initial => (unitOscillatorBath.residualModel 1).process first initial 0,
      fun initial => (unitOscillatorBath.residualModel 1).process second initial 0; standardInitialLaw 2] =
      Real.cos (first - second) := by
  rw [(unitOscillatorBath.residualModel 1).the_two_time_matrix_is_the_actual_force_covariance
    (standardInitialLaw 2) the_unit_oscillator_has_actual_gaussian_initial_moments,
    unit_oscillator_noise_covariance]
  rfl

theorem the_recurrent_gaussian_bath_is_not_independently_resampled :
    (unitOscillatorBath.residualModel 1).NonvacuousEnsembleResidual (standardInitialLaw 2) ∧
      ¬IndepFun (fun initial => (unitOscillatorBath.residualModel 1).process 0 initial 0)
        (fun initial => (unitOscillatorBath.residualModel 1).process (2 * Real.pi) initial 0)
        (standardInitialLaw 2) := by
  refine ⟨the_unit_gaussian_bath_realizes_an_actual_residual_process, ?_⟩
  apply (unitOscillatorBath.residualModel 1).nonzero_actual_force_covariance_rejects_independent_resampling
    (standardInitialLaw 2) the_unit_oscillator_has_actual_gaussian_initial_moments
  rw [unit_oscillator_noise_covariance]
  norm_num [rotation]

theorem quarter_period_force_samples_are_independent_but_half_period_samples_are_not :
    IndepFun (fun initial => (unitOscillatorBath.residualModel 1).process 0 initial 0)
      (fun initial => (unitOscillatorBath.residualModel 1).process (Real.pi / 2) initial 0)
      (standardInitialLaw 2) ∧
    ¬IndepFun (fun initial => (unitOscillatorBath.residualModel 1).process 0 initial 0)
      (fun initial => (unitOscillatorBath.residualModel 1).process Real.pi initial 0)
      (standardInitialLaw 2) := by
  have scalarGaussian := the_unit_bath_force_has_stationary_gaussian_joint_laws.1.comp_left
    (fun _ => ContinuousLinearMap.proj (0 : Fin 2))
  constructor
  · apply (scalarGaussian.hasGaussianLaw_prodMk (s := 0) (t := Real.pi / 2)).indepFun_of_covariance_eq_zero
    change cov[fun initial => (unitOscillatorBath.residualModel 1).process 0 initial 0,
      fun initial => (unitOscillatorBath.residualModel 1).process (Real.pi / 2) initial 0;
      standardInitialLaw 2] = 0
    rw [the_actual_unit_bath_force_retains_its_cosine_covariance]
    simp
  · apply (unitOscillatorBath.residualModel 1).nonzero_actual_force_covariance_rejects_independent_resampling
      (standardInitialLaw 2) the_unit_oscillator_has_actual_gaussian_initial_moments
    rw [unit_oscillator_noise_covariance]
    norm_num [rotation]

theorem the_unit_bath_force_is_the_rotated_initial_displacement
    (initial : Fin 2 -> Real) (time : Real) :
    (unitOscillatorBath.residualModel 1).process time initial 0 =
      -(Real.cos time * initial 0 + Real.sin time * initial 1) := by
  norm_num [LinearResidualModel.process, LinearResidualModel.force, LinearResidualModel.forceMap,
    Model.residualModel, unitOscillatorBath, rotation, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Fin.sum_univ_two]

def displacedCenter : Fin 2 -> Real := ![2, 0]

def displacedBathLaw : Measure (Fin 2 -> Real) := preparedBathLaw (standardInitialLaw 2) displacedCenter

theorem the_fixed_preparation_center_cannot_be_erased_from_the_noise :
    ((unitOscillatorBath.residualModel 1).NonvacuousEnsembleResidual
      (displacementLaw displacedBathLaw displacedCenter) ∧
      (∫ bath, forceFromBath unitOscillatorBath 1 displacedCenter 0 bath 0 ∂displacedBathLaw) = 0) ∧
      (∫ bath, (unitOscillatorBath.residualModel 1).process 0 bath 0 ∂displacedBathLaw) = -2 := by
  have recentered : displacementLaw displacedBathLaw displacedCenter = standardInitialLaw 2 :=
    recentering_the_prepared_bath_recovers_the_same_initial_law _ _
  have moments : InitialMoments (displacementLaw displacedBathLaw displacedCenter)
      ((1 : Real) • unitOscillatorBath.stiffness⁻¹) := by
    rw [recentered]
    exact the_unit_oscillator_has_actual_gaussian_initial_moments
  refine ⟨⟨by rw [recentered]; exact the_unit_gaussian_bath_realizes_an_actual_residual_process,
    the_canonical_force_mean_is_an_actual_initial_ensemble_integral unitOscillatorBath 1
      displacedBathLaw displacedCenter moments 0 0⟩, ?_⟩
  simp only [the_unit_bath_force_is_the_rotated_initial_displacement, Real.cos_zero, Real.sin_zero,
    one_mul, zero_mul, add_zero, integral_neg]
  rw [displacedBathLaw, a_centered_preparation_has_the_source_bath_mean (standardInitialLaw 2) 1
    (the_standard_initial_law_realizes_identity_covariance 2) displacedCenter 0]
  rfl

theorem the_four_phase_bath_still_has_the_canonical_two_point_relation :
    (unitOscillatorBath.residualModel 1).NonvacuousEnsembleResidual FourPhaseControl.law := by
  apply physical_canonical_moments_realize_nonvacuous_residual_noise unitOscillatorBath 1
    FourPhaseControl.law _ unit_oscillator_canonical_domain
      unit_oscillator_propagator_solves_bath_dynamics.1
      unit_oscillator_propagator_group unit_oscillator_equation_eighteen
  simpa [unitOscillatorBath] using FourPhaseControl.the_four_phase_initial_law_realizes_identity_covariance

def firstForceLaw (initialLaw : Measure (Fin 2 -> Real)) (time : Real) : Measure Real :=
  initialLaw.map (fun initial => (unitOscillatorBath.residualModel 1).process time initial 0)

theorem the_four_phase_force_has_a_zero_atom_at_the_initial_time :
    firstForceLaw FourPhaseControl.law 0 {0} = 1 / 2 := by
  have measurableForce : Measurable
      (fun initial => (unitOscillatorBath.residualModel 1).process 0 initial 0) := by
    simp only [the_unit_bath_force_is_the_rotated_initial_displacement]
    fun_prop
  rw [firstForceLaw, Measure.map_apply measurableForce (measurableSet_singleton 0)]
  change FourPhaseControl.law {initial |
    (unitOscillatorBath.residualModel 1).process 0 initial 0 = 0} = 1 / 2
  simp only [the_unit_bath_force_is_the_rotated_initial_displacement, Real.cos_zero, Real.sin_zero,
    one_mul, zero_mul, add_zero, neg_eq_zero]
  exact FourPhaseControl.either_initial_coordinate_has_a_nonzero_atom_at_zero 0

theorem the_same_four_phase_force_has_no_zero_atom_after_an_eighth_period :
    firstForceLaw FourPhaseControl.law (Real.pi / 4) {0} = 0 := by
  have measurableForce : Measurable
      (fun initial => (unitOscillatorBath.residualModel 1).process (Real.pi / 4) initial 0) := by
    simp only [the_unit_bath_force_is_the_rotated_initial_displacement]
    fun_prop
  have nonzero (phase : Fin 4) :
      (unitOscillatorBath.residualModel 1).process (Real.pi / 4) (FourPhaseControl.point phase) 0 ≠ 0 := by
    fin_cases phase <;> norm_num [the_unit_bath_force_is_the_rotated_initial_displacement,
      FourPhaseControl.point, Real.cos_pi_div_four, Real.sin_pi_div_four, Fin.ext_iff]
  rw [firstForceLaw, FourPhaseControl.law,
    Measure.map_map measurableForce (measurable_of_finite FourPhaseControl.point),
    Measure.map_apply (measurableForce.comp (measurable_of_finite FourPhaseControl.point))
      (measurableSet_singleton 0)]
  have empty : (fun phase => (unitOscillatorBath.residualModel 1).process
      (Real.pi / 4) (FourPhaseControl.point phase) 0) ⁻¹' {0} = ∅ := by
    ext phase
    simp [nonzero phase]
  change FourPhaseControl.phaseLaw ((fun phase => (unitOscillatorBath.residualModel 1).process
    (Real.pi / 4) (FourPhaseControl.point phase) 0) ⁻¹' {0}) = 0
  rw [empty, measure_empty]

theorem the_two_point_relation_alone_does_not_make_the_noise_law_stationary :
    (unitOscillatorBath.residualModel 1).NonvacuousEnsembleResidual FourPhaseControl.law ∧
      ¬(unitOscillatorBath.residualModel 1).StationaryJointLaws FourPhaseControl.law := by
  refine ⟨the_four_phase_bath_still_has_the_canonical_two_point_relation, ?_⟩
  intro stationary
  have same := stationary 1 (fun _ => 0) (Real.pi / 4)
  have marginal := congrArg
    (fun measure : Measure (Fin 1 -> Fin 2 -> Real) => measure.map (fun values => values 0 0)) same
  dsimp only at marginal
  rw [LinearResidualModel.the_joint_law_has_the_actual_force_marginal,
    LinearResidualModel.the_joint_law_has_the_actual_force_marginal] at marginal
  simp only [zero_add] at marginal
  have atom := congrArg (fun measure : Measure Real => measure {0}) marginal
  change firstForceLaw FourPhaseControl.law (Real.pi / 4) {0} =
    firstForceLaw FourPhaseControl.law 0 {0} at atom
  rw [the_same_four_phase_force_has_no_zero_atom_after_an_eighth_period,
    the_four_phase_force_has_a_zero_atom_at_the_initial_time] at atom
  simp only [one_div] at atom
  exact (ENNReal.inv_ne_zero.mpr (by norm_num : (2 : ENNReal) ≠ ⊤)) atom.symm

end

end PhysicsLogic.Papers.Zwanzig1973.CanonicalEnsemble

/-!
Prediction from actual bath-force observations.

Original equations (14)-(18), p. 218, specify one common initial bath; pp. 219-220
add continuum and slow-system assumptions before localizing the particle
equation. For the finite unit bath, the full force vector recovers the initial
bath displacement, whereas its scalar readout need not be Markov. These are
force-observation statements, not a universal non-Markov theorem about the
reduced particle process, and not a white-noise limit.
-/

namespace PhysicsLogic.Papers.Zwanzig1973.StateSufficiency

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open PhysicsLogic.Framework.FiniteResidualCovariance
open PhysicsLogic.Framework.InitialEnsemblePrediction
open PhysicsLogic.Framework.CausalMemoryLocalization
open PhysicsLogic.Papers.Zwanzig1973.FiniteQuadraticBath
open PhysicsLogic.Papers.Zwanzig1973.CanonicalEnsemble

def fullForce (time : Real) (initial : Fin 2 -> Real) : Fin 2 -> Real :=
  (unitOscillatorBath.residualModel 1).process time initial

def scalarForce (time : Real) (initial : Fin 2 -> Real) : Real := fullForce time initial 0

theorem the_full_force_is_the_negative_rotated_bath_displacement
    (time : Real) (initial : Fin 2 -> Real) :
    fullForce time initial = -(rotation time).mulVec initial := by
  simp [fullForce, LinearResidualModel.process, LinearResidualModel.force,
    LinearResidualModel.forceMap, Model.residualModel, unitOscillatorBath, Matrix.neg_mulVec]

theorem every_full_force_observation_is_measurable (time : Real) :
    Measurable (fullForce time) := by
  have same : fullForce time = fun initial => -(matrixOperator (rotation time)) initial := by
    funext initial
    exact the_full_force_is_the_negative_rotated_bath_displacement time initial
  rw [same]
  exact (matrixOperator (rotation time)).measurable.neg

theorem the_full_force_recovers_the_same_initial_bath_displacement
    (time : Real) (initial : Fin 2 -> Real) :
    -(rotation (-time)).mulVec (fullForce time initial) = initial := by
  rw [the_full_force_is_the_negative_rotated_bath_displacement, Matrix.mulVec_neg,
    neg_neg, Matrix.mulVec_mulVec, rotation_add, neg_add_cancel, rotation_zero, Matrix.one_mulVec]

theorem the_complete_bath_force_has_exact_measurable_state_closure :
    MeasurableStateClosureOn fullForce (Set.Ici 0) := by
  apply a_reconstructible_initial_state_gives_exact_observed_state_closure fullForce (Set.Ici 0)
    (fun time _ => every_full_force_observation_is_measurable time)
  intro time _
  exact ⟨fun state => -(rotation (-time)).mulVec state,
    (matrixOperator (rotation (-time))).measurable.neg,
    the_full_force_recovers_the_same_initial_bath_displacement time⟩

theorem the_complete_gaussian_bath_force_has_the_actual_markov_property :
    MarkovOn fullForce (standardInitialLaw 2) (Set.Ici 0) :=
  measurable_state_closure_gives_the_actual_markov_prediction_property fullForce (standardInitialLaw 2)
    (Set.Ici 0) (the_standard_initial_law_realizes_identity_covariance 2).1
      ⟨0, by simp⟩ (fun time _ => every_full_force_observation_is_measurable time)
      the_complete_bath_force_has_exact_measurable_state_closure

theorem the_scalar_force_observations_retain_the_actual_rotating_coordinates (initial : Fin 2 -> Real) :
    scalarForce 0 initial = -initial 0 ∧
      scalarForce (Real.pi / 2) initial = -initial 1 ∧
      scalarForce Real.pi initial = initial 0 := by
  simp [scalarForce, fullForce, the_unit_bath_force_is_the_rotated_initial_displacement]

theorem the_complete_bath_force_has_nonvacuous_markov_predictions :
    NonvacuousMarkovOn fullForce (standardInitialLaw 2) (Set.Ici 0) := by
  exact (unitOscillatorBath.residualModel 1).exact_force_state_closure_gives_nonvacuous_markov_prediction
    (standardInitialLaw 2) the_unit_gaussian_bath_realizes_an_actual_residual_process
      the_complete_bath_force_has_exact_measurable_state_closure

theorem the_observed_scalar_force_is_not_markov_under_actual_gaussian_sampling :
    ¬MarkovOn scalarForce (standardInitialLaw 2) (Set.Ici 0) := by
  have half : scalarForce (Real.pi / 2) = fun initial => -initial 1 := by
    funext initial
    exact (the_scalar_force_observations_retain_the_actual_rotating_coordinates initial).2.1
  have full : scalarForce Real.pi = fun initial => initial 0 := by
    funext initial
    exact (the_scalar_force_observations_retain_the_actual_rotating_coordinates initial).2.2
  apply a_fluctuating_future_known_from_the_past_but_independent_of_the_present_is_not_markov
    scalarForce (standardInitialLaw 2) (Set.Ici 0) (Real.pi / 2) Real.pi
      (by change 0 ≤ Real.pi / 2; positivity) (by exact Real.pi_pos.le)
      (by linarith [Real.pi_pos]) id measurable_id
  · simpa only [Function.id_comp, full] using
      (the_standard_initial_law_realizes_identity_covariance 2).2.1 0
  · have known := a_measurable_query_of_an_earlier_state_is_known_from_the_past
      scalarForce (Set.Ici 0) 0 (Real.pi / 2) (by simp) (by positivity)
        (fun value : Real => -value) (by fun_prop)
    have same : id ∘ scalarForce Real.pi = (fun value : Real => -value) ∘ scalarForce 0 := by
      funext initial
      simp [scalarForce, fullForce, the_unit_bath_force_is_the_rotated_initial_displacement]
    rw [same]
    exact known
  · have independent : IndepFun (fun initial : Fin 2 -> Real => initial 0)
        (fun initial => initial 1) (standardInitialLaw 2) :=
      (iIndepFun_pi (fun _ : Fin 2 => aemeasurable_id)).indepFun (by decide)
    simpa only [Function.id_comp, full, half, Function.comp_def, id_eq] using
      independent.comp (φ := id) (ψ := fun value : Real => -value)
        measurable_id (by fun_prop)
  · change 0 < cov[fun initial => (unitOscillatorBath.residualModel 1).process Real.pi initial 0,
      fun initial => (unitOscillatorBath.residualModel 1).process Real.pi initial 0; standardInitialLaw 2]
    rw [the_actual_unit_bath_force_retains_its_cosine_covariance]
    norm_num

theorem projecting_an_actual_markov_bath_force_can_destroy_markov_prediction :
    (MarkovOn fullForce (standardInitialLaw 2) (Set.Ici 0) ∧
      (unitOscillatorBath.residualModel 1).NonvacuousEnsembleResidual (standardInitialLaw 2)) ∧
      ¬MarkovOn scalarForce (standardInitialLaw 2) (Set.Ici 0) :=
  ⟨⟨the_complete_gaussian_bath_force_has_the_actual_markov_property,
    the_unit_gaussian_bath_realizes_an_actual_residual_process⟩,
    the_observed_scalar_force_is_not_markov_under_actual_gaussian_sampling⟩

theorem an_actual_markov_gaussian_force_need_not_have_independent_time_samples :
    (MarkovOn fullForce (standardInitialLaw 2) (Set.Ici 0) ∧
      (unitOscillatorBath.residualModel 1).NonvacuousEnsembleResidual (standardInitialLaw 2)) ∧
      ¬IndepFun (scalarForce 0) (scalarForce (2 * Real.pi)) (standardInitialLaw 2) :=
  ⟨⟨the_complete_gaussian_bath_force_has_the_actual_markov_property,
    the_unit_gaussian_bath_realizes_an_actual_residual_process⟩,
    the_recurrent_gaussian_bath_is_not_independently_resampled.2⟩

end

end PhysicsLogic.Papers.Zwanzig1973.StateSufficiency
