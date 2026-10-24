import PhysicsLogic.Framework.LinearResponseTransport
import PhysicsLogic.Framework.EquilibriumNoiseDissipation
import PhysicsLogic.Paradigm.ResponseCausality
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Nakano 1956

This module parses Huzio Nakano's short paper *A Method of Calculation of
Electrical Conductivity*.  It separates the exact linear-response and
equilibrium current-correlation formulas from the later subsystem,
perturbative-interaction, and one-relaxation-time approximation.

The current kernel is calculated from actual Hamiltonian exponentials and a
normalized Gibbs trace. A common energy representation and explicit trace,
interchange, and summability domains derive the spectral formula, including
its equal-energy continuation. Pulse-response identification, the DC
distributional limit, and the later approximate conductivity evaluation
remain separate paper-local inputs. Finite operator diagnostics do not prove
macroscopic conduction or irreversible relaxation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Nakano1956

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ResponseCausality
open PhysicsLogic.Paradigm.ScaleAndRegime
open scoped BigOperators

universe
  uRegime uSystem uTemperature uTime uProtocol uForce uFlux uHamiltonian
  uKernel uTransport uSubsystem uInteraction uObservable

inductive NakanoResponseTheory where
  | exactConductivityTheory

inductive NakanoResponseWorld where
  | selectedEquilibriumConductor

/-- Nakano's pulse-response, thermal-kernel, and static-conductivity route. -/
inductive NakanoLinearResponseTransportDerivation where
  | pulseThermalKernelAndStaticConductivity

/--
Selected value-level content of Nakano's exact equations (1)-(5). The
observable type retains the general thermal-average definition in equation
(3), while `currentProductObservableAt mu nu lambda time` represents the
operator product
`exp(lambda H) j_nu exp(-lambda H) j_mu(t)` used in equation (2).

The selected framework computes this product and its trace from operators;
an arbitrary readout alone does not certify those identifications. Equation
(4) retains the printed nonzero-gap quotient and the beta-weighted equal-
energy term derived from (2). The state index defaults to Nat but also admits
finite controls. The DC delta distribution is still a separate input.
-/
structure NakanoFormulaReadout (Observable : Type uObservable) (State : Type := Nat) where
  boltzmannConstant : Real
  temperature : Real
  inverseTemperature : Real
  reducedPlanckConstant : Real
  currentResponse : Fin 3 -> Real -> Complex
  electricField : Fin 3 -> Real -> Complex
  responseKernel : Fin 3 -> Fin 3 -> Real -> Complex
  currentProductObservableAt : Fin 3 -> Fin 3 -> Real -> Real -> Observable
  thermalAverageValueAt : Observable -> Complex
  boltzmannWeightedTraceNumeratorAt : Observable -> Complex
  partitionTraceValue : Real
  energyLevel : State -> Real
  currentMatrixElementValueAt : Fin 3 -> State -> State -> Complex
  boltzmannDifferenceQuotientAt : State -> State -> Real
  deltaDistributionValueAt : Real -> Real
  staticConductivityValueAt : Fin 3 -> Real

namespace NakanoFormulaReadout

variable {Observable : Type uObservable} {State : Type}

noncomputable def boltzmannWeightAt
    (readout : NakanoFormulaReadout Observable State) (n : State) : Real :=
  Real.exp (-(readout.inverseTemperature * readout.energyLevel n))

noncomputable def partitionSumAt
    (readout : NakanoFormulaReadout Observable State) : Real :=
  ∑' n : State, readout.boltzmannWeightAt n

noncomputable def causalConvolutionIntegrandAt
    (readout : NakanoFormulaReadout Observable State)
    (mu nu : Fin 3) (time sourceTime : Real) : Complex :=
  readout.electricField nu sourceTime *
    readout.responseKernel mu nu (time - sourceTime)

noncomputable def thermalKernelIntegrandAt
    (readout : NakanoFormulaReadout Observable State)
    (mu nu : Fin 3) (time lambda : Real) : Complex :=
  readout.thermalAverageValueAt
    (readout.currentProductObservableAt mu nu lambda time)

noncomputable def spectralKernelTermAt
    (readout : NakanoFormulaReadout Observable State)
    (mu nu : Fin 3) (time : Real) (m n : State) : Complex :=
  (readout.boltzmannDifferenceQuotientAt m n : Complex) *
    readout.currentMatrixElementValueAt nu m n *
      readout.currentMatrixElementValueAt mu n m *
        Complex.exp
          (Complex.I *
            ((readout.energyLevel n - readout.energyLevel m) * time /
              readout.reducedPlanckConstant : Real))

noncomputable def spectralConductivityTermAt
    (readout : NakanoFormulaReadout Observable State)
    (mu : Fin 3) (m n : State) : Real :=
  Complex.normSq (readout.currentMatrixElementValueAt mu m n) *
    readout.deltaDistributionValueAt
      (readout.energyLevel m - readout.energyLevel n)

/--
Shared domain for equations (2)-(5): beta is `1/(kT)`, the partition sum is
summable and agrees with the trace denominator, and the denominator is
positive. The operator route derives these from the common canonical
representation and the stated temperature convention.
-/
def ThermodynamicFormulaDomainAt
    (readout : NakanoFormulaReadout Observable State) : Prop :=
  0 < readout.boltzmannConstant /\
    0 < readout.temperature /\
      0 < readout.reducedPlanckConstant /\
        readout.inverseTemperature =
          1 / (readout.boltzmannConstant * readout.temperature) /\
          Summable (fun n : State => readout.boltzmannWeightAt n) /\
            readout.partitionTraceValue = readout.partitionSumAt /\
              0 < readout.partitionTraceValue

/--
Journal p. 77, equation (1):
`J_mu(t) = sum_nu integral_{-infinity}^t
  F_nu(t0) phi_{mu nu}(t-t0) dt0`.
-/
def EquationOneCausalCurrentConvolutionAt
    (readout : NakanoFormulaReadout Observable State) : Prop :=
  ∀ mu time,
    (∀ nu, MeasureTheory.IntegrableOn
      (readout.causalConvolutionIntegrandAt mu nu time)
      (Set.Iic time)) /\
      readout.currentResponse mu time =
        ∑ nu : Fin 3,
          ∫ sourceTime in Set.Iic time,
            readout.causalConvolutionIntegrandAt mu nu time sourceTime

/--
Journal p. 78, equation (2):
`phi_{mu nu}(t) = integral_0^beta
  < exp(lambda H) j_nu exp(-lambda H) j_mu(t) > d lambda`.
-/
def EquationTwoThermalKernelAt
    (readout : NakanoFormulaReadout Observable State) : Prop :=
  readout.ThermodynamicFormulaDomainAt /\
    ∀ mu nu time,
      IntervalIntegrable
        (readout.thermalKernelIntegrandAt mu nu time)
        MeasureTheory.volume 0 readout.inverseTemperature /\
        readout.responseKernel mu nu time =
          intervalIntegral
            (readout.thermalKernelIntegrandAt mu nu time)
            0 readout.inverseTemperature MeasureTheory.volume

/--
Journal p. 78, equation (3):
`<a> = Tr(exp(-beta H) a) / Tr(exp(-beta H))`.
-/
def EquationThreeNormalizedThermalAverageAt
    (readout : NakanoFormulaReadout Observable State) : Prop :=
  readout.ThermodynamicFormulaDomainAt /\
    ∀ observable,
      readout.thermalAverageValueAt observable =
        readout.boltzmannWeightedTraceNumeratorAt observable /
          (readout.partitionTraceValue : Complex)

/--
Journal p. 78, equation (4): the diagonal-energy representation of the
thermal response kernel, with Boltzmann-difference quotient, two current
matrix elements, and the oscillatory energy-gap phase retained explicitly.
-/
def EquationFourSpectralKernelAt
    (readout : NakanoFormulaReadout Observable State) : Prop :=
  readout.ThermodynamicFormulaDomainAt /\
    (∀ m n,
      readout.energyLevel m ≠ readout.energyLevel n ->
        readout.boltzmannDifferenceQuotientAt m n =
          (readout.boltzmannWeightAt n - readout.boltzmannWeightAt m) /
            (readout.energyLevel m - readout.energyLevel n)) /\
      (∀ m n, readout.energyLevel m = readout.energyLevel n ->
        readout.boltzmannDifferenceQuotientAt m n =
          readout.inverseTemperature * readout.boltzmannWeightAt m) /\
      ∀ mu nu time,
        (∀ m : State,
          Summable
            (fun n : State =>
              readout.spectralKernelTermAt mu nu time m n)) /\
          Summable
            (fun m : State =>
              ∑' n : State,
                readout.spectralKernelTermAt mu nu time m n) /\
            readout.responseKernel mu nu time =
              (∑' m : State,
                ∑' n : State,
                  readout.spectralKernelTermAt mu nu time m n) /
                (readout.partitionSumAt : Complex)

def EquationsOneThroughFourAt
    (readout : NakanoFormulaReadout Observable State) : Prop :=
  readout.EquationOneCausalCurrentConvolutionAt /\
    readout.EquationTwoThermalKernelAt /\
      readout.EquationThreeNormalizedThermalAverageAt /\
        readout.EquationFourSpectralKernelAt

/--
Journal p. 78, equation (5): static conductivity is both the positive-time
kernel integral and the exact Boltzmann-weighted, energy-delta spectral sum.
-/
def EquationFiveStaticConductivityAt
    (readout : NakanoFormulaReadout Observable State) : Prop :=
  readout.ThermodynamicFormulaDomainAt /\
    ∀ mu,
      MeasureTheory.IntegrableOn
        (fun time => readout.responseKernel mu mu time)
        (Set.Ioi (0 : Real)) /\
        (readout.staticConductivityValueAt mu : Complex) =
          ∫ time in Set.Ioi (0 : Real),
            readout.responseKernel mu mu time /\
          (∀ n : State,
            Summable
              (fun m : State =>
                readout.spectralConductivityTermAt mu m n)) /\
            Summable
              (fun n : State =>
                readout.boltzmannWeightAt n *
                  ∑' m : State,
                    readout.spectralConductivityTermAt mu m n) /\
              readout.staticConductivityValueAt mu =
                (Real.pi * readout.reducedPlanckConstant /
                  (readout.boltzmannConstant * readout.temperature)) *
                  (∑' n : State,
                    readout.boltzmannWeightAt n *
                      ∑' m : State,
                        readout.spectralConductivityTermAt mu m n) /
                    readout.partitionSumAt

namespace Countermodels

/-- Positive thermal inputs and nonzero named outputs still do not retain the formulas. -/
def PositiveThermalInputsAndNamedOutputsAt
    (readout : NakanoFormulaReadout Observable) : Prop :=
  0 < readout.boltzmannConstant ∧
    0 < readout.temperature ∧
      0 < readout.reducedPlanckConstant ∧
        readout.inverseTemperature =
          1 / (readout.boltzmannConstant * readout.temperature) ∧
          0 < readout.partitionTraceValue ∧
            readout.currentResponse (0 : Fin 3) 0 ≠ 0 ∧
              readout.staticConductivityValueAt (0 : Fin 3) ≠ 0

def wrongNamedOutputs : NakanoFormulaReadout Unit where
  boltzmannConstant := 1
  temperature := 1
  inverseTemperature := 1
  reducedPlanckConstant := 1
  currentResponse := fun _ _ => 1
  electricField := fun _ _ => 0
  responseKernel := fun _ _ _ => 0
  currentProductObservableAt := fun _ _ _ _ => ()
  thermalAverageValueAt := fun _ => 0
  boltzmannWeightedTraceNumeratorAt := fun _ => 0
  partitionTraceValue := 1
  energyLevel := fun _ => 0
  currentMatrixElementValueAt := fun _ _ _ => 0
  boltzmannDifferenceQuotientAt := fun _ _ => 0
  deltaDistributionValueAt := fun _ => 0
  staticConductivityValueAt := fun _ => 1

theorem named_outputs_do_not_supply_equations_one_through_five :
    PositiveThermalInputsAndNamedOutputsAt wrongNamedOutputs ∧
      ¬wrongNamedOutputs.EquationsOneThroughFourAt ∧
        ¬wrongNamedOutputs.EquationFiveStaticConductivityAt := by
  refine ⟨by norm_num [PositiveThermalInputsAndNamedOutputsAt,
    wrongNamedOutputs], ?_, ?_⟩
  · intro equations
    have equationOne := equations.1 (0 : Fin 3) 0
    have equality := equationOne.2
    norm_num [wrongNamedOutputs, EquationOneCausalCurrentConvolutionAt,
      causalConvolutionIntegrandAt] at equality
  · intro equationFive
    have equality := (equationFive.2 (0 : Fin 3)).2.1
    norm_num [wrongNamedOutputs] at equality

end Countermodels

end NakanoFormulaReadout

/-- Equation (7): resonant interaction modes and their memory-kernel weights. -/
structure FrequencyResolvedInteractionReadout where
  reducedPlanckConstantValue : Real
  firstUnperturbedEnergyValue : Real
  secondUnperturbedEnergyValue : Real
  resonantFrequencyValue : Real
  resonantInteractionMatrixElementValue : Real
  offResonantFrequencyValue : Real
  offResonantInteractionMatrixElementValue : Real
  zeroFrequencyDoubleCommutatorWeightValue : Real
  resonantDoubleCommutatorWeightValue : Real
  equilibriumCurrentVarianceValue : Real
  interactionEvolutionRealPartValueAt : Real -> Real
  memoryFunctionValueAt : Real -> Real

namespace FrequencyResolvedInteractionReadout

def RetainsPrintedFrequencySectorsAndMemoryKernel
    (readout : FrequencyResolvedInteractionReadout) : Prop :=
  0 < readout.reducedPlanckConstantValue ∧
    0 < readout.resonantFrequencyValue ∧
      readout.secondUnperturbedEnergyValue =
          readout.firstUnperturbedEnergyValue +
            readout.reducedPlanckConstantValue *
              readout.resonantFrequencyValue ∧
        readout.resonantInteractionMatrixElementValue ≠ 0 ∧
          readout.offResonantFrequencyValue ≠
              readout.resonantFrequencyValue ∧
            readout.offResonantInteractionMatrixElementValue = 0 ∧
              0 < readout.equilibriumCurrentVarianceValue ∧
                0 < readout.zeroFrequencyDoubleCommutatorWeightValue ∧
                  0 < readout.resonantDoubleCommutatorWeightValue ∧
                    (∀ time,
                      readout.interactionEvolutionRealPartValueAt time =
                        readout.resonantInteractionMatrixElementValue *
                          Real.cos
                            (readout.resonantFrequencyValue * time)) ∧
                      ∀ time,
                        readout.memoryFunctionValueAt time =
                          (readout.zeroFrequencyDoubleCommutatorWeightValue +
                            readout.resonantDoubleCommutatorWeightValue *
                              Real.cos
                                (readout.resonantFrequencyValue * time)) /
                            (readout.reducedPlanckConstantValue ^ 2 *
                              readout.equilibriumCurrentVarianceValue)

noncomputable def physicalFrequencyResolvedInteraction :
    FrequencyResolvedInteractionReadout where
  reducedPlanckConstantValue := 1
  firstUnperturbedEnergyValue := 0
  secondUnperturbedEnergyValue := 1
  resonantFrequencyValue := 1
  resonantInteractionMatrixElementValue := 1
  offResonantFrequencyValue := 2
  offResonantInteractionMatrixElementValue := 0
  zeroFrequencyDoubleCommutatorWeightValue := 2
  resonantDoubleCommutatorWeightValue := 1
  equilibriumCurrentVarianceValue := 2
  interactionEvolutionRealPartValueAt := fun time => Real.cos time
  memoryFunctionValueAt := fun time => (2 + Real.cos time) / 2

theorem original_frequency_sectors_realize_the_double_commutator_memory_kernel :
    physicalFrequencyResolvedInteraction
      |>.RetainsPrintedFrequencySectorsAndMemoryKernel := by
  norm_num [RetainsPrintedFrequencySectorsAndMemoryKernel,
    physicalFrequencyResolvedInteraction]

end FrequencyResolvedInteractionReadout

/-- Equations (7)-(9): perturbative memory, relaxation ansatz, and transport. -/
structure RelaxationMemoryConductivityReadout where
  boltzmannConstantValue : Real
  temperatureValue : Real
  inverseTemperatureValue : Real
  reducedPlanckConstantValue : Real
  equilibriumCurrentVarianceValue : Real
  memoryFunctionValueAt : Real -> Real
  perturbativeKernelValueAt : Real -> Real
  relaxationAmplitudeValue : Real
  relaxationDecayRateValue : Real
  asymptoticKernelValueAt : Real -> Real
  zeroFrequencyCollisionWeightValue : Real
  approximateConductivityValue : Real

namespace RelaxationMemoryConductivityReadout

def RetainsPrintedSecondOrderMemoryExpansion
    (readout : RelaxationMemoryConductivityReadout) : Prop :=
  0 < readout.boltzmannConstantValue ∧
    0 < readout.temperatureValue ∧
      0 < readout.reducedPlanckConstantValue ∧
        readout.inverseTemperatureValue =
            1 / (readout.boltzmannConstantValue * readout.temperatureValue) ∧
          0 < readout.equilibriumCurrentVarianceValue ∧
            ∀ time,
              0 ≤ time →
                readout.perturbativeKernelValueAt time =
                  readout.inverseTemperatureValue *
                    readout.equilibriumCurrentVarianceValue *
                      (1 - intervalIntegral
                        (fun earlier =>
                          (time - earlier) *
                            readout.memoryFunctionValueAt earlier)
                        0 time MeasureTheory.volume)

def RetainsPrintedSingleRelaxationTimeTail
    (readout : RelaxationMemoryConductivityReadout) : Prop :=
  0 < readout.relaxationAmplitudeValue ∧
    readout.relaxationAmplitudeValue =
        readout.inverseTemperatureValue *
          readout.equilibriumCurrentVarianceValue ∧
      0 < readout.relaxationDecayRateValue ∧
        ∀ time,
          0 ≤ time →
            readout.asymptoticKernelValueAt time =
              readout.relaxationAmplitudeValue *
                Real.exp (-readout.relaxationDecayRateValue * time)

def RetainsPrintedZeroFrequencyConductivity
    (readout : RelaxationMemoryConductivityReadout) : Prop :=
  0 < readout.zeroFrequencyCollisionWeightValue ∧
    0 < readout.approximateConductivityValue ∧
      readout.approximateConductivityValue *
          (Real.pi * readout.boltzmannConstantValue *
            readout.temperatureValue *
              readout.zeroFrequencyCollisionWeightValue) =
        (readout.reducedPlanckConstantValue *
          readout.equilibriumCurrentVarianceValue) ^ 2

def RetainsEquationsSevenEightAndNine
    (readout : RelaxationMemoryConductivityReadout) : Prop :=
  readout.RetainsPrintedSecondOrderMemoryExpansion ∧
    readout.RetainsPrintedSingleRelaxationTimeTail ∧
      readout.RetainsPrintedZeroFrequencyConductivity

noncomputable def physicalMemoryRelaxationConductivity :
    RelaxationMemoryConductivityReadout where
  boltzmannConstantValue := 1
  temperatureValue := 1
  inverseTemperatureValue := 1
  reducedPlanckConstantValue := 1
  equilibriumCurrentVarianceValue := 2
  memoryFunctionValueAt := fun time => (2 + Real.cos time) / 2
  perturbativeKernelValueAt := fun time =>
    2 * (1 - intervalIntegral
      (fun earlier =>
        (time - earlier) * ((2 + Real.cos earlier) / 2))
      0 time MeasureTheory.volume)
  relaxationAmplitudeValue := 2
  relaxationDecayRateValue := 1
  asymptoticKernelValueAt := fun time => 2 * Real.exp (-time)
  zeroFrequencyCollisionWeightValue := 2
  approximateConductivityValue := 2 / Real.pi

theorem original_memory_relaxation_and_zero_frequency_conductivity_are_inhabited :
    physicalMemoryRelaxationConductivity.RetainsEquationsSevenEightAndNine := by
  have piPositive : 0 < Real.pi := Real.pi_pos
  constructor
  · norm_num [RetainsPrintedSecondOrderMemoryExpansion,
      physicalMemoryRelaxationConductivity]
  constructor
  · norm_num [RetainsPrintedSingleRelaxationTimeTail,
      physicalMemoryRelaxationConductivity]
  · constructor
    · norm_num [physicalMemoryRelaxationConductivity]
    constructor
    · exact div_pos (by norm_num) piPositive
    · change (2 / Real.pi) * (Real.pi * 1 * 1 * 2) = (1 * 2) ^ 2
      field_simp

theorem printed_memory_kernel_starts_at_the_equilibrium_current_variance :
    physicalMemoryRelaxationConductivity.perturbativeKernelValueAt 0 = 2 := by
  simp [physicalMemoryRelaxationConductivity]

end RelaxationMemoryConductivityReadout

structure NakanoTypes where
  Regime : Type uRegime
  System : Type uSystem
  Temperature : Type uTemperature
  Time : Type uTime
  Protocol : Type uProtocol
  Force : Type uForce
  Flux : Type uFlux
  Hamiltonian : Type uHamiltonian
  KernelValue : Type uKernel
  TransportValue : Type uTransport
  Subsystem : Type uSubsystem
  Interaction : Type uInteraction
  Observable : Type uObservable
  [observableRing : Ring Observable]
  [observableAlgebra : Algebra Complex Observable]
  [observableStarRing : StarRing Observable]
  EnergyState : Type := Nat
  [energyStateCountable : Countable EnergyState]

attribute [instance] NakanoTypes.observableRing NakanoTypes.observableAlgebra
  NakanoTypes.observableStarRing NakanoTypes.energyStateCountable

noncomputable abbrev canonicalEnsemble (State : Type) (energy : State -> Real) (inverseTemperature : Real) :
    ThermalTransitionSpectrum.CanonicalEnsemble where
  State := State
  stateMeasurable := ⊤
  stateMeasure := @MeasureTheory.Measure.count State ⊤
  energy := energy
  inverseTemperature := inverseTemperature

structure ConductivityFramework (T : NakanoTypes) where
  equilibriumRegime : T.Regime
  selectedSystem : T.System
  selectedTemperature : T.Temperature
  arbitraryTimeFieldProtocol : T.Protocol
  electricField : T.Force
  selectedCurrent : T.Flux
  unperturbedHamiltonian : T.Hamiltonian
  selectedSubsystem : T.Subsystem
  pairInteraction : T.Interaction
  formulaBoltzmannConstantValue : Real
  formulaTemperatureValue : Real
  formulaInverseTemperatureValue : Real
  formulaReducedPlanckConstantValue : Real
  formulaCurrentResponseValueAt : Fin 3 -> Real -> Complex
  formulaElectricFieldValueAt : Fin 3 -> Real -> Complex
  formulaEnergyLevelValueAt : T.EnergyState -> Real
  canonicalOperators : ThermalTransitionSpectrum.CanonicalOperatorCorrelation.Operators T.Observable
    (canonicalEnsemble T.EnergyState formulaEnergyLevelValueAt formulaInverseTemperatureValue)
  hamiltonianOperatorAt : T.Hamiltonian -> T.Observable
  currentOperatorAt : Fin 3 -> T.Observable
  formulaDeltaDistributionValueAt : Real -> Real
  formulaStaticConductivityValueAt : Fin 3 -> Real
  formulaApproximateConductivityValueAt : Fin 3 -> Real
  frequencyResolvedInteractionReadout : FrequencyResolvedInteractionReadout
  relaxationMemoryConductivityReadout : RelaxationMemoryConductivityReadout
  formulaTimeAt : Real -> T.Time
  formulaCurrentResponseValueRepresentsAt :
    Complex -> Fin 3 -> Real -> T.Time -> T.Flux -> T.System -> T.Regime -> Prop
  formulaElectricFieldValueRepresentsAt :
    Complex -> Fin 3 -> Real -> T.Time -> T.Force -> T.System -> T.Regime -> Prop
  formulaResponseKernelValueRepresentsAt :
    Complex -> Fin 3 -> Fin 3 -> Real -> T.Time -> T.KernelValue ->
      T.System -> T.Flux -> T.Force -> T.Regime -> Prop
  formulaStaticConductivityValueRepresentsAt :
    Real -> Fin 3 -> T.TransportValue -> T.System -> T.Flux -> T.Force ->
      T.Regime -> Prop
  formulaApproximateConductivityValueRepresentsAt :
    Real -> Fin 3 -> T.TransportValue -> T.System -> T.Flux -> T.Force ->
      T.Regime -> Prop
  selectedTimeSector : T.Time → Prop
  validity : ValidityContext T.System T.Regime

  timeNotLaterThan : T.Time → T.Time → Prop
  electricFieldPresentAt :
    T.Protocol → T.Force → T.System → T.Time → T.Regime → Prop
  currentResponsePresentAt :
    T.Flux → T.System → T.Time → T.Regime → Prop
  currentResponseDependsOnFieldAt :
    T.Flux → T.Protocol → T.Force → T.System →
      T.Time → T.Time → T.Regime → Prop
  responseKernelSupportsAt :
    T.System → T.Flux → T.Force → T.Time → T.Time → T.Regime → Prop

  responseKernelAt :
    T.System → T.Flux → T.Force → T.Time → T.KernelValue
  staticConductivityAt :
    T.System → T.Flux → T.Force → T.TransportValue
  approximateConductivityAt :
    T.System → T.Flux → T.Force → T.TransportValue

  equilibriumAt : T.System → T.Temperature → T.Regime → Prop
  linearResponseRegimeAt : T.System → T.Regime → Prop
  protocolHasArbitraryTimeDependenceAt :
    T.Protocol → T.Force → T.System → T.Regime → Prop
  electricFieldActsOnSystemAt :
    T.Force → T.System → T.Regime → Prop
  currentComponentSelectedAt :
    T.Flux → T.System → T.Regime → Prop
  naturalMotionGeneratedBy :
    T.Hamiltonian → T.System → T.Regime → Prop
  currentOperatorAvailableAt :
    T.Flux → T.Hamiltonian → T.System → Prop

  pulseResponseCalculationAt : T.System → Prop
  causalCurrentConvolutionAt :
    T.System → T.Protocol → T.Force → T.Flux → T.Regime → Prop
  thermalCurrentCorrelationRepresentsKernelAt :
    T.KernelValue → T.System → T.Flux → T.Force →
      T.Time → T.Regime → Prop

  staticConductivityCalculationAt : T.System → Prop
  staticConductivityFromKernelAt :
    T.TransportValue → (T.Time → T.KernelValue) →
      T.System → T.Flux → T.Force → T.Regime → Prop
  staticConductivityValueRepresentsAt :
    T.TransportValue → T.System → T.Flux → T.Force → T.Regime → Prop
  exactSpectralConductivityFormulaAt : T.System → T.Flux → Prop

  HamiltonianDecomposesIntoIndependentPartAndInteractionAt :
    T.Hamiltonian → T.Interaction → T.System → Prop
  subsystemMovesIndependentlyInUnperturbedPartAt :
    T.Subsystem → T.Hamiltonian → T.System → Prop
  interactionActsPairwiseBetweenSubsystemsAt :
    T.Interaction → T.System → Prop
  interactionTreatedPerturbativelyAt :
    T.Interaction → T.Hamiltonian → T.System → Prop
  oneRelaxationTimeAssumedAt : T.System → T.Flux → Prop
  responseKernelDecaysToZeroAtLongTime :
    T.System → T.Flux → T.Force → Prop
  relaxationApproximationCalculationAt : T.System → Prop
  approximateConductivityValueRepresentsAt :
    T.TransportValue → T.System → T.Flux → T.Force → T.Regime → Prop

  exactFormulaDirectlyEvaluableAtPresent : T.System → Prop
  approximationRestrictedToTypicalCaseAt : T.System → Prop
  broadMaterialCalculationClaimEstablishedInPaper : T.System → Prop
  broadMaterialCalculationSuggestedByPaper : T.System → Prop

namespace ConductivityFramework

variable {T : NakanoTypes}

open ThermalTransitionSpectrum
open CanonicalOperatorCorrelation

noncomputable def formulaResponseKernelValueAt (framework : ConductivityFramework T)
    (mu nu : Fin 3) (time : Real) : Complex :=
  framework.canonicalOperators.thermalIntegral (framework.currentOperatorAt nu) (framework.currentOperatorAt mu) time

noncomputable def formulaCurrentProductObservableAt (framework : ConductivityFramework T)
    (mu nu : Fin 3) (lambda time : Real) : T.Observable :=
  framework.canonicalOperators.imaginaryConjugate lambda (framework.currentOperatorAt nu) *
    framework.canonicalOperators.heisenberg time (framework.currentOperatorAt mu)

noncomputable def formulaThermalAverageValueAt (framework : ConductivityFramework T) : T.Observable -> Complex :=
  framework.canonicalOperators.normalizedMean

noncomputable def formulaBoltzmannWeightedTraceNumeratorAt (framework : ConductivityFramework T)
    (observable : T.Observable) : Complex :=
  framework.canonicalOperators.trace (framework.canonicalOperators.gibbsWeight * observable)

noncomputable def formulaPartitionTraceValue (framework : ConductivityFramework T) : Real :=
  (canonicalEnsemble T.EnergyState framework.formulaEnergyLevelValueAt framework.formulaInverseTemperatureValue).partition

def formulaCurrentMatrixElementValueAt (framework : ConductivityFramework T)
    (mu : Fin 3) : T.EnergyState -> T.EnergyState -> Complex :=
  framework.canonicalOperators.coefficients (framework.currentOperatorAt mu)

noncomputable def formulaBoltzmannDifferenceQuotientAt (framework : ConductivityFramework T) :
    T.EnergyState -> T.EnergyState -> Real :=
  boltzmannDividedDifference
    (canonicalEnsemble T.EnergyState framework.formulaEnergyLevelValueAt framework.formulaInverseTemperatureValue)

noncomputable def selectedCurrentFamily (framework : ConductivityFramework T)
    (mu nu : Fin 3) : SpectralFamily (T.EnergyState × T.EnergyState) where
  ensemble := canonicalEnsemble T.EnergyState framework.formulaEnergyLevelValueAt framework.formulaInverseTemperatureValue
  firstOperator := framework.formulaCurrentMatrixElementValueAt nu
  secondOperator := framework.formulaCurrentMatrixElementValueAt mu
  Transition := fun _ => Unit
  transitionMeasurable := fun _ => ⊤
  transitionMeasure := fun _ => MeasureTheory.Measure.dirac ()
  initial := fun states _ => states.1
  final := fun states _ => states.2

def thermalKernelCalculationAt (framework : ConductivityFramework T) (system : T.System) : Prop :=
  system = framework.selectedSystem ∧ ∀ mu nu time,
    IntervalIntegrable
      (framework.canonicalOperators.thermalIntegrand (framework.currentOperatorAt nu) (framework.currentOperatorAt mu) time)
        MeasureTheory.volume 0 framework.formulaInverseTemperatureValue ∧
    framework.formulaResponseKernelValueAt mu nu time =
      timeCorrelation (framework.selectedCurrentFamily mu nu) framework.canonicalOperators.hbar time

/-- Nakano's selected current-response problem with explicit time support. -/
def toResponseCausalityContext
    (framework : ConductivityFramework T) :
    ResponseCausalityContext
      T.System T.Protocol T.Force T.Flux T.Time T.Regime where
  notLaterThan := framework.timeNotLaterThan
  stimulusPresentAt := framework.electricFieldPresentAt
  responsePresentAt := framework.currentResponsePresentAt
  responseDependsOnAt := framework.currentResponseDependsOnFieldAt
  responseKernelSupportsAt := fun system sourceTime responseTime regime =>
    framework.responseKernelSupportsAt
      system framework.selectedCurrent framework.electricField
        sourceTime responseTime regime

def RetardedCurrentResponseAt
    (framework : ConductivityFramework T) : Prop :=
  framework.toResponseCausalityContext.RetardedResponseAt
    framework.arbitraryTimeFieldProtocol framework.electricField
      framework.selectedCurrent framework.selectedSystem
        framework.equilibriumRegime

/--
Exact logical output of Nakano's upper-limit-`t` convolution and pulse-response
calculation.  The time integral itself remains imported.

Primary-source anchor: pp. 77-78, equations (1)-(4).
-/
def RetardedKernelCalculation
    (framework : ConductivityFramework T) : Prop :=
  framework.toResponseCausalityContext.KernelPastSupportedAt
      framework.selectedSystem framework.equilibriumRegime ∧
    framework.toResponseCausalityContext.KernelRepresentsResponseAt
        framework.arbitraryTimeFieldProtocol framework.electricField
          framework.selectedCurrent framework.selectedSystem
            framework.equilibriumRegime ∧
      framework.toResponseCausalityContext.KernelResponseWitnessAt
        framework.arbitraryTimeFieldProtocol framework.electricField
          framework.selectedCurrent framework.selectedSystem
            framework.equilibriumRegime

theorem retarded_kernel_calculation_realizes_retarded_current_response
    (framework : ConductivityFramework T)
    (calculation : framework.RetardedKernelCalculation) :
    framework.RetardedCurrentResponseAt :=
  framework.toResponseCausalityContext
    |>.retarded_kernel_representation_with_witness_realizes_retarded_response
      framework.arbitraryTimeFieldProtocol framework.electricField
        framework.selectedCurrent framework.selectedSystem
          framework.equilibriumRegime
      calculation.1 calculation.2.1 calculation.2.2

def toLinearResponseTransportContext
    (framework : ConductivityFramework T) :
    LinearResponseTransportContext
      T.System T.Regime T.Temperature T.Protocol T.Force T.Flux T.Time
        T.KernelValue T.TransportValue where
  validity := framework.validity
  selectedSystem := framework.selectedSystem
  selectedRegime := framework.equilibriumRegime
  selectedTemperature := framework.selectedTemperature
  selectedProtocol := framework.arbitraryTimeFieldProtocol
  selectedForce := framework.electricField
  selectedFlux := framework.selectedCurrent
  selectedKernelSector := framework.selectedTimeSector
  responseKernelAt := framework.responseKernelAt
  transportValueAt := framework.staticConductivityAt
  equilibriumAt := framework.equilibriumAt
  linearResponseRegimeAt := framework.linearResponseRegimeAt
  protocolAdmissibleAt :=
    framework.protocolHasArbitraryTimeDependenceAt
  fluxReadoutSelectedAt := framework.currentComponentSelectedAt
  causalLinearResponseAt := fun system protocol force flux regime =>
    framework.causalCurrentConvolutionAt
        system protocol force flux regime ∧
      framework.toResponseCausalityContext.RetardedResponseAt
        protocol force flux system regime
  equilibriumCorrelationRepresentsKernelAt :=
    framework.thermalCurrentCorrelationRepresentsKernelAt
  transportFromKernelFamilyAt :=
    framework.staticConductivityFromKernelAt
  transportValueRepresentsAt :=
    framework.staticConductivityValueRepresentsAt
  responseCalculation := framework.pulseResponseCalculationAt
  equilibriumKernelCalculation := framework.thermalKernelCalculationAt
  transportCalculation := framework.staticConductivityCalculationAt

/--
The exact proof-free shared model selected by Nakano's conductivity route.
-/
def linearResponseTransportModel
    (framework : ConductivityFramework T) :
    LinearResponseTransportCalculationModel
      T.System T.Regime T.Temperature T.Protocol T.Force T.Flux T.Time
        T.KernelValue T.TransportValue :=
  framework.toLinearResponseTransportContext.calculationModel

theorem linear_response_transport_model_retains_paper_semantics
    (framework : ConductivityFramework T) :
    framework.toLinearResponseTransportContext
      |>.SelectedLinearResponseTransportSemanticsAt
        framework.linearResponseTransportModel :=
  rfl

/--
Nakano's shared model retains the equilibrium conductor, equilibrium regime,
temperature, arbitrary-time electric-field protocol, electric field, and
selected current as six distinct physical indices.

Primary-source anchors: pp. 77-79, equations (1)-(8).
-/
theorem linear_response_transport_model_retains_all_physical_indices
    (framework : ConductivityFramework T) :
    framework.linearResponseTransportModel.system =
        framework.selectedSystem ∧
      framework.linearResponseTransportModel.regime =
          framework.equilibriumRegime ∧
        framework.linearResponseTransportModel.temperature =
            framework.selectedTemperature ∧
          framework.linearResponseTransportModel.protocol =
              framework.arbitraryTimeFieldProtocol ∧
            framework.linearResponseTransportModel.force =
                framework.electricField ∧
              framework.linearResponseTransportModel.flux =
                  framework.selectedCurrent := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
Nakano's selected conductivity calculation is distinct from the exact
conductivity theory using it and from the represented equilibrium conductor.

Primary-source anchors: pp. 77-78 for the arbitrary-time response and thermal
kernel; pp. 78-79 for static conductivity and its physical interpretation.
-/
def toLinearResponseTransportInterpretation
    (framework : ConductivityFramework T) :
    LinearResponseTransportInterpretation
      NakanoResponseTheory NakanoResponseWorld
      T.System T.Regime T.Temperature T.Protocol T.Force T.Flux T.Time
        T.KernelValue T.TransportValue where
  theoryUsesLinearResponseModel :=
    fun theory model =>
      theory = .exactConductivityTheory ∧
        model = framework.linearResponseTransportModel ∧
          model.Setup ∧
            framework.electricFieldActsOnSystemAt
                framework.electricField framework.selectedSystem
                  framework.equilibriumRegime ∧
              framework.naturalMotionGeneratedBy
                  framework.unperturbedHamiltonian framework.selectedSystem
                    framework.equilibriumRegime ∧
                framework.currentOperatorAvailableAt
                  framework.selectedCurrent framework.unperturbedHamiltonian
                    framework.selectedSystem
  linearResponseModelRepresentsWorld :=
    fun model world =>
      model = framework.linearResponseTransportModel ∧
        world = .selectedEquilibriumConductor ∧
          model.Setup
  theoryClaim :=
    fun theory model claim =>
      theory = .exactConductivityTheory ∧
        model = framework.linearResponseTransportModel ∧
          (framework.toLinearResponseTransportContext
            |>.ClaimHoldsAt model claim)
  physicalClaim :=
    fun world model claim =>
      world = .selectedEquilibriumConductor ∧
        model = framework.linearResponseTransportModel ∧
          (framework.toLinearResponseTransportContext
            |>.ClaimHoldsAt model claim)

def ArbitraryFieldResponseSetup
    (framework : ConductivityFramework T) : Prop :=
  framework.linearResponseTransportModel.Setup ∧
    framework.electricFieldActsOnSystemAt
        framework.electricField framework.selectedSystem
          framework.equilibriumRegime ∧
      framework.naturalMotionGeneratedBy
          framework.unperturbedHamiltonian framework.selectedSystem
            framework.equilibriumRegime ∧
        framework.currentOperatorAvailableAt
          framework.selectedCurrent framework.unperturbedHamiltonian
            framework.selectedSystem

/--
The selected value-level equation readout attached to Nakano's physical
conductivity route. This remains paper-local: the shared transport framework
receives only the repeated response/kernel/transport inference pattern, not
Nakano's trace normalization or spectral conventions.
-/
noncomputable def selectedNakanoFormulaReadout
    (framework : ConductivityFramework T) :
    NakanoFormulaReadout T.Observable T.EnergyState where
  boltzmannConstant := framework.formulaBoltzmannConstantValue
  temperature := framework.formulaTemperatureValue
  inverseTemperature := framework.formulaInverseTemperatureValue
  reducedPlanckConstant := framework.formulaReducedPlanckConstantValue
  currentResponse := framework.formulaCurrentResponseValueAt
  electricField := framework.formulaElectricFieldValueAt
  responseKernel := framework.formulaResponseKernelValueAt
  currentProductObservableAt := framework.formulaCurrentProductObservableAt
  thermalAverageValueAt := framework.formulaThermalAverageValueAt
  boltzmannWeightedTraceNumeratorAt :=
    framework.formulaBoltzmannWeightedTraceNumeratorAt
  partitionTraceValue := framework.formulaPartitionTraceValue
  energyLevel := framework.formulaEnergyLevelValueAt
  currentMatrixElementValueAt := framework.formulaCurrentMatrixElementValueAt
  boltzmannDifferenceQuotientAt :=
    framework.formulaBoltzmannDifferenceQuotientAt
  deltaDistributionValueAt := framework.formulaDeltaDistributionValueAt
  staticConductivityValueAt := framework.formulaStaticConductivityValueAt

/--
The real/complex equation readout is not allowed to float beside the physical
route. Each displayed current, field, kernel, and static-conductivity value
must be represented as the selected paper-local current, electric field,
kernel family, and transport value at the corresponding real time.
-/
def FormulaReadoutRepresentsSelectedPhysicsAt
    (framework : ConductivityFramework T) : Prop :=
  (∀ mu time,
    framework.formulaCurrentResponseValueRepresentsAt
      (framework.formulaCurrentResponseValueAt mu time) mu time
      (framework.formulaTimeAt time) framework.selectedCurrent
      framework.selectedSystem framework.equilibriumRegime) ∧
    (∀ nu time,
      framework.formulaElectricFieldValueRepresentsAt
        (framework.formulaElectricFieldValueAt nu time) nu time
        (framework.formulaTimeAt time) framework.electricField
        framework.selectedSystem framework.equilibriumRegime) ∧
      (∀ mu nu time,
        framework.formulaResponseKernelValueRepresentsAt
          (framework.formulaResponseKernelValueAt mu nu time) mu nu time
          (framework.formulaTimeAt time)
          (framework.responseKernelAt framework.selectedSystem
            framework.selectedCurrent framework.electricField
              (framework.formulaTimeAt time))
          framework.selectedSystem framework.selectedCurrent
            framework.electricField framework.equilibriumRegime) ∧
        ∀ mu,
          framework.formulaStaticConductivityValueRepresentsAt
            (framework.formulaStaticConductivityValueAt mu) mu
            (framework.staticConductivityAt framework.selectedSystem
              framework.selectedCurrent framework.electricField)
            framework.selectedSystem framework.selectedCurrent
              framework.electricField framework.equilibriumRegime

def EquationsOneThroughFourFormulaAt
    (framework : ConductivityFramework T) : Prop :=
  framework.FormulaReadoutRepresentsSelectedPhysicsAt ∧
    (framework.selectedNakanoFormulaReadout
      |>.EquationsOneThroughFourAt)

def EquationFiveStaticConductivityFormulaAt
    (framework : ConductivityFramework T) : Prop :=
  framework.FormulaReadoutRepresentsSelectedPhysicsAt ∧
    (framework.selectedNakanoFormulaReadout
      |>.EquationFiveStaticConductivityAt)

section CanonicalOperatorDerivation

open MeasureTheory
open CanonicalOperatorCorrelation.Operators
set_option backward.isDefEq.respectTransparency false
local instance : MeasurableSpace T.EnergyState := ⊤

/-- Discrete energy representation and lower trace/interchange/summability
domains. Neither the printed spectral kernel nor equations (2)-(4) are inputs. -/
def CanonicalOperatorKernelDomainsAt (framework : ConductivityFramework T) : Prop :=
  framework.canonicalOperators.RepresentationAt ∧
  framework.canonicalOperators.hbar = framework.formulaReducedPlanckConstantValue ∧
  framework.canonicalOperators.hamiltonian = framework.hamiltonianOperatorAt framework.unperturbedHamiltonian ∧
  (∀ mu, star (framework.currentOperatorAt mu) = framework.currentOperatorAt mu) ∧
  0 < framework.formulaBoltzmannConstantValue ∧ 0 < framework.formulaTemperatureValue ∧
  framework.formulaInverseTemperatureValue = 1 / (framework.formulaBoltzmannConstantValue * framework.formulaTemperatureValue) ∧
  ∀ mu nu time,
    framework.canonicalOperators.PairTraceDomainsAt (framework.currentOperatorAt nu) (framework.currentOperatorAt mu) time ∧
    IntegralInterchangeAt (framework.selectedCurrentFamily mu nu) framework.canonicalOperators.hbar time ∧
    Integrable (timeIntegrand (framework.selectedCurrentFamily mu nu) framework.canonicalOperators.hbar time)
      (framework.selectedCurrentFamily mu nu).canonicalPairMeasure ∧
    (∀ initial, Summable (fun final =>
      framework.selectedNakanoFormulaReadout.spectralKernelTermAt mu nu time initial final)) ∧
    Summable (fun initial => ∑' final,
      framework.selectedNakanoFormulaReadout.spectralKernelTermAt mu nu time initial final)

theorem the_readout_population_is_the_same_hamiltonian_gibbs_weight
    (framework : ConductivityFramework T) (state : T.EnergyState) :
    framework.selectedNakanoFormulaReadout.boltzmannWeightAt state =
      (canonicalEnsemble T.EnergyState framework.formulaEnergyLevelValueAt framework.formulaInverseTemperatureValue).boltzmannWeight state := by
  simp only [selectedNakanoFormulaReadout, NakanoFormulaReadout.boltzmannWeightAt,
    CanonicalEnsemble.boltzmannWeight, neg_mul]

theorem the_actual_operator_domain_supplies_the_thermal_normalization
    (framework : ConductivityFramework T) (domains : framework.CanonicalOperatorKernelDomainsAt) :
    framework.selectedNakanoFormulaReadout.ThermodynamicFormulaDomainAt := by
  obtain ⟨representation, hbar, _hamiltonian, _currents, positiveK, positiveT, beta, _integrals⟩ := domains
  refine ⟨positiveK, positiveT, ?_, beta, ?_, ?_, representation.1.2⟩
  · change 0 < framework.formulaReducedPlanckConstantValue
    rw [← hbar]
    exact representation.2.2.1
  · have summable := (integrable_count_iff.mp representation.1.1).of_norm
    convert summable using 1
    funext state
    exact framework.the_readout_population_is_the_same_hamiltonian_gibbs_weight state
  · change (canonicalEnsemble T.EnergyState framework.formulaEnergyLevelValueAt framework.formulaInverseTemperatureValue).partition =
      ∑' state : T.EnergyState, framework.selectedNakanoFormulaReadout.boltzmannWeightAt state
    rw [CanonicalEnsemble.partition, integral_countable' representation.1.1]
    simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    exact tsum_congr (fun state => (framework.the_readout_population_is_the_same_hamiltonian_gibbs_weight state).symm)

theorem the_same_current_operators_derive_the_full_canonical_kernel
    (framework : ConductivityFramework T) (domains : framework.CanonicalOperatorKernelDomainsAt)
    (mu nu : Fin 3) (time : Real) :
    IntervalIntegrable
      (framework.canonicalOperators.thermalIntegrand (framework.currentOperatorAt nu) (framework.currentOperatorAt mu) time)
        volume 0 framework.formulaInverseTemperatureValue ∧
    framework.formulaResponseKernelValueAt mu nu time =
      timeCorrelation (framework.selectedCurrentFamily mu nu) framework.canonicalOperators.hbar time := by
  obtain ⟨_normalizable, _beta, _hbar, _count, _faithful, _identity, _adjoint,
    _hamiltonianHermitian, _hamiltonian, exponential, partition⟩ := domains.1
  have analytic := domains.2.2.2.2.2.2.2 mu nu time
  exact the_actual_thermal_trace_derives_the_full_canonical_correlation
    (framework.selectedCurrentFamily mu nu) framework.canonicalOperators
    (framework.currentOperatorAt nu) (framework.currentOperatorAt mu)
    exponential partition rfl rfl time analytic.1 analytic.2.1

theorem the_actual_operator_trace_derives_equations_two_and_three
    (framework : ConductivityFramework T) (domains : framework.CanonicalOperatorKernelDomainsAt) :
    framework.selectedNakanoFormulaReadout.EquationTwoThermalKernelAt ∧
      framework.selectedNakanoFormulaReadout.EquationThreeNormalizedThermalAverageAt := by
  have thermal := framework.the_actual_operator_domain_supplies_the_thermal_normalization domains
  constructor
  · refine ⟨thermal, ?_⟩
    intro mu nu time
    exact ⟨(framework.the_same_current_operators_derive_the_full_canonical_kernel domains mu nu time).1, rfl⟩
  · refine ⟨thermal, ?_⟩
    intro observable
    change framework.canonicalOperators.trace (framework.canonicalOperators.gibbsWeight * observable) /
      framework.canonicalOperators.trace framework.canonicalOperators.gibbsWeight =
        framework.canonicalOperators.trace (framework.canonicalOperators.gibbsWeight * observable) /
          (framework.formulaPartitionTraceValue : Complex)
    obtain ⟨_normalizable, _beta, _hbar, _count, _faithful, _identity, _adjoint,
      _hamiltonianHermitian, _hamiltonian, _exponential, partition⟩ := domains.1
    rw [partition]
    rfl

theorem the_actual_pair_integrand_is_the_printed_term_over_the_partition
    (framework : ConductivityFramework T) (hbar : framework.canonicalOperators.hbar = framework.formulaReducedPlanckConstantValue)
    (mu nu : Fin 3) (time : Real) (initial final : T.EnergyState) :
    timeIntegrand (framework.selectedCurrentFamily mu nu) framework.canonicalOperators.hbar time (initial, final) =
      framework.selectedNakanoFormulaReadout.spectralKernelTermAt mu nu time initial final /
        (framework.formulaPartitionTraceValue : Complex) := by
  simp only [timeIntegrand, phase, SpectralFamily.canonicalResponsePairIntegrand,
    SpectralFamily.canonicalForwardIntegrand, SpectralFamily.pairEnergyGap, selectedCurrentFamily,
    CanonicalEnsemble.density, CanonicalEnsemble.boltzmannWeight,
    selectedNakanoFormulaReadout, NakanoFormulaReadout.spectralKernelTermAt,
    formulaBoltzmannDifferenceQuotientAt, boltzmannDividedDifference, hbar, formulaPartitionTraceValue]
  push_cast
  ring

theorem the_operator_trace_and_interchange_derive_equation_four
    (framework : ConductivityFramework T) (domains : framework.CanonicalOperatorKernelDomainsAt) :
    framework.selectedNakanoFormulaReadout.EquationFourSpectralKernelAt := by
  have thermal := framework.the_actual_operator_domain_supplies_the_thermal_normalization domains
  refine ⟨thermal, ?_, ?_, ?_⟩
  · intro initial final differentEnergy
    change boltzmannDividedDifference
      (canonicalEnsemble T.EnergyState framework.formulaEnergyLevelValueAt framework.formulaInverseTemperatureValue) initial final =
        (framework.selectedNakanoFormulaReadout.boltzmannWeightAt final -
          framework.selectedNakanoFormulaReadout.boltzmannWeightAt initial) /
          (framework.formulaEnergyLevelValueAt initial - framework.formulaEnergyLevelValueAt final)
    rw [framework.the_readout_population_is_the_same_hamiltonian_gibbs_weight,
      framework.the_readout_population_is_the_same_hamiltonian_gibbs_weight]
    exact the_nonzero_energy_divided_difference_has_the_printed_quotient
      (canonicalEnsemble T.EnergyState framework.formulaEnergyLevelValueAt framework.formulaInverseTemperatureValue)
      initial final differentEnergy
  · intro initial final equalEnergy
    change boltzmannDividedDifference
      (canonicalEnsemble T.EnergyState framework.formulaEnergyLevelValueAt framework.formulaInverseTemperatureValue) initial final =
        framework.formulaInverseTemperatureValue * framework.selectedNakanoFormulaReadout.boltzmannWeightAt initial
    rw [framework.the_readout_population_is_the_same_hamiltonian_gibbs_weight]
    exact the_equal_energy_divided_difference_is_beta_times_population
      (canonicalEnsemble T.EnergyState framework.formulaEnergyLevelValueAt framework.formulaInverseTemperatureValue)
      initial final equalEnergy
  · intro mu nu time
    have analytic := domains.2.2.2.2.2.2.2 mu nu time
    refine ⟨analytic.2.2.2.1, analytic.2.2.2.2, ?_⟩
    change framework.formulaResponseKernelValueAt mu nu time = _
    rw [(framework.the_same_current_operators_derive_the_full_canonical_kernel domains mu nu time).2]
    change (∫ states : T.EnergyState × T.EnergyState,
      timeIntegrand (framework.selectedCurrentFamily mu nu) framework.canonicalOperators.hbar time states
        ∂(Measure.count.prod Measure.count)) = _
    have finite : Integrable
        (fun states : T.EnergyState × T.EnergyState =>
          timeIntegrand (framework.selectedCurrentFamily mu nu) framework.canonicalOperators.hbar time states)
          (Measure.count.prod Measure.count) := analytic.2.2.1
    rw [integral_prod _ finite, integral_countable' finite.integral_prod_left]
    simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    have rows := Measure.ae_count_iff.mp finite.prod_right_ae
    have inner (initial : T.EnergyState) :
        (∫ final : T.EnergyState,
          timeIntegrand (framework.selectedCurrentFamily mu nu) framework.canonicalOperators.hbar time (initial, final)
            ∂Measure.count) =
          (∑' final : T.EnergyState,
            framework.selectedNakanoFormulaReadout.spectralKernelTermAt mu nu time initial final) /
              (framework.formulaPartitionTraceValue : Complex) := by
      rw [integral_countable' (rows initial)]
      simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      simp_rw [framework.the_actual_pair_integrand_is_the_printed_term_over_the_partition domains.2.1,
        tsum_div_const]
    simp_rw [inner, tsum_div_const]
    have partition : framework.formulaPartitionTraceValue =
        framework.selectedNakanoFormulaReadout.partitionSumAt := thermal.2.2.2.2.2.1
    rw [partition]

theorem the_lower_operator_calculation_derives_the_thermal_kernel
    (framework : ConductivityFramework T) (domains : framework.CanonicalOperatorKernelDomainsAt) :
    framework.thermalKernelCalculationAt framework.selectedSystem :=
  ⟨rfl, fun mu nu time => framework.the_same_current_operators_derive_the_full_canonical_kernel domains mu nu time⟩

theorem actual_current_operators_and_the_pulse_response_derive_equations_one_through_four
    (framework : ConductivityFramework T) (domains : framework.CanonicalOperatorKernelDomainsAt)
    (represented : framework.FormulaReadoutRepresentsSelectedPhysicsAt)
    (response : framework.selectedNakanoFormulaReadout.EquationOneCausalCurrentConvolutionAt) :
    framework.EquationsOneThroughFourFormulaAt :=
  ⟨represented, response, (framework.the_actual_operator_trace_derives_equations_two_and_three domains).1,
    (framework.the_actual_operator_trace_derives_equations_two_and_three domains).2,
    framework.the_operator_trace_and_interchange_derive_equation_four domains⟩

theorem the_actual_current_kernel_exhibits_nonvacuous_shared_operator_correlation
    (framework : ConductivityFramework T) (domains : framework.CanonicalOperatorKernelDomainsAt)
    (mu nu : Fin 3) (time : Real) (active : framework.formulaResponseKernelValueAt mu nu time ≠ 0) :
    NonvacuousCanonicalCorrelationAt (framework.selectedCurrentFamily mu nu) framework.canonicalOperators
      (framework.currentOperatorAt nu) (framework.currentOperatorAt mu) time := by
  apply represented_operators_and_trace_domains_derive_a_nonvacuous_correlation
    (framework.selectedCurrentFamily mu nu) framework.canonicalOperators
    (framework.currentOperatorAt nu) (framework.currentOperatorAt mu) domains.1
    (domains.2.2.2.1 nu) (domains.2.2.2.1 mu) rfl rfl time
    (domains.2.2.2.2.2.2.2 mu nu time).1 (domains.2.2.2.2.2.2.2 mu nu time).2.1
  rwa [← (framework.the_same_current_operators_derive_the_full_canonical_kernel domains mu nu time).2]

end CanonicalOperatorDerivation

def ResponseKernelCalculation
    (framework : ConductivityFramework T) : Prop :=
  framework.ArbitraryFieldResponseSetup →
    framework.pulseResponseCalculationAt framework.selectedSystem ∧
      framework.causalCurrentConvolutionAt
        framework.selectedSystem framework.arbitraryTimeFieldProtocol
          framework.electricField framework.selectedCurrent framework.equilibriumRegime ∧
      framework.RetardedKernelCalculation ∧
      (∀ time, framework.selectedTimeSector time →
        framework.thermalCurrentCorrelationRepresentsKernelAt
          (framework.responseKernelAt framework.selectedSystem framework.selectedCurrent framework.electricField time)
          framework.selectedSystem framework.selectedCurrent framework.electricField time framework.equilibriumRegime) ∧
      framework.FormulaReadoutRepresentsSelectedPhysicsAt ∧
      framework.selectedNakanoFormulaReadout.EquationOneCausalCurrentConvolutionAt ∧
      framework.CanonicalOperatorKernelDomainsAt

def EstablishedCurrentResponse
    (framework : ConductivityFramework T) : Prop :=
  framework.ArbitraryFieldResponseSetup ∧
    framework.pulseResponseCalculationAt framework.selectedSystem ∧
      framework.thermalKernelCalculationAt framework.selectedSystem ∧
        framework.causalCurrentConvolutionAt
            framework.selectedSystem framework.arbitraryTimeFieldProtocol
              framework.electricField framework.selectedCurrent
                framework.equilibriumRegime ∧
          framework.RetardedKernelCalculation ∧
            framework.RetardedCurrentResponseAt ∧
              (∀ time,
                framework.selectedTimeSector time →
                  framework.thermalCurrentCorrelationRepresentsKernelAt
                    (framework.responseKernelAt
                      framework.selectedSystem framework.selectedCurrent
                        framework.electricField time)
                    framework.selectedSystem framework.selectedCurrent
                      framework.electricField time framework.equilibriumRegime) ∧
                framework.EquationsOneThroughFourFormulaAt

theorem pulse_response_and_thermal_trace_establish_current_kernel
    (framework : ConductivityFramework T)
    (setup : framework.ArbitraryFieldResponseSetup)
    (calculation : framework.ResponseKernelCalculation) :
    framework.EstablishedCurrentResponse := by
  obtain
    ⟨pulseCalculation, currentConvolution, retardedKernelCalculation,
      thermalKernelRepresentation, represented, pulseResponse, operatorDomains⟩ :=
    calculation setup
  have thermalCalculation := framework.the_lower_operator_calculation_derives_the_thermal_kernel operatorDomains
  have formulas := framework.actual_current_operators_and_the_pulse_response_derive_equations_one_through_four
    operatorDomains represented pulseResponse
  have retardedResponse :=
    framework.retarded_kernel_calculation_realizes_retarded_current_response
      retardedKernelCalculation
  exact
    ⟨setup, pulseCalculation, thermalCalculation, currentConvolution,
      retardedKernelCalculation, retardedResponse,
        thermalKernelRepresentation, formulas⟩

theorem response_kernel_calculation_retains_equations_one_through_four
    (framework : ConductivityFramework T)
    (setup : framework.ArbitraryFieldResponseSetup)
    (calculation : framework.ResponseKernelCalculation) :
    framework.EquationsOneThroughFourFormulaAt := by
  rcases calculation setup with
    ⟨_pulse, _convolution, _retarded, _representation, represented, pulseResponse, operatorDomains⟩
  exact framework.actual_current_operators_and_the_pulse_response_derive_equations_one_through_four
    operatorDomains represented pulseResponse

theorem established_current_response_realizes_retarded_response
    (framework : ConductivityFramework T)
    (response : framework.EstablishedCurrentResponse) :
    framework.RetardedCurrentResponseAt :=
  response.2.2.2.2.2.1

def StaticConductivityCalculation
    (framework : ConductivityFramework T) : Prop :=
  framework.EstablishedCurrentResponse →
    framework.staticConductivityCalculationAt framework.selectedSystem ∧
      framework.staticConductivityFromKernelAt
          (framework.staticConductivityAt
            framework.selectedSystem framework.selectedCurrent
              framework.electricField)
          (fun time =>
            framework.responseKernelAt
              framework.selectedSystem framework.selectedCurrent
                framework.electricField time)
          framework.selectedSystem framework.selectedCurrent
            framework.electricField framework.equilibriumRegime ∧
        framework.staticConductivityValueRepresentsAt
            (framework.staticConductivityAt
              framework.selectedSystem framework.selectedCurrent
                framework.electricField)
            framework.selectedSystem framework.selectedCurrent
              framework.electricField framework.equilibriumRegime ∧
          framework.exactSpectralConductivityFormulaAt
            framework.selectedSystem framework.selectedCurrent ∧
            framework.EquationFiveStaticConductivityFormulaAt

def EstablishedStaticConductivity
    (framework : ConductivityFramework T) : Prop :=
  framework.EstablishedCurrentResponse ∧
    framework.staticConductivityCalculationAt framework.selectedSystem ∧
      framework.staticConductivityFromKernelAt
          (framework.staticConductivityAt
            framework.selectedSystem framework.selectedCurrent
              framework.electricField)
          (fun time =>
            framework.responseKernelAt
              framework.selectedSystem framework.selectedCurrent
                framework.electricField time)
          framework.selectedSystem framework.selectedCurrent
            framework.electricField framework.equilibriumRegime ∧
        framework.staticConductivityValueRepresentsAt
            (framework.staticConductivityAt
              framework.selectedSystem framework.selectedCurrent
                framework.electricField)
            framework.selectedSystem framework.selectedCurrent
              framework.electricField framework.equilibriumRegime ∧
          framework.exactSpectralConductivityFormulaAt
            framework.selectedSystem framework.selectedCurrent ∧
            framework.EquationFiveStaticConductivityFormulaAt

theorem kernel_integral_and_spectral_sum_establish_static_conductivity
    (framework : ConductivityFramework T)
    (response : framework.EstablishedCurrentResponse)
    (calculation : framework.StaticConductivityCalculation) :
    framework.EstablishedStaticConductivity :=
  ⟨response, calculation response⟩

theorem static_conductivity_calculation_retains_equation_five
    (framework : ConductivityFramework T)
    (response : framework.EstablishedCurrentResponse)
    (calculation : framework.StaticConductivityCalculation) :
    framework.EquationFiveStaticConductivityFormulaAt := by
  rcases calculation response with
    ⟨_calculation, _fromKernel, _value, _spectral, formula⟩
  exact formula

/-!
The source relation retains the arbitrary-field setup, pulse/thermal-kernel
calculation, and static-conductivity calculation. It contains no established
current response, conductivity result, or shared transport endpoint.
-/
def nakanoLinearResponseTransportDerivationObtains
    (framework : ConductivityFramework T) :
    NakanoLinearResponseTransportDerivation -> Prop
  | .pulseThermalKernelAndStaticConductivity =>
      framework.ArbitraryFieldResponseSetup ∧
        framework.ResponseKernelCalculation ∧
          framework.StaticConductivityCalculation

theorem nakano_inputs_make_shared_linear_response_transport_route_applicable
    (framework : ConductivityFramework T)
    (responseSetup : framework.ArbitraryFieldResponseSetup)
    (responseCalculation : framework.ResponseKernelCalculation)
    (transportCalculation : framework.StaticConductivityCalculation) :
    framework.toLinearResponseTransportContext
      |>.RouteApplicableAt framework.linearResponseTransportModel := by
  let shared := framework.toLinearResponseTransportContext
  let model := framework.linearResponseTransportModel
  have responseResult :=
    framework.pulse_response_and_thermal_trace_establish_current_kernel
      responseSetup responseCalculation
  have transportResult :=
    framework.kernel_integral_and_spectral_sum_establish_static_conductivity
      responseResult transportCalculation
  have selected :
      shared.SelectedLinearResponseTransportSemanticsAt model :=
    framework.linear_response_transport_model_retains_paper_semantics
  have sharedSetup : model.Setup :=
    responseSetup.1
  have responseBridge : model.ResponseBridge := by
    intro _response
    exact
      ⟨responseResult.2.2.2.1,
        framework.established_current_response_realizes_retarded_response
          responseResult⟩
  have kernelBridge : model.EquilibriumKernelBridge := by
    intro _kernel
    exact responseResult.2.2.2.2.2.2.1
  have transportBridge : model.TransportBridge := by
    intro _transport
    exact ⟨transportResult.2.2.1, transportResult.2.2.2.1⟩
  exact
    shared.setup_calculations_and_bridges_make_route_applicable
      selected sharedSetup responseResult.2.1 responseResult.2.2.1
        transportResult.2.1 responseBridge kernelBridge transportBridge

/--
Nakano's arbitrary-field response, equilibrium current-correlation kernel, and
static-conductivity extraction directly realize the shared derivational
reduction from equilibrium response data to represented transport.

Primary-source anchors: pp. 77-78, equations (1)-(5), especially the statement
that conductivity is condensed in the response function and the subsequent
kernel integral and spectral formula.
-/
theorem nakano_inputs_realize_equilibrium_transport_derivational_reduction
    (framework : ConductivityFramework T)
    (responseSetup : framework.ArbitraryFieldResponseSetup)
    (responseCalculation : framework.ResponseKernelCalculation)
    (transportCalculation : framework.StaticConductivityCalculation) :
    framework.linearResponseTransportModel
      |>.DirectEquilibriumTransportDerivationalReductionAt :=
  framework.toLinearResponseTransportContext
    |>.applicable_route_realizes_equilibrium_transport_derivational_reduction
      (framework
        |>.nakano_inputs_make_shared_linear_response_transport_route_applicable
          responseSetup responseCalculation transportCalculation)

/--
Nakano's raw pulse, thermal-kernel, and static-conductivity route also
realizes the ordinary shared structural explanation. This keeps explanation
separate from the derivational-reduction classification above.
-/
theorem
    nakano_inputs_realize_structural_linear_response_transport_explanation
    (framework : ConductivityFramework T)
    (responseSetup : framework.ArbitraryFieldResponseSetup)
    (responseCalculation : framework.ResponseKernelCalculation)
    (transportCalculation : framework.StaticConductivityCalculation) :
    framework.toLinearResponseTransportContext
      |>.DirectStructuralLinearResponseTransportExplanationAt
        framework.linearResponseTransportModel :=
  framework.toLinearResponseTransportContext
    |>.applicable_route_realizes_structural_linear_response_transport_explanation
      (framework
        |>.nakano_inputs_make_shared_linear_response_transport_route_applicable
          responseSetup responseCalculation transportCalculation)

/--
The typed Nakano source reconstructs the raw shared route rather than storing
an established transport endpoint or either explanatory classification.
-/
theorem
    nakano_source_derivation_makes_shared_linear_response_transport_route_applicable
    (framework : ConductivityFramework T)
    (source :
      framework.nakanoLinearResponseTransportDerivationObtains
        .pulseThermalKernelAndStaticConductivity) :
    framework.toLinearResponseTransportContext
      |>.RouteApplicableAt framework.linearResponseTransportModel := by
  rcases source with
    ⟨responseSetup, responseCalculation, transportCalculation⟩
  exact
    framework
      |>.nakano_inputs_make_shared_linear_response_transport_route_applicable
        responseSetup responseCalculation transportCalculation

/-!
Journal pp. 77-78: the pulse response, thermal current-correlation kernel, and
static-conductivity extraction realize the source-sensitive transport
reduction without identifying this time-domain route with Kubo's later
canonical relaxation and frequency-domain correlation derivation.
-/
theorem
    nakano_inputs_realize_source_equilibrium_transport_derivational_reduction
    (framework : ConductivityFramework T)
    (responseSetup : framework.ArbitraryFieldResponseSetup)
    (responseCalculation : framework.ResponseKernelCalculation)
    (transportCalculation : framework.StaticConductivityCalculation) :
    framework.linearResponseTransportModel
      |>.DirectSourceEquilibriumTransportDerivationalReductionAt
        .pulseThermalKernelAndStaticConductivity
        framework.nakanoLinearResponseTransportDerivationObtains := by
  have route :=
    framework
      |>.nakano_inputs_make_shared_linear_response_transport_route_applicable
        responseSetup responseCalculation transportCalculation
  exact
    framework.toLinearResponseTransportContext
      |>.source_derivation_and_applicable_route_realize_source_equilibrium_transport_derivational_reduction
        framework.linearResponseTransportModel
        .pulseThermalKernelAndStaticConductivity
        framework.nakanoLinearResponseTransportDerivationObtains
        ⟨responseSetup, responseCalculation, transportCalculation⟩ route

/--
Nakano's typed time-domain derivation realizes the source-sensitive shared
structural explanation without consuming the ordinary reduction or a completed
transport endpoint.
-/
theorem
    nakano_source_inputs_realize_source_structural_linear_response_transport_explanation
    (framework : ConductivityFramework T)
    (source :
      framework.nakanoLinearResponseTransportDerivationObtains
        .pulseThermalKernelAndStaticConductivity) :
    framework.toLinearResponseTransportContext
      |>.DirectSourceStructuralLinearResponseTransportExplanationAt
        framework.linearResponseTransportModel
          .pulseThermalKernelAndStaticConductivity
            framework.nakanoLinearResponseTransportDerivationObtains :=
  framework.toLinearResponseTransportContext
    |>.source_derivation_and_applicable_route_realize_source_structural_linear_response_transport_explanation
      framework.linearResponseTransportModel
      .pulseThermalKernelAndStaticConductivity
      framework.nakanoLinearResponseTransportDerivationObtains source
      (framework
        |>.nakano_source_derivation_makes_shared_linear_response_transport_route_applicable
          source)

theorem nakano_routes_realize_shared_linear_response_transport
    (framework : ConductivityFramework T)
    (responseSetup : framework.ArbitraryFieldResponseSetup)
    (responseCalculation : framework.ResponseKernelCalculation)
    (transportCalculation : framework.StaticConductivityCalculation) :
    framework.toLinearResponseTransportContext
      |>.EstablishedLinearResponseTransportAt
        framework.linearResponseTransportModel := by
  let shared := framework.toLinearResponseTransportContext
  have applicable :
      shared.RouteApplicableAt framework.linearResponseTransportModel :=
    framework
      |>.nakano_inputs_make_shared_linear_response_transport_route_applicable
        responseSetup responseCalculation transportCalculation
  exact
    shared.applicable_route_establishes_linear_response_transport
      applicable

/--
Nakano's arbitrary-time response setup contains an actual selected time, so
the thermal current-correlation kernel and static-conductivity extraction are
exercised on a nonempty time sector.

Primary-source anchors: pp. 77-78, equations (1)-(5).
-/
theorem nakano_routes_exhibit_nonvacuous_shared_linear_response_transport
    (framework : ConductivityFramework T)
    (responseSetup : framework.ArbitraryFieldResponseSetup)
    (responseCalculation : framework.ResponseKernelCalculation)
    (transportCalculation : framework.StaticConductivityCalculation) :
    framework.linearResponseTransportModel
      |>.NonvacuousLinearResponseTransportAt := by
  exact
    framework.toLinearResponseTransportContext
      |>.established_transport_exhibits_nonvacuous_kernel_route
        (framework.nakano_routes_realize_shared_linear_response_transport
          responseSetup responseCalculation transportCalculation)

/--
The completed shared transport route retains Nakano's independently checked
retarded temporal support. The projection uses the explicit paper-local
response-causality context; the framework's historical causal-response field
is not interpreted by its name alone.

Primary-source anchor: pp. 77-78, equations (1)-(5).
-/
theorem nakano_shared_transport_realizes_retarded_current_response
    (framework : ConductivityFramework T)
    (responseSetup : framework.ArbitraryFieldResponseSetup)
    (responseCalculation : framework.ResponseKernelCalculation)
    (transportCalculation : framework.StaticConductivityCalculation) :
    framework.RetardedCurrentResponseAt := by
  exact
    framework.toLinearResponseTransportContext
      |>.established_transport_with_retarded_response_semantics_realizes_retarded_response
        framework.toResponseCausalityContext
        (framework.nakano_routes_realize_shared_linear_response_transport
          responseSetup responseCalculation transportCalculation)
        (fun causalResponse => causalResponse.2)

theorem nakano_inputs_establish_theory_model_grounding
    (framework : ConductivityFramework T)
    (responseSetup : framework.ArbitraryFieldResponseSetup) :
    framework.toLinearResponseTransportContext
      |>.TheoryModelGroundingAt
        framework.toLinearResponseTransportInterpretation
        .exactConductivityTheory
        .selectedEquilibriumConductor
        framework.linearResponseTransportModel := by
  let shared := framework.toLinearResponseTransportContext
  let interpretation := framework.toLinearResponseTransportInterpretation
  have theoryUse :
      interpretation
        |>.theoryUsesLinearResponseModel
          .exactConductivityTheory framework.linearResponseTransportModel :=
    ⟨rfl, rfl, responseSetup.1, responseSetup.2.1,
      responseSetup.2.2.1, responseSetup.2.2.2⟩
  have represents :
      interpretation
        |>.linearResponseModelRepresentsWorld
          framework.linearResponseTransportModel
          .selectedEquilibriumConductor :=
    ⟨rfl, rfl, responseSetup.1⟩
  apply
    shared.theory_model_inputs_establish_grounding
      interpretation .exactConductivityTheory
        .selectedEquilibriumConductor framework.linearResponseTransportModel
  · exact framework.linear_response_transport_model_retains_paper_semantics
  · exact responseSetup.1
  · exact theoryUse
  · exact represents
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩

theorem nakano_route_establishes_theory_model_grounded_transport
    (framework : ConductivityFramework T)
    (responseSetup : framework.ArbitraryFieldResponseSetup)
    (responseCalculation : framework.ResponseKernelCalculation)
    (transportCalculation : framework.StaticConductivityCalculation) :
    framework.toLinearResponseTransportContext
      |>.TheoryModelGroundedLinearResponseTransportAt
        framework.toLinearResponseTransportInterpretation
        .exactConductivityTheory
        .selectedEquilibriumConductor
        framework.linearResponseTransportModel := by
  have established :=
    framework.nakano_routes_realize_shared_linear_response_transport
      responseSetup responseCalculation transportCalculation
  exact
    framework.toLinearResponseTransportContext
      |>.established_transport_and_grounding_establish_theory_model_grounded_transport
        framework.toLinearResponseTransportInterpretation
        established
        (framework
          |>.nakano_inputs_establish_theory_model_grounding responseSetup)

theorem grounded_nakano_transport_transfers_every_shared_claim
    (framework : ConductivityFramework T)
    (grounded :
      framework.toLinearResponseTransportContext
        |>.TheoryModelGroundedLinearResponseTransportAt
          framework.toLinearResponseTransportInterpretation
          .exactConductivityTheory
          .selectedEquilibriumConductor
          framework.linearResponseTransportModel) :
    ∀ claim : LinearResponseTransportClaim,
      (framework.toLinearResponseTransportContext.toTheoryModelContext
          framework.toLinearResponseTransportInterpretation
          |>.theoryEntails
            (linearResponseTransportTheoryAt
              NakanoResponseTheory.exactConductivityTheory
              framework.linearResponseTransportModel)
            claim ()) ∧
        (framework.toLinearResponseTransportContext.toTheoryModelContext
          framework.toLinearResponseTransportInterpretation
          |>.trueIn
            (linearResponseTransportWorldAt
              NakanoResponseWorld.selectedEquilibriumConductor
              framework.linearResponseTransportModel)
            claim ()) :=
  framework.toLinearResponseTransportContext
    |>.grounded_transport_transfers_all_claims_to_theory_and_world
      grounded

theorem established_response_and_conductivity_realize_shared_transport
    (framework : ConductivityFramework T)
    (response : framework.EstablishedCurrentResponse)
    (transport : framework.EstablishedStaticConductivity) :
    framework.toLinearResponseTransportContext
      |>.EstablishedLinearResponseTransportAt
        framework.linearResponseTransportModel := by
  let shared := framework.toLinearResponseTransportContext
  have applicable := shared.setup_calculations_and_bridges_make_route_applicable
    framework.linear_response_transport_model_retains_paper_semantics response.1.1
    response.2.1 response.2.2.1 transport.2.1
    (fun _ => ⟨response.2.2.2.1, framework.established_current_response_realizes_retarded_response response⟩)
    (fun _ => response.2.2.2.2.2.2.1)
    (fun _ => ⟨transport.2.2.1, transport.2.2.2.1⟩)
  exact shared.applicable_route_establishes_linear_response_transport applicable

/-- Equations (7)-(9) refer to the selected conductor, interaction, and output. -/
def SelectedPrintedFrequencyResolvedRelaxationFormulaAt
    (framework : ConductivityFramework T) : Prop :=
  (framework.frequencyResolvedInteractionReadout
    |>.RetainsPrintedFrequencySectorsAndMemoryKernel) ∧
    (framework.relaxationMemoryConductivityReadout
      |>.RetainsEquationsSevenEightAndNine) ∧
      framework.frequencyResolvedInteractionReadout.reducedPlanckConstantValue =
        framework.relaxationMemoryConductivityReadout.reducedPlanckConstantValue ∧
        framework.frequencyResolvedInteractionReadout.equilibriumCurrentVarianceValue =
          framework.relaxationMemoryConductivityReadout.equilibriumCurrentVarianceValue ∧
          framework.frequencyResolvedInteractionReadout.zeroFrequencyDoubleCommutatorWeightValue =
            framework.relaxationMemoryConductivityReadout.zeroFrequencyCollisionWeightValue ∧
            (∀ time,
              framework.frequencyResolvedInteractionReadout.memoryFunctionValueAt time =
                framework.relaxationMemoryConductivityReadout.memoryFunctionValueAt time) ∧
              framework.relaxationMemoryConductivityReadout.boltzmannConstantValue =
                framework.formulaBoltzmannConstantValue ∧
                framework.relaxationMemoryConductivityReadout.temperatureValue =
                  framework.formulaTemperatureValue ∧
                  framework.relaxationMemoryConductivityReadout.inverseTemperatureValue =
                    framework.formulaInverseTemperatureValue ∧
                    framework.relaxationMemoryConductivityReadout.reducedPlanckConstantValue =
                      framework.formulaReducedPlanckConstantValue ∧
                      framework.relaxationMemoryConductivityReadout.approximateConductivityValue =
                        framework.formulaApproximateConductivityValueAt 0 ∧
                        framework.formulaApproximateConductivityValueRepresentsAt
                          framework.relaxationMemoryConductivityReadout.approximateConductivityValue
                          0
                          (framework.approximateConductivityAt
                            framework.selectedSystem framework.selectedCurrent
                              framework.electricField)
                          framework.selectedSystem framework.selectedCurrent
                            framework.electricField framework.equilibriumRegime

def RelaxationApproximationSetup
    (framework : ConductivityFramework T) : Prop :=
  framework.HamiltonianDecomposesIntoIndependentPartAndInteractionAt
      framework.unperturbedHamiltonian framework.pairInteraction
        framework.selectedSystem ∧
    framework.subsystemMovesIndependentlyInUnperturbedPartAt
      framework.selectedSubsystem framework.unperturbedHamiltonian
        framework.selectedSystem ∧
      framework.interactionActsPairwiseBetweenSubsystemsAt
        framework.pairInteraction framework.selectedSystem

def RelaxationApproximationCalculation
    (framework : ConductivityFramework T) : Prop :=
  framework.EstablishedStaticConductivity →
    framework.RelaxationApproximationSetup →
      framework.interactionTreatedPerturbativelyAt
          framework.pairInteraction framework.unperturbedHamiltonian
            framework.selectedSystem ∧
      framework.oneRelaxationTimeAssumedAt
          framework.selectedSystem framework.selectedCurrent ∧
        framework.responseKernelDecaysToZeroAtLongTime
            framework.selectedSystem framework.selectedCurrent
              framework.electricField ∧
          framework.relaxationApproximationCalculationAt
              framework.selectedSystem ∧
            framework.approximateConductivityValueRepresentsAt
              (framework.approximateConductivityAt
                framework.selectedSystem framework.selectedCurrent
                  framework.electricField)
              framework.selectedSystem framework.selectedCurrent
                framework.electricField framework.equilibriumRegime ∧
                framework.SelectedPrintedFrequencyResolvedRelaxationFormulaAt

def EstablishedRelaxationApproximation
    (framework : ConductivityFramework T) : Prop :=
  framework.EstablishedStaticConductivity ∧
    framework.RelaxationApproximationSetup ∧
      framework.interactionTreatedPerturbativelyAt
          framework.pairInteraction framework.unperturbedHamiltonian
            framework.selectedSystem ∧
      framework.oneRelaxationTimeAssumedAt
          framework.selectedSystem framework.selectedCurrent ∧
        framework.responseKernelDecaysToZeroAtLongTime
            framework.selectedSystem framework.selectedCurrent
              framework.electricField ∧
          framework.relaxationApproximationCalculationAt
              framework.selectedSystem ∧
            framework.approximateConductivityValueRepresentsAt
              (framework.approximateConductivityAt
                framework.selectedSystem framework.selectedCurrent
                  framework.electricField)
              framework.selectedSystem framework.selectedCurrent
                framework.electricField framework.equilibriumRegime ∧
                framework.SelectedPrintedFrequencyResolvedRelaxationFormulaAt

theorem subsystem_decomposition_and_relaxation_ansatz_yield_approximation
    (framework : ConductivityFramework T)
    (static : framework.EstablishedStaticConductivity)
    (setup : framework.RelaxationApproximationSetup)
    (calculation : framework.RelaxationApproximationCalculation) :
    framework.EstablishedRelaxationApproximation :=
  ⟨static, setup, calculation static setup⟩

theorem relaxation_route_retains_original_frequency_memory_and_conductivity_formulas
    (framework : ConductivityFramework T)
    (static : framework.EstablishedStaticConductivity)
    (setup : framework.RelaxationApproximationSetup)
    (calculation : framework.RelaxationApproximationCalculation) :
    (framework.frequencyResolvedInteractionReadout
      |>.RetainsPrintedFrequencySectorsAndMemoryKernel) ∧
      (framework.relaxationMemoryConductivityReadout
        |>.RetainsPrintedSecondOrderMemoryExpansion) ∧
        (framework.relaxationMemoryConductivityReadout
          |>.RetainsPrintedSingleRelaxationTimeTail) ∧
          (framework.relaxationMemoryConductivityReadout
            |>.RetainsPrintedZeroFrequencyConductivity) := by
  have source := (calculation static setup).2.2.2.2.2
  exact ⟨source.1, source.2.1.1, source.2.1.2.1, source.2.1.2.2⟩

def ScopeAssessment (framework : ConductivityFramework T) : Prop :=
  ¬framework.exactFormulaDirectlyEvaluableAtPresent
      framework.selectedSystem ∧
    framework.approximationRestrictedToTypicalCaseAt
        framework.selectedSystem ∧
      ¬framework.broadMaterialCalculationClaimEstablishedInPaper
          framework.selectedSystem ∧
        framework.broadMaterialCalculationSuggestedByPaper
          framework.selectedSystem

def ScopedConductivityConclusion
    (framework : ConductivityFramework T) : Prop :=
  framework.EstablishedStaticConductivity ∧
    framework.EstablishedRelaxationApproximation ∧
      framework.ScopeAssessment

theorem exact_formula_and_typical_case_approximation_retain_distinct_scope
    (framework : ConductivityFramework T)
    (exactResult : framework.EstablishedStaticConductivity)
    (approximation : framework.EstablishedRelaxationApproximation)
    (scope : framework.ScopeAssessment) :
    framework.ScopedConductivityConclusion :=
  ⟨exactResult, approximation, scope⟩

namespace Countermodels

/-- A one-pulse specialization of Nakano's equations (1) and (2). -/
structure ReducedCausalThermalReadout where
  sourceTime : Real
  responseTime : Real
  electricPulseAmplitude : Real
  responseKernelValue : Real
  currentResponseValue : Real
  inverseTemperature : Real
  thermalCurrentCorrelationValue : Real

def causalPulseResponseAvailable
    (readout : ReducedCausalThermalReadout) : Prop :=
  readout.sourceTime ≤ readout.responseTime ∧
    readout.electricPulseAmplitude ≠ 0 ∧
      readout.responseKernelValue ≠ 0 ∧
        readout.currentResponseValue =
          readout.electricPulseAmplitude * readout.responseKernelValue

def thermalKernelFromCurrentCorrelation
    (readout : ReducedCausalThermalReadout) : Prop :=
  0 < readout.inverseTemperature ∧
    readout.responseKernelValue =
      readout.inverseTemperature * readout.thermalCurrentCorrelationValue

def causalWithoutThermalKernel : ReducedCausalThermalReadout where
  sourceTime := 0
  responseTime := 1
  electricPulseAmplitude := 1
  responseKernelValue := 2
  currentResponseValue := 2
  inverseTemperature := 1
  thermalCurrentCorrelationValue := 1

theorem causal_response_does_not_supply_thermal_kernel :
    causalPulseResponseAvailable causalWithoutThermalKernel ∧
      ¬thermalKernelFromCurrentCorrelation causalWithoutThermalKernel := by
  norm_num [causalPulseResponseAvailable,
    thermalKernelFromCurrentCorrelation, causalWithoutThermalKernel]

/-- The exact static formula (5) and the independent late-time ansatz (8). -/
structure ReducedStaticRelaxationReadout where
  boltzmannConstant : Real
  temperature : Real
  inverseTemperature : Real
  reducedPlanckConstant : Real
  currentVariance : Real
  staticConductivity : Real
  positiveTimeKernelIntegral : Real
  spectralConductivityWeight : Real
  relaxationAmplitude : Real
  relaxationDecayRate : Real
  responseKernelTailAt : Real -> Real

def exactStaticConductivityFormula
    (readout : ReducedStaticRelaxationReadout) : Prop :=
  0 < readout.boltzmannConstant ∧
    0 < readout.temperature ∧
      0 < readout.reducedPlanckConstant ∧
        readout.inverseTemperature =
          1 / (readout.boltzmannConstant * readout.temperature) ∧
          0 < readout.currentVariance ∧
            0 < readout.spectralConductivityWeight ∧
              readout.staticConductivity =
                readout.positiveTimeKernelIntegral ∧
                readout.staticConductivity =
                  (Real.pi * readout.reducedPlanckConstant /
                    (readout.boltzmannConstant * readout.temperature)) *
                      readout.spectralConductivityWeight

def oneRelaxationTimeAndDecayingTail
    (readout : ReducedStaticRelaxationReadout) : Prop :=
  0 < readout.relaxationAmplitude ∧
    readout.relaxationAmplitude =
        readout.inverseTemperature * readout.currentVariance ∧
      0 < readout.relaxationDecayRate ∧
        ∀ tolerance : Real, 0 < tolerance ->
          ∃ onsetTime : Real, ∀ time : Real, onsetTime ≤ time ->
            abs (readout.responseKernelTailAt time /
              (readout.relaxationAmplitude *
                Real.exp (-readout.relaxationDecayRate * time)) - 1) <
                  tolerance

noncomputable def exactStaticWithoutRelaxation :
    ReducedStaticRelaxationReadout where
  boltzmannConstant := 1
  temperature := 1
  inverseTemperature := 1
  reducedPlanckConstant := 1
  currentVariance := 1
  staticConductivity := Real.pi
  positiveTimeKernelIntegral := Real.pi
  spectralConductivityWeight := 1
  relaxationAmplitude := 1
  relaxationDecayRate := 1
  responseKernelTailAt := fun _ => 0

theorem exact_static_formula_does_not_supply_relaxation_ansatz :
    exactStaticConductivityFormula exactStaticWithoutRelaxation ∧
      ¬oneRelaxationTimeAndDecayingTail exactStaticWithoutRelaxation := by
  constructor
  · norm_num [exactStaticConductivityFormula, exactStaticWithoutRelaxation]
  · intro tail
    rcases tail.2.2.2 (1 / 2) (by norm_num) with ⟨onsetTime, asymptotic⟩
    have atOnset := asymptotic onsetTime le_rfl
    norm_num [exactStaticWithoutRelaxation] at atOnset

/-- Nakano's independent-subsystem decomposition with a quantitative control test. -/
structure ReducedHamiltonianPerturbationReadout where
  subsystemCount : Nat
  firstSubsystemEnergy : Real
  secondSubsystemEnergy : Real
  unperturbedEnergy : Real
  pairInteractionEnergy : Real
  totalEnergy : Real
  perturbativeFraction : Real

def independentSubsystemHamiltonianDecomposition
    (readout : ReducedHamiltonianPerturbationReadout) : Prop :=
  2 ≤ readout.subsystemCount ∧
    readout.unperturbedEnergy =
      readout.firstSubsystemEnergy + readout.secondSubsystemEnergy ∧
      readout.totalEnergy =
        readout.unperturbedEnergy + readout.pairInteractionEnergy ∧
        readout.pairInteractionEnergy ≠ 0

def pairInteractionPerturbativelyControlled
    (readout : ReducedHamiltonianPerturbationReadout) : Prop :=
  0 ≤ readout.perturbativeFraction ∧
    readout.perturbativeFraction < 1 ∧
      abs readout.pairInteractionEnergy ≤
        readout.perturbativeFraction * abs readout.unperturbedEnergy

noncomputable def decomposedWithLargePairInteraction :
    ReducedHamiltonianPerturbationReadout where
  subsystemCount := 2
  firstSubsystemEnergy := 1
  secondSubsystemEnergy := 1
  unperturbedEnergy := 2
  pairInteractionEnergy := 2
  totalEnergy := 4
  perturbativeFraction := 1 / 2

theorem Hamiltonian_decomposition_does_not_supply_perturbative_control :
    independentSubsystemHamiltonianDecomposition
        decomposedWithLargePairInteraction ∧
      ¬pairInteractionPerturbativelyControlled
        decomposedWithLargePairInteraction := by
  norm_num [independentSubsystemHamiltonianDecomposition,
    pairInteractionPerturbativelyControlled,
      decomposedWithLargePairInteraction]

def HasResonantInteractionMatrixElement
    (readout : FrequencyResolvedInteractionReadout) : Prop :=
  0 < readout.reducedPlanckConstantValue ∧
    readout.secondUnperturbedEnergyValue =
        readout.firstUnperturbedEnergyValue +
          readout.reducedPlanckConstantValue *
            readout.resonantFrequencyValue ∧
      readout.resonantInteractionMatrixElementValue ≠ 0

def HasCorrectOffResonantFrequencySelection
    (readout : FrequencyResolvedInteractionReadout) : Prop :=
  readout.offResonantFrequencyValue ≠ readout.resonantFrequencyValue ∧
    readout.offResonantInteractionMatrixElementValue = 0

noncomputable def offResonantInteractionIncorrectlySurvives :
    FrequencyResolvedInteractionReadout :=
  { FrequencyResolvedInteractionReadout.physicalFrequencyResolvedInteraction with
    offResonantInteractionMatrixElementValue := 1 }

theorem a_resonant_interaction_does_not_remove_off_resonant_matrix_elements :
    HasResonantInteractionMatrixElement
        offResonantInteractionIncorrectlySurvives ∧
      ¬HasCorrectOffResonantFrequencySelection
        offResonantInteractionIncorrectlySurvives := by
  norm_num [HasResonantInteractionMatrixElement,
    HasCorrectOffResonantFrequencySelection,
    offResonantInteractionIncorrectlySurvives,
    FrequencyResolvedInteractionReadout.physicalFrequencyResolvedInteraction]

noncomputable def wrongResonantEnergyGap : FrequencyResolvedInteractionReadout :=
  { FrequencyResolvedInteractionReadout.physicalFrequencyResolvedInteraction with
    secondUnperturbedEnergyValue := 2 }

theorem a_nonzero_interaction_matrix_element_does_not_fix_its_frequency_sector :
    wrongResonantEnergyGap.resonantInteractionMatrixElementValue ≠ 0 ∧
      ¬HasResonantInteractionMatrixElement wrongResonantEnergyGap := by
  norm_num [HasResonantInteractionMatrixElement, wrongResonantEnergyGap,
    FrequencyResolvedInteractionReadout.physicalFrequencyResolvedInteraction]

def HasZeroFrequencyCollisionChannel
    (readout : FrequencyResolvedInteractionReadout) : Prop :=
  0 < readout.zeroFrequencyDoubleCommutatorWeightValue

noncomputable def finiteFrequencyInteractionWithoutStaticChannel :
    FrequencyResolvedInteractionReadout :=
  { FrequencyResolvedInteractionReadout.physicalFrequencyResolvedInteraction with
    zeroFrequencyDoubleCommutatorWeightValue := 0 }

theorem a_finite_frequency_interaction_does_not_supply_zero_frequency_conductivity :
    HasResonantInteractionMatrixElement
        finiteFrequencyInteractionWithoutStaticChannel ∧
      ¬HasZeroFrequencyCollisionChannel
        finiteFrequencyInteractionWithoutStaticChannel := by
  norm_num [HasResonantInteractionMatrixElement,
    HasZeroFrequencyCollisionChannel,
    finiteFrequencyInteractionWithoutStaticChannel,
    FrequencyResolvedInteractionReadout.physicalFrequencyResolvedInteraction]

noncomputable def constantMemoryWithCorrectInitialValue :
    FrequencyResolvedInteractionReadout :=
  { FrequencyResolvedInteractionReadout.physicalFrequencyResolvedInteraction with
    memoryFunctionValueAt := fun _ => 3 / 2 }

def HasPrintedInitialMemoryValue
    (readout : FrequencyResolvedInteractionReadout) : Prop :=
  readout.memoryFunctionValueAt 0 =
    (readout.zeroFrequencyDoubleCommutatorWeightValue +
      readout.resonantDoubleCommutatorWeightValue) /
      (readout.reducedPlanckConstantValue ^ 2 *
        readout.equilibriumCurrentVarianceValue)

theorem one_correct_memory_value_does_not_supply_the_frequency_resolved_kernel :
    HasPrintedInitialMemoryValue constantMemoryWithCorrectInitialValue ∧
      ¬(constantMemoryWithCorrectInitialValue
        |>.RetainsPrintedFrequencySectorsAndMemoryKernel) := by
  constructor
  · norm_num [HasPrintedInitialMemoryValue,
      constantMemoryWithCorrectInitialValue,
      FrequencyResolvedInteractionReadout.physicalFrequencyResolvedInteraction]
  · intro source
    obtain ⟨_, _, _, _, _, _, _, _, _, _, memory⟩ := source
    have atPi := memory Real.pi
    norm_num [constantMemoryWithCorrectInitialValue,
      FrequencyResolvedInteractionReadout.physicalFrequencyResolvedInteraction,
      Real.cos_pi] at atPi
    change (3 : Real) = 1 at atPi
    norm_num at atPi

noncomputable def interactionWithoutFrequencyEvolution :
    FrequencyResolvedInteractionReadout :=
  { FrequencyResolvedInteractionReadout.physicalFrequencyResolvedInteraction with
    interactionEvolutionRealPartValueAt := fun _ => 1 }

theorem a_resonant_energy_gap_does_not_supply_the_interaction_picture_evolution :
    HasResonantInteractionMatrixElement
        interactionWithoutFrequencyEvolution ∧
      ¬(interactionWithoutFrequencyEvolution
        |>.RetainsPrintedFrequencySectorsAndMemoryKernel) := by
  constructor
  · norm_num [HasResonantInteractionMatrixElement,
      interactionWithoutFrequencyEvolution,
      FrequencyResolvedInteractionReadout.physicalFrequencyResolvedInteraction]
  · intro source
    obtain ⟨_, _, _, _, _, _, _, _, _, evolution, _⟩ := source
    have atPi := evolution Real.pi
    norm_num [interactionWithoutFrequencyEvolution,
      FrequencyResolvedInteractionReadout.physicalFrequencyResolvedInteraction,
      Real.cos_pi] at atPi

noncomputable def perturbativeMemoryWithoutExponentialTail :
    RelaxationMemoryConductivityReadout :=
  { RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity with
    asymptoticKernelValueAt := fun _ => 2 }

theorem second_order_memory_does_not_imply_a_single_relaxation_time_tail :
    (perturbativeMemoryWithoutExponentialTail
        |>.RetainsPrintedSecondOrderMemoryExpansion) ∧
      ¬(perturbativeMemoryWithoutExponentialTail
        |>.RetainsPrintedSingleRelaxationTimeTail) := by
  constructor
  · simpa [perturbativeMemoryWithoutExponentialTail] using
      RelaxationMemoryConductivityReadout.original_memory_relaxation_and_zero_frequency_conductivity_are_inhabited.1
  · intro tail
    have atOne := tail.2.2.2 1 (by norm_num)
    have exponentialBelowOne : Real.exp (-1 : Real) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    norm_num [perturbativeMemoryWithoutExponentialTail,
      RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity]
      at atOne

noncomputable def exponentialTailWithoutPerturbativeKernel :
    RelaxationMemoryConductivityReadout :=
  { RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity with
    perturbativeKernelValueAt := fun _ => 0 }

theorem an_exponential_relaxation_tail_does_not_supply_the_memory_expansion :
    (exponentialTailWithoutPerturbativeKernel
        |>.RetainsPrintedSingleRelaxationTimeTail) ∧
      ¬(exponentialTailWithoutPerturbativeKernel
        |>.RetainsPrintedSecondOrderMemoryExpansion) := by
  constructor
  · simpa [exponentialTailWithoutPerturbativeKernel] using
      RelaxationMemoryConductivityReadout.original_memory_relaxation_and_zero_frequency_conductivity_are_inhabited.2.1
  · intro expansion
    have atZero := expansion.2.2.2.2.2 0 (by norm_num)
    norm_num [exponentialTailWithoutPerturbativeKernel,
      RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity]
      at atZero

def HasPositiveNamedRelaxationRate
    (readout : RelaxationMemoryConductivityReadout) : Prop :=
  0 < readout.relaxationDecayRateValue

theorem a_positive_named_relaxation_rate_does_not_establish_exponential_decay :
    HasPositiveNamedRelaxationRate perturbativeMemoryWithoutExponentialTail ∧
      ¬(perturbativeMemoryWithoutExponentialTail
        |>.RetainsPrintedSingleRelaxationTimeTail) := by
  exact
    ⟨by norm_num [HasPositiveNamedRelaxationRate,
      perturbativeMemoryWithoutExponentialTail,
      RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity],
      second_order_memory_does_not_imply_a_single_relaxation_time_tail.2⟩

noncomputable def vanishingRelaxationRate :
    RelaxationMemoryConductivityReadout :=
  { RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity with
    relaxationDecayRateValue := 0 }

theorem a_positive_relaxation_amplitude_does_not_supply_a_positive_decay_rate :
    0 < vanishingRelaxationRate.relaxationAmplitudeValue ∧
      ¬HasPositiveNamedRelaxationRate vanishingRelaxationRate := by
  norm_num [HasPositiveNamedRelaxationRate, vanishingRelaxationRate,
    RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity]

noncomputable def positiveConductivityWithoutPrintedFormula :
    RelaxationMemoryConductivityReadout :=
  { RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity with
    approximateConductivityValue := 1 }

theorem a_positive_named_conductivity_does_not_supply_equation_nine :
    0 < positiveConductivityWithoutPrintedFormula.approximateConductivityValue ∧
      ¬(positiveConductivityWithoutPrintedFormula
        |>.RetainsPrintedZeroFrequencyConductivity) := by
  constructor
  · norm_num [positiveConductivityWithoutPrintedFormula]
  · intro formula
    have value := formula.2.2
    norm_num [positiveConductivityWithoutPrintedFormula,
      RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity]
      at value
    nlinarith [Real.pi_gt_three]

noncomputable def missingStaticCollisionChannel :
    RelaxationMemoryConductivityReadout :=
  { RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity with
    zeroFrequencyCollisionWeightValue := 0 }

theorem exponential_relaxation_does_not_supply_the_zero_frequency_collision_channel :
    missingStaticCollisionChannel.RetainsPrintedSingleRelaxationTimeTail ∧
      ¬missingStaticCollisionChannel.RetainsPrintedZeroFrequencyConductivity := by
  constructor
  · simpa [missingStaticCollisionChannel] using
      RelaxationMemoryConductivityReadout.original_memory_relaxation_and_zero_frequency_conductivity_are_inhabited.2.1
  · intro collision
    have positive := collision.1
    norm_num [missingStaticCollisionChannel] at positive

noncomputable def strongerZeroFrequencyScattering :
    RelaxationMemoryConductivityReadout :=
  { RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity with
    zeroFrequencyCollisionWeightValue := 4
    approximateConductivityValue := 1 / Real.pi }

theorem doubled_zero_frequency_scattering_halves_the_printed_conductivity :
    (RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity
        |>.RetainsPrintedZeroFrequencyConductivity) ∧
      strongerZeroFrequencyScattering.RetainsPrintedZeroFrequencyConductivity ∧
        2 * strongerZeroFrequencyScattering.approximateConductivityValue =
          RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity.approximateConductivityValue := by
  have physical :=
    RelaxationMemoryConductivityReadout.original_memory_relaxation_and_zero_frequency_conductivity_are_inhabited
  refine ⟨physical.2.2, ?_, ?_⟩
  · refine ⟨by norm_num [strongerZeroFrequencyScattering],
      div_pos (by norm_num) Real.pi_pos, ?_⟩
    change (1 / Real.pi) * (Real.pi * 1 * 1 * 4) = (1 * 2) ^ 2
    field_simp
    norm_num
  · change 2 * (1 / Real.pi) = 2 / Real.pi
    ring

def HasEqualEquilibriumCurrentVariance
    (first second : RelaxationMemoryConductivityReadout) : Prop :=
  first.equilibriumCurrentVarianceValue =
    second.equilibriumCurrentVarianceValue

def HasEqualApproximateConductivity
    (first second : RelaxationMemoryConductivityReadout) : Prop :=
  first.approximateConductivityValue = second.approximateConductivityValue

theorem equal_current_variance_does_not_fix_zero_frequency_conductivity :
    HasEqualEquilibriumCurrentVariance
        RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity
        strongerZeroFrequencyScattering ∧
      ¬HasEqualApproximateConductivity
        RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity
        strongerZeroFrequencyScattering := by
  constructor
  · rfl
  · intro equal
    change 2 / Real.pi = 1 / Real.pi at equal
    field_simp at equal
    norm_num at equal

noncomputable def heatedRelaxationConductor :
    RelaxationMemoryConductivityReadout :=
  { RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity with
    temperatureValue := 2
    inverseTemperatureValue := 1 / 2
    relaxationAmplitudeValue := 1
    asymptoticKernelValueAt := fun time => Real.exp (-time)
    approximateConductivityValue := 1 / Real.pi }

theorem doubled_temperature_changes_both_relaxation_amplitude_and_conductivity :
    heatedRelaxationConductor.RetainsPrintedSingleRelaxationTimeTail ∧
      heatedRelaxationConductor.RetainsPrintedZeroFrequencyConductivity ∧
        heatedRelaxationConductor.relaxationAmplitudeValue = 1 ∧
          RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity.relaxationAmplitudeValue = 2 := by
  refine ⟨?_, ?_, by rfl, by rfl⟩
  · norm_num [RelaxationMemoryConductivityReadout.RetainsPrintedSingleRelaxationTimeTail,
      heatedRelaxationConductor,
      RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity]
  · refine ⟨by norm_num [heatedRelaxationConductor,
      RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity],
      div_pos (by norm_num) Real.pi_pos, ?_⟩
    change (1 / Real.pi) * (Real.pi * 1 * 2 * 2) = (1 * 2) ^ 2
    field_simp

def HasSameZeroFrequencyCollisionWeight
    (first second : RelaxationMemoryConductivityReadout) : Prop :=
  first.zeroFrequencyCollisionWeightValue =
    second.zeroFrequencyCollisionWeightValue

def HasSameRelaxationAmplitude
    (first second : RelaxationMemoryConductivityReadout) : Prop :=
  first.relaxationAmplitudeValue = second.relaxationAmplitudeValue

theorem fixed_collision_weight_does_not_make_relaxation_amplitude_temperature_independent :
    HasSameZeroFrequencyCollisionWeight
        RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity
        heatedRelaxationConductor ∧
      ¬HasSameRelaxationAmplitude
        RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity
        heatedRelaxationConductor := by
  constructor
  · rfl
  · norm_num [HasSameRelaxationAmplitude, heatedRelaxationConductor,
      RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity]

theorem fixed_collision_weight_does_not_make_conductivity_temperature_independent :
    HasSameZeroFrequencyCollisionWeight
        RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity
        heatedRelaxationConductor ∧
      ¬HasEqualApproximateConductivity
        RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity
        heatedRelaxationConductor := by
  constructor
  · rfl
  · intro equal
    change 2 / Real.pi = 1 / Real.pi at equal
    field_simp at equal
    norm_num at equal

theorem the_exact_spectral_conductivity_need_not_equal_the_relaxation_estimate :
    exactStaticWithoutRelaxation.staticConductivity ≠
      RelaxationMemoryConductivityReadout.physicalMemoryRelaxationConductivity.approximateConductivityValue := by
  change Real.pi ≠ 2 / Real.pi
  intro equality
  have piPositive := Real.pi_pos
  have multiplied : Real.pi ^ 2 = 2 := by
    field_simp at equality
    nlinarith
  nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]

end Countermodels

end ConductivityFramework

/-!
Printed pp. 77-78, equations (1) and (5): the regular current convolution and
the static positive-time kernel integral have direct shared realizations.
Ideal pulses use Dirac measure, not a function value at a singleton. These
operations alone supply neither the thermal trace formula nor the later
single-relaxation-time approximation.
-/

namespace NakanoFormulaReadout

open PhysicsLogic.Framework MeasureTheory

variable {Observable : Type uObservable}

noncomputable section

/-- Only the selected force component is present before the readout time;
future fields need not vanish. -/
def SinglePastForceChannelAt (readout : NakanoFormulaReadout Observable)
    (selected : Fin 3) (time : Real) : Prop :=
  ∀ other : Fin 3, other ≠ selected ->
    ∀ sourceTime ≤ time, readout.electricField other sourceTime = 0

theorem equation_one_with_one_active_channel_realizes_shared_causal_convolution
    (readout : NakanoFormulaReadout Observable) (mu nu : Fin 3) (time : Real)
    (formula : readout.EquationOneCausalCurrentConvolutionAt)
    (singleChannel : readout.SinglePastForceChannelAt nu time)
    (currentNonzero : readout.currentResponse mu time ≠ 0) :
    RetardedLinearResponse.NonvacuousConvolutionAt
      (readout.responseKernel mu nu) (readout.electricField nu) time ∧
      readout.currentResponse mu time = RetardedLinearResponse.convolution
        (readout.responseKernel mu nu) (readout.electricField nu) time := by
  have equality : readout.currentResponse mu time =
      ∑ other : Fin 3, RetardedLinearResponse.convolution
        (readout.responseKernel mu other) (readout.electricField other) time := (formula mu time).2
  have selected : (∑ other : Fin 3, RetardedLinearResponse.convolution
      (readout.responseKernel mu other) (readout.electricField other) time) =
      RetardedLinearResponse.convolution (readout.responseKernel mu nu) (readout.electricField nu) time := by
    apply Finset.sum_eq_single nu
    · intro other _member different
      exact RetardedLinearResponse.forcing_supported_strictly_in_the_future_has_zero_present_response
        _ _ time (singleChannel other different)
    · simp
  rw [selected] at equality
  refine ⟨⟨(formula mu time).1 nu, ?_⟩, equality⟩
  rwa [← equality]

theorem equation_one_is_insensitive_to_changes_only_in_future_fields
    (first second : NakanoFormulaReadout Observable) (mu : Fin 3) (time : Real)
    (firstFormula : first.EquationOneCausalCurrentConvolutionAt)
    (secondFormula : second.EquationOneCausalCurrentConvolutionAt)
    (sameKernels : ∀ nu, first.responseKernel mu nu = second.responseKernel mu nu)
    (pastAgreement : ∀ nu, RetardedLinearResponse.PastAgreementAt
      (first.electricField nu) (second.electricField nu) time) :
    first.currentResponse mu time = second.currentResponse mu time := by
  rw [(firstFormula mu time).2, (secondFormula mu time).2]
  apply Finset.sum_congr rfl
  intro nu _member
  change RetardedLinearResponse.convolution (first.responseKernel mu nu) (first.electricField nu) time =
    RetardedLinearResponse.convolution (second.responseKernel mu nu) (second.electricField nu) time
  rw [sameKernels nu]
  exact RetardedLinearResponse.almost_everywhere_past_agreement_preserves_the_causal_readout
    _ _ _ time (pastAgreement nu)

theorem equation_five_realizes_the_nonzero_static_frequency_response
    (readout : NakanoFormulaReadout Observable) (mu : Fin 3)
    (formula : readout.EquationFiveStaticConductivityAt)
    (conductivityNonzero : readout.staticConductivityValueAt mu ≠ 0) :
    RetardedLinearResponse.NonvacuousFrequencyResponseAt (readout.responseKernel mu mu) 0 ∧
      RetardedLinearResponse.frequencyResponse (readout.responseKernel mu mu) 0 =
        (readout.staticConductivityValueAt mu : Complex) := by
  have nonzero : (∫ delay in Set.Ioi (0 : Real), readout.responseKernel mu mu delay) ≠ 0 := by
    rw [← (formula.2 mu).2.1]
    exact_mod_cast conductivityNonzero
  exact ⟨RetardedLinearResponse.a_nonzero_integrable_kernel_integral_realizes_the_static_response
      _ (formula.2 mu).1 nonzero,
    (RetardedLinearResponse.the_zero_frequency_response_is_the_positive_time_kernel_integral
      _).trans (formula.2 mu).2.1.symm⟩

theorem equation_one_superposes_two_integrable_electric_fields
    (first second combined : NakanoFormulaReadout Observable) (mu : Fin 3) (time : Real)
    (firstFormula : first.EquationOneCausalCurrentConvolutionAt)
    (secondFormula : second.EquationOneCausalCurrentConvolutionAt)
    (combinedFormula : combined.EquationOneCausalCurrentConvolutionAt)
    (sameSecondKernel : ∀ nu, first.responseKernel mu nu = second.responseKernel mu nu)
    (sameCombinedKernel : ∀ nu, combined.responseKernel mu nu = first.responseKernel mu nu)
    (combinedField : ∀ nu, combined.electricField nu =
      fun sourceTime => first.electricField nu sourceTime + second.electricField nu sourceTime) :
    combined.currentResponse mu time = first.currentResponse mu time + second.currentResponse mu time := by
  rw [(combinedFormula mu time).2, (firstFormula mu time).2, (secondFormula mu time).2,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro nu _member
  change RetardedLinearResponse.convolution (combined.responseKernel mu nu) (combined.electricField nu) time =
    RetardedLinearResponse.convolution (first.responseKernel mu nu) (first.electricField nu) time +
      RetardedLinearResponse.convolution (second.responseKernel mu nu) (second.electricField nu) time
  rw [sameCombinedKernel nu, combinedField nu, ← sameSecondKernel nu]
  apply RetardedLinearResponse.integrable_force_histories_superpose_their_responses
  · exact (firstFormula mu time).1 nu
  · rw [sameSecondKernel nu]
    exact (secondFormula mu time).1 nu

/-- The ideal pulse is measure-valued. Its linearized current is separate
from the ordinary field function in equation (1). -/
def pulseCurrentAt (readout : NakanoFormulaReadout Observable) (mu nu : Fin 3)
    (amplitude sourceTime responseTime : Real) : Complex :=
  RetardedLinearResponse.impulseResponse (readout.responseKernel mu nu)
    amplitude sourceTime responseTime

theorem the_selected_pulse_kernel_is_an_actual_current_derivative
    (readout : NakanoFormulaReadout Observable) (mu nu : Fin 3) (sourceTime responseTime : Real) :
    HasDerivAt (fun amplitude => readout.pulseCurrentAt mu nu amplitude sourceTime responseTime)
      (RetardedLinearResponse.impulseKernelValue (readout.responseKernel mu nu) sourceTime responseTime) 0 :=
  RetardedLinearResponse.the_impulse_response_coefficient_is_an_actual_amplitude_derivative
    _ sourceTime responseTime

set_option backward.isDefEq.respectTransparency false in
theorem an_active_pulse_kernel_realizes_shared_retarded_current_response
    (readout : NakanoFormulaReadout Observable) (mu nu : Fin 3)
    (amplitude sourceTime responseTime : Real) (amplitudeNonzero : amplitude ≠ 0)
    (past : sourceTime < responseTime)
    (kernelNonzero : readout.responseKernel mu nu (responseTime - sourceTime) ≠ 0) :
    RetardedLinearResponse.NonvacuousImpulseResponseAt (readout.responseKernel mu nu)
      amplitude sourceTime responseTime ∧
      (RetardedLinearResponse.impulseCausalityContext (readout.responseKernel mu nu)
        amplitude sourceTime).RetardedResponseAt () () () () () := by
  have active : RetardedLinearResponse.NonvacuousImpulseResponseAt (readout.responseKernel mu nu)
      amplitude sourceTime responseTime := by
    refine ⟨ne_of_lt past, ?_⟩
    rw [RetardedLinearResponse.impulseResponse,
      RetardedLinearResponse.the_dirac_probe_evaluates_the_past_response_kernel, if_pos past.le]
    exact smul_ne_zero amplitudeNonzero kernelNonzero
  exact ⟨active, RetardedLinearResponse.a_nonvacuous_impulse_readout_realizes_retarded_response
    _ amplitude sourceTime responseTime active⟩

namespace Countermodels

/-- A regular decaying response channel, not a microscopic conductor or a
derivation of Nakano's later relaxation-time approximation. -/
def decayingPulseKernel (delay : Real) : Complex := (Real.exp (-delay) : Real)

def singlePointElectricField (time : Real) : Complex := if time = 0 then 1 else 0

set_option backward.isDefEq.respectTransparency false in
theorem a_field_value_at_one_time_is_not_a_nonzero_pulse_area :
    singlePointElectricField 0 = 1 ∧
      RetardedLinearResponse.NonvacuousImpulseResponseAt decayingPulseKernel 1 0 1 ∧
      RetardedLinearResponse.impulseResponse decayingPulseKernel 1 0 1 = (Real.exp (-1) : Real) ∧
      ¬RetardedLinearResponse.NonvacuousConvolutionAt decayingPulseKernel singlePointElectricField 1 := by
  have impulse : RetardedLinearResponse.impulseResponse decayingPulseKernel 1 0 1 =
      (Real.exp (-1) : Real) := by
    norm_num [RetardedLinearResponse.impulseResponse,
      RetardedLinearResponse.the_dirac_probe_evaluates_the_past_response_kernel, decayingPulseKernel]
  have vanished : RetardedLinearResponse.convolution decayingPulseKernel singlePointElectricField 1 = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae ((volume : Measure Real).ae_ne 0)] with time nonzero
    simp [singlePointElectricField, nonzero]
  refine ⟨by simp [singlePointElectricField], ⟨by norm_num, ?_⟩, impulse, ?_⟩
  · rw [impulse]
    exact_mod_cast Real.exp_ne_zero (-1)
  · intro active
    exact active.2 vanished

end Countermodels

end
end NakanoFormulaReadout


/-! Finite operator diagnostics. The nondegenerate example has a current
computed as the Heisenberg derivative of a polarization. The degenerate
example is deliberately only an observable: its failure to be such a
current is proved, so it is not advertised as an electrical conductor. -/

namespace CanonicalCurrentControls

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Set
open PhysicsLogic.Framework.ThermalTransitionSpectrum
open CanonicalOperatorCorrelation CanonicalOperatorCorrelation.Operators
open scoped BigOperators Topology

noncomputable section
variable {State : Type} [Fintype State] [DecidableEq State]

def polarizationCurrent (energy : State → Real) (hbar : Real)
    (polarization : Matrix State State Complex) : Matrix State State Complex :=
  (Complex.I / (hbar : Complex)) •
    (Matrix.diagonal (fun state => (energy state : Complex)) * polarization -
      polarization * Matrix.diagonal (fun state => (energy state : Complex)))

theorem the_current_matrix_element_is_the_actual_energy_commutator
    (energy : State → Real) (hbar : Real) (polarization : Matrix State State Complex)
    (initial final : State) :
    polarizationCurrent energy hbar polarization initial final =
      (Complex.I / (hbar : Complex)) * ((energy initial - energy final : Real) : Complex) *
        polarization initial final := by
  simp only [polarizationCurrent, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_sub]
  ring

theorem a_polarization_current_has_no_equal_energy_matrix_elements
    (energy : State → Real) (hbar : Real) (polarization : Matrix State State Complex)
    (initial final : State) (equalEnergy : energy initial = energy final) :
    polarizationCurrent energy hbar polarization initial final = 0 := by
  rw [the_current_matrix_element_is_the_actual_energy_commutator, equalEnergy]
  simp

theorem the_evolved_operator_has_its_actual_energy_phase
    (energy : State → Real) (inverseTemperature hbar time : Real)
    (operator : Matrix State State Complex) (initial final : State) :
    (Finite.operators energy inverseTemperature hbar).heisenberg time operator initial final =
      Complex.exp (Complex.I * (((energy initial - energy final) * time / hbar : Real) : Complex)) *
        operator initial final := by
  exact ((Finite.operators energy inverseTemperature hbar).the_common_exponential_fixes_both_time_evolutions
    (Finite.the_matrix_exponential_has_its_actual_energy_action energy inverseTemperature hbar)
    operator time 0 initial final).2

theorem the_current_is_the_actual_heisenberg_time_derivative
    (energy : State → Real) (inverseTemperature hbar time : Real)
    (polarization : Matrix State State Complex) (initial final : State) :
    HasDerivAt (fun elapsed => (Finite.operators energy inverseTemperature hbar).heisenberg elapsed polarization initial final)
      ((Finite.operators energy inverseTemperature hbar).heisenberg time
        (polarizationCurrent energy hbar polarization) initial final) time := by
  simp only [the_evolved_operator_has_its_actual_energy_phase,
    the_current_matrix_element_is_the_actual_energy_commutator]
  have exponent := (((hasDerivAt_id time).const_mul (energy initial - energy final)).div_const hbar).ofReal_comp.const_mul Complex.I
  have derivative := exponent.cexp.mul_const (polarization initial final)
  simp only [id_eq, mul_one] at derivative
  convert derivative using 1
  push_cast
  ring

abbrev Op := Matrix (Fin 2) (Fin 2) Complex

def energy (state : Fin 2) : Real := if state = 0 then 0 else Real.log 2
def position : Op := !![0, 1; 1, 0]
def yMatrix : Op := !![0, -Complex.I; Complex.I, 0]
def current : Op := polarizationCurrent energy (Real.log 2) position
def operators := Finite.operators energy 1 (Real.log 2)
def currentFamily := Finite.family energy 1 current current
def currentKernel (time : Real) : Complex := operators.thermalIntegral current current time

theorem the_current_is_the_computed_y_matrix : current = yMatrix := by
  have nonzero : (Real.log (2 : Real) : Complex) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have complexNonzero : Complex.log (2 : Complex) ≠ 0 := by
    simpa using nonzero
  ext initial final
  rw [current, the_current_matrix_element_is_the_actual_energy_commutator]
  fin_cases initial <;> fin_cases final <;>
    norm_num [energy, position, yMatrix, Complex.ofReal_sub] <;> field_simp [complexNonzero]

theorem both_position_and_current_are_hermitian : star position = position ∧ star current = current := by
  rw [the_current_is_the_computed_y_matrix]
  constructor <;> ext initial final <;> fin_cases initial <;> fin_cases final <;>
    norm_num [position, yMatrix, Matrix.star_apply]

theorem the_same_hamiltonian_fixes_both_gibbs_populations :
    (Finite.ensemble energy 1).density 0 = 2 / 3 ∧
      (Finite.ensemble energy 1).density 1 = 1 / 3 := by
  have suppressed : Real.exp (-Real.log (2 : Real)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have partition : (Finite.ensemble energy 1).partition = 3 / 2 := by
    change (∫ state : Fin 2, Real.exp (-1 * energy state) ∂Measure.count : Real) = _
    rw [integral_count, Fin.sum_univ_two]
    norm_num [energy, suppressed]
  norm_num [CanonicalEnsemble.density, CanonicalEnsemble.boltzmannWeight, partition, energy, suppressed]

theorem the_same_current_has_a_computed_full_canonical_kernel (time : Real) :
    currentKernel time = ((2 / (3 * Real.log 2) * Real.cos time : Real) : Complex) := by
  have positive : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have up : canonicalThermalKernel 1 (Real.log 2) = 1 / (2 * Real.log 2) := by
    rw [canonical_thermal_kernel_at_nonzero_gap _ _ positive.ne', neg_one_mul,
      Real.exp_neg, Real.exp_log (by norm_num)]
    ring
  have down : canonicalThermalKernel 1 (-Real.log 2) = 1 / Real.log 2 := by
    rw [canonical_thermal_kernel_at_nonzero_gap _ _ (neg_ne_zero.mpr positive.ne')]
    norm_num [Real.exp_log (by norm_num : (0 : Real) < 2)]
  change (Finite.operators energy 1 (Real.log 2)).thermalIntegral current current time = _
  rw [(Finite.the_finite_thermal_trace_has_the_actual_full_spectral_kernel energy 1 (Real.log 2) time current current).2]
  unfold timeCorrelation
  rw [Finite.finite_pair_integrals_are_the_actual_double_sums]
  simp only [Fin.sum_univ_two]
  dsimp only [timeIntegrand, phase, SpectralFamily.canonicalResponsePairIntegrand,
    SpectralFamily.canonicalForwardIntegrand, SpectralFamily.pairEnergyGap, Finite.family]
  rw [the_current_is_the_computed_y_matrix]
  norm_num [energy, yMatrix, up, down, canonical_thermal_kernel_at_zero,
    the_same_hamiltonian_fixes_both_gibbs_populations.1,
    the_same_hamiltonian_fixes_both_gibbs_populations.2,
    mul_div_cancel_left₀ time positive.ne', neg_mul, neg_div, Complex.ofReal_neg]
  rw [Complex.cos]
  ring_nf

theorem the_actual_current_kernel_is_nonzero_at_the_origin : currentKernel 0 ≠ 0 := by
  rw [the_same_current_has_a_computed_full_canonical_kernel]
  norm_num only [Real.cos_zero, mul_one]
  exact Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num)
    (mul_ne_zero (by norm_num) (Real.log_pos (by norm_num)).ne'))

theorem actual_heisenberg_currents_realize_nonvacuous_canonical_correlation :
    NonvacuousCanonicalCorrelationAt currentFamily operators current current 0 := by
  apply represented_operators_and_trace_domains_derive_a_nonvacuous_correlation currentFamily operators current current
    (Finite.actual_finite_matrices_realize_the_common_hamiltonian_representation energy 1 (Real.log 2)
      (by norm_num) (Real.log_pos (by norm_num)))
    both_position_and_current_are_hermitian.2 both_position_and_current_are_hermitian.2 rfl rfl 0
  · intro lambda
    exact Finite.actual_finite_matrix_products_have_the_required_trace_sum energy 1 (Real.log 2) _ _
  · exact Finite.finite_matrices_supply_the_actual_imaginary_time_interchange energy 1 (Real.log 2) 0 current current
  · change timeCorrelation (Finite.family energy 1 current current) (Real.log 2) 0 ≠ 0
    rw [← (Finite.the_finite_thermal_trace_has_the_actual_full_spectral_kernel energy 1 (Real.log 2) 0 current current).2]
    exact the_actual_current_kernel_is_nonzero_at_the_origin

def degenerateOperators := Finite.operators (fun _ : Fin 2 => 0) 1 1
def degenerateFamily := Finite.family (fun _ : Fin 2 => 0) 1 position position

theorem the_degenerate_model_is_a_positive_normalized_gibbs_system :
    degenerateOperators.RepresentationAt ∧
    Matrix.trace (Finite.density (fun _ : Fin 2 => 0) 1) = 1 ∧
    ∀ test : Op, 0 ≤ (Matrix.trace (Finite.density (fun _ : Fin 2 => 0) 1 * star test * test)).re ∧
      (Matrix.trace (Finite.density (fun _ : Fin 2 => 0) 1 * star test * test)).im = 0 :=
  ⟨Finite.actual_finite_matrices_realize_the_common_hamiltonian_representation _ 1 1 (by norm_num) (by norm_num),
    Finite.the_actual_density_is_normalized _ 1, Finite.the_actual_density_has_positive_quadratic_expectations _ 1⟩

theorem the_degenerate_observable_has_its_nonzero_canonical_correlation (time : Real) :
    degenerateOperators.thermalIntegral position position time = 1 := by
  have integrand : ∀ lambda, degenerateOperators.thermalIntegrand position position time lambda = 1 := by
    intro lambda
    norm_num [degenerateOperators, thermalIntegrand, normalizedMean, gibbsWeight, imaginaryConjugate,
      heisenberg, Finite.operators, position, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [thermalIntegral, integrand]
  norm_num [degenerateOperators, Finite.operators]

theorem a_hermitian_conserved_observable_need_not_be_a_finite_polarization_current :
    star position = position ∧
    degenerateOperators.thermalIntegral position position 0 = 1 ∧
    ¬∃ polarization : Op, position = polarizationCurrent (fun _ : Fin 2 => 0) 1 polarization := by
  refine ⟨both_position_and_current_are_hermitian.1,
    the_degenerate_observable_has_its_nonzero_canonical_correlation 0, ?_⟩
  rintro ⟨polarization, equality⟩
  have entry := congrArg (fun operator : Op => operator 0 1) equality
  change position 0 1 = polarizationCurrent (fun _ : Fin 2 => 0) 1 polarization 0 1 at entry
  rw [a_polarization_current_has_no_equal_energy_matrix_elements (fun _ : Fin 2 => 0) 1 polarization 0 1 rfl] at entry
  norm_num [position] at entry

def naiveDegenerateQuotientKernel : Complex :=
  (∑ initial : Fin 2, ∑ final : Fin 2,
    (((degenerateFamily.ensemble.boltzmannWeight final - degenerateFamily.ensemble.boltzmannWeight initial) /
      (degenerateFamily.ensemble.energy initial - degenerateFamily.ensemble.energy final) : Real) : Complex) *
      position initial final * position final initial) /
        (degenerateFamily.ensemble.partition : Complex)

theorem totalized_zero_gap_division_loses_the_actual_canonical_correlation :
    degenerateOperators.thermalIntegral position position 0 = 1 ∧
      naiveDegenerateQuotientKernel = 0 ∧
      degenerateOperators.thermalIntegral position position 0 ≠ naiveDegenerateQuotientKernel := by
  have naive : naiveDegenerateQuotientKernel = 0 := by
    simp [naiveDegenerateQuotientKernel, degenerateFamily, Finite.family]
  exact ⟨the_degenerate_observable_has_its_nonzero_canonical_correlation 0, naive, by
    rw [the_degenerate_observable_has_its_nonzero_canonical_correlation, naive]; exact one_ne_zero⟩

theorem the_finite_current_correlation_has_no_ordinary_late_time_limit (limit : Complex) :
    ¬Tendsto currentKernel atTop (𝓝 limit) := by
  intro settles
  have periodPositive : 0 < 2 * Real.pi := by positivity
  have times : Tendsto (fun n : Nat => (n : Real) * (2 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const periodPositive
  have atMaximum : Tendsto (fun _ : Nat => ((2 / (3 * Real.log 2) : Real) : Complex)) atTop (𝓝 limit) := by
    apply (settles.comp times).congr'
    apply Eventually.of_forall
    intro n
    dsimp only [Function.comp_def]
    rw [the_same_current_has_a_computed_full_canonical_kernel]
    have angle : Real.cos ((n : Real) * (2 * Real.pi)) = 1 := by
      simp
    rw [angle, mul_one]
  have shifted := tendsto_atTop_add_const_left atTop Real.pi times
  have atMinimum : Tendsto (fun _ : Nat => ((-(2 / (3 * Real.log 2)) : Real) : Complex)) atTop (𝓝 limit) := by
    apply (settles.comp shifted).congr'
    apply Eventually.of_forall
    intro n
    dsimp only [Function.comp_def]
    rw [the_same_current_has_a_computed_full_canonical_kernel, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    simp
  have first : ((2 / (3 * Real.log 2) : Real) : Complex) = limit :=
    tendsto_nhds_unique tendsto_const_nhds atMaximum
  have second : ((-(2 / (3 * Real.log 2)) : Real) : Complex) = limit :=
    tendsto_nhds_unique tendsto_const_nhds atMinimum
  have contradiction : (2 / (3 * Real.log 2) : Real) = -(2 / (3 * Real.log 2)) := by
    exact_mod_cast first.trans second.symm
  have positive : 0 < (2 / (3 * Real.log 2) : Real) :=
    div_pos (by norm_num) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  linarith

theorem the_finite_time_conductivity_integral_is_its_actual_oscillatory_primitive (upper : Real) :
    (∫ time in (0 : Real)..upper, currentKernel time) =
      ((2 / (3 * Real.log 2) * Real.sin upper : Real) : Complex) := by
  simp_rw [the_same_current_has_a_computed_full_canonical_kernel, Complex.ofReal_mul]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, integral_cos]
  simp

theorem the_finite_current_has_no_ordinary_dc_integral_limit (limit : Complex) :
    ¬Tendsto (fun upper => ∫ time in (0 : Real)..upper, currentKernel time) atTop (𝓝 limit) := by
  intro converges
  have periodPositive : 0 < 2 * Real.pi := by positivity
  have times : Tendsto (fun n : Nat => (n : Real) * (2 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const periodPositive
  have zeroSequence : Tendsto (fun _ : Nat => (0 : Complex)) atTop (𝓝 limit) := by
    apply (converges.comp times).congr'
    apply Eventually.of_forall
    intro n
    dsimp only [Function.comp_def]
    rw [the_finite_time_conductivity_integral_is_its_actual_oscillatory_primitive]
    have angle : Real.sin ((n : Real) * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_add_nat_mul_two_pi 0 n
    rw [angle, mul_zero, Complex.ofReal_zero]
  have shifted := tendsto_atTop_add_const_left atTop (Real.pi / 2) times
  have maximumSequence : Tendsto (fun _ : Nat => ((2 / (3 * Real.log 2) : Real) : Complex)) atTop (𝓝 limit) := by
    apply (converges.comp shifted).congr'
    apply Eventually.of_forall
    intro n
    dsimp only [Function.comp_def]
    rw [the_finite_time_conductivity_integral_is_its_actual_oscillatory_primitive,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one]
  have zero : (0 : Complex) = limit := tendsto_nhds_unique tendsto_const_nhds zeroSequence
  have nonzero : ((2 / (3 * Real.log 2) : Real) : Complex) = limit :=
    tendsto_nhds_unique tendsto_const_nhds maximumSequence
  have impossible := nonzero.trans zero.symm
  exact (Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num)
    (mul_ne_zero (by norm_num) (Real.log_pos (by norm_num)).ne'))) impossible

theorem the_actual_canonical_current_kernel_is_not_absolutely_dc_integrable :
    ¬IntegrableOn currentKernel (Ioi (0 : Real)) := by
  intro finite
  exact the_finite_current_has_no_ordinary_dc_integral_limit _
    (intervalIntegral_tendsto_integral_Ioi 0 finite tendsto_id)

theorem the_actual_current_mean_is_centered_without_removing_its_correlation :
    operators.normalizedMean current = 0 ∧ currentKernel 0 ≠ 0 := by
  refine ⟨?_, the_actual_current_kernel_is_nonzero_at_the_origin⟩
  rw [operators, Finite.the_normalized_operator_trace_uses_the_actual_gibbs_density,
    the_current_is_the_computed_y_matrix]
  simp [Finite.density, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, yMatrix, Fin.sum_univ_two]

theorem the_degenerate_correlation_is_not_its_invariant_subtracted_part :
    degenerateOperators.normalizedMean position = 0 ∧
    degenerateOperators.thermalIntegral position position 0 = 1 ∧
    timeCorrelation
      (Finite.family (fun _ : Fin 2 => 0) 1
        (TransitionSlice.dynamicPart degenerateFamily.ensemble position)
        (TransitionSlice.dynamicPart degenerateFamily.ensemble position)) 1 0 = 0 := by
  refine ⟨?_, the_degenerate_observable_has_its_nonzero_canonical_correlation 0, ?_⟩
  · rw [degenerateOperators, Finite.the_normalized_operator_trace_uses_the_actual_gibbs_density]
    simp [Finite.density, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, position, Fin.sum_univ_two]
  · have dynamic : TransitionSlice.dynamicPart degenerateFamily.ensemble position = 0 := by
      funext initial final
      simp [TransitionSlice.dynamicPart, TransitionSlice.invariantPart, degenerateFamily, Finite.family]
    rw [dynamic]
    simp [timeCorrelation, timeIntegrand, SpectralFamily.canonicalResponsePairIntegrand,
      SpectralFamily.canonicalForwardIntegrand, Finite.family]

end
end CanonicalCurrentControls

end PhysicsLogic.Papers.Nakano1956
