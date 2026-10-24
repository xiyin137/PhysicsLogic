import PhysicsLogic.Paradigm.ContinuumAndHydrodynamicLimits
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ReductionAndEmergence
import PhysicsLogic.Paradigm.ReductionAndOntologyPositions
import PhysicsLogic.Framework.CoarseGrainedScaling
import PhysicsLogic.Framework.IncompressibleVelocityCorrelation
import PhysicsLogic.Framework.LinearResponseTransport
import PhysicsLogic.Paradigm.RenormalizationGroup
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Forster, Nelson, and Stephen 1977

This module parses the dynamic renormalization-group argument for randomly
stirred incompressible fluids. Momentum-shell calculations, recursion
relations, Ward identities, and exponent evaluations remain explicit theorem
hypotheses. The Lean deductions preserve the different infrared behavior of
models A, B, and C and the paper's dimensional and perturbative scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ForsterNelsonStephen1977

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ContinuumAndHydrodynamicLimits
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Paradigm.ReductionAndOntologyPositions

universe u

structure FNSTypes where
  Model : Type u
  Scale : Type u
  Regime : Type u
  Observable : Type u
  Value : Type u
  Coupling : Type u
  Term : Type u

inductive FNSScalingTheory where
  | dynamicRenormalizationGroup

inductive FNSScalingWorld where
  | selectedRandomlyStirredFluid

/--
Typed source route for the momentum-shell reexpression of the selected
infrared velocity correlation. It is distinct from a cell-spin derivation.
-/
inductive FNSScaleMatchingDerivation where
  | momentumShellVelocityReexpression

inductive FNSIncompressibleCorrelationDerivation where
  | finiteWaveVectorSolenoidalProjectorAndInfraredVelocityTensor
deriving DecidableEq, Repr

inductive FNSHydrodynamicMode where
  | transverseMomentum
deriving DecidableEq, Repr

/-- Physical Review A p. 736, equation (3.5), at a selected nonzero
three-dimensional Fourier wave vector and nonzero velocity-correlation
amplitude. -/
structure EquationThreeFiveProjectorReadout where
  waveVectorValueAt : Fin 3 -> Real
  projectorValueAt : Fin 3 -> Fin 3 -> Real
  correlationValueAt : Fin 3 -> Fin 3 -> Real
  spectralAmplitudeValue : Real

namespace EquationThreeFiveProjectorReadout

def squaredWaveNumberValue
    (readout : EquationThreeFiveProjectorReadout) : Real :=
  readout.waveVectorValueAt 0 ^ 2 +
    readout.waveVectorValueAt 1 ^ 2 +
      readout.waveVectorValueAt 2 ^ 2

/-- Equation (3.5), `P_ij(k)=delta_ij-k_i k_j/k^2`, together with the
nontrivial selected solenoidal velocity-correlation tensor. -/
def SourceFormulaAt
    (readout : EquationThreeFiveProjectorReadout) : Prop :=
  0 < readout.squaredWaveNumberValue /\
    0 < readout.spectralAmplitudeValue /\
      (∀ first second,
        readout.projectorValueAt first second =
          (if first = second then 1 else 0) -
            readout.waveVectorValueAt first *
                readout.waveVectorValueAt second /
              readout.squaredWaveNumberValue) /\
        ∀ first second,
          readout.correlationValueAt first second =
            readout.spectralAmplitudeValue *
              readout.projectorValueAt first second

/-- The printed projector formula itself annihilates the selected Fourier
direction. This is algebra, not an additional incompressibility axiom. -/
theorem printed_projector_annihilates_the_selected_wave_vector
    (readout : EquationThreeFiveProjectorReadout)
    (formula : readout.SourceFormulaAt)
    (component : Fin 3) :
    readout.waveVectorValueAt 0 * readout.projectorValueAt 0 component +
        readout.waveVectorValueAt 1 * readout.projectorValueAt 1 component +
          readout.waveVectorValueAt 2 * readout.projectorValueAt 2 component =
      0 := by
  have nonzero := ne_of_gt formula.1
  rw [formula.2.2.1 0 component, formula.2.2.1 1 component,
    formula.2.2.1 2 component]
  fin_cases component <;>
    simp <;>
    field_simp [nonzero] <;>
    simp only [squaredWaveNumberValue] <;>
    ring

/-- The selected velocity correlation inherits the projector's exact
transverse Fourier constraint. -/
theorem printed_projector_makes_velocity_correlation_transverse
    (readout : EquationThreeFiveProjectorReadout)
    (formula : readout.SourceFormulaAt)
    (component : Fin 3) :
    readout.waveVectorValueAt 0 * readout.correlationValueAt 0 component +
        readout.waveVectorValueAt 1 * readout.correlationValueAt 1 component +
          readout.waveVectorValueAt 2 *
              readout.correlationValueAt 2 component = 0 := by
  rw [formula.2.2.2 0 component, formula.2.2.2 1 component,
    formula.2.2.2 2 component]
  have transverse :=
    readout.printed_projector_annihilates_the_selected_wave_vector
      formula component
  calc
    readout.waveVectorValueAt 0 *
          (readout.spectralAmplitudeValue *
            readout.projectorValueAt 0 component) +
        readout.waveVectorValueAt 1 *
          (readout.spectralAmplitudeValue *
            readout.projectorValueAt 1 component) +
        readout.waveVectorValueAt 2 *
          (readout.spectralAmplitudeValue *
            readout.projectorValueAt 2 component) =
      readout.spectralAmplitudeValue *
        (readout.waveVectorValueAt 0 *
            readout.projectorValueAt 0 component +
          readout.waveVectorValueAt 1 *
            readout.projectorValueAt 1 component +
          readout.waveVectorValueAt 2 *
            readout.projectorValueAt 2 component) := by ring
    _ = 0 := by rw [transverse, mul_zero]

/-- A nonzero three-dimensional transverse projector has trace two, so a
strictly positive spectral amplitude cannot describe the zero tensor. -/
theorem positive_amplitude_projector_has_nonzero_velocity_correlation
    (readout : EquationThreeFiveProjectorReadout)
    (formula : readout.SourceFormulaAt) :
    exists first second,
      readout.correlationValueAt first second ≠ 0 := by
  by_cases firstNonzero : readout.correlationValueAt 0 0 ≠ 0
  · exact ⟨0, 0, firstNonzero⟩
  by_cases secondNonzero : readout.correlationValueAt 1 1 ≠ 0
  · exact ⟨1, 1, secondNonzero⟩
  refine ⟨2, 2, ?_⟩
  intro thirdZero
  have amplitudeNonzero := ne_of_gt formula.2.1
  have firstZero : readout.correlationValueAt 0 0 = 0 :=
    not_ne_iff.mp firstNonzero
  have secondZero : readout.correlationValueAt 1 1 = 0 :=
    not_ne_iff.mp secondNonzero
  have projectorFirstZero : readout.projectorValueAt 0 0 = 0 := by
    have equation := formula.2.2.2 0 0
    rw [firstZero] at equation
    exact (mul_eq_zero.mp equation.symm).resolve_left amplitudeNonzero
  have projectorSecondZero : readout.projectorValueAt 1 1 = 0 := by
    have equation := formula.2.2.2 1 1
    rw [secondZero] at equation
    exact (mul_eq_zero.mp equation.symm).resolve_left amplitudeNonzero
  have projectorThirdZero : readout.projectorValueAt 2 2 = 0 := by
    have equation := formula.2.2.2 2 2
    rw [thirdZero] at equation
    exact (mul_eq_zero.mp equation.symm).resolve_left amplitudeNonzero
  have nonzeroWaveNumber := ne_of_gt formula.1
  have projectorTrace :
      readout.projectorValueAt 0 0 +
          readout.projectorValueAt 1 1 +
            readout.projectorValueAt 2 2 = 2 := by
    rw [formula.2.2.1 0 0, formula.2.2.1 1 1,
      formula.2.2.1 2 2]
    simp
    field_simp [nonzeroWaveNumber]
    simp only [squaredWaveNumberValue]
    ring
  rw [projectorFirstZero, projectorSecondZero,
    projectorThirdZero] at projectorTrace
  norm_num at projectorTrace

/-- Positive spectral amplitude and the printed projector also give an
actual positive semidefinite covariance, not just a transverse matrix. -/
theorem positive_amplitude_projector_has_positive_semidefinite_correlation
    (readout : EquationThreeFiveProjectorReadout)
    (formula : readout.SourceFormulaAt) : Matrix.PosSemidef readout.correlationValueAt := by
  have symmetric : Matrix.IsHermitian readout.correlationValueAt := by
    ext first second
    simp only [Matrix.conjTranspose_apply, star_trivial,
      formula.2.2.2, formula.2.2.1]
    simp only [eq_comm, mul_comm]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg symmetric
  intro probe
  have quadratic : dotProduct (star probe) (Matrix.mulVec readout.correlationValueAt probe) =
      (readout.spectralAmplitudeValue / readout.squaredWaveNumberValue) *
        ((readout.waveVectorValueAt 0 * probe 1 - readout.waveVectorValueAt 1 * probe 0) ^ 2 +
          (readout.waveVectorValueAt 0 * probe 2 - readout.waveVectorValueAt 2 * probe 0) ^ 2 +
          (readout.waveVectorValueAt 1 * probe 2 - readout.waveVectorValueAt 2 * probe 1) ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply,
      star_trivial, formula.2.2.2, formula.2.2.1]
    norm_num [show (0 : Fin 3) ≠ 2 from by decide,
      show (2 : Fin 3) ≠ 0 from by decide, show (1 : Fin 3) ≠ 2 from by decide,
      show (2 : Fin 3) ≠ 1 from by decide]
    field_simp [formula.1.ne']
    simp only [squaredWaveNumberValue]
    ring
  rw [quadratic]
  exact mul_nonneg (div_nonneg formula.2.1.le formula.1.le)
    (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

def threeFourZeroWaveComponentAt (component : Fin 3) : Real :=
  if component = 0 then 3 else if component = 1 then 4 else 0

noncomputable def physicalThreeFourZeroTransverseProjector :
    EquationThreeFiveProjectorReadout where
  waveVectorValueAt := threeFourZeroWaveComponentAt
  projectorValueAt := fun first second =>
    (if first = second then 1 else 0) -
      threeFourZeroWaveComponentAt first *
        threeFourZeroWaveComponentAt second / 25
  correlationValueAt := fun first second =>
    25 * ((if first = second then 1 else 0) -
      threeFourZeroWaveComponentAt first *
        threeFourZeroWaveComponentAt second / 25)
  spectralAmplitudeValue := 25

theorem original_nonzero_wave_vector_realizes_the_printed_transverse_projector :
    physicalThreeFourZeroTransverseProjector.SourceFormulaAt := by
  have thirdNotZero : (2 : Fin 3) ≠ 0 := by decide
  have thirdNotOne : (2 : Fin 3) ≠ 1 := by decide
  refine ⟨by norm_num [squaredWaveNumberValue,
      physicalThreeFourZeroTransverseProjector,
      threeFourZeroWaveComponentAt, thirdNotZero, thirdNotOne],
    by norm_num [physicalThreeFourZeroTransverseProjector], ?_, ?_⟩
  · intro first second
    fin_cases first <;> fin_cases second <;>
      norm_num [physicalThreeFourZeroTransverseProjector,
        threeFourZeroWaveComponentAt, squaredWaveNumberValue,
        thirdNotZero, thirdNotOne]
  · intro first second
    rfl

theorem original_transverse_projector_has_nonzero_negative_cross_correlation :
    physicalThreeFourZeroTransverseProjector.projectorValueAt 0 1 =
        -(12 / 25 : Real) ∧
      physicalThreeFourZeroTransverseProjector.correlationValueAt 0 1 =
        -12 := by
  norm_num [physicalThreeFourZeroTransverseProjector,
    threeFourZeroWaveComponentAt]

namespace Countermodels

def NamedTransverseMomentumAt
    (readout : EquationThreeFiveProjectorReadout) : Prop :=
  0 < readout.squaredWaveNumberValue /\
    0 < readout.spectralAmplitudeValue

def namedTransverseMomentumWithoutEquationThreeFive :
    EquationThreeFiveProjectorReadout where
  waveVectorValueAt := fun _index => 1
  projectorValueAt := fun first second => if first = second then 1 else 0
  correlationValueAt := fun first second => if first = second then 1 else 0
  spectralAmplitudeValue := 1

theorem named_transverse_momentum_does_not_supply_printed_projector :
    NamedTransverseMomentumAt
        namedTransverseMomentumWithoutEquationThreeFive /\
      Not (namedTransverseMomentumWithoutEquationThreeFive.SourceFormulaAt) := by
  constructor
  · norm_num [NamedTransverseMomentumAt,
      namedTransverseMomentumWithoutEquationThreeFive,
      squaredWaveNumberValue]
  intro formula
  have wrong := formula.2.2.1 0 0
  norm_num [namedTransverseMomentumWithoutEquationThreeFive,
    squaredWaveNumberValue] at wrong

end Countermodels

end EquationThreeFiveProjectorReadout

/--
Physical Review A p. 737, equation (3.9), as a selected scalar component of
the tensor velocity-correlation homogeneity law. The paper's vector/tensor
indices, Fourier normalization, shell integration, and correlation evaluation
remain imported physics; this readout keeps the printed rescaling relation
itself from collapsing into a named scaling predicate.
-/
structure EquationThreeNineFormulaReadout where
  shellParameterValue : Real
  selectedWaveNumberValue : Real
  selectedFrequencyValue : Real
  bareCouplingValue : Real
  timeRescalingValueAt : Real -> Real
  runningCouplingValueAt : Real -> Real
  velocityCorrelationComponentValueAt : Real -> Real -> Real -> Real
  smallWaveNumberAt : Real -> Prop
  smallFrequencyAt : Real -> Prop

namespace EquationThreeNineFormulaReadout

/--
The paper states equation (3.9) for small wave number and frequency. The
selected readout therefore has a positive shell parameter and at least one
selected pair in that domain; the quantified formula below cannot pass on an
empty domain.
-/
def FormulaDomainAt
    (readout : EquationThreeNineFormulaReadout) : Prop :=
  0 < readout.shellParameterValue /\
    readout.smallWaveNumberAt readout.selectedWaveNumberValue /\
      readout.smallFrequencyAt readout.selectedFrequencyValue

/--
Physical Review A p. 737, equation (3.9):
`G_ij(k, omega; lambda_0) =
  exp(alpha(l)) G_ij(exp(l) k, exp(alpha(l)) omega; lambda(l))`.

The selected scalar component retains the paper's two distinct exponential
rescalings: `exp(l)` for wave number and `exp(alpha(l))` for
frequency and the overall correlation prefactor.
-/
def EquationThreeNineAt
    (readout : EquationThreeNineFormulaReadout) : Prop :=
  forall waveNumber frequency,
    readout.smallWaveNumberAt waveNumber ->
      readout.smallFrequencyAt frequency ->
        readout.velocityCorrelationComponentValueAt
            waveNumber frequency readout.bareCouplingValue =
          Real.exp
              (readout.timeRescalingValueAt readout.shellParameterValue) *
            readout.velocityCorrelationComponentValueAt
              (Real.exp readout.shellParameterValue * waveNumber)
              (Real.exp
                  (readout.timeRescalingValueAt readout.shellParameterValue) *
                frequency)
              (readout.runningCouplingValueAt readout.shellParameterValue)

def SourceFormulaAt
    (readout : EquationThreeNineFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\ readout.EquationThreeNineAt

/--
One literal consequence of equation (3.9): if the selected reduced
correlation component vanishes at the reexpressed arguments, the original
component vanishes at the corresponding source arguments.
-/
theorem equation_three_nine_transfers_zero_reduced_component
    (readout : EquationThreeNineFormulaReadout)
    (waveNumber frequency : Real)
    (equation : readout.EquationThreeNineAt)
    (smallWaveNumber : readout.smallWaveNumberAt waveNumber)
    (smallFrequency : readout.smallFrequencyAt frequency)
    (reducedZero :
      readout.velocityCorrelationComponentValueAt
          (Real.exp readout.shellParameterValue * waveNumber)
          (Real.exp
              (readout.timeRescalingValueAt readout.shellParameterValue) *
            frequency)
          (readout.runningCouplingValueAt readout.shellParameterValue) = 0) :
    readout.velocityCorrelationComponentValueAt
        waveNumber frequency readout.bareCouplingValue = 0 := by
  rw [equation waveNumber frequency smallWaveNumber smallFrequency,
    reducedZero, mul_zero]

noncomputable def physicalNontrivialShellVelocityScaling :
    EquationThreeNineFormulaReadout where
  shellParameterValue := 1
  selectedWaveNumberValue := 1 / 10
  selectedFrequencyValue := 1 / 10
  bareCouplingValue := 1
  timeRescalingValueAt := fun _ => 2
  runningCouplingValueAt := fun _ => 2
  velocityCorrelationComponentValueAt := fun _ _ coupling =>
    if coupling = 1 then Real.exp 2 else 1
  smallWaveNumberAt := fun waveNumber => abs waveNumber ≤ 1
  smallFrequencyAt := fun frequency => abs frequency ≤ 1

theorem original_shell_formula_has_distinct_wave_frequency_and_coupling_rescalings :
    physicalNontrivialShellVelocityScaling.SourceFormulaAt ∧
      Real.exp physicalNontrivialShellVelocityScaling.shellParameterValue ≠
        Real.exp
          (physicalNontrivialShellVelocityScaling.timeRescalingValueAt
            physicalNontrivialShellVelocityScaling.shellParameterValue) ∧
        physicalNontrivialShellVelocityScaling.bareCouplingValue ≠
          physicalNontrivialShellVelocityScaling.runningCouplingValueAt
            physicalNontrivialShellVelocityScaling.shellParameterValue ∧
          physicalNontrivialShellVelocityScaling.velocityCorrelationComponentValueAt
                physicalNontrivialShellVelocityScaling.selectedWaveNumberValue
                physicalNontrivialShellVelocityScaling.selectedFrequencyValue
                physicalNontrivialShellVelocityScaling.bareCouplingValue ≠ 0 := by
  have distinctExponents : Real.exp (1 : Real) ≠ Real.exp 2 := by
    intro equal
    have equalArguments := Real.exp_injective equal
    norm_num at equalArguments
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · norm_num [FormulaDomainAt, physicalNontrivialShellVelocityScaling]
  · intro waveNumber frequency _smallWaveNumber _smallFrequency
    simp [physicalNontrivialShellVelocityScaling]
  · change Real.exp (1 : Real) ≠ Real.exp 2
    exact distinctExponents
  · norm_num [physicalNontrivialShellVelocityScaling]
  · simp [physicalNontrivialShellVelocityScaling]

namespace Countermodels

def NamedVelocityCorrelationScalingAt
    (readout : EquationThreeNineFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedVelocityCorrelationScaling :
    EquationThreeNineFormulaReadout where
  shellParameterValue := 1
  selectedWaveNumberValue := 0
  selectedFrequencyValue := 0
  bareCouplingValue := 0
  timeRescalingValueAt := fun _ => 0
  runningCouplingValueAt := fun _ => 1
  velocityCorrelationComponentValueAt := fun _ _ coupling => coupling
  smallWaveNumberAt := fun waveNumber => abs waveNumber ≤ 1
  smallFrequencyAt := fun frequency => abs frequency ≤ 1

/--
A relation merely named velocity scaling can hold while the selected scalar
component violates equation (3.9): here the bare-coupling component is zero
but the running-coupling component is one.
-/
theorem named_velocity_scaling_does_not_supply_equation_three_nine :
    NamedVelocityCorrelationScalingAt wrongNamedVelocityCorrelationScaling /\
      ¬wrongNamedVelocityCorrelationScaling.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedVelocityCorrelationScalingAt, FormulaDomainAt,
      wrongNamedVelocityCorrelationScaling]
  intro source
  have equation := source.2 0 0 (by norm_num
    [wrongNamedVelocityCorrelationScaling]) (by norm_num
    [wrongNamedVelocityCorrelationScaling])
  norm_num [EquationThreeNineAt, wrongNamedVelocityCorrelationScaling]
    at equation

end Countermodels

end EquationThreeNineFormulaReadout

/-- Printed model-A/B/C forcing spectra and finite-shell elimination. -/
structure FiniteBandForcingReadout where
  forcingAmplitudeValue : Real
  upperWaveNumberCutoffValue : Real
  lowerWaveNumberCutoffValue : Real
  selectedInfraredWaveNumberValue : Real
  selectedBandWaveNumberValue : Real
  modelAForcingAt : Real -> Real
  modelBForcingAt : Real -> Real
  modelCForcingAt : Real -> Real
  generatedInfraredForcingValue : Real
  finiteShellEliminationDepthValue : Real
  kinematicViscosityValue : Real
  thermalEnergyValue : Real
  massDensityValue : Real

namespace FiniteBandForcingReadout

def RetainsPrintedQuadraticConstantAndFiniteBandForcing
    (readout : FiniteBandForcingReadout) : Prop :=
  0 < readout.forcingAmplitudeValue /\
    0 < readout.lowerWaveNumberCutoffValue /\
      readout.lowerWaveNumberCutoffValue <
          readout.upperWaveNumberCutoffValue /\
        0 < readout.selectedInfraredWaveNumberValue /\
          readout.selectedInfraredWaveNumberValue <
              readout.lowerWaveNumberCutoffValue /\
            readout.lowerWaveNumberCutoffValue <
                readout.selectedBandWaveNumberValue /\
              readout.selectedBandWaveNumberValue <
                  readout.upperWaveNumberCutoffValue /\
                (∀ waveNumber,
                  abs waveNumber < readout.upperWaveNumberCutoffValue ->
                    readout.modelAForcingAt waveNumber =
                      readout.forcingAmplitudeValue * waveNumber ^ 2) /\
                  (∀ waveNumber,
                    abs waveNumber < readout.upperWaveNumberCutoffValue ->
                      readout.modelBForcingAt waveNumber =
                        readout.forcingAmplitudeValue) /\
                    (∀ waveNumber,
                      readout.modelCForcingAt waveNumber =
                        if readout.lowerWaveNumberCutoffValue <
                            abs waveNumber ∧
                            abs waveNumber <
                              readout.upperWaveNumberCutoffValue
                        then readout.forcingAmplitudeValue else 0) /\
                      readout.modelAForcingAt 0 = 0 /\
                        readout.modelBForcingAt 0 =
                            readout.forcingAmplitudeValue /\
                          readout.modelCForcingAt 0 = 0 /\
                            readout.modelCForcingAt
                                readout.selectedBandWaveNumberValue =
                              readout.forcingAmplitudeValue /\
                              readout.generatedInfraredForcingValue =
                                  readout.forcingAmplitudeValue *
                                    readout.selectedInfraredWaveNumberValue ^ 2 /\
                                readout.finiteShellEliminationDepthValue =
                                    Real.log
                                      (readout.upperWaveNumberCutoffValue /
                                        readout.lowerWaveNumberCutoffValue) /\
                                  0 < readout.kinematicViscosityValue /\
                                    0 < readout.thermalEnergyValue /\
                                      0 < readout.massDensityValue /\
                                        readout.forcingAmplitudeValue =
                                          readout.kinematicViscosityValue *
                                            readout.thermalEnergyValue /
                                              readout.massDensityValue

noncomputable def physicalQuadraticConstantAndFiniteBandForcing :
    FiniteBandForcingReadout where
  forcingAmplitudeValue := 2
  upperWaveNumberCutoffValue := 4
  lowerWaveNumberCutoffValue := 1
  selectedInfraredWaveNumberValue := 1 / 2
  selectedBandWaveNumberValue := 2
  modelAForcingAt := fun waveNumber => 2 * waveNumber ^ 2
  modelBForcingAt := fun _ => 2
  modelCForcingAt := fun waveNumber =>
    if 1 < abs waveNumber ∧ abs waveNumber < 4 then 2 else 0
  generatedInfraredForcingValue := 1 / 2
  finiteShellEliminationDepthValue := Real.log 4
  kinematicViscosityValue := 1
  thermalEnergyValue := 2
  massDensityValue := 1

theorem original_models_a_b_and_c_have_distinct_zero_mode_and_finite_band_forcing :
    physicalQuadraticConstantAndFiniteBandForcing
      |>.RetainsPrintedQuadraticConstantAndFiniteBandForcing := by
  norm_num [RetainsPrintedQuadraticConstantAndFiniteBandForcing,
    physicalQuadraticConstantAndFiniteBandForcing]

end FiniteBandForcingReadout

/-- Model-dependent critical dimensions, exponents, and proof scope. -/
structure InfraredCriticalDimensionReadout where
  physicalDimensionValue : Nat
  modelACriticalDimensionValue : Nat
  modelBCriticalDimensionValue : Nat
  modelADynamicExponentValue : Real
  modelBDynamicExponentValue : Real
  modelAEquilibriumSpectrumExponentValue : Nat
  modelAProtectedPerturbativeOrderValue : Nat
  modelBEstablishedPerturbativeOrderValue : Nat
  modelBAllOrderTargetValue : Nat
  controlledInfraredWaveNumberValue : Real
  uncontrolledUltravioletWaveNumberValue : Real

namespace InfraredCriticalDimensionReadout

def RetainsPrintedTwoAndFourDimensionalInfraredThresholds
    (readout : InfraredCriticalDimensionReadout) : Prop :=
  readout.physicalDimensionValue = 3 /\
    readout.modelACriticalDimensionValue = 2 /\
      readout.modelBCriticalDimensionValue = 4 /\
        readout.modelACriticalDimensionValue <
            readout.physicalDimensionValue /\
          readout.physicalDimensionValue <
              readout.modelBCriticalDimensionValue /\
            readout.modelADynamicExponentValue = 2 /\
              readout.modelBDynamicExponentValue =
                  2 - ((readout.modelBCriticalDimensionValue : Real) -
                    (readout.physicalDimensionValue : Real)) / 3 /\
                readout.modelADynamicExponentValue ≠
                    readout.modelBDynamicExponentValue /\
                  readout.modelAEquilibriumSpectrumExponentValue =
                      readout.physicalDimensionValue - 1 /\
                    readout.modelBEstablishedPerturbativeOrderValue <
                        readout.modelBAllOrderTargetValue /\
                      readout.modelBAllOrderTargetValue ≤
                          readout.modelAProtectedPerturbativeOrderValue /\
                        0 < readout.controlledInfraredWaveNumberValue /\
                          readout.controlledInfraredWaveNumberValue <
                            readout.uncontrolledUltravioletWaveNumberValue

noncomputable def physicalThreeDimensionalDistinctCriticalRegimes :
    InfraredCriticalDimensionReadout where
  physicalDimensionValue := 3
  modelACriticalDimensionValue := 2
  modelBCriticalDimensionValue := 4
  modelADynamicExponentValue := 2
  modelBDynamicExponentValue := 5 / 3
  modelAEquilibriumSpectrumExponentValue := 2
  modelAProtectedPerturbativeOrderValue := 3
  modelBEstablishedPerturbativeOrderValue := 1
  modelBAllOrderTargetValue := 2
  controlledInfraredWaveNumberValue := 1 / 2
  uncontrolledUltravioletWaveNumberValue := 2

theorem original_three_dimensional_models_have_distinct_critical_dimensions_and_exponents :
    physicalThreeDimensionalDistinctCriticalRegimes
      |>.RetainsPrintedTwoAndFourDimensionalInfraredThresholds := by
  norm_num [RetainsPrintedTwoAndFourDimensionalInfraredThresholds,
    physicalThreeDimensionalDistinctCriticalRegimes]
  change (5 : Real) / 3 = 2 - 1 / 3
  norm_num

end InfraredCriticalDimensionReadout

structure DynamicRGFramework (T : FNSTypes) where
  modelA : T.Model
  modelB : T.Model
  modelC : T.Model
  selectedShell : T.Scale
  infraredHydrodynamicRegime : T.Regime
  velocityCorrelation : T.Observable
  equationThreeFiveProjectorReadout : EquationThreeFiveProjectorReadout
  equationThreeNineFormulaReadout : EquationThreeNineFormulaReadout
  finiteBandForcingReadout : FiniteBandForcingReadout
  infraredCriticalDimensionReadout : InfraredCriticalDimensionReadout

  eliminateShell : T.Scale → T.Model → T.Model
  rescaleModel : T.Scale → T.Model → T.Model
  rescaleObservable : T.Scale → T.Observable → T.Observable
  rescaleValue : T.Scale → T.Value → T.Value
  predicts : T.Model → T.Observable → T.Value → Prop
  equationThreeFiveProjectorRepresentsAt :
    EquationThreeFiveProjectorReadout -> T.Model -> T.Observable ->
      T.Regime -> Prop
  equationThreeNineFormulaRepresentsAt :
    EquationThreeNineFormulaReadout -> T.Model -> T.Observable -> T.Scale ->
      T.Regime -> Prop
  finiteBandForcingRepresentsAt :
    FiniteBandForcingReadout -> T.Model -> T.Model -> T.Model -> T.Scale ->
      T.Regime -> Prop
  infraredCriticalDimensionsRepresentAt :
    InfraredCriticalDimensionReadout -> T.Model -> T.Model -> T.Regime -> Prop

  regimeSelected : T.Regime → Prop
  observableIn : T.Observable → T.Regime → Prop
  shellEliminationControlledAt : T.Model → T.Scale → T.Regime → Prop
  rescalingControlledAt : T.Model → T.Scale → T.Regime → Prop

  incompressibleNavierStokesModel : T.Model → Prop
  randomForceModel : T.Model → Prop
  ultravioletCutoffPresent : T.Model → Prop
  longDistance : T.Regime → Prop
  longTime : T.Regime → Prop
  transverseMomentumConservedAt : T.Model → T.Regime → Prop
  transverseMomentumSlowAt : T.Model → T.Regime → Prop
  transverseMomentumRetainedByAt : T.Model → T.Regime → Prop
  shortDistanceDataAffectOnlyNonuniversalAmplitudes : T.Model → Prop

  recursionRelationsDerivedFor : T.Model → Prop
  homogeneityLawDerivedFor : T.Model → Prop
  couplingFlowsToGaussianFixedPointAboveTwoDimensions : T.Model → Prop
  logarithmicApproachAtTwoDimensions : T.Model → Prop
  stableNontrivialFixedPointBelowTwoDimensions : T.Model → Prop
  conventionalHydrodynamicScalingAboveTwoDimensions : T.Model → Prop
  longTimeTailCorrectionsDerivedFor : T.Model → Prop

  forcingNonzeroAtZeroWaveNumber : T.Model → Prop
  stableGaussianFixedPointAboveFourDimensions : T.Model → Prop
  stableNontrivialFixedPointBelowFourDimensions : T.Model → Prop
  hydrodynamicsBreaksDownBelowFourDimensions : T.Model → Prop
  anomalousEnergySpectrumBelowFourDimensions : T.Model → Prop

  forceSupportedInFiniteWaveNumberBand : T.Model → Prop
  forceAutocorrelationCutOffAboveAndBelow : T.Model → Prop
  finiteShellEliminationRemovesConstantForcePart : T.Model → Prop
  flowsIntoInfraredClassOf : T.Model → T.Model → Prop
  expectedToFlowIntoInfraredClassOf : T.Model → T.Model → Prop
  sameInfraredPredictions : T.Model → T.Model → T.Regime → Prop

  galileanInvariant : T.Model → Prop
  wardIdentityAvailableFor : T.Model → Prop
  vertexRenormalizationVanishesInInfrared : T.Model → Prop
  exponentResultValidToAllOrdersFor : T.Model → Prop
  perturbativeAnalysisNearSelectedFixedPointOnly : T.Model → Prop
  ultravioletTurbulenceControlledByInfraredExpansion : T.Model → Prop

  theoryUsesDynamicScalingModelAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime → Prop
  dynamicScalingModelRepresentsFluidAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime → Prop
  dynamicRGTheorySelectedControlledScalingSetupAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime → Prop
  fluidSelectedControlledScalingSetupAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime → Prop
  dynamicRGTheorySelectedRegimeAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime → Prop
  fluidSelectedRegimeAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime → Prop
  dynamicRGTheoryShellEliminationControlledAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime → Prop
  fluidShellEliminationControlledAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime → Prop
  dynamicRGTheoryRescalingControlledAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime → Prop
  fluidRescalingControlledAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime → Prop
  dynamicRGTheoryScalingBridgeAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime → Prop
  fluidScalingBridgeAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime → Prop
  dynamicRGTheoryPredictionScalingAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime →
      T.Observable → Prop
  fluidPredictionScalingAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime →
      T.Observable → Prop
  dynamicRGTheoryNonvacuousControlledSectorScalingAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime → Prop
  fluidNonvacuousControlledSectorScalingAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime → Prop
  dynamicRGTheoryEstablishedSectorScalingAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime → Prop
  fluidEstablishedSectorScalingAt :
    T.Model → T.Model → T.Model → T.Scale → T.Regime → Prop

namespace DynamicRGFramework

variable {T : FNSTypes}

def SelectedPrintedFiniteBandForcingAt
    (framework : DynamicRGFramework T) : Prop :=
  framework.finiteBandForcingRepresentsAt framework.finiteBandForcingReadout
      framework.modelA framework.modelB framework.modelC
        framework.selectedShell framework.infraredHydrodynamicRegime /\
    (framework.finiteBandForcingReadout
      |>.RetainsPrintedQuadraticConstantAndFiniteBandForcing)

def SelectedPrintedCriticalDimensionRegimesAt
    (framework : DynamicRGFramework T) : Prop :=
  framework.infraredCriticalDimensionsRepresentAt
      framework.infraredCriticalDimensionReadout framework.modelA
        framework.modelB framework.infraredHydrodynamicRegime /\
    (framework.infraredCriticalDimensionReadout
      |>.RetainsPrintedTwoAndFourDimensionalInfraredThresholds)

def toCoarseGrainedScalingContext
    (framework : DynamicRGFramework T)
    (selectedModel : T.Model) :
    CoarseGrainedScalingContext
      T.Model T.Model T.Model T.Scale T.Regime T.Observable T.Value where
  selectedMicroscopicDescription := selectedModel
  selectedScale := framework.selectedShell
  selectedRegime := framework.infraredHydrodynamicRegime
  selectedSector := fun observable =>
    observable = framework.velocityCorrelation
  coarseGrain := framework.eliminateShell
  rescaleDescription := framework.rescaleModel
  rescaleObservable := framework.rescaleObservable
  rescaleValue := framework.rescaleValue
  microscopicPredicts := framework.predicts
  effectivePredicts := framework.predicts
  regimeSelected := framework.regimeSelected
  observableIn := framework.observableIn
  coarseGrainingControlledAt := framework.shellEliminationControlledAt
  rescalingControlledAt := framework.rescalingControlledAt

def toReexpressedScaleMatchingContext
    (framework : DynamicRGFramework T)
    (selectedModel : T.Model) :
    PhysicsLogic.Paradigm.RenormalizationGroup.ReexpressedScaleMatchingContext
      T.Model T.Model T.Scale T.Regime T.Observable T.Value :=
  (framework.toCoarseGrainedScalingContext selectedModel)
    |>.toReexpressedScaleMatchingContext

def toCoarseGrainedScalingInterpretation
    (framework : DynamicRGFramework T)
    (selectedModel : T.Model) :
    CoarseGrainedScalingInterpretation
      FNSScalingTheory FNSScalingWorld
      T.Model T.Model T.Model T.Scale T.Regime T.Observable T.Value where
  theoryUsesScalingModel := fun theory model =>
    theory = .dynamicRenormalizationGroup ∧
      framework.theoryUsesDynamicScalingModelAt
        model.microscopicDescription model.reducedDescription
          model.effectiveDescription model.scale model.regime
  scalingModelRepresentsWorld := fun model world =>
    world = .selectedRandomlyStirredFluid ∧
      framework.dynamicScalingModelRepresentsFluidAt
        model.microscopicDescription model.reducedDescription
          model.effectiveDescription model.scale model.regime
  theoryClaim := fun _ model claim =>
    match claim with
    | .selectedCoarseGrainedScalingSemantics =>
        framework.toCoarseGrainedScalingContext selectedModel
          |>.SelectedCoarseGrainedScalingSemanticsAt model
    | .selectedControlledScalingSetup =>
        framework.dynamicRGTheorySelectedControlledScalingSetupAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .selectedRegime =>
        framework.dynamicRGTheorySelectedRegimeAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .coarseGrainingControlled =>
        framework.dynamicRGTheoryShellEliminationControlledAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .rescalingControlled =>
        framework.dynamicRGTheoryRescalingControlledAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .scalingBridge =>
        framework.dynamicRGTheoryScalingBridgeAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .selectedSectorPredictionScaling =>
        ∀ observable,
          model.sector observable →
            framework.dynamicRGTheoryPredictionScalingAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime observable
    | .nonvacuousControlledSectorScaling =>
        framework.dynamicRGTheoryNonvacuousControlledSectorScalingAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .establishedSectorScaling =>
        framework.dynamicRGTheoryEstablishedSectorScalingAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
  physicalClaim := fun _ model claim =>
    match claim with
    | .selectedCoarseGrainedScalingSemantics =>
        framework.toCoarseGrainedScalingContext selectedModel
          |>.SelectedCoarseGrainedScalingSemanticsAt model
    | .selectedControlledScalingSetup =>
        framework.fluidSelectedControlledScalingSetupAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .selectedRegime =>
        framework.fluidSelectedRegimeAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .coarseGrainingControlled =>
        framework.fluidShellEliminationControlledAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .rescalingControlled =>
        framework.fluidRescalingControlledAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .scalingBridge =>
        framework.fluidScalingBridgeAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .selectedSectorPredictionScaling =>
        ∀ observable,
          model.sector observable →
            framework.fluidPredictionScalingAt
              model.microscopicDescription model.reducedDescription
                model.effectiveDescription model.scale model.regime observable
    | .nonvacuousControlledSectorScaling =>
        framework.fluidNonvacuousControlledSectorScalingAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime
    | .establishedSectorScaling =>
        framework.fluidEstablishedSectorScalingAt
          model.microscopicDescription model.reducedDescription
            model.effectiveDescription model.scale model.regime

/-- The incompressible setup retains the literal p. 736 Fourier projector,
its nonzero wave vector, and the selected nonzero transverse correlation. -/
def EquationThreeFiveSolenoidalCorrelationFormulaAt
    (framework : DynamicRGFramework T) (model : T.Model) : Prop :=
  framework.equationThreeFiveProjectorRepresentsAt
      framework.equationThreeFiveProjectorReadout model
        framework.velocityCorrelation framework.infraredHydrodynamicRegime /\
    framework.equationThreeFiveProjectorReadout.SourceFormulaAt

def InfraredRGSetup
    (framework : DynamicRGFramework T) (model : T.Model) : Prop :=
  framework.incompressibleNavierStokesModel model ∧
    framework.EquationThreeFiveSolenoidalCorrelationFormulaAt model ∧
      framework.randomForceModel model ∧
      framework.ultravioletCutoffPresent model ∧
        framework.regimeSelected framework.infraredHydrodynamicRegime ∧
          framework.longDistance framework.infraredHydrodynamicRegime ∧
            framework.longTime framework.infraredHydrodynamicRegime ∧
              framework.transverseMomentumConservedAt
                  model framework.infraredHydrodynamicRegime ∧
                framework.transverseMomentumSlowAt
                    model framework.infraredHydrodynamicRegime ∧
                  framework.transverseMomentumRetainedByAt
                      model framework.infraredHydrodynamicRegime ∧
                    framework.shortDistanceDataAffectOnlyNonuniversalAmplitudes
                      model ∧
                      framework.shellEliminationControlledAt model
                        framework.selectedShell
                          framework.infraredHydrodynamicRegime ∧
                        framework.rescalingControlledAt
                          (framework.eliminateShell framework.selectedShell model)
                          framework.selectedShell
                            framework.infraredHydrodynamicRegime

theorem infrared_setup_retains_printed_transverse_projector_equation_three_five
    (framework : DynamicRGFramework T) (model : T.Model)
    (setup : framework.InfraredRGSetup model) :
    framework.EquationThreeFiveSolenoidalCorrelationFormulaAt model :=
  setup.2.1

/-- The shared fluid constraint is realized by the original finite-wave-vector
Fourier projector, not by Kolmogorov's local radial increment equation. -/
noncomputable def toIncompressibleVelocityCorrelationContext
    (framework : DynamicRGFramework T)
    (model : T.Model) :
    IncompressibleVelocityCorrelationContext
      T.Model T.Observable (Fin 3 -> Real) T.Regime where
  selectedSystem := model
  selectedCorrelation := framework.velocityCorrelation
  selectedDirection :=
    framework.equationThreeFiveProjectorReadout.waveVectorValueAt
  selectedRegime := framework.infraredHydrodynamicRegime
  realization := .fourier 3 id
    (fun _observable => framework.equationThreeFiveProjectorReadout.correlationValueAt)
  validity.validAt := fun candidate regime =>
    candidate = model /\
      regime = framework.infraredHydrodynamicRegime /\
        framework.regimeSelected regime /\
          framework.longDistance regime /\ framework.longTime regime
  incompressibilityHoldsAt := fun candidate regime =>
    candidate = model /\
      regime = framework.infraredHydrodynamicRegime /\
        framework.incompressibleNavierStokesModel candidate
  correlationSelectedAt := fun observable candidate regime =>
    observable = framework.velocityCorrelation /\
      candidate = model /\
        regime = framework.infraredHydrodynamicRegime /\
          framework.equationThreeFiveProjectorRepresentsAt
            framework.equationThreeFiveProjectorReadout
              candidate observable regime
  directionAdmissibleAt := fun direction candidate regime =>
    direction =
        framework.equationThreeFiveProjectorReadout.waveVectorValueAt /\
      candidate = model /\
        regime = framework.infraredHydrodynamicRegime /\
          0 < direction 0 ^ 2 + direction 1 ^ 2 + direction 2 ^ 2
  sourceRepresentationAppliesAt :=
    fun branch observable direction candidate regime =>
      branch = .infraredFourierSolenoidalProjector /\
        observable = framework.velocityCorrelation /\
          direction =
              framework.equationThreeFiveProjectorReadout.waveVectorValueAt /\
            candidate = model /\
              regime = framework.infraredHydrodynamicRegime /\
                framework.equationThreeFiveProjectorReadout.SourceFormulaAt
  sourceTransverseCalculationCompletedAt :=
    fun branch observable direction candidate regime =>
      branch = .infraredFourierSolenoidalProjector /\
        observable = framework.velocityCorrelation /\
          direction =
              framework.equationThreeFiveProjectorReadout.waveVectorValueAt /\
            candidate = model /\
              regime = framework.infraredHydrodynamicRegime /\
                framework.EquationThreeFiveSolenoidalCorrelationFormulaAt
                  candidate

theorem infrared_projector_realizes_nonvacuous_incompressible_velocity_correlation
    (framework : DynamicRGFramework T)
    (model : T.Model)
    (setup : framework.InfraredRGSetup model) :
    (framework.toIncompressibleVelocityCorrelationContext model)
      |>.NonvacuousIncompressibleVelocityCorrelationAt := by
  obtain ⟨navier, projector, _random, _cutoff, selected,
    longDistance, longTime, _remaining⟩ := setup
  obtain ⟨represents, formula⟩ := projector
  have positiveWaveNumber :
      0 <
        framework.equationThreeFiveProjectorReadout.waveVectorValueAt 0 ^ 2 +
          framework.equationThreeFiveProjectorReadout.waveVectorValueAt 1 ^ 2 +
            framework.equationThreeFiveProjectorReadout.waveVectorValueAt 2 ^ 2 := by
    simpa [EquationThreeFiveProjectorReadout.squaredWaveNumberValue]
      using formula.1
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, selected, longDistance, longTime⟩
    · exact ⟨rfl, rfl, navier⟩
    · exact ⟨rfl, rfl, rfl, represents⟩
    · exact ⟨rfl, rfl, rfl, positiveWaveNumber⟩
    · refine ⟨rfl, ⟨?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, formula⟩
      · simpa only [Fin.sum_univ_three, add_assoc] using positiveWaveNumber
      · exact framework.equationThreeFiveProjectorReadout
          |>.positive_amplitude_projector_has_positive_semidefinite_correlation formula
    · simpa only [IncompressibleVelocityCorrelationContext.directionSquaredMagnitudeValueAt,
        toIncompressibleVelocityCorrelationContext,
        IncompressibleVelocityCorrelationData.squaredMagnitude, id_eq,
        Fin.sum_univ_three, add_assoc] using positiveWaveNumber
    · exact
        framework.equationThreeFiveProjectorReadout
          |>.positive_amplitude_projector_has_nonzero_velocity_correlation
            formula
  · intro component
    simpa only [IncompressibleVelocityCorrelationContext.transverseResidualValueAt,
      toIncompressibleVelocityCorrelationContext,
      IncompressibleVelocityCorrelationData.residualAt, id_eq,
      Fin.sum_univ_three, add_assoc] using
      framework.equationThreeFiveProjectorReadout
        |>.printed_projector_makes_velocity_correlation_transverse
          formula component
  · exact ⟨rfl, rfl, rfl, rfl, rfl, represents, formula⟩

def fnsIncompressibleCorrelationDerivationObtains
    (framework : DynamicRGFramework T)
    (model : T.Model) : FNSIncompressibleCorrelationDerivation -> Prop
  | .finiteWaveVectorSolenoidalProjectorAndInfraredVelocityTensor =>
      framework.InfraredRGSetup model /\
        framework.EquationThreeFiveSolenoidalCorrelationFormulaAt model

theorem infrared_incompressible_setup_realizes_source_velocity_explanation
    (framework : DynamicRGFramework T)
    (model : T.Model)
    (setup : framework.InfraredRGSetup model) :
    (framework.toIncompressibleVelocityCorrelationContext model)
      |>.SourceStructuralIncompressibleVelocityExplanationAt
        .finiteWaveVectorSolenoidalProjectorAndInfraredVelocityTensor
          (framework.fnsIncompressibleCorrelationDerivationObtains model) := by
  have formula :=
    framework.infrared_setup_retains_printed_transverse_projector_equation_three_five
      model setup
  exact
    (framework.toIncompressibleVelocityCorrelationContext model)
      |>.source_derivation_and_nonvacuous_incompressible_velocity_realize_source_explanation
        .finiteWaveVectorSolenoidalProjectorAndInfraredVelocityTensor
          (framework.fnsIncompressibleCorrelationDerivationObtains model)
            ⟨setup, formula⟩
              (framework
                |>.infrared_projector_realizes_nonvacuous_incompressible_velocity_correlation
                  model setup)

theorem shared_source_fns_incompressibility_retains_equation_three_five
    (framework : DynamicRGFramework T)
    (model : T.Model)
    (explanation :
      (framework.toIncompressibleVelocityCorrelationContext model)
        |>.SourceStructuralIncompressibleVelocityExplanationAt
          .finiteWaveVectorSolenoidalProjectorAndInfraredVelocityTensor
            (framework.fnsIncompressibleCorrelationDerivationObtains model)) :
    framework.InfraredRGSetup model /\
      framework.EquationThreeFiveSolenoidalCorrelationFormulaAt model :=
  (framework.toIncompressibleVelocityCorrelationContext model)
    |>.source_structural_incompressible_velocity_explanation_exposes_derivation
      (Derivation := FNSIncompressibleCorrelationDerivation)
      (sourceDerivation :=
        .finiteWaveVectorSolenoidalProjectorAndInfraredVelocityTensor)
      (derivationObtains :=
        framework.fnsIncompressibleCorrelationDerivationObtains model)
      explanation

def toHydrodynamicModeContext
    (framework : DynamicRGFramework T) :
    HydrodynamicModeContext
      T.Model T.Model T.Regime FNSHydrodynamicMode where
  longWavelength := framework.longDistance
  longTime := framework.longTime
  conservedAt := fun mode regime =>
    match mode with
    | .transverseMomentum =>
        framework.transverseMomentumConservedAt framework.modelA regime
  slowAt := fun mode regime =>
    match mode with
    | .transverseMomentum =>
        framework.transverseMomentumSlowAt framework.modelA regime
  retainedByAt := fun model mode regime =>
    match mode with
    | .transverseMomentum =>
        framework.transverseMomentumRetainedByAt model regime
  coarseGrainsTo := fun microscopicModel macroscopicModel regime =>
    framework.flowsIntoInfraredClassOf
        microscopicModel macroscopicModel ∧
      regime = framework.infraredHydrodynamicRegime

def VelocitySector
    (framework : DynamicRGFramework T) (observable : T.Observable) : Prop :=
  observable = framework.velocityCorrelation

def dynamicScalingModel
    (framework : DynamicRGFramework T) (model : T.Model) :
    CoarseGrainedScalingModel
      T.Model T.Model T.Model T.Scale T.Regime T.Observable T.Value :=
  (framework.toCoarseGrainedScalingContext model).selectedModel

theorem dynamic_scaling_model_retains_paper_semantics
    (framework : DynamicRGFramework T) (model : T.Model) :
    framework.toCoarseGrainedScalingContext model
      |>.SelectedCoarseGrainedScalingSemanticsAt
        (framework.dynamicScalingModel model) :=
  rfl

/--
The selected scalar equation-(3.9) readout is attached to the exact fluid
model, velocity-correlation observable, shell, and infrared regime used by
the shared scaling adapter. The formula remains FNS-local.
-/
def EquationThreeNineVelocityCorrelationFormulaAt
    (framework : DynamicRGFramework T) (model : T.Model) : Prop :=
  framework.equationThreeNineFormulaRepresentsAt
      framework.equationThreeNineFormulaReadout model
        framework.velocityCorrelation framework.selectedShell
          framework.infraredHydrodynamicRegime /\
    framework.equationThreeNineFormulaReadout.SourceFormulaAt

def MomentumShellCalculation
    (framework : DynamicRGFramework T) (model : T.Model) : Prop :=
  framework.InfraredRGSetup model →
    (framework.toCoarseGrainedScalingContext model).SectorScalingAt
        model framework.selectedShell framework.infraredHydrodynamicRegime
          framework.VelocitySector /\
      framework.EquationThreeNineVelocityCorrelationFormulaAt model

/--
The generic shared bridge receives the first output of the FNS shell
calculation. Equation (3.9)'s scalar normalization stays paper-local rather
than entering `Framework/CoarseGrainedScaling.lean`.
-/
theorem momentum_shell_calculation_retains_equation_three_nine
    (framework : DynamicRGFramework T) (model : T.Model)
    (setup : framework.InfraredRGSetup model)
    (calculation : framework.MomentumShellCalculation model) :
    framework.EquationThreeNineVelocityCorrelationFormulaAt model :=
  (calculation setup).2

/--
The route output keeps both the already-earned shared sector-scaling result
and FNS's literal equation-(3.9) component formula.
-/
def ModelAVelocityScalingResult
    (framework : DynamicRGFramework T) (model : T.Model) : Prop :=
  (framework.toCoarseGrainedScalingContext model).EstablishedSectorScalingAt
      model framework.selectedShell framework.infraredHydrodynamicRegime
        framework.VelocitySector /\
    framework.EquationThreeNineVelocityCorrelationFormulaAt model

/--
The paper-local source relation requires the hydrodynamic infrared setup and
the selected momentum-shell velocity-correlation calculation.
-/
def FNSScaleMatchingDerivationObtains
    (framework : DynamicRGFramework T) (model : T.Model) :
    FNSScaleMatchingDerivation → Prop
  | .momentumShellVelocityReexpression =>
      framework.InfraredRGSetup model ∧
        framework.MomentumShellCalculation model

def DynamicRGTheoryModelUse
    (framework : DynamicRGFramework T) (model : T.Model) : Prop :=
  let reduced := framework.eliminateShell framework.selectedShell model
  let effective := framework.rescaleModel framework.selectedShell reduced
  framework.theoryUsesDynamicScalingModelAt
    model reduced effective framework.selectedShell
      framework.infraredHydrodynamicRegime

def FluidWorldRepresentation
    (framework : DynamicRGFramework T) (model : T.Model) : Prop :=
  let reduced := framework.eliminateShell framework.selectedShell model
  let effective := framework.rescaleModel framework.selectedShell reduced
  framework.dynamicScalingModelRepresentsFluidAt
    model reduced effective framework.selectedShell
      framework.infraredHydrodynamicRegime

def InfraredScalingClaimInterpretation
    (framework : DynamicRGFramework T) (model : T.Model) : Prop :=
  let scalingModel := framework.dynamicScalingModel model
  ∀ claim,
    (framework.toCoarseGrainedScalingContext model).ScalingClaimHoldsAt
        scalingModel claim →
      match claim with
      | .selectedCoarseGrainedScalingSemantics =>
          (framework.toCoarseGrainedScalingContext model
              |>.SelectedCoarseGrainedScalingSemanticsAt scalingModel) ∧
            (framework.toCoarseGrainedScalingContext model
              |>.SelectedCoarseGrainedScalingSemanticsAt scalingModel)
      | .selectedControlledScalingSetup =>
          framework.dynamicRGTheorySelectedControlledScalingSetupAt
              scalingModel.microscopicDescription
                scalingModel.reducedDescription
                scalingModel.effectiveDescription scalingModel.scale
                scalingModel.regime ∧
            framework.fluidSelectedControlledScalingSetupAt
              scalingModel.microscopicDescription
                scalingModel.reducedDescription
                scalingModel.effectiveDescription scalingModel.scale
                scalingModel.regime
      | .selectedRegime =>
          framework.dynamicRGTheorySelectedRegimeAt
              scalingModel.microscopicDescription
                scalingModel.reducedDescription
                scalingModel.effectiveDescription scalingModel.scale
                scalingModel.regime ∧
            framework.fluidSelectedRegimeAt
              scalingModel.microscopicDescription
                scalingModel.reducedDescription
                scalingModel.effectiveDescription scalingModel.scale
                scalingModel.regime
      | .coarseGrainingControlled =>
          framework.dynamicRGTheoryShellEliminationControlledAt
              scalingModel.microscopicDescription
                scalingModel.reducedDescription
                scalingModel.effectiveDescription scalingModel.scale
                scalingModel.regime ∧
            framework.fluidShellEliminationControlledAt
              scalingModel.microscopicDescription
                scalingModel.reducedDescription
                scalingModel.effectiveDescription scalingModel.scale
                scalingModel.regime
      | .rescalingControlled =>
          framework.dynamicRGTheoryRescalingControlledAt
              scalingModel.microscopicDescription
                scalingModel.reducedDescription
                scalingModel.effectiveDescription scalingModel.scale
                scalingModel.regime ∧
            framework.fluidRescalingControlledAt
              scalingModel.microscopicDescription
                scalingModel.reducedDescription
                scalingModel.effectiveDescription scalingModel.scale
                scalingModel.regime
      | .scalingBridge =>
          framework.dynamicRGTheoryScalingBridgeAt
              scalingModel.microscopicDescription
                scalingModel.reducedDescription
                scalingModel.effectiveDescription scalingModel.scale
                scalingModel.regime ∧
            framework.fluidScalingBridgeAt
              scalingModel.microscopicDescription
                scalingModel.reducedDescription
                scalingModel.effectiveDescription scalingModel.scale
                scalingModel.regime
      | .selectedSectorPredictionScaling =>
          (∀ observable,
              scalingModel.sector observable →
                framework.dynamicRGTheoryPredictionScalingAt
                  scalingModel.microscopicDescription
                    scalingModel.reducedDescription
                    scalingModel.effectiveDescription scalingModel.scale
                    scalingModel.regime observable) ∧
            (∀ observable,
              scalingModel.sector observable →
                framework.fluidPredictionScalingAt
                  scalingModel.microscopicDescription
                    scalingModel.reducedDescription
                    scalingModel.effectiveDescription scalingModel.scale
                    scalingModel.regime observable)
      | .nonvacuousControlledSectorScaling =>
          framework.dynamicRGTheoryNonvacuousControlledSectorScalingAt
              scalingModel.microscopicDescription
                scalingModel.reducedDescription
                scalingModel.effectiveDescription scalingModel.scale
                scalingModel.regime ∧
            framework.fluidNonvacuousControlledSectorScalingAt
              scalingModel.microscopicDescription
                scalingModel.reducedDescription
                scalingModel.effectiveDescription scalingModel.scale
                scalingModel.regime
      | .establishedSectorScaling =>
          framework.dynamicRGTheoryEstablishedSectorScalingAt
              scalingModel.microscopicDescription
                scalingModel.reducedDescription
                scalingModel.effectiveDescription scalingModel.scale
                scalingModel.regime ∧
            framework.fluidEstablishedSectorScalingAt
              scalingModel.microscopicDescription
                scalingModel.reducedDescription
                scalingModel.effectiveDescription scalingModel.scale
                scalingModel.regime

theorem infrared_setup_makes_shell_scaling_applicable
    (framework : DynamicRGFramework T) (model : T.Model)
    (setup : framework.InfraredRGSetup model) :
    (framework.toCoarseGrainedScalingContext model).ScalingStepApplicableAt
      model framework.selectedShell framework.infraredHydrodynamicRegime := by
  rcases setup with
    ⟨_navierStokes, _projector, _randomForce, _cutoff, regimeSelected,
      _longDistance, _longTime, _conserved, _slow, _retained,
      _shortDistance, shellControlled, rescalingControlled⟩
  exact ⟨regimeSelected, shellControlled, rescalingControlled⟩

theorem infrared_setup_realizes_selected_scaling_setup
    (framework : DynamicRGFramework T) (model : T.Model)
    (setup : framework.InfraredRGSetup model) :
    (framework.toCoarseGrainedScalingContext model)
      |>.SelectedCoarseGrainedScalingSetupAt
        (framework.dynamicScalingModel model) := by
  have step := framework.infrared_setup_makes_shell_scaling_applicable model setup
  exact
    ⟨rfl, ⟨rfl, rfl, step.1, step.2.1, step.2.2⟩,
      ⟨framework.velocityCorrelation, rfl⟩⟩

theorem momentum_shell_calculation_realizes_shared_scaling_bridge
    (framework : DynamicRGFramework T) (model : T.Model)
    (setup : framework.InfraredRGSetup model)
    (calculation : framework.MomentumShellCalculation model) :
    (framework.toCoarseGrainedScalingContext model).ScalingBridgeAt
      model framework.selectedShell framework.infraredHydrodynamicRegime
        framework.VelocitySector := by
  intro _applicable
  exact (calculation setup).1

theorem infrared_setup_and_shell_calculation_make_shared_scaling_route_applicable
    (framework : DynamicRGFramework T) (model : T.Model)
    (setup : framework.InfraredRGSetup model)
    (calculation : framework.MomentumShellCalculation model) :
    (framework.toCoarseGrainedScalingContext model).ScalingRouteApplicableAt
      model framework.selectedShell framework.infraredHydrodynamicRegime
        framework.VelocitySector :=
  PhysicsLogic.Framework.CoarseGrainedScalingContext.controlled_step_and_bridge_make_scaling_route_applicable
      (framework.toCoarseGrainedScalingContext model) model
      framework.selectedShell framework.infraredHydrodynamicRegime
      framework.VelocitySector
      ⟨rfl, rfl, rfl, rfl⟩
      (framework.infrared_setup_makes_shell_scaling_applicable
        model setup)
      ⟨framework.velocityCorrelation, rfl⟩
      (framework.momentum_shell_calculation_realizes_shared_scaling_bridge
        model setup calculation)

/--
The infrared hydrodynamic setup and momentum-shell calculation, rather than
an already established scaling endpoint, structurally explain the selected
velocity-correlation matching at the ordinary shared level.
-/
theorem momentum_shell_source_inputs_realize_structural_scale_matching
    (framework : DynamicRGFramework T) (model : T.Model)
    (setup : framework.InfraredRGSetup model)
    (calculation : framework.MomentumShellCalculation model) :
    (framework.toCoarseGrainedScalingContext model)
      |>.DirectStructuralSelectedSectorScaleMatchingExplanationAt
        (framework.dynamicScalingModel model) := by
  exact
    PhysicsLogic.Framework.CoarseGrainedScalingContext.applicable_route_realizes_structural_sector_scale_matching
        (framework.toCoarseGrainedScalingContext model) model
        framework.selectedShell framework.infraredHydrodynamicRegime
        framework.VelocitySector
        (framework.infrared_setup_and_shell_calculation_make_shared_scaling_route_applicable
          model setup calculation)

/-- FNS's typed momentum-shell derivation reconstructs the shared route. -/
theorem
    fns_scale_matching_source_derivation_makes_shared_route_applicable
    (framework : DynamicRGFramework T) (model : T.Model)
    (source :
      framework.FNSScaleMatchingDerivationObtains model
        .momentumShellVelocityReexpression) :
    (framework.toCoarseGrainedScalingContext model).ScalingRouteApplicableAt
      model framework.selectedShell framework.infraredHydrodynamicRegime
        framework.VelocitySector := by
  rcases source with ⟨setup, calculation⟩
  exact
    framework.infrared_setup_and_shell_calculation_make_shared_scaling_route_applicable
      model setup calculation

/--
FNS's typed infrared-shell/velocity-correlation derivation realizes the
stronger source-sensitive explanation without consuming the completed scaling
endpoint or ordinary explanation.
-/
theorem
    momentum_shell_velocity_reexpression_realizes_source_structural_scale_matching
    (framework : DynamicRGFramework T) (model : T.Model)
    (setup : framework.InfraredRGSetup model)
    (calculation : framework.MomentumShellCalculation model) :
    (framework.toCoarseGrainedScalingContext model)
      |>.DirectSourceStructuralSelectedSectorScaleMatchingExplanationAt
        (framework.dynamicScalingModel model)
        .momentumShellVelocityReexpression
        (framework.FNSScaleMatchingDerivationObtains model) := by
  have source :
      framework.FNSScaleMatchingDerivationObtains model
        .momentumShellVelocityReexpression :=
    ⟨setup, calculation⟩
  exact
    PhysicsLogic.Framework.CoarseGrainedScalingContext.source_derivation_and_applicable_route_realize_source_structural_sector_scale_matching
        (framework.toCoarseGrainedScalingContext model) model
        framework.selectedShell framework.infraredHydrodynamicRegime
        framework.VelocitySector
        FNSScaleMatchingDerivation.momentumShellVelocityReexpression
        (framework.FNSScaleMatchingDerivationObtains model)
        source
        (framework
          |>.fns_scale_matching_source_derivation_makes_shared_route_applicable
            model source)

theorem shell_elimination_and_rescaling_establish_velocity_scaling
    (framework : DynamicRGFramework T) (model : T.Model)
    (setup : framework.InfraredRGSetup model)
    (calculation : framework.MomentumShellCalculation model) :
    (framework.toCoarseGrainedScalingContext model).EstablishedSectorScalingAt
      model framework.selectedShell framework.infraredHydrodynamicRegime
        framework.VelocitySector := by
  exact
    PhysicsLogic.Framework.CoarseGrainedScalingContext.applicable_route_establishes_sector_scaling
        (framework.toCoarseGrainedScalingContext model) model
        framework.selectedShell framework.infraredHydrodynamicRegime
        framework.VelocitySector
      (framework.infrared_setup_and_shell_calculation_make_shared_scaling_route_applicable
        model setup calculation)

/--
The source-map velocity-scaling output retains the generic established shared
route and the paper-local equation-(3.9) component together.
-/
theorem
    shell_elimination_and_rescaling_establish_velocity_scaling_with_equation_three_nine
    (framework : DynamicRGFramework T) (model : T.Model)
    (setup : framework.InfraredRGSetup model)
    (calculation : framework.MomentumShellCalculation model) :
    framework.ModelAVelocityScalingResult model :=
  ⟨framework.shell_elimination_and_rescaling_establish_velocity_scaling
      model setup calculation,
    framework.momentum_shell_calculation_retains_equation_three_nine
      model setup calculation⟩

theorem model_a_velocity_scaling_result_retains_equation_three_nine
    (framework : DynamicRGFramework T) (model : T.Model)
    (result : framework.ModelAVelocityScalingResult model) :
    framework.EquationThreeNineVelocityCorrelationFormulaAt model :=
  result.2

/--
Journal pp. 736-738, equations (3.9) and (3.32): shell elimination followed by
space-time, velocity, and force rescaling relates the original and reduced
velocity correlations. The selected velocity correlation witnesses an
inhabited controlled infrared sector.
-/
theorem dynamic_rg_exhibits_nonvacuous_controlled_velocity_matching
    (framework : DynamicRGFramework T) (model : T.Model)
    (setup : framework.InfraredRGSetup model)
    (calculation : framework.MomentumShellCalculation model) :
    (framework.dynamicScalingModel model)
      |>.NonvacuousControlledSectorScalingAt := by
  exact
    framework.toCoarseGrainedScalingContext model
      |>.established_sector_scaling_exhibits_nonvacuous_controlled_matching
        model framework.selectedShell framework.infraredHydrodynamicRegime
        framework.VelocitySector
        (framework.shell_elimination_and_rescaling_establish_velocity_scaling
          model setup calculation)

theorem established_dynamic_scaling_realizes_reexpressed_scale_matching
    (framework : DynamicRGFramework T) (model : T.Model)
    (setup : framework.InfraredRGSetup model)
    (calculation : framework.MomentumShellCalculation model) :
    (framework.toReexpressedScaleMatchingContext model).MatchedAt
      model framework.selectedShell framework.infraredHydrodynamicRegime
        framework.VelocitySector :=
  PhysicsLogic.Framework.CoarseGrainedScalingContext.established_sector_scaling_establishes_reexpressed_scale_matching
      (framework.toCoarseGrainedScalingContext model) model
      framework.selectedShell framework.infraredHydrodynamicRegime
      framework.VelocitySector
      (framework.shell_elimination_and_rescaling_establish_velocity_scaling
        model setup calculation)

theorem dynamic_scaling_model_inputs_establish_theory_model_grounding
    (framework : DynamicRGFramework T) (model : T.Model)
    (setup : framework.InfraredRGSetup model)
    (theoryUse : framework.DynamicRGTheoryModelUse model)
    (representation : framework.FluidWorldRepresentation model)
    (interpretationBridge :
      framework.InfraredScalingClaimInterpretation model) :
    (framework.toCoarseGrainedScalingContext model).TheoryModelGroundingAt
      (framework.toCoarseGrainedScalingInterpretation model)
      .dynamicRenormalizationGroup .selectedRandomlyStirredFluid
      model framework.selectedShell framework.infraredHydrodynamicRegime
        framework.VelocitySector := by
  apply
    framework.toCoarseGrainedScalingContext model
      |>.theory_model_inputs_establish_grounding
        (framework.toCoarseGrainedScalingInterpretation model)
  · exact framework.infrared_setup_realizes_selected_scaling_setup model setup
  · exact ⟨rfl, theoryUse⟩
  · exact ⟨rfl, representation⟩
  · intro claim modelConclusion
    cases claim <;>
      exact (interpretationBridge _ modelConclusion).1
  · intro claim modelConclusion
    cases claim <;>
      exact (interpretationBridge _ modelConclusion).2

theorem shell_elimination_establishes_theory_model_grounded_velocity_scaling
    (framework : DynamicRGFramework T) (model : T.Model)
    (setup : framework.InfraredRGSetup model)
    (calculation : framework.MomentumShellCalculation model)
    (theoryUse : framework.DynamicRGTheoryModelUse model)
    (representation : framework.FluidWorldRepresentation model)
    (interpretationBridge :
      framework.InfraredScalingClaimInterpretation model) :
    framework.toCoarseGrainedScalingContext model
      |>.TheoryModelGroundedSectorScalingAt
        (framework.toCoarseGrainedScalingInterpretation model)
        .dynamicRenormalizationGroup .selectedRandomlyStirredFluid
        model framework.selectedShell framework.infraredHydrodynamicRegime
          framework.VelocitySector := by
  have established :=
    framework.shell_elimination_and_rescaling_establish_velocity_scaling
      model setup calculation
  exact
    framework.toCoarseGrainedScalingContext model
      |>.established_scaling_and_grounding_establish_theory_model_grounded_scaling
        (framework.toCoarseGrainedScalingInterpretation model) established
        (framework
          |>.dynamic_scaling_model_inputs_establish_theory_model_grounding
            model setup theoryUse representation interpretationBridge)

theorem grounded_dynamic_scaling_transfers_every_shared_claim
    (framework : DynamicRGFramework T) (model : T.Model)
    (grounded :
      framework.toCoarseGrainedScalingContext model
        |>.TheoryModelGroundedSectorScalingAt
          (framework.toCoarseGrainedScalingInterpretation model)
          .dynamicRenormalizationGroup .selectedRandomlyStirredFluid
          model framework.selectedShell framework.infraredHydrodynamicRegime
            framework.VelocitySector) :
    ∀ claim,
      (framework.toCoarseGrainedScalingContext model
        |>.toTheoryModelContext
          (framework.toCoarseGrainedScalingInterpretation model)
        |>.theoryEntails
          (PhysicsLogic.Framework.CoarseGrainedScalingContext.scalingTheoryAt
            .dynamicRenormalizationGroup
            (framework.toCoarseGrainedScalingContext model
              |>.selectedModel))
          claim framework.infraredHydrodynamicRegime) ∧
        (framework.toCoarseGrainedScalingContext model
          |>.toTheoryModelContext
            (framework.toCoarseGrainedScalingInterpretation model)
          |>.trueIn
            (PhysicsLogic.Framework.CoarseGrainedScalingContext.scalingWorldAt
              .selectedRandomlyStirredFluid
              (framework.toCoarseGrainedScalingContext model
                |>.selectedModel))
            claim framework.infraredHydrodynamicRegime) :=
  framework.toCoarseGrainedScalingContext model
    |>.grounded_scaling_transfers_every_shared_claim grounded

def ModelACalculation (framework : DynamicRGFramework T) : Prop :=
  (framework.toCoarseGrainedScalingContext framework.modelA).PredictionScalingAt
      framework.modelA framework.selectedShell
        framework.infraredHydrodynamicRegime framework.velocityCorrelation →
    framework.recursionRelationsDerivedFor framework.modelA ∧
      framework.homogeneityLawDerivedFor framework.modelA ∧
        framework.couplingFlowsToGaussianFixedPointAboveTwoDimensions
            framework.modelA ∧
          framework.logarithmicApproachAtTwoDimensions framework.modelA ∧
            framework.stableNontrivialFixedPointBelowTwoDimensions
                framework.modelA ∧
              framework.conventionalHydrodynamicScalingAboveTwoDimensions
                  framework.modelA ∧
                framework.longTimeTailCorrectionsDerivedFor framework.modelA ∧
                  framework.SelectedPrintedFiniteBandForcingAt ∧
                    framework.SelectedPrintedCriticalDimensionRegimesAt

theorem model_a_recursion_flow_controls_long_distance_long_time_behavior
    (framework : DynamicRGFramework T)
    (established :
      (framework.toCoarseGrainedScalingContext framework.modelA
        |>.EstablishedSectorScalingAt)
        framework.modelA framework.selectedShell
          framework.infraredHydrodynamicRegime framework.VelocitySector)
    (calculation : framework.ModelACalculation) :
    framework.recursionRelationsDerivedFor framework.modelA ∧
      framework.homogeneityLawDerivedFor framework.modelA ∧
        framework.couplingFlowsToGaussianFixedPointAboveTwoDimensions
            framework.modelA ∧
          framework.logarithmicApproachAtTwoDimensions framework.modelA ∧
            framework.stableNontrivialFixedPointBelowTwoDimensions
                framework.modelA ∧
              framework.conventionalHydrodynamicScalingAboveTwoDimensions
                  framework.modelA ∧
                framework.longTimeTailCorrectionsDerivedFor framework.modelA ∧
                  framework.SelectedPrintedFiniteBandForcingAt ∧
                    framework.SelectedPrintedCriticalDimensionRegimesAt :=
  calculation
    (PhysicsLogic.Framework.CoarseGrainedScalingContext.established_sector_scaling_exposes_sector_predictions
      (framework.toCoarseGrainedScalingContext framework.modelA)
      framework.modelA
      framework.selectedShell framework.infraredHydrodynamicRegime
      framework.VelocitySector established framework.velocityCorrelation rfl)

theorem model_a_route_retains_original_quadratic_forcing_and_two_dimensional_threshold
    (framework : DynamicRGFramework T)
    (established :
      (framework.toCoarseGrainedScalingContext framework.modelA
        |>.EstablishedSectorScalingAt)
        framework.modelA framework.selectedShell
          framework.infraredHydrodynamicRegime framework.VelocitySector)
    (calculation : framework.ModelACalculation) :
    (framework.finiteBandForcingReadout
        |>.RetainsPrintedQuadraticConstantAndFiniteBandForcing) ∧
      (framework.infraredCriticalDimensionReadout
        |>.RetainsPrintedTwoAndFourDimensionalInfraredThresholds) := by
  have result :=
    framework.model_a_recursion_flow_controls_long_distance_long_time_behavior
      established calculation
  rcases result with ⟨_, _, _, _, _, _, _, forcing, dimensions⟩
  exact ⟨forcing.2, dimensions.2⟩

def ModelBCalculation (framework : DynamicRGFramework T) : Prop :=
  framework.forcingNonzeroAtZeroWaveNumber framework.modelB →
    framework.recursionRelationsDerivedFor framework.modelB ∧
      framework.homogeneityLawDerivedFor framework.modelB ∧
        framework.stableGaussianFixedPointAboveFourDimensions
            framework.modelB ∧
          framework.stableNontrivialFixedPointBelowFourDimensions
              framework.modelB ∧
            framework.hydrodynamicsBreaksDownBelowFourDimensions
                framework.modelB ∧
              framework.anomalousEnergySpectrumBelowFourDimensions
                framework.modelB ∧
                framework.SelectedPrintedFiniteBandForcingAt ∧
                  framework.SelectedPrintedCriticalDimensionRegimesAt

theorem model_b_forcing_has_distinct_four_dimensional_infrared_threshold
    (framework : DynamicRGFramework T)
    (forcing :
      framework.forcingNonzeroAtZeroWaveNumber framework.modelB)
    (calculation : framework.ModelBCalculation) :
    framework.stableGaussianFixedPointAboveFourDimensions framework.modelB ∧
      framework.stableNontrivialFixedPointBelowFourDimensions
          framework.modelB ∧
        framework.hydrodynamicsBreaksDownBelowFourDimensions
            framework.modelB ∧
          framework.anomalousEnergySpectrumBelowFourDimensions
            framework.modelB ∧
            framework.SelectedPrintedFiniteBandForcingAt ∧
              framework.SelectedPrintedCriticalDimensionRegimesAt := by
  have result := calculation forcing
  exact ⟨result.2.2.1, result.2.2.2.1, result.2.2.2.2.1,
    result.2.2.2.2.2.1, result.2.2.2.2.2.2.1,
    result.2.2.2.2.2.2.2⟩

theorem model_b_route_retains_original_zero_mode_forcing_and_four_dimensional_threshold
    (framework : DynamicRGFramework T)
    (forcing : framework.forcingNonzeroAtZeroWaveNumber framework.modelB)
    (calculation : framework.ModelBCalculation) :
    (framework.finiteBandForcingReadout
        |>.RetainsPrintedQuadraticConstantAndFiniteBandForcing) ∧
      (framework.infraredCriticalDimensionReadout
        |>.RetainsPrintedTwoAndFourDimensionalInfraredThresholds) := by
  have result :=
    framework.model_b_forcing_has_distinct_four_dimensional_infrared_threshold
      forcing calculation
  rcases result with ⟨_, _, _, _, sourceForcing, dimensions⟩
  exact ⟨sourceForcing.2, dimensions.2⟩

def ModelCUniversalitySetup (framework : DynamicRGFramework T) : Prop :=
  framework.forceSupportedInFiniteWaveNumberBand framework.modelC ∧
    framework.modelC ≠ framework.modelA

def ModelCFlowCalculation (framework : DynamicRGFramework T) : Prop :=
  framework.ModelCUniversalitySetup →
    framework.finiteShellEliminationRemovesConstantForcePart
        framework.modelC ∧
      framework.flowsIntoInfraredClassOf framework.modelC framework.modelA ∧
        framework.SelectedPrintedFiniteBandForcingAt

def InfraredClassBridge (framework : DynamicRGFramework T) : Prop :=
  framework.flowsIntoInfraredClassOf framework.modelC framework.modelA →
    framework.sameInfraredPredictions framework.modelC framework.modelA
      framework.infraredHydrodynamicRegime

def BroadFiniteBandUniversalityExpectation
    (framework : DynamicRGFramework T) : Prop :=
  ∀ model,
    framework.forceAutocorrelationCutOffAboveAndBelow model →
      framework.expectedToFlowIntoInfraredClassOf model framework.modelA

def BroadFiniteBandUniversalityClaim
    (framework : DynamicRGFramework T) : Prop :=
  ∀ model,
    framework.forceAutocorrelationCutOffAboveAndBelow model →
      framework.flowsIntoInfraredClassOf model framework.modelA

theorem finite_band_model_c_shares_model_a_infrared_predictions
    (framework : DynamicRGFramework T)
    (setup : framework.ModelCUniversalitySetup)
    (calculation : framework.ModelCFlowCalculation)
    (bridge : framework.InfraredClassBridge) :
    framework.modelC ≠ framework.modelA ∧
      framework.finiteShellEliminationRemovesConstantForcePart
          framework.modelC ∧
        framework.flowsIntoInfraredClassOf framework.modelC framework.modelA ∧
          framework.sameInfraredPredictions framework.modelC framework.modelA
            framework.infraredHydrodynamicRegime ∧
            framework.SelectedPrintedFiniteBandForcingAt := by
  have flow := calculation setup
  exact ⟨setup.2, flow.1, flow.2.1, bridge flow.2.1, flow.2.2⟩

theorem model_c_route_retains_original_finite_pulse_and_generated_quadratic_force
    (framework : DynamicRGFramework T)
    (setup : framework.ModelCUniversalitySetup)
    (calculation : framework.ModelCFlowCalculation)
    (bridge : framework.InfraredClassBridge) :
    framework.finiteBandForcingReadout
      |>.RetainsPrintedQuadraticConstantAndFiniteBandForcing := by
  have result :=
    framework.finite_band_model_c_shares_model_a_infrared_predictions
      setup calculation bridge
  rcases result with ⟨_, _, _, _, forcing⟩
  exact forcing.2

theorem model_a_setup_and_model_c_result_realize_hydrodynamic_reduction
    (framework : DynamicRGFramework T)
    (modelASetup : framework.InfraredRGSetup framework.modelA)
    (modelCResult :
      framework.modelC ≠ framework.modelA ∧
        framework.finiteShellEliminationRemovesConstantForcePart
            framework.modelC ∧
          framework.flowsIntoInfraredClassOf
              framework.modelC framework.modelA ∧
            framework.sameInfraredPredictions
              framework.modelC framework.modelA
                framework.infraredHydrodynamicRegime) :
    framework.toHydrodynamicModeContext.HydrodynamicReductionAt
      framework.modelC framework.modelA
        framework.infraredHydrodynamicRegime := by
  rcases modelASetup with
    ⟨_navierStokes, _projector, _randomForce, _cutoff, _regimeSelected,
      longDistance, longTime, conserved, slow, retained,
      _shortDistance, _shellControlled, _rescalingControlled⟩
  refine ⟨⟨modelCResult.2.2.1, rfl⟩, ⟨longDistance, longTime⟩, ?_⟩
  constructor
  · intro mode _modeConserved _modeSlow
    cases mode
    exact retained
  · exact ⟨.transverseMomentum, conserved, slow⟩

theorem model_c_flow_realizes_nonvacuous_hydrodynamic_reduction
    (framework : DynamicRGFramework T)
    (modelASetup : framework.InfraredRGSetup framework.modelA)
    (modelCSetup : framework.ModelCUniversalitySetup)
    (calculation : framework.ModelCFlowCalculation)
    (bridge : framework.InfraredClassBridge) :
    framework.toHydrodynamicModeContext.HydrodynamicReductionAt
      framework.modelC framework.modelA
        framework.infraredHydrodynamicRegime := by
  have modelCResult :=
    framework.finite_band_model_c_shares_model_a_infrared_predictions
      modelCSetup calculation bridge
  exact
    framework.model_a_setup_and_model_c_result_realize_hydrodynamic_reduction
      modelASetup
        ⟨modelCResult.1, modelCResult.2.1, modelCResult.2.2.1,
          modelCResult.2.2.2.1⟩

theorem model_c_hydrodynamic_reduction_retains_transverse_momentum
    (framework : DynamicRGFramework T)
    (modelASetup : framework.InfraredRGSetup framework.modelA)
    (modelCSetup : framework.ModelCUniversalitySetup)
    (calculation : framework.ModelCFlowCalculation)
    (bridge : framework.InfraredClassBridge) :
    ∃ mode,
      framework.toHydrodynamicModeContext.conservedAt mode
          framework.infraredHydrodynamicRegime ∧
        framework.toHydrodynamicModeContext.slowAt mode
            framework.infraredHydrodynamicRegime ∧
          framework.toHydrodynamicModeContext.retainedByAt
            framework.modelA mode framework.infraredHydrodynamicRegime :=
  hydrodynamic_reduction_retains_a_conserved_slow_mode
    framework.toHydrodynamicModeContext framework.modelC framework.modelA
      framework.infraredHydrodynamicRegime
        (framework.model_c_flow_realizes_nonvacuous_hydrodynamic_reduction
          modelASetup modelCSetup calculation bridge)

def toInfraredModelAgreementContext
    (framework : DynamicRGFramework T) :
    CrossRealizerAgreementContext T.Model T.Observable T.Regime where
  inScopeAt := fun _ regime =>
    regime = framework.infraredHydrodynamicRegime
  agreesOnAt := fun first second observable regime =>
    observable = framework.velocityCorrelation ∧
      framework.sameInfraredPredictions first second regime

theorem model_c_route_realizes_selected_infrared_agreement
    (framework : DynamicRGFramework T)
    (setup : framework.ModelCUniversalitySetup)
    (calculation : framework.ModelCFlowCalculation)
    (bridge : framework.InfraredClassBridge) :
    framework.toInfraredModelAgreementContext.SelectedAgreementAt
      framework.modelC framework.modelA framework.velocityCorrelation
        framework.infraredHydrodynamicRegime := by
  have result :=
    framework.finite_band_model_c_shares_model_a_infrared_predictions
      setup calculation bridge
  refine ⟨result.1, rfl, rfl, ?_⟩
  exact ⟨rfl, result.2.2.2.1⟩

/-!
## Universality-explanation adapter

The paper derives the selected Model C example and calls its infrared
behavior an example of universality. Its extension to arbitrary forces cut
off above and below is only expected. The realization relation below
therefore contains exactly Model A and the calculated Model C case; it does
not quantify over every finite-band forcing model.
-/

def toSelectedModelCUniversalityExplanationContext
    (framework : DynamicRGFramework T) :
    UniversalityExplanationContext
      T.Model T.Model T.Model (T.Observable × T.Regime) where
  realization :=
    { realizes := fun microDescription macroDescription =>
        macroDescription = framework.modelA ∧
          (microDescription = framework.modelA ∨
            (microDescription = framework.modelC ∧
              framework.forceSupportedInFiniteWaveNumberBand
                microDescription ∧
              framework.flowsIntoInfraredClassOf
                microDescription framework.modelA))
      microSupports := fun microDescription behavior =>
        behavior.1 = framework.velocityCorrelation ∧
          behavior.2 = framework.infraredHydrodynamicRegime ∧
            ((microDescription = framework.modelA ∧
                framework.homogeneityLawDerivedFor microDescription) ∨
              (microDescription = framework.modelC ∧
                framework.sameInfraredPredictions
                  microDescription framework.modelA behavior.2 ∧
                framework.homogeneityLawDerivedFor framework.modelA))
      macroExhibits := fun macroDescription behavior =>
        macroDescription = framework.modelA ∧
          behavior.1 = framework.velocityCorrelation ∧
            behavior.2 = framework.infraredHydrodynamicRegime ∧
              framework.homogeneityLawDerivedFor macroDescription }
  hasFeature := fun microDescription feature =>
    feature = framework.modelA ∧
      (microDescription = framework.modelA ∨
        (microDescription = framework.modelC ∧
          framework.forceSupportedInFiniteWaveNumberBand microDescription ∧
            framework.flowsIntoInfraredClassOf
              microDescription framework.modelA))

theorem selected_model_c_realization_has_derivation_bridge
    (framework : DynamicRGFramework T)
    (modelAEstablished :
      (framework.toCoarseGrainedScalingContext framework.modelA
        |>.EstablishedSectorScalingAt)
        framework.modelA framework.selectedShell
          framework.infraredHydrodynamicRegime framework.VelocitySector)
    (modelACalculation : framework.ModelACalculation)
    (modelCSetup : framework.ModelCUniversalitySetup)
    (modelCCalculation : framework.ModelCFlowCalculation)
    (classBridge : framework.InfraredClassBridge) :
    framework.toSelectedModelCUniversalityExplanationContext
      |>.realization.DerivationBridge := by
  have modelAResults :=
    framework.model_a_recursion_flow_controls_long_distance_long_time_behavior
      modelAEstablished modelACalculation
  have modelCResult :=
    framework.finite_band_model_c_shares_model_a_infrared_predictions
      modelCSetup modelCCalculation classBridge
  intro microDescription macroDescription behavior realizes supports
  refine ⟨realizes.1, supports.1, supports.2.1, ?_⟩
  rcases supports.2.2 with modelA | modelC
  · exact realizes.1.symm ▸ (modelA.1 ▸ modelA.2)
  · exact realizes.1.symm ▸ modelC.2.2

theorem model_a_and_calculated_model_c_realize_selected_universality_explanation
    (framework : DynamicRGFramework T)
    (modelAEstablished :
      (framework.toCoarseGrainedScalingContext framework.modelA
        |>.EstablishedSectorScalingAt)
        framework.modelA framework.selectedShell
          framework.infraredHydrodynamicRegime framework.VelocitySector)
    (modelACalculation : framework.ModelACalculation)
    (modelCSetup : framework.ModelCUniversalitySetup)
    (modelCCalculation : framework.ModelCFlowCalculation)
    (classBridge : framework.InfraredClassBridge) :
    framework.toSelectedModelCUniversalityExplanationContext
      |>.UniversalityExplains framework.modelA framework.modelA
        (framework.velocityCorrelation,
          framework.infraredHydrodynamicRegime) := by
  have modelAResults :=
    framework.model_a_recursion_flow_controls_long_distance_long_time_behavior
      modelAEstablished modelACalculation
  have modelCResult :=
    framework.finite_band_model_c_shares_model_a_infrared_predictions
      modelCSetup modelCCalculation classBridge
  let context := framework.toSelectedModelCUniversalityExplanationContext
  have multiple :
      context.realization.MultipleRealization framework.modelA := by
    refine
      ⟨framework.modelA, framework.modelC, ?_, ?_, modelCResult.1.symm⟩
    · exact ⟨rfl, Or.inl rfl⟩
    · exact
        ⟨rfl, Or.inr
          ⟨rfl, modelCSetup.1, modelCResult.2.2.1⟩⟩
  have shared : context.AllRealizersShare framework.modelA framework.modelA := by
    intro microDescription realizes
    exact ⟨rfl, realizes.2⟩
  have controls :
      context.FeatureControls framework.modelA
        (framework.velocityCorrelation,
          framework.infraredHydrodynamicRegime) := by
    intro microDescription feature
    refine ⟨rfl, rfl, ?_⟩
    rcases feature.2 with modelA | modelC
    · exact
        Or.inl
          ⟨modelA, modelA.symm ▸ modelAResults.2.1⟩
    · exact
        Or.inr
          ⟨modelC.1, modelC.1.symm ▸ modelCResult.2.2.2.1,
            modelAResults.2.1⟩
  have derivation : context.realization.DerivationBridge :=
    framework.selected_model_c_realization_has_derivation_bridge
      modelAEstablished modelACalculation modelCSetup modelCCalculation
        classBridge
  exact
    shared_controlling_feature_yields_universality_explanation
      context framework.modelA framework.modelA
        (framework.velocityCorrelation,
          framework.infraredHydrodynamicRegime)
      multiple shared controls derivation

theorem calculated_model_c_universality_realizes_reduction_and_autonomous_emergence
    (framework : DynamicRGFramework T)
    (modelAEstablished :
      (framework.toCoarseGrainedScalingContext framework.modelA
        |>.EstablishedSectorScalingAt)
        framework.modelA framework.selectedShell
          framework.infraredHydrodynamicRegime framework.VelocitySector)
    (modelACalculation : framework.ModelACalculation)
    (modelCSetup : framework.ModelCUniversalitySetup)
    (modelCCalculation : framework.ModelCFlowCalculation)
    (classBridge : framework.InfraredClassBridge) :
    DerivationalReductionAt
        framework.toSelectedModelCUniversalityExplanationContext.realization
        framework.modelA
        (framework.velocityCorrelation,
          framework.infraredHydrodynamicRegime) ∧
      AutonomousEmergenceAt
        framework.toSelectedModelCUniversalityExplanationContext.realization
        framework.modelA
        (framework.velocityCorrelation,
          framework.infraredHydrodynamicRegime) := by
  let context := framework.toSelectedModelCUniversalityExplanationContext
  let behavior :=
    (framework.velocityCorrelation,
      framework.infraredHydrodynamicRegime)
  have explanation :=
    framework.model_a_and_calculated_model_c_realize_selected_universality_explanation
      modelAEstablished modelACalculation modelCSetup modelCCalculation
        classBridge
  have derivation : context.realization.DerivationBridge :=
    framework.selected_model_c_realization_has_derivation_bridge
      modelAEstablished modelACalculation modelCSetup modelCCalculation
        classBridge
  have realized :
      ∃ microDescription,
        context.realization.realizes microDescription framework.modelA := by
    rcases explanation.1 with
      ⟨first, _second, firstRealizes, _secondRealizes, _distinct⟩
    exact ⟨first, firstRealizes⟩
  have reduction :
      DerivationalReductionAt
        context.realization framework.modelA behavior :=
    ⟨derivation, realized, explanation.2.2.2.2.2⟩
  exact
    derivational_reduction_and_autonomous_emergence_are_compatible
      context.realization framework.modelA behavior reduction explanation.1

def SymmetryCalculation (framework : DynamicRGFramework T) : Prop :=
  framework.galileanInvariant framework.modelA →
    framework.wardIdentityAvailableFor framework.modelA ∧
      framework.vertexRenormalizationVanishesInInfrared framework.modelA ∧
        framework.exponentResultValidToAllOrdersFor framework.modelA

theorem galilean_ward_identity_supports_model_a_all_order_exponent
    (framework : DynamicRGFramework T)
    (galilean : framework.galileanInvariant framework.modelA)
    (calculation : framework.SymmetryCalculation) :
    framework.wardIdentityAvailableFor framework.modelA ∧
      framework.vertexRenormalizationVanishesInInfrared framework.modelA ∧
        framework.exponentResultValidToAllOrdersFor framework.modelA :=
  calculation galilean

def ScopeAssessment (framework : DynamicRGFramework T) : Prop :=
  framework.perturbativeAnalysisNearSelectedFixedPointOnly framework.modelB ∧
    ¬framework.exponentResultValidToAllOrdersFor framework.modelB ∧
      ¬framework.ultravioletTurbulenceControlledByInfraredExpansion
        framework.modelB

theorem incompressible_velocity_realization_preserves_fns_infrared_scope
    (framework : DynamicRGFramework T)
    (setup : framework.InfraredRGSetup framework.modelA)
    (scope : framework.ScopeAssessment) :
    (framework.toIncompressibleVelocityCorrelationContext framework.modelA
        |>.NonvacuousIncompressibleVelocityCorrelationAt) /\
      framework.EquationThreeFiveSolenoidalCorrelationFormulaAt
          framework.modelA /\
        Not (framework.exponentResultValidToAllOrdersFor framework.modelB) /\
          Not (framework.ultravioletTurbulenceControlledByInfraredExpansion
            framework.modelB) :=
  ⟨framework
      |>.infrared_projector_realizes_nonvacuous_incompressible_velocity_correlation
        framework.modelA setup,
    framework
      |>.infrared_setup_retains_printed_transverse_projector_equation_three_five
        framework.modelA setup,
    scope.2.1, scope.2.2⟩

theorem model_b_and_ultraviolet_claims_retain_paper_scope
    (framework : DynamicRGFramework T)
    (scope : framework.ScopeAssessment) :
    framework.perturbativeAnalysisNearSelectedFixedPointOnly framework.modelB ∧
      ¬framework.exponentResultValidToAllOrdersFor framework.modelB ∧
        ¬framework.ultravioletTurbulenceControlledByInfraredExpansion
          framework.modelB :=
  scope

namespace Countermodels

open EquationThreeFiveProjectorReadout
open EquationThreeNineFormulaReadout
open FiniteBandForcingReadout
open InfraredCriticalDimensionReadout

def HasNonzeroFirstWaveComponentAt
    (readout : EquationThreeFiveProjectorReadout) : Prop :=
  0 < readout.waveVectorValueAt 0

def HasPrintedNegativeCrossProjectorAt
    (readout : EquationThreeFiveProjectorReadout) : Prop :=
  readout.projectorValueAt 0 1 = -(12 / 25 : Real)

def HasPositiveSpectralAmplitudeAt
    (readout : EquationThreeFiveProjectorReadout) : Prop :=
  0 < readout.spectralAmplitudeValue

def HasPrintedCrossCorrelationAt
    (readout : EquationThreeFiveProjectorReadout) : Prop :=
  readout.correlationValueAt 0 1 =
    readout.spectralAmplitudeValue * readout.projectorValueAt 0 1

def HasNegativeCrossCorrelationAt
    (readout : EquationThreeFiveProjectorReadout) : Prop :=
  readout.correlationValueAt 0 1 < 0

noncomputable def nonzeroWaveWithoutPrintedCrossProjector :
    EquationThreeFiveProjectorReadout :=
  { physicalThreeFourZeroTransverseProjector with
      projectorValueAt := fun _ _ => 0 }

theorem a_nonzero_wave_vector_does_not_fix_the_transverse_cross_projector :
    HasNonzeroFirstWaveComponentAt nonzeroWaveWithoutPrintedCrossProjector ∧
      ¬HasPrintedNegativeCrossProjectorAt
        nonzeroWaveWithoutPrintedCrossProjector := by
  norm_num [HasNonzeroFirstWaveComponentAt,
    HasPrintedNegativeCrossProjectorAt,
    nonzeroWaveWithoutPrintedCrossProjector,
    physicalThreeFourZeroTransverseProjector,
    threeFourZeroWaveComponentAt]

noncomputable def printedCrossProjectorWithoutPositiveSpectralAmplitude :
    EquationThreeFiveProjectorReadout :=
  { physicalThreeFourZeroTransverseProjector with
      spectralAmplitudeValue := 0 }

theorem the_printed_cross_projector_does_not_supply_positive_spectral_amplitude :
    HasPrintedNegativeCrossProjectorAt
        printedCrossProjectorWithoutPositiveSpectralAmplitude ∧
      ¬HasPositiveSpectralAmplitudeAt
        printedCrossProjectorWithoutPositiveSpectralAmplitude := by
  norm_num [HasPrintedNegativeCrossProjectorAt,
    HasPositiveSpectralAmplitudeAt,
    printedCrossProjectorWithoutPositiveSpectralAmplitude,
    physicalThreeFourZeroTransverseProjector,
    threeFourZeroWaveComponentAt]

noncomputable def positiveAmplitudeWithoutPrintedCrossCorrelation :
    EquationThreeFiveProjectorReadout :=
  { physicalThreeFourZeroTransverseProjector with
      correlationValueAt := fun _ _ => 0 }

theorem positive_spectral_amplitude_does_not_fix_the_velocity_cross_correlation :
    HasPositiveSpectralAmplitudeAt
        positiveAmplitudeWithoutPrintedCrossCorrelation ∧
      ¬HasPrintedCrossCorrelationAt
        positiveAmplitudeWithoutPrintedCrossCorrelation := by
  norm_num [HasPositiveSpectralAmplitudeAt,
    HasPrintedCrossCorrelationAt,
    positiveAmplitudeWithoutPrintedCrossCorrelation,
    physicalThreeFourZeroTransverseProjector,
    threeFourZeroWaveComponentAt]

noncomputable def printedCrossCorrelationWithWrongProjectorSign :
    EquationThreeFiveProjectorReadout :=
  { physicalThreeFourZeroTransverseProjector with
      projectorValueAt := fun _ _ => 12 / 25
      correlationValueAt := fun _ _ => 12 }

theorem the_correlation_amplitude_relation_does_not_fix_the_projector_sign :
    HasPrintedCrossCorrelationAt
        printedCrossCorrelationWithWrongProjectorSign ∧
      ¬HasNegativeCrossCorrelationAt
        printedCrossCorrelationWithWrongProjectorSign := by
  norm_num [HasPrintedCrossCorrelationAt,
    HasNegativeCrossCorrelationAt,
    printedCrossCorrelationWithWrongProjectorSign,
    physicalThreeFourZeroTransverseProjector]
  rfl

def HasPositiveShellParameterAt
    (readout : EquationThreeNineFormulaReadout) : Prop :=
  0 < readout.shellParameterValue

def HasDistinctWaveAndFrequencyRescalingsAt
    (readout : EquationThreeNineFormulaReadout) : Prop :=
  Real.exp readout.shellParameterValue ≠
    Real.exp (readout.timeRescalingValueAt readout.shellParameterValue)

def HasDistinctBareAndRunningCouplingsAt
    (readout : EquationThreeNineFormulaReadout) : Prop :=
  readout.bareCouplingValue ≠
    readout.runningCouplingValueAt readout.shellParameterValue

def HasNonzeroSelectedBareCorrelationAt
    (readout : EquationThreeNineFormulaReadout) : Prop :=
  readout.velocityCorrelationComponentValueAt
    readout.selectedWaveNumberValue readout.selectedFrequencyValue
      readout.bareCouplingValue ≠ 0

noncomputable def positiveShellWithoutDistinctFrequencyRescaling :
    EquationThreeNineFormulaReadout :=
  { physicalNontrivialShellVelocityScaling with
      timeRescalingValueAt := fun _ => 1 }

theorem a_positive_shell_parameter_does_not_separate_wave_and_frequency_rescaling :
    HasPositiveShellParameterAt
        positiveShellWithoutDistinctFrequencyRescaling ∧
      ¬HasDistinctWaveAndFrequencyRescalingsAt
        positiveShellWithoutDistinctFrequencyRescaling := by
  norm_num [HasPositiveShellParameterAt,
    HasDistinctWaveAndFrequencyRescalingsAt,
    positiveShellWithoutDistinctFrequencyRescaling,
    physicalNontrivialShellVelocityScaling]

noncomputable def distinctRescalingsWithoutRunningCoupling :
    EquationThreeNineFormulaReadout :=
  { physicalNontrivialShellVelocityScaling with
      runningCouplingValueAt := fun _ => 1 }

theorem distinct_wave_and_frequency_scales_do_not_force_coupling_running :
    HasDistinctWaveAndFrequencyRescalingsAt
        distinctRescalingsWithoutRunningCoupling ∧
      ¬HasDistinctBareAndRunningCouplingsAt
        distinctRescalingsWithoutRunningCoupling := by
  constructor
  · change Real.exp (1 : Real) ≠ Real.exp 2
    intro equal
    have equalArguments := Real.exp_injective equal
    norm_num at equalArguments
  · norm_num [HasDistinctBareAndRunningCouplingsAt,
      distinctRescalingsWithoutRunningCoupling,
      physicalNontrivialShellVelocityScaling]

noncomputable def runningCouplingWithoutNonzeroCorrelation :
    EquationThreeNineFormulaReadout :=
  { physicalNontrivialShellVelocityScaling with
      velocityCorrelationComponentValueAt := fun _ _ _ => 0 }

theorem running_couplings_do_not_supply_a_nonzero_velocity_correlation :
    HasDistinctBareAndRunningCouplingsAt
        runningCouplingWithoutNonzeroCorrelation ∧
      ¬HasNonzeroSelectedBareCorrelationAt
        runningCouplingWithoutNonzeroCorrelation := by
  norm_num [HasDistinctBareAndRunningCouplingsAt,
    HasNonzeroSelectedBareCorrelationAt,
    runningCouplingWithoutNonzeroCorrelation,
    physicalNontrivialShellVelocityScaling]

def HasVanishingModelAZeroModeAt
    (readout : FiniteBandForcingReadout) : Prop :=
  readout.modelAForcingAt 0 = 0

def HasNonzeroModelBZeroModeAt
    (readout : FiniteBandForcingReadout) : Prop :=
  0 < readout.modelBForcingAt 0

def HasVanishingModelCZeroModeAt
    (readout : FiniteBandForcingReadout) : Prop :=
  readout.modelCForcingAt 0 = 0

def HasNonzeroModelCFiniteBandPulseAt
    (readout : FiniteBandForcingReadout) : Prop :=
  0 < readout.modelCForcingAt readout.selectedBandWaveNumberValue

def HasPositiveFiniteBandLowerCutoffAt
    (readout : FiniteBandForcingReadout) : Prop :=
  0 < readout.lowerWaveNumberCutoffValue

def HasInfraredWaveNumberBelowFiniteBandAt
    (readout : FiniteBandForcingReadout) : Prop :=
  readout.selectedInfraredWaveNumberValue <
    readout.lowerWaveNumberCutoffValue

def HasPrintedModelAInfraredQuadraticForcingAt
    (readout : FiniteBandForcingReadout) : Prop :=
  readout.modelAForcingAt readout.selectedInfraredWaveNumberValue =
    readout.forcingAmplitudeValue *
      readout.selectedInfraredWaveNumberValue ^ 2

def HasPrintedModelBInfraredConstantForcingAt
    (readout : FiniteBandForcingReadout) : Prop :=
  readout.modelBForcingAt readout.selectedInfraredWaveNumberValue =
    readout.forcingAmplitudeValue

def HasPrintedGeneratedInfraredQuadraticForcingAt
    (readout : FiniteBandForcingReadout) : Prop :=
  readout.generatedInfraredForcingValue =
    readout.forcingAmplitudeValue *
      readout.selectedInfraredWaveNumberValue ^ 2

def HasPrintedFiniteShellEliminationDepthAt
    (readout : FiniteBandForcingReadout) : Prop :=
  readout.finiteShellEliminationDepthValue =
    Real.log
      (readout.upperWaveNumberCutoffValue /
        readout.lowerWaveNumberCutoffValue)

def HasPrintedModelAFluctuationDissipationAt
    (readout : FiniteBandForcingReadout) : Prop :=
  readout.forcingAmplitudeValue =
    readout.kinematicViscosityValue * readout.thermalEnergyValue /
      readout.massDensityValue

noncomputable def vanishingModelAZeroModeWithoutQuadraticSpectrum :
    FiniteBandForcingReadout :=
  { physicalQuadraticConstantAndFiniteBandForcing with
      modelAForcingAt := fun waveNumber =>
        if waveNumber = 0 then 0 else 1 }

theorem vanishing_model_a_zero_mode_does_not_fix_quadratic_infrared_forcing :
    HasVanishingModelAZeroModeAt
        vanishingModelAZeroModeWithoutQuadraticSpectrum ∧
      ¬HasPrintedModelAInfraredQuadraticForcingAt
        vanishingModelAZeroModeWithoutQuadraticSpectrum := by
  norm_num [HasVanishingModelAZeroModeAt,
    HasPrintedModelAInfraredQuadraticForcingAt,
    vanishingModelAZeroModeWithoutQuadraticSpectrum,
    physicalQuadraticConstantAndFiniteBandForcing]

noncomputable def nonzeroModelBWithoutVanishingModelA :
    FiniteBandForcingReadout :=
  { physicalQuadraticConstantAndFiniteBandForcing with
      modelAForcingAt := fun _ => 1 }

theorem nonzero_model_b_zero_mode_does_not_impose_model_a_zero_mode :
    HasNonzeroModelBZeroModeAt nonzeroModelBWithoutVanishingModelA ∧
      ¬HasVanishingModelAZeroModeAt
        nonzeroModelBWithoutVanishingModelA := by
  norm_num [HasNonzeroModelBZeroModeAt, HasVanishingModelAZeroModeAt,
    nonzeroModelBWithoutVanishingModelA,
    physicalQuadraticConstantAndFiniteBandForcing]

noncomputable def vanishingModelCZeroModeWithoutFiniteBandPulse :
    FiniteBandForcingReadout :=
  { physicalQuadraticConstantAndFiniteBandForcing with
      modelCForcingAt := fun _ => 0 }

theorem vanishing_model_c_zero_mode_does_not_supply_a_finite_band_pulse :
    HasVanishingModelCZeroModeAt
        vanishingModelCZeroModeWithoutFiniteBandPulse ∧
      ¬HasNonzeroModelCFiniteBandPulseAt
        vanishingModelCZeroModeWithoutFiniteBandPulse := by
  norm_num [HasVanishingModelCZeroModeAt,
    HasNonzeroModelCFiniteBandPulseAt,
    vanishingModelCZeroModeWithoutFiniteBandPulse,
    physicalQuadraticConstantAndFiniteBandForcing]

noncomputable def finiteBandPulseWithoutVanishingZeroMode :
    FiniteBandForcingReadout :=
  { physicalQuadraticConstantAndFiniteBandForcing with
      modelCForcingAt := fun _ => 2 }

theorem a_nonzero_forcing_pulse_does_not_impose_a_vanishing_zero_mode :
    HasNonzeroModelCFiniteBandPulseAt
        finiteBandPulseWithoutVanishingZeroMode ∧
      ¬HasVanishingModelCZeroModeAt
        finiteBandPulseWithoutVanishingZeroMode := by
  norm_num [HasNonzeroModelCFiniteBandPulseAt,
    HasVanishingModelCZeroModeAt,
    finiteBandPulseWithoutVanishingZeroMode,
    physicalQuadraticConstantAndFiniteBandForcing]

noncomputable def finiteBandPulseWithoutPositiveLowerCutoff :
    FiniteBandForcingReadout :=
  { physicalQuadraticConstantAndFiniteBandForcing with
      lowerWaveNumberCutoffValue := 0 }

theorem a_finite_band_pulse_does_not_supply_a_positive_lower_cutoff :
    HasNonzeroModelCFiniteBandPulseAt
        finiteBandPulseWithoutPositiveLowerCutoff ∧
      ¬HasPositiveFiniteBandLowerCutoffAt
        finiteBandPulseWithoutPositiveLowerCutoff := by
  norm_num [HasNonzeroModelCFiniteBandPulseAt,
    HasPositiveFiniteBandLowerCutoffAt,
    finiteBandPulseWithoutPositiveLowerCutoff,
    physicalQuadraticConstantAndFiniteBandForcing]

noncomputable def positiveLowerCutoffWithoutInfraredSeparation :
    FiniteBandForcingReadout :=
  { physicalQuadraticConstantAndFiniteBandForcing with
      selectedInfraredWaveNumberValue := 2 }

theorem a_positive_lower_cutoff_does_not_place_the_selected_scale_below_the_band :
    HasPositiveFiniteBandLowerCutoffAt
        positiveLowerCutoffWithoutInfraredSeparation ∧
      ¬HasInfraredWaveNumberBelowFiniteBandAt
        positiveLowerCutoffWithoutInfraredSeparation := by
  norm_num [HasPositiveFiniteBandLowerCutoffAt,
    HasInfraredWaveNumberBelowFiniteBandAt,
    positiveLowerCutoffWithoutInfraredSeparation,
    physicalQuadraticConstantAndFiniteBandForcing]

noncomputable def finiteBandPulseWithoutGeneratedQuadraticForce :
    FiniteBandForcingReadout :=
  { physicalQuadraticConstantAndFiniteBandForcing with
      generatedInfraredForcingValue := 1 }

theorem a_finite_band_pulse_does_not_derive_generated_quadratic_infrared_force :
    HasNonzeroModelCFiniteBandPulseAt
        finiteBandPulseWithoutGeneratedQuadraticForce ∧
      ¬HasPrintedGeneratedInfraredQuadraticForcingAt
        finiteBandPulseWithoutGeneratedQuadraticForce := by
  norm_num [HasNonzeroModelCFiniteBandPulseAt,
    HasPrintedGeneratedInfraredQuadraticForcingAt,
    finiteBandPulseWithoutGeneratedQuadraticForce,
    physicalQuadraticConstantAndFiniteBandForcing]

noncomputable def generatedQuadraticForceWithoutShellEliminationDepth :
    FiniteBandForcingReadout :=
  { physicalQuadraticConstantAndFiniteBandForcing with
      finiteShellEliminationDepthValue := 0 }

theorem generated_quadratic_force_does_not_fix_finite_shell_elimination_depth :
    HasPrintedGeneratedInfraredQuadraticForcingAt
        generatedQuadraticForceWithoutShellEliminationDepth ∧
      ¬HasPrintedFiniteShellEliminationDepthAt
        generatedQuadraticForceWithoutShellEliminationDepth := by
  constructor
  · norm_num [HasPrintedGeneratedInfraredQuadraticForcingAt,
      generatedQuadraticForceWithoutShellEliminationDepth,
      physicalQuadraticConstantAndFiniteBandForcing]
  intro depth
  have positive : 0 < Real.log (4 : Real) :=
    Real.log_pos (by norm_num)
  norm_num [HasPrintedFiniteShellEliminationDepthAt,
    generatedQuadraticForceWithoutShellEliminationDepth,
    physicalQuadraticConstantAndFiniteBandForcing] at depth
  linarith

noncomputable def quadraticModelAWithoutFluctuationDissipation :
    FiniteBandForcingReadout :=
  { physicalQuadraticConstantAndFiniteBandForcing with
      kinematicViscosityValue := 2 }

theorem quadratic_model_a_forcing_does_not_fix_fluctuation_dissipation_normalization :
    HasPrintedModelAInfraredQuadraticForcingAt
        quadraticModelAWithoutFluctuationDissipation ∧
      ¬HasPrintedModelAFluctuationDissipationAt
        quadraticModelAWithoutFluctuationDissipation := by
  norm_num [HasPrintedModelAInfraredQuadraticForcingAt,
    HasPrintedModelAFluctuationDissipationAt,
    quadraticModelAWithoutFluctuationDissipation,
    physicalQuadraticConstantAndFiniteBandForcing]

theorem constant_model_b_forcing_does_not_supply_a_model_c_finite_band_pulse :
    HasPrintedModelBInfraredConstantForcingAt
        vanishingModelCZeroModeWithoutFiniteBandPulse ∧
      ¬HasNonzeroModelCFiniteBandPulseAt
        vanishingModelCZeroModeWithoutFiniteBandPulse := by
  norm_num [HasPrintedModelBInfraredConstantForcingAt,
    HasNonzeroModelCFiniteBandPulseAt,
    vanishingModelCZeroModeWithoutFiniteBandPulse,
    physicalQuadraticConstantAndFiniteBandForcing]

def HasModelACriticalDimensionTwoAt
    (readout : InfraredCriticalDimensionReadout) : Prop :=
  readout.modelACriticalDimensionValue = 2

def HasModelBCriticalDimensionFourAt
    (readout : InfraredCriticalDimensionReadout) : Prop :=
  readout.modelBCriticalDimensionValue = 4

def HasPhysicalDimensionAboveModelAThresholdAt
    (readout : InfraredCriticalDimensionReadout) : Prop :=
  readout.modelACriticalDimensionValue < readout.physicalDimensionValue

def HasPhysicalDimensionBelowModelBThresholdAt
    (readout : InfraredCriticalDimensionReadout) : Prop :=
  readout.physicalDimensionValue < readout.modelBCriticalDimensionValue

def HasModelADynamicExponentTwoAt
    (readout : InfraredCriticalDimensionReadout) : Prop :=
  readout.modelADynamicExponentValue = 2

def HasPrintedModelBDynamicExponentAt
    (readout : InfraredCriticalDimensionReadout) : Prop :=
  readout.modelBDynamicExponentValue =
    2 - ((readout.modelBCriticalDimensionValue : Real) -
      (readout.physicalDimensionValue : Real)) / 3

def HasPrintedModelAEquilibriumSpectrumAt
    (readout : InfraredCriticalDimensionReadout) : Prop :=
  readout.modelAEquilibriumSpectrumExponentValue =
    readout.physicalDimensionValue - 1

def HasModelAHigherOrderProtectionAt
    (readout : InfraredCriticalDimensionReadout) : Prop :=
  readout.modelBAllOrderTargetValue ≤
    readout.modelAProtectedPerturbativeOrderValue

def HasPositiveModelBPerturbativeOrderAt
    (readout : InfraredCriticalDimensionReadout) : Prop :=
  0 < readout.modelBEstablishedPerturbativeOrderValue

def HasModelBAllRequiredPerturbativeOrdersAt
    (readout : InfraredCriticalDimensionReadout) : Prop :=
  readout.modelBAllOrderTargetValue ≤
    readout.modelBEstablishedPerturbativeOrderValue

def HasInfraredUltravioletScaleSeparationAt
    (readout : InfraredCriticalDimensionReadout) : Prop :=
  readout.controlledInfraredWaveNumberValue <
    readout.uncontrolledUltravioletWaveNumberValue

def HasUltravioletInsideControlledInfraredWindowAt
    (readout : InfraredCriticalDimensionReadout) : Prop :=
  readout.uncontrolledUltravioletWaveNumberValue ≤
    readout.controlledInfraredWaveNumberValue

noncomputable def modelACriticalDimensionWithoutModelBThreshold :
    InfraredCriticalDimensionReadout :=
  { physicalThreeDimensionalDistinctCriticalRegimes with
      modelBCriticalDimensionValue := 3 }

theorem the_model_a_critical_dimension_does_not_fix_the_model_b_critical_dimension :
    HasModelACriticalDimensionTwoAt
        modelACriticalDimensionWithoutModelBThreshold ∧
      ¬HasModelBCriticalDimensionFourAt
        modelACriticalDimensionWithoutModelBThreshold := by
  norm_num [HasModelACriticalDimensionTwoAt,
    HasModelBCriticalDimensionFourAt,
    modelACriticalDimensionWithoutModelBThreshold,
    physicalThreeDimensionalDistinctCriticalRegimes]

theorem being_above_the_model_a_threshold_does_not_place_a_dimension_below_model_b :
    HasPhysicalDimensionAboveModelAThresholdAt
        modelACriticalDimensionWithoutModelBThreshold ∧
      ¬HasPhysicalDimensionBelowModelBThresholdAt
        modelACriticalDimensionWithoutModelBThreshold := by
  norm_num [HasPhysicalDimensionAboveModelAThresholdAt,
    HasPhysicalDimensionBelowModelBThresholdAt,
    modelACriticalDimensionWithoutModelBThreshold,
    physicalThreeDimensionalDistinctCriticalRegimes]

noncomputable def modelAExponentWithoutModelBAnomalousExponent :
    InfraredCriticalDimensionReadout :=
  { physicalThreeDimensionalDistinctCriticalRegimes with
      modelBDynamicExponentValue := 2 }

theorem the_model_a_dynamic_exponent_does_not_fix_the_model_b_dynamic_exponent :
    HasModelADynamicExponentTwoAt
        modelAExponentWithoutModelBAnomalousExponent ∧
      ¬HasPrintedModelBDynamicExponentAt
        modelAExponentWithoutModelBAnomalousExponent := by
  norm_num [HasModelADynamicExponentTwoAt,
    HasPrintedModelBDynamicExponentAt,
    modelAExponentWithoutModelBAnomalousExponent,
    physicalThreeDimensionalDistinctCriticalRegimes]
  change (2 : Real) ≠ 2 - 1 / 3
  norm_num

noncomputable def modelBExponentWithoutModelAHydrodynamicExponent :
    InfraredCriticalDimensionReadout :=
  { physicalThreeDimensionalDistinctCriticalRegimes with
      modelADynamicExponentValue := 5 / 3 }

theorem the_model_b_anomalous_exponent_does_not_fix_model_a_hydrodynamics :
    HasPrintedModelBDynamicExponentAt
        modelBExponentWithoutModelAHydrodynamicExponent ∧
      ¬HasModelADynamicExponentTwoAt
        modelBExponentWithoutModelAHydrodynamicExponent := by
  norm_num [HasPrintedModelBDynamicExponentAt,
    HasModelADynamicExponentTwoAt,
    modelBExponentWithoutModelAHydrodynamicExponent,
    physicalThreeDimensionalDistinctCriticalRegimes]
  change (5 : Real) / 3 = 2 - 1 / 3
  norm_num

noncomputable def modelACriticalDimensionWithoutEquilibriumSpectrum :
    InfraredCriticalDimensionReadout :=
  { physicalThreeDimensionalDistinctCriticalRegimes with
      modelAEquilibriumSpectrumExponentValue := 1 }

theorem the_model_a_critical_dimension_does_not_fix_its_equilibrium_spectrum :
    HasModelACriticalDimensionTwoAt
        modelACriticalDimensionWithoutEquilibriumSpectrum ∧
      ¬HasPrintedModelAEquilibriumSpectrumAt
        modelACriticalDimensionWithoutEquilibriumSpectrum := by
  norm_num [HasModelACriticalDimensionTwoAt,
    HasPrintedModelAEquilibriumSpectrumAt,
    modelACriticalDimensionWithoutEquilibriumSpectrum,
    physicalThreeDimensionalDistinctCriticalRegimes]

theorem model_a_higher_order_protection_does_not_prove_model_b_to_all_orders :
    HasModelAHigherOrderProtectionAt
        physicalThreeDimensionalDistinctCriticalRegimes ∧
      ¬HasModelBAllRequiredPerturbativeOrdersAt
        physicalThreeDimensionalDistinctCriticalRegimes := by
  norm_num [HasModelAHigherOrderProtectionAt,
    HasModelBAllRequiredPerturbativeOrdersAt,
    physicalThreeDimensionalDistinctCriticalRegimes]

theorem a_positive_model_b_perturbative_order_does_not_prove_all_orders :
    HasPositiveModelBPerturbativeOrderAt
        physicalThreeDimensionalDistinctCriticalRegimes ∧
      ¬HasModelBAllRequiredPerturbativeOrdersAt
        physicalThreeDimensionalDistinctCriticalRegimes := by
  norm_num [HasPositiveModelBPerturbativeOrderAt,
    HasModelBAllRequiredPerturbativeOrdersAt,
    physicalThreeDimensionalDistinctCriticalRegimes]

theorem separated_infrared_and_ultraviolet_scales_do_not_control_ultraviolet_turbulence :
    HasInfraredUltravioletScaleSeparationAt
        physicalThreeDimensionalDistinctCriticalRegimes ∧
      ¬HasUltravioletInsideControlledInfraredWindowAt
        physicalThreeDimensionalDistinctCriticalRegimes := by
  norm_num [HasInfraredUltravioletScaleSeparationAt,
    HasUltravioletInsideControlledInfraredWindowAt,
    physicalThreeDimensionalDistinctCriticalRegimes]

structure ReducedFiniteBandUniversalityFamily where
  selectedBandAmplitudeValue : Real
  selectedGeneratedQuadraticCoefficientValue : Real
  alternativeBandAmplitudeValue : Real
  alternativeGeneratedQuadraticCoefficientValue : Real

def HasSelectedFiniteBandUniversalityAt
    (readout : ReducedFiniteBandUniversalityFamily) : Prop :=
  0 < readout.selectedBandAmplitudeValue ∧
    0 < readout.selectedGeneratedQuadraticCoefficientValue

def HasAlternativeFiniteBandUniversalityAt
    (readout : ReducedFiniteBandUniversalityFamily) : Prop :=
  0 < readout.alternativeBandAmplitudeValue →
    0 < readout.alternativeGeneratedQuadraticCoefficientValue

def selectedFiniteBandWithoutAlternativeUniversality :
    ReducedFiniteBandUniversalityFamily where
  selectedBandAmplitudeValue := 2
  selectedGeneratedQuadraticCoefficientValue := 2
  alternativeBandAmplitudeValue := 2
  alternativeGeneratedQuadraticCoefficientValue := 0

theorem the_selected_model_c_flow_does_not_prove_universality_for_every_finite_band_force :
    HasSelectedFiniteBandUniversalityAt
        selectedFiniteBandWithoutAlternativeUniversality ∧
      ¬HasAlternativeFiniteBandUniversalityAt
        selectedFiniteBandWithoutAlternativeUniversality := by
  norm_num [HasSelectedFiniteBandUniversalityAt,
    HasAlternativeFiniteBandUniversalityAt,
    selectedFiniteBandWithoutAlternativeUniversality]

end Countermodels

end DynamicRGFramework

/-!
## Actual Retained Fourier-Field Laws

Section III A, journal pp. 736-737, first restricts to the low-wave-number
modes and then derives and approximates their effective dynamics. The
following dimension-general projection acts on an actual random Fourier
velocity field and preserves each measurable retained correlation readout.
Its regulated state space has an explicit ultraviolet cutoff, transverse
velocity constraint, and Fourier reality condition. A normalized law and integrability remain inputs;
identifying these regularized point-mode readouts with the source's
distribution-valued Fourier spectra is a separate representation obligation.
No Navier-Stokes solution law, closed noise dynamics, or neglect of generated
velocity and gradient couplings is inferred from kinematic projection.
-/

namespace StatisticalModeProjection

open MeasureTheory PhysicsLogic.Framework.StatisticalCoarseGraining
open scoped BigOperators

abbrev WaveVector (dimension : Nat) := EuclideanSpace Real (Fin dimension)
abbrev VelocityField (dimension : Nat) := WaveVector dimension -> Real -> Fin dimension -> Complex

def TransverseAt {dimension : Nat} (field : VelocityField dimension) : Prop :=
  ∀ wave frequency, ∑ component, (wave component : Complex) * field wave frequency component = 0

def FourierRealityAt {dimension : Nat} (field : VelocityField dimension) : Prop :=
  ∀ wave frequency component,
    field (-wave) (-frequency) component = star (field wave frequency component)

def HasUltravioletCutoffAt {dimension : Nat} (field : VelocityField dimension) (cutoff : Real) : Prop :=
  ∀ wave frequency component, cutoff < ‖wave‖ -> field wave frequency component = 0

abbrev RegulatedVelocityField (dimension : Nat) (cutoff : Real) :=
  {field : VelocityField dimension //
    TransverseAt field ∧ FourierRealityAt field ∧ HasUltravioletCutoffAt field cutoff}

def RetainedMode (dimension : Nat) (cutoff shell : Real) :=
  {wave : WaveVector dimension // 0 < ‖wave‖ ∧ ‖wave‖ < cutoff * Real.exp (-shell)}

abbrev RetainedVelocityField (dimension : Nat) (cutoff shell : Real) :=
  RetainedMode dimension cutoff shell -> Real -> Fin dimension -> Complex

def retainModes {dimension : Nat} (cutoff shell : Real) (field : RegulatedVelocityField dimension cutoff) :
    RetainedVelocityField dimension cutoff shell :=
  fun wave frequency component => field.val wave.val frequency component

def modeReduction {dimension : Nat} (cutoff shell : Real)
    (law : Measure (RegulatedVelocityField dimension cutoff)) :
    Data (RegulatedVelocityField dimension cutoff) (RetainedVelocityField dimension cutoff shell) where
  microscopicLaw := law
  retain := retainModes cutoff shell

def velocityPair {dimension : Nat} (cutoff shell : Real) (wave : RetainedMode dimension cutoff shell)
    (frequency : Real) (left right : Fin dimension)
    (field : RetainedVelocityField dimension cutoff shell) : Real :=
  (star (field wave frequency left) * field wave frequency right).re

theorem positive_shell_depth_really_reduces_the_wave_number_cutoff
    (cutoff shell : Real) (cutoffPositive : 0 < cutoff) (shellPositive : 0 < shell) :
    0 < cutoff * Real.exp (-shell) ∧ cutoff * Real.exp (-shell) < cutoff := by
  refine ⟨mul_pos cutoffPositive (Real.exp_pos _), ?_⟩
  nlinarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos shellPositive)]

theorem retained_mode_projection_keeps_the_actual_transverse_constraint
    {dimension : Nat} (cutoff shell : Real) (field : RegulatedVelocityField dimension cutoff)
    (wave : RetainedMode dimension cutoff shell) (frequency : Real) :
    (∑ component, (wave.val component : Complex) *
      retainModes cutoff shell field wave frequency component) = 0 :=
  field.property.1 wave.val frequency

theorem actual_fourier_reality_identifies_the_opposite_mode_correlation
    {dimension : Nat} (cutoff shell : Real) (field : RegulatedVelocityField dimension cutoff)
    (wave : RetainedMode dimension cutoff shell) (frequency : Real) (left right : Fin dimension) :
    velocityPair cutoff shell wave frequency left right (retainModes cutoff shell field) =
      (field.val (-wave.val) (-frequency) left * field.val wave.val frequency right).re := by
  rw [field.property.2.1 wave.val frequency left]
  rfl

theorem actual_low_mode_projection_retains_the_velocity_pair_probability_law
    {dimension : Nat} (cutoff shell : Real)
    (law : Measure (RegulatedVelocityField dimension cutoff))
    (normalized : IsProbabilityMeasure law)
    (wave : RetainedMode dimension cutoff shell)
    (frequency : Real) (left right : Fin dimension) :
    (modeReduction cutoff shell law).NonvacuousRetainedPredictionAt
      (velocityPair cutoff shell wave frequency left right) := by
  apply Data.actual_probability_projection_realizes_nonvacuous_retained_predictions
    _ _ normalized
  · change Measurable (retainModes cutoff shell)
    unfold retainModes
    apply measurable_pi_lambda
    intro selectedWave
    apply measurable_pi_lambda
    intro selectedFrequency
    apply measurable_pi_lambda
    intro selectedComponent
    exact (measurable_pi_apply selectedComponent).comp
      ((measurable_pi_apply selectedFrequency).comp
        ((measurable_pi_apply selectedWave.val).comp measurable_subtype_coe))
  · unfold velocityPair
    fun_prop

theorem actual_velocity_pair_mean_is_the_projected_full_field_mean
    {dimension : Nat} (cutoff shell : Real)
    (law : Measure (RegulatedVelocityField dimension cutoff))
    (normalized : IsProbabilityMeasure law)
    (wave : RetainedMode dimension cutoff shell)
    (frequency : Real) (left right : Fin dimension)
    (integrable : Integrable (velocityPair cutoff shell wave frequency left right)
      (modeReduction cutoff shell law).retainedLaw) :
    (∫ field, velocityPair cutoff shell wave frequency left right field
      ∂(modeReduction cutoff shell law).retainedLaw) =
        ∫ field, (star (field.val wave.val frequency left) *
          field.val wave.val frequency right).re ∂law :=
  Data.a_nonvacuous_integrable_retained_observable_has_the_microscopic_mean
    _ _ (actual_low_mode_projection_retains_the_velocity_pair_probability_law
      cutoff shell law normalized wave frequency left right) integrable

end StatisticalModeProjection

/-!
## Successive Momentum-Shell Reexpressions

Journal pp. 737-738, equations (3.9), (3.15), and (3.24)-(3.32):
iteration changes both the arguments and the running state. The accumulated
time exponent is a sum evaluated along that state, not two evaluations at
the same initial coupling. Every equality here remains conditional on the
source's scaling relation and its approximation scope.
-/

namespace EquationThreeNineFormulaReadout

noncomputable section

def PointDomainAt (readout : EquationThreeNineFormulaReadout)
    (waveNumber frequency : Real) : Prop :=
  readout.smallWaveNumberAt waveNumber ∧ readout.smallFrequencyAt frequency

/-- The second shell starts from the first shell's running coupling and
uses the same scalar component of the same correlation family. -/
def ContinuationCompatible (first second : EquationThreeNineFormulaReadout) : Prop :=
  second.bareCouplingValue = first.runningCouplingValueAt first.shellParameterValue ∧
    second.velocityCorrelationComponentValueAt = first.velocityCorrelationComponentValueAt

/-- Both the source point and its first transformed point must be admissible;
two individually inhabited source domains do not imply this intersection. -/
def TwoStepDomainAt (first second : EquationThreeNineFormulaReadout)
    (waveNumber frequency : Real) : Prop :=
  first.PointDomainAt waveNumber frequency ∧
    second.PointDomainAt (Real.exp first.shellParameterValue * waveNumber)
      (Real.exp (first.timeRescalingValueAt first.shellParameterValue) * frequency)

open PhysicsLogic.Framework.ObservableScaleTransport

/-- The two distinct argument rescalings and the spectral prefactor in
(3.9). In particular this is not a probability-law pushforward Jacobian. -/
def spectralTransport (readout : EquationThreeNineFormulaReadout) : Data (Real × Real) where
  domain := fun query => readout.PointDomainAt query.1 query.2
  argument := fun query =>
    (Real.exp readout.shellParameterValue * query.1,
      Real.exp (readout.timeRescalingValueAt readout.shellParameterValue) * query.2)
  prefactor := Real.exp (readout.timeRescalingValueAt readout.shellParameterValue)

def bareComponent (readout : EquationThreeNineFormulaReadout) (query : Real × Real) : Real :=
  readout.velocityCorrelationComponentValueAt query.1 query.2 readout.bareCouplingValue

def runningComponent (readout : EquationThreeNineFormulaReadout) (query : Real × Real) : Real :=
  readout.velocityCorrelationComponentValueAt query.1 query.2
    (readout.runningCouplingValueAt readout.shellParameterValue)

theorem equation_three_nine_establishes_nonvacuous_observable_transport
    (readout : EquationThreeNineFormulaReadout) (source : readout.SourceFormulaAt) :
    readout.spectralTransport.NonvacuousExactAgreementAt
      readout.bareComponent readout.runningComponent :=
  ⟨⟨(readout.selectedWaveNumberValue, readout.selectedFrequencyValue), source.1.2⟩,
    fun query domain => source.2 query.1 query.2 domain.1 domain.2⟩

theorem successive_shells_use_the_shared_composed_observable_transport
    (first second : EquationThreeNineFormulaReadout)
    (firstSource : first.SourceFormulaAt) (secondSource : second.SourceFormulaAt)
    (compatible : first.ContinuationCompatible second)
    (active : ∃ query : Real × Real, first.TwoStepDomainAt second query.1 query.2) :
    (first.spectralTransport.followedBy second.spectralTransport).NonvacuousExactAgreementAt
      first.bareComponent second.runningComponent := by
  have firstAgreement := first.equation_three_nine_establishes_nonvacuous_observable_transport firstSource
  have secondAgreement := second.equation_three_nine_establishes_nonvacuous_observable_transport secondSource
  have middle : first.runningComponent = second.bareComponent := by
    funext query
    simp only [bareComponent, runningComponent, compatible.1, compatible.2]
  rw [middle] at firstAgreement
  exact Data.exact_agreements_compose_on_an_inhabited_transformed_domain
    _ _ _ _ _ firstAgreement secondAgreement active

/-- Conditional residual propagation at the updated coupling. No numerical
control of the paper's omitted generated interactions is asserted here. -/
theorem supplied_shell_residuals_compose_with_the_spectral_prefactor
    (first second : EquationThreeNineFormulaReadout) (firstError secondError : Real)
    (compatible : first.ContinuationCompatible second)
    (firstBound : first.spectralTransport.NonvacuousResidualBoundAt
      first.bareComponent first.runningComponent firstError)
    (secondBound : second.spectralTransport.NonvacuousResidualBoundAt
      second.bareComponent second.runningComponent secondError)
    (active : ∃ query : Real × Real, first.TwoStepDomainAt second query.1 query.2) :
    (first.spectralTransport.followedBy second.spectralTransport).NonvacuousResidualBoundAt
      first.bareComponent second.runningComponent
      (firstError + Real.exp (first.timeRescalingValueAt first.shellParameterValue) * secondError) := by
  have middle : first.runningComponent = second.bareComponent := by
    funext query
    simp only [bareComponent, runningComponent, compatible.1, compatible.2]
  rw [middle] at firstBound
  have result := Data.residual_bounds_compose_with_the_first_readout_amplification
    _ _ _ _ _ firstError secondError firstBound secondBound active
  simpa only [spectralTransport, abs_of_pos (Real.exp_pos _)] using result

theorem two_shell_reexpressions_compose_at_admissible_updated_data
    (first second : EquationThreeNineFormulaReadout)
    (waveNumber frequency : Real)
    (firstSource : first.SourceFormulaAt)
    (secondSource : second.SourceFormulaAt)
    (compatible : first.ContinuationCompatible second)
    (domain : first.TwoStepDomainAt second waveNumber frequency) :
    first.velocityCorrelationComponentValueAt waveNumber frequency first.bareCouplingValue =
      Real.exp (first.timeRescalingValueAt first.shellParameterValue +
        second.timeRescalingValueAt second.shellParameterValue) *
      first.velocityCorrelationComponentValueAt
        (Real.exp (first.shellParameterValue + second.shellParameterValue) * waveNumber)
        (Real.exp (first.timeRescalingValueAt first.shellParameterValue +
          second.timeRescalingValueAt second.shellParameterValue) * frequency)
        (second.runningCouplingValueAt second.shellParameterValue) := by
  have composed := successive_shells_use_the_shared_composed_observable_transport
    first second firstSource secondSource compatible ⟨(waveNumber, frequency), domain⟩
  have equality := composed.2 (waveNumber, frequency) domain
  change first.velocityCorrelationComponentValueAt waveNumber frequency first.bareCouplingValue =
    (Real.exp (first.timeRescalingValueAt first.shellParameterValue) *
      Real.exp (second.timeRescalingValueAt second.shellParameterValue)) *
    second.velocityCorrelationComponentValueAt
      (Real.exp second.shellParameterValue * (Real.exp first.shellParameterValue * waveNumber))
      (Real.exp (second.timeRescalingValueAt second.shellParameterValue) *
        (Real.exp (first.timeRescalingValueAt first.shellParameterValue) * frequency))
      (second.runningCouplingValueAt second.shellParameterValue) at equality
  rw [compatible.2] at equality
  have wave : Real.exp second.shellParameterValue *
      (Real.exp first.shellParameterValue * waveNumber) =
      Real.exp (first.shellParameterValue + second.shellParameterValue) * waveNumber := by
    rw [Real.exp_add]
    ring
  have time : Real.exp (second.timeRescalingValueAt second.shellParameterValue) *
      (Real.exp (first.timeRescalingValueAt first.shellParameterValue) * frequency) =
      Real.exp (first.timeRescalingValueAt first.shellParameterValue +
        second.timeRescalingValueAt second.shellParameterValue) * frequency := by
    rw [Real.exp_add]
    ring
  rw [wave, time, ← Real.exp_add] at equality
  exact equality

/-- Model-A Gaussian transverse eigencomponent, from the linear propagator
(3.3) and the noise normalization (3.13). It is not an interacting spectrum. -/
def gaussianComponent (noise viscosity waveNumber frequency : Real) : Real :=
  2 * noise * waveNumber ^ 2 / (frequency ^ 2 + viscosity ^ 2 * waveNumber ^ 4)

theorem the_gaussian_spectrum_obeys_diffusive_rescaling
    (noise viscosity shell waveNumber frequency : Real)
    (viscosityPositive : 0 < viscosity) (wavePositive : 0 < waveNumber) :
    gaussianComponent noise viscosity waveNumber frequency =
      Real.exp (2 * shell) * gaussianComponent noise viscosity
        (Real.exp shell * waveNumber) (Real.exp (2 * shell) * frequency) := by
  have time : Real.exp (2 * shell) = Real.exp shell ^ 2 := by
    rw [two_mul, Real.exp_add, pow_two]
  have denominator : frequency ^ 2 + viscosity ^ 2 * waveNumber ^ 4 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg frequency)
      (mul_pos (pow_pos viscosityPositive _) (pow_pos wavePositive _))).ne'
  have scaledDenominator : (Real.exp shell ^ 2 * frequency) ^ 2 +
      viscosity ^ 2 * (Real.exp shell * waveNumber) ^ 4 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (pow_pos viscosityPositive _)
        (pow_pos (mul_pos (Real.exp_pos _) wavePositive) _))).ne'
  simp only [gaussianComponent, time]
  field_simp

/-- Unit noise, viscosity, and ultraviolet cutoff; shell log(2) leaves
0 < k < 1/2. The displayed frequency window is an explicit selected scope. -/
def gaussianShellReadout : EquationThreeNineFormulaReadout where
  shellParameterValue := Real.log 2
  selectedWaveNumberValue := 1 / 8
  selectedFrequencyValue := 0
  bareCouplingValue := 0
  timeRescalingValueAt := fun shell => 2 * shell
  runningCouplingValueAt := fun _ => 0
  velocityCorrelationComponentValueAt := fun wave frequency _ => gaussianComponent 1 1 wave frequency
  smallWaveNumberAt := fun wave => 0 < wave ∧ wave < 1 / 2
  smallFrequencyAt := fun frequency => |frequency| < 1

theorem the_gaussian_shell_has_an_inhabited_source_formula :
    gaussianShellReadout.SourceFormulaAt := by
  constructor
  · change 0 < Real.log 2 ∧ (0 < (1 / 8 : Real) ∧ (1 / 8 : Real) < 1 / 2) ∧
      |(0 : Real)| < 1
    exact ⟨Real.log_pos (by norm_num), by norm_num, by norm_num⟩
  · intro wave frequency domain _frequency
    exact the_gaussian_spectrum_obeys_diffusive_rescaling
      1 1 (Real.log 2) wave frequency (by norm_num) domain.1

theorem a_valid_first_gaussian_shell_point_can_leave_the_second_domain :
    gaussianShellReadout.SourceFormulaAt ∧
      gaussianShellReadout.PointDomainAt (3 / 8) 0 ∧
        ¬gaussianShellReadout.TwoStepDomainAt gaussianShellReadout (3 / 8) 0 := by
  refine ⟨the_gaussian_shell_has_an_inhabited_source_formula, ?_, ?_⟩
  · norm_num [PointDomainAt, gaussianShellReadout]
  · norm_num [TwoStepDomainAt, PointDomainAt, gaussianShellReadout,
      Real.exp_log (by norm_num : (0 : Real) < 2)]

set_option backward.isDefEq.respectTransparency false in
theorem two_gaussian_shells_have_a_nonzero_admissible_comparison :
    gaussianShellReadout.TwoStepDomainAt gaussianShellReadout (1 / 8) 0 ∧
      gaussianComponent 1 1 (1 / 8) 0 =
        16 * gaussianComponent 1 1 (4 * (1 / 8)) (16 * 0) ∧
      gaussianComponent 1 1 (1 / 8) 0 ≠ 0 := by
  have domain : gaussianShellReadout.TwoStepDomainAt gaussianShellReadout (1 / 8) 0 := by
    norm_num [TwoStepDomainAt, PointDomainAt, gaussianShellReadout,
      Real.exp_log (by norm_num : (0 : Real) < 2)]
  have compatible : gaussianShellReadout.ContinuationCompatible gaussianShellReadout :=
    ⟨rfl, rfl⟩
  have two := two_shell_reexpressions_compose_at_admissible_updated_data
    gaussianShellReadout gaussianShellReadout (1 / 8) 0
    the_gaussian_shell_has_an_inhabited_source_formula
    the_gaussian_shell_has_an_inhabited_source_formula compatible domain
  have time : Real.exp (2 * Real.log 2) = 4 := by
    rw [two_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : Real) < 2)]
    norm_num
  refine ⟨domain, ?_, ?_⟩
  · norm_num [gaussianShellReadout, Real.exp_add, Real.exp_log
      (by norm_num : (0 : Real) < 2), time] at two ⊢
    exact two
  · norm_num [gaussianComponent]

end
end EquationThreeNineFormulaReadout

/-!
At d=2 set r=A_d*lambdaBar^2. Equations (3.24), (3.26), and (3.30)
then give r'=-2*r^2 and alpha'=2-r. The following functions solve those
one-loop equations. Their composition tests running parameters; it neither
constructs an interacting velocity spectrum nor bounds omitted couplings.
-/

namespace TwoDimensionalOneLoopFlow

noncomputable section

def running (initial shell : Real) : Real := initial / (1 + 2 * initial * shell)

def timeExponent (initial shell : Real) : Real :=
  2 * shell - Real.log (1 + 2 * initial * shell) / 2

theorem nonnegative_flow_stays_bounded_by_the_initial_coupling
    (initial shell : Real) (initialNonnegative : 0 ≤ initial) (shellNonnegative : 0 ≤ shell) :
    0 ≤ running initial shell ∧ running initial shell ≤ initial := by
  have growth : 0 ≤ 2 * initial * shell := by positivity
  refine ⟨div_nonneg initialNonnegative (by linarith), ?_⟩
  exact div_le_self initialNonnegative (by linarith)

theorem the_running_coupling_satisfies_the_two_dimensional_one_loop_equation
    (initial shell : Real) (initialNonnegative : 0 ≤ initial) (shellNonnegative : 0 ≤ shell) :
    HasDerivAt (running initial) (-2 * running initial shell ^ 2) shell := by
  have denominator : 1 + 2 * initial * shell ≠ 0 := by positivity
  have derivative := (hasDerivAt_const shell initial).div
    (((hasDerivAt_id shell).const_mul (2 * initial)).const_add 1) denominator
  convert derivative using 1
  simp only [running, id_eq]
  field_simp
  ring

theorem the_time_exponent_integrates_the_running_dynamical_exponent
    (initial shell : Real) (initialNonnegative : 0 ≤ initial) (shellNonnegative : 0 ≤ shell) :
    timeExponent initial 0 = 0 ∧
      HasDerivAt (timeExponent initial) (2 - running initial shell) shell := by
  have denominator : 1 + 2 * initial * shell ≠ 0 := by positivity
  refine ⟨by simp [timeExponent], ?_⟩
  have derivative := ((hasDerivAt_id shell).const_mul 2).sub
    (((((hasDerivAt_id shell).const_mul (2 * initial)).const_add 1).log denominator).div_const 2)
  convert derivative using 1
  simp only [running, id_eq]
  field_simp

theorem updated_couplings_compose_the_one_loop_flow
    (initial first second : Real)
    (initialNonnegative : 0 ≤ initial) (firstNonnegative : 0 ≤ first)
    (secondNonnegative : 0 ≤ second) :
    running (running initial first) second = running initial (first + second) ∧
      timeExponent initial first + timeExponent (running initial first) second =
        timeExponent initial (first + second) := by
  have denominator : 0 < 1 + 2 * initial * first := by positivity
  have totalDenominator : 0 < 1 + 2 * initial * (first + second) := by positivity
  have runningNonnegative :=
    (nonnegative_flow_stays_bounded_by_the_initial_coupling initial first
      initialNonnegative firstNonnegative).1
  have secondDenominator : 0 < 1 + 2 * running initial first * second := by positivity
  have factorization : (1 + 2 * initial * first) *
      (1 + 2 * running initial first * second) = 1 + 2 * initial * (first + second) := by
    simp only [running]
    field_simp
    ring
  constructor
  · simp only [running]
    field_simp
    ring
  · have logarithms := Real.log_mul denominator.ne' secondDenominator.ne'
    rw [factorization] at logarithms
    simp only [timeExponent]
    rw [logarithms]
    ring

theorem resetting_the_bare_coupling_changes_the_time_rescaling
    (initial first second : Real)
    (initialPositive : 0 < initial) (firstPositive : 0 < first) (secondPositive : 0 < second) :
    timeExponent initial first + timeExponent initial second <
      timeExponent initial (first + second) := by
  have firstDenominator : 0 < 1 + 2 * initial * first := by positivity
  have secondDenominator : 0 < 1 + 2 * initial * second := by positivity
  have totalDenominator : 0 < 1 + 2 * initial * (first + second) := by positivity
  have productLarger : 1 + 2 * initial * (first + second) <
      (1 + 2 * initial * first) * (1 + 2 * initial * second) := by
    nlinarith [mul_pos (mul_pos (mul_pos initialPositive initialPositive) firstPositive) secondPositive]
  have logarithms := Real.log_lt_log totalDenominator productLarger
  rw [Real.log_mul firstDenominator.ne' secondDenominator.ne'] at logarithms
  simp only [timeExponent]
  linarith

set_option backward.isDefEq.respectTransparency false in
theorem weak_initial_coupling_does_not_authorize_resetting_between_steps :
    (0 : Real) < (1 / 100) ∧
      running (1 / 100) 100 = 1 / 300 ∧
      running (running (1 / 100) 100) 100 = 1 / 500 ∧
      timeExponent (1 / 100) 100 + timeExponent (1 / 300) 100 =
        timeExponent (1 / 100) 200 ∧
      timeExponent (1 / 100) 100 + timeExponent (1 / 100) 100 ≠
        timeExponent (1 / 100) 200 := by
  have composition := updated_couplings_compose_the_one_loop_flow (1 / 100) 100 100
    (by norm_num) (by norm_num) (by norm_num)
  have wrong := resetting_the_bare_coupling_changes_the_time_rescaling (1 / 100) 100 100
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num [running], by norm_num [running], ?_, ?_⟩
  · norm_num [running] at composition
    exact composition
  · norm_num at wrong
    exact wrong.ne

end
end TwoDimensionalOneLoopFlow

/-!
Printed p. 739, equations (3.37)-(3.38): the scalar coefficient of the
transverse projector is computed from a complex response. Real-part equality
alone is not full response reconstruction. The literal k=0 formula erases
viscosity and does not supply the nonzero-k continuation used in that limit.
-/

namespace RenormalizedVelocityResponse

noncomputable section

def denominator (waveNumber frequency : Real) (viscosity : Complex) : Complex :=
  -Complex.I * (frequency : Complex) + (waveNumber : Complex) ^ 2 * viscosity

def response (susceptibility waveNumber frequency : Real) (viscosity : Complex) : Complex :=
  (susceptibility : Complex) / denominator waveNumber frequency viscosity

def spectrum (susceptibility waveNumber frequency : Real) (viscosity : Complex) : Real :=
  2 * (response susceptibility waveNumber frequency viscosity).re

def DissipativePoint (susceptibility waveNumber : Real) (viscosity : Complex) : Prop :=
  0 < susceptibility /\ 0 < waveNumber /\ 0 < viscosity.re

theorem the_response_denominator_retains_both_viscosity_components
    (waveNumber frequency : Real) (viscosity : Complex) :
    (denominator waveNumber frequency viscosity).re = waveNumber ^ 2 * viscosity.re /\
      (denominator waveNumber frequency viscosity).im =
        waveNumber ^ 2 * viscosity.im - frequency := by
  simp [denominator, Complex.mul_re, Complex.mul_im, pow_two]
  ring

theorem a_dissipative_nonzero_wave_number_has_a_finite_response
    (susceptibility waveNumber frequency : Real) (viscosity : Complex)
    (admissible : DissipativePoint susceptibility waveNumber viscosity) :
    denominator waveNumber frequency viscosity ≠ 0 := by
  have realPositive : 0 < (denominator waveNumber frequency viscosity).re := by
    rw [(the_response_denominator_retains_both_viscosity_components waveNumber frequency viscosity).1]
    exact mul_pos (pow_pos admissible.2.1 2) admissible.2.2
  intro zero
  simp [zero] at realPositive

theorem the_spectrum_keeps_the_dissipative_and_dispersive_parts
    (susceptibility waveNumber frequency : Real) (viscosity : Complex) :
    spectrum susceptibility waveNumber frequency viscosity =
      2 * susceptibility * waveNumber ^ 2 * viscosity.re /
        ((waveNumber ^ 2 * viscosity.re) ^ 2 +
          (waveNumber ^ 2 * viscosity.im - frequency) ^ 2) := by
  have parts := the_response_denominator_retains_both_viscosity_components waveNumber frequency viscosity
  simp only [spectrum, response, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, zero_div, add_zero, Complex.normSq_apply, parts.1, parts.2, ← pow_two]
  ring

theorem the_dissipative_spectrum_is_strictly_positive
    (susceptibility waveNumber frequency : Real) (viscosity : Complex)
    (admissible : DissipativePoint susceptibility waveNumber viscosity) :
    0 < spectrum susceptibility waveNumber frequency viscosity := by
  rw [the_spectrum_keeps_the_dissipative_and_dispersive_parts]
  have dissipative : 0 < waveNumber ^ 2 * viscosity.re :=
    mul_pos (pow_pos admissible.2.1 2) admissible.2.2
  exact div_pos (by rcases admissible with ⟨hchi, hk, hnu⟩; positivity)
    (add_pos_of_pos_of_nonneg (pow_pos dissipative 2) (sq_nonneg _))

def ViscosityReexpression (source target : Complex) (waveFactor timeFactor : Real) : Prop :=
  source = ((waveFactor ^ 2 / timeFactor : Real) : Complex) * target

def ComplexResponseReexpression (susceptibility waveNumber frequency waveFactor timeFactor : Real)
    (source target : Complex) : Prop :=
  response susceptibility waveNumber frequency source =
    (timeFactor : Complex) * response susceptibility (waveFactor * waveNumber)
      (timeFactor * frequency) target

theorem viscosity_reexpression_scales_the_full_response
    (susceptibility waveNumber frequency waveFactor timeFactor : Real)
    (source target : Complex)
    (admissible : DissipativePoint susceptibility waveNumber source)
    (timePositive : 0 < timeFactor)
    (scaling : ViscosityReexpression source target waveFactor timeFactor) :
    ComplexResponseReexpression susceptibility waveNumber frequency waveFactor timeFactor
      source target := by
  have timeNonzero : (timeFactor : Complex) ≠ 0 := by exact_mod_cast timePositive.ne'
  have denominatorRelation : denominator (waveFactor * waveNumber) (timeFactor * frequency) target =
      (timeFactor : Complex) * denominator waveNumber frequency source := by
    rw [ViscosityReexpression] at scaling
    rw [scaling]
    simp only [denominator, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
    field_simp
  have sourceNonzero := a_dissipative_nonzero_wave_number_has_a_finite_response
    susceptibility waveNumber frequency source admissible
  have targetNonzero : denominator (waveFactor * waveNumber) (timeFactor * frequency) target ≠ 0 := by
    rw [denominatorRelation]
    exact mul_ne_zero timeNonzero sourceNonzero
  unfold ComplexResponseReexpression response
  rw [denominatorRelation]
  field_simp

theorem full_response_reexpression_implies_spectral_reexpression
    (susceptibility waveNumber frequency waveFactor timeFactor : Real)
    (source target : Complex)
    (scaling : ComplexResponseReexpression susceptibility waveNumber frequency waveFactor timeFactor
      source target) :
    spectrum susceptibility waveNumber frequency source =
      timeFactor * spectrum susceptibility (waveFactor * waveNumber) (timeFactor * frequency) target := by
  unfold spectrum
  rw [ComplexResponseReexpression] at scaling
  rw [scaling]
  simp [Complex.mul_re]
  ring

theorem full_response_reexpression_identifies_viscosity_at_nonzero_wave_number
    (susceptibility waveNumber frequency waveFactor timeFactor : Real)
    (source target : Complex)
    (admissible : DissipativePoint susceptibility waveNumber source)
    (timePositive : 0 < timeFactor)
    (targetFinite : denominator (waveFactor * waveNumber) (timeFactor * frequency) target ≠ 0)
    (scaling : ComplexResponseReexpression susceptibility waveNumber frequency waveFactor timeFactor
      source target) :
    ViscosityReexpression source target waveFactor timeFactor := by
  have chiNonzero : (susceptibility : Complex) ≠ 0 := by exact_mod_cast admissible.1.ne'
  have waveNonzero : (waveNumber : Complex) ≠ 0 := by exact_mod_cast admissible.2.1.ne'
  have timeNonzero : (timeFactor : Complex) ≠ 0 := by exact_mod_cast timePositive.ne'
  have sourceFinite := a_dissipative_nonzero_wave_number_has_a_finite_response
    susceptibility waveNumber frequency source admissible
  unfold ComplexResponseReexpression response at scaling
  have cross := (div_eq_iff sourceFinite).mp scaling
  have multiplied := congrArg
    (fun z : Complex => z * denominator (waveFactor * waveNumber) (timeFactor * frequency) target) cross
  field_simp at multiplied
  have denominatorRelation : denominator (waveFactor * waveNumber) (timeFactor * frequency) target =
      (timeFactor : Complex) * denominator waveNumber frequency source := multiplied
  unfold ViscosityReexpression
  simp only [Complex.ofReal_div, Complex.ofReal_pow]
  field_simp
  simp only [denominator, Complex.ofReal_mul] at denominatorRelation
  have weighted : (waveNumber : Complex) ^ 2 *
      (source * (timeFactor : Complex) - (waveFactor : Complex) ^ 2 * target) = 0 := by
    linear_combination -denominatorRelation
  have difference := (mul_eq_zero.mp weighted).resolve_left (pow_ne_zero _ waveNonzero)
  exact sub_eq_zero.mp difference

def retardedViscosity (_frequency : Real) : Complex := 1

def advancedControlViscosity (frequency : Real) : Complex :=
  1 + 2 * Complex.I * (frequency : Complex)

def EqualRealAxisSpectra (first second : Real -> Complex) : Prop :=
  forall frequency : Real, spectrum 1 1 frequency (first frequency) =
    spectrum 1 1 frequency (second frequency)

def UpperHalfPlaneDenominatorRegular (denominatorAt : Complex -> Complex) : Prop :=
  forall frequency : Complex, 0 < frequency.im -> denominatorAt frequency ≠ 0

set_option backward.isDefEq.respectTransparency false in
theorem equal_real_axis_spectra_do_not_identify_the_complex_response :
    EqualRealAxisSpectra retardedViscosity advancedControlViscosity /\
      (forall frequency : Real, DissipativePoint 1 1 (retardedViscosity frequency) /\
        DissipativePoint 1 1 (advancedControlViscosity frequency)) /\
      response 1 1 1 (retardedViscosity 1) ≠ response 1 1 1 (advancedControlViscosity 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro frequency
    rw [the_spectrum_keeps_the_dissipative_and_dispersive_parts,
      the_spectrum_keeps_the_dissipative_and_dispersive_parts]
    simp [retardedViscosity, advancedControlViscosity, Complex.mul_re, Complex.mul_im]
    congr 2
    ring
  · intro frequency
    norm_num [DissipativePoint, retardedViscosity, advancedControlViscosity, Complex.mul_re]
  · intro equal
    have imaginary := congrArg Complex.im equal
    norm_num [response, denominator, retardedViscosity, advancedControlViscosity,
      Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] at imaginary

theorem the_advanced_control_has_an_upper_half_plane_pole :
    UpperHalfPlaneDenominatorRegular (fun z => 1 - Complex.I * z) /\
      Not (UpperHalfPlaneDenominatorRegular (fun z => 1 + Complex.I * z)) := by
  constructor
  · intro z positive zero
    have real := congrArg Complex.re zero
    simp [Complex.mul_re] at real
    linarith
  · intro regular
    have pole := regular Complex.I (by norm_num)
    norm_num [Complex.I_sq] at pole

theorem literal_zero_wave_number_erases_viscosity_from_the_response
    (susceptibility frequency : Real) (first second : Complex) :
    response susceptibility 0 frequency first = response susceptibility 0 frequency second := by
  simp [response, denominator]

theorem a_nonzero_zero_wave_number_response_still_does_not_identify_viscosity :
    response 1 0 1 1 = Complex.I /\ response 1 0 1 2 = Complex.I /\ (1 : Complex) ≠ 2 := by
  norm_num [response, denominator, Complex.inv_I]

end
end RenormalizedVelocityResponse

/-!
The d=2 leading-log, zero-frequency ansatz suggested by (3.42) is coupled
to the one-loop flow (3.26), (3.30). Algebraic consistency of this ansatz is
not an exact Navier-Stokes solution or an error estimate. The finite-frequency
formula and causal reconstruction remain separate physical inputs.
Wave numbers use the source's ultraviolet-cutoff normalization Lambda=1.
-/

namespace TwoDimensionalOneLoopSpectrum

noncomputable section

def couplingCoordinate (coupling : Real) : Real := coupling ^ 2 / (16 * Real.pi)

def growth (coupling shell : Real) : Real := 1 + 2 * couplingCoordinate coupling * shell

def runningCoupling (coupling shell : Real) : Real := coupling / Real.sqrt (growth coupling shell)

def viscosityAtZeroFrequency (bareViscosity coupling waveNumber : Real) : Real :=
  bareViscosity * Real.sqrt (1 + 2 * couplingCoordinate coupling * Real.log (1 / waveNumber))

theorem the_actual_squared_coupling_coordinate_is_nonnegative (coupling : Real) :
    0 ≤ couplingCoordinate coupling := by
  unfold couplingCoordinate
  positivity

theorem a_nonnegative_shell_has_positive_growth (coupling shell : Real) (shellNonnegative : 0 ≤ shell) :
    0 < growth coupling shell := by
  have nonnegative := the_actual_squared_coupling_coordinate_is_nonnegative coupling
  unfold growth
  positivity

theorem the_signed_running_coupling_realizes_the_squared_coordinate
    (coupling shell : Real) (shellNonnegative : 0 ≤ shell) :
    couplingCoordinate (runningCoupling coupling shell) =
      TwoDimensionalOneLoopFlow.running (couplingCoordinate coupling) shell := by
  have positive := a_nonnegative_shell_has_positive_growth coupling shell shellNonnegative
  have square := Real.sq_sqrt positive.le
  simp only [couplingCoordinate, runningCoupling, div_pow, square,
    TwoDimensionalOneLoopFlow.running]
  unfold growth couplingCoordinate
  ring

theorem a_positive_coupling_really_runs_down (coupling shell : Real)
    (couplingPositive : 0 < coupling) (shellPositive : 0 < shell) :
    0 < runningCoupling coupling shell /\ runningCoupling coupling shell < coupling := by
  have coordinatePositive : 0 < couplingCoordinate coupling := by
    unfold couplingCoordinate
    positivity
  have growthPositive := a_nonnegative_shell_has_positive_growth coupling shell shellPositive.le
  have rootLarger : 1 < Real.sqrt (growth coupling shell) := by
    rw [Real.lt_sqrt (by norm_num : (0 : Real) ≤ 1)]
    have productPositive := mul_pos (mul_pos (by norm_num : (0 : Real) < 2) coordinatePositive) shellPositive
    unfold growth
    nlinarith
  exact ⟨div_pos couplingPositive (Real.sqrt_pos.mpr growthPositive),
    div_lt_self couplingPositive rootLarger⟩

theorem the_integrated_time_exponent_gives_the_viscosity_factor
    (coupling shell : Real) (shellNonnegative : 0 ≤ shell) :
    Real.exp (2 * shell - TwoDimensionalOneLoopFlow.timeExponent (couplingCoordinate coupling) shell) =
      Real.sqrt (growth coupling shell) := by
  have positive := a_nonnegative_shell_has_positive_growth coupling shell shellNonnegative
  have exponent : 2 * shell - TwoDimensionalOneLoopFlow.timeExponent (couplingCoordinate coupling) shell =
      Real.log (growth coupling shell) / 2 := by
    unfold TwoDimensionalOneLoopFlow.timeExponent growth
    ring
  rw [exponent, Real.exp_half, Real.exp_log positive]

theorem the_zero_frequency_viscosity_is_positive_below_the_cutoff
    (bareViscosity coupling waveNumber : Real)
    (barePositive : 0 < bareViscosity) (wavePositive : 0 < waveNumber) (belowCutoff : waveNumber < 1) :
    0 < viscosityAtZeroFrequency bareViscosity coupling waveNumber := by
  have logarithm : 0 < Real.log (1 / waveNumber) :=
    Real.log_pos ((lt_div_iff₀ wavePositive).mpr (by simpa using belowCutoff))
  have nonnegative := the_actual_squared_coupling_coordinate_is_nonnegative coupling
  unfold viscosityAtZeroFrequency
  positivity

theorem the_zero_frequency_ansatz_uses_the_updated_viscosity
    (bareViscosity coupling shell waveNumber : Real)
    (shellNonnegative : 0 ≤ shell) (wavePositive : 0 < waveNumber) :
    viscosityAtZeroFrequency bareViscosity coupling waveNumber =
      Real.exp (2 * shell - TwoDimensionalOneLoopFlow.timeExponent (couplingCoordinate coupling) shell) *
        viscosityAtZeroFrequency bareViscosity (runningCoupling coupling shell)
          (Real.exp shell * waveNumber) := by
  have positive := a_nonnegative_shell_has_positive_growth coupling shell shellNonnegative
  have logarithm : Real.log (1 / (Real.exp shell * waveNumber)) = Real.log (1 / waveNumber) - shell := by
    rw [Real.log_div one_ne_zero (mul_ne_zero (Real.exp_ne_zero shell) wavePositive.ne'),
      Real.log_div one_ne_zero wavePositive.ne',
      Real.log_mul (Real.exp_ne_zero shell) wavePositive.ne', Real.log_exp]
    ring
  have factorization : growth coupling shell *
      (1 + 2 * couplingCoordinate (runningCoupling coupling shell) *
        Real.log (1 / (Real.exp shell * waveNumber))) =
      1 + 2 * couplingCoordinate coupling * Real.log (1 / waveNumber) := by
    rw [the_signed_running_coupling_realizes_the_squared_coordinate coupling shell shellNonnegative,
      logarithm]
    unfold TwoDimensionalOneLoopFlow.running growth
    have denominatorNonzero : 1 + 2 * couplingCoordinate coupling * shell ≠ 0 := positive.ne'
    field_simp
    ring
  rw [the_integrated_time_exponent_gives_the_viscosity_factor coupling shell shellNonnegative]
  unfold viscosityAtZeroFrequency
  rw [← factorization, Real.sqrt_mul positive.le]
  ring

/-- Only omega=0 is claimed; the unused frequency argument is a total-function
interface for the existing scoped equation-(3.9) readout. -/
def zeroFrequencyComponent (susceptibility bareViscosity waveNumber _frequency coupling : Real) : Real :=
  RenormalizedVelocityResponse.spectrum susceptibility waveNumber 0
    (viscosityAtZeroFrequency bareViscosity coupling waveNumber : Complex)

def readout (susceptibility bareViscosity coupling shell : Real) : EquationThreeNineFormulaReadout where
  shellParameterValue := shell
  selectedWaveNumberValue := Real.exp (-shell) / 2
  selectedFrequencyValue := 0
  bareCouplingValue := coupling
  timeRescalingValueAt := TwoDimensionalOneLoopFlow.timeExponent (couplingCoordinate coupling)
  runningCouplingValueAt := runningCoupling coupling
  velocityCorrelationComponentValueAt := zeroFrequencyComponent susceptibility bareViscosity
  smallWaveNumberAt := fun waveNumber => 0 < waveNumber /\ waveNumber < Real.exp (-shell)
  smallFrequencyAt := fun frequency => frequency = 0

theorem the_coupled_zero_frequency_ansatz_has_an_inhabited_source_formula
    (susceptibility bareViscosity coupling shell : Real)
    (susceptibilityPositive : 0 < susceptibility) (barePositive : 0 < bareViscosity)
    (shellPositive : 0 < shell) :
    (readout susceptibility bareViscosity coupling shell).SourceFormulaAt := by
  have expPositive := Real.exp_pos (-shell)
  refine ⟨⟨shellPositive, ⟨by dsimp [readout]; positivity,
    by dsimp [readout]; linarith⟩, rfl⟩, ?_⟩
  intro waveNumber frequency waveDomain frequencyDomain
  change 0 < waveNumber /\ waveNumber < Real.exp (-shell) at waveDomain
  change frequency = 0 at frequencyDomain
  have belowCutoff : waveNumber < 1 := lt_trans waveDomain.2
    (Real.exp_lt_one_iff.mpr (by linarith))
  have viscosityPositive := the_zero_frequency_viscosity_is_positive_below_the_cutoff
    bareViscosity coupling waveNumber barePositive waveDomain.1 belowCutoff
  have admissible : RenormalizedVelocityResponse.DissipativePoint susceptibility waveNumber
      (viscosityAtZeroFrequency bareViscosity coupling waveNumber : Complex) :=
    ⟨susceptibilityPositive, waveDomain.1, by simpa using viscosityPositive⟩
  have factor : (Real.exp shell) ^ 2 /
      Real.exp (TwoDimensionalOneLoopFlow.timeExponent (couplingCoordinate coupling) shell) =
      Real.exp (2 * shell - TwoDimensionalOneLoopFlow.timeExponent (couplingCoordinate coupling) shell) := by
    rw [Real.exp_sub, two_mul shell, Real.exp_add]
    ring
  have viscosityScaling : RenormalizedVelocityResponse.ViscosityReexpression
      (viscosityAtZeroFrequency bareViscosity coupling waveNumber : Complex)
      (viscosityAtZeroFrequency bareViscosity (runningCoupling coupling shell)
        (Real.exp shell * waveNumber) : Complex)
      (Real.exp shell) (Real.exp (TwoDimensionalOneLoopFlow.timeExponent (couplingCoordinate coupling) shell)) := by
    unfold RenormalizedVelocityResponse.ViscosityReexpression
    rw [factor, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal
      (the_zero_frequency_ansatz_uses_the_updated_viscosity bareViscosity coupling shell waveNumber
        shellPositive.le waveDomain.1)
  have fullResponse := RenormalizedVelocityResponse.viscosity_reexpression_scales_the_full_response
    susceptibility waveNumber 0 (Real.exp shell)
    (Real.exp (TwoDimensionalOneLoopFlow.timeExponent (couplingCoordinate coupling) shell))
    _ _ admissible (Real.exp_pos _) viscosityScaling
  have spectral := RenormalizedVelocityResponse.full_response_reexpression_implies_spectral_reexpression
    _ _ _ _ _ _ _ fullResponse
  simpa [readout, zeroFrequencyComponent, frequencyDomain] using spectral

theorem the_coupled_ansatz_exports_actual_observable_transport
    (susceptibility bareViscosity coupling shell : Real)
    (susceptibilityPositive : 0 < susceptibility) (barePositive : 0 < bareViscosity)
    (shellPositive : 0 < shell) :
    (readout susceptibility bareViscosity coupling shell).spectralTransport.NonvacuousExactAgreementAt
      (readout susceptibility bareViscosity coupling shell).bareComponent
      (readout susceptibility bareViscosity coupling shell).runningComponent :=
  EquationThreeNineFormulaReadout.equation_three_nine_establishes_nonvacuous_observable_transport _
    (the_coupled_zero_frequency_ansatz_has_an_inhabited_source_formula
      susceptibility bareViscosity coupling shell susceptibilityPositive barePositive shellPositive)

/-- Equation (3.25) at unit bare advection, with chi=D0/nu0. The positive
branch is explicit; no thermal fluctuation-dissipation interpretation is added. -/
def UnitAdvectionBareNormalization (susceptibility bareViscosity coupling : Real) : Prop :=
  0 < bareViscosity ∧ 0 < coupling ∧ susceptibility = bareViscosity ^ 2 * coupling ^ 2

theorem a_normalized_running_readout_has_a_positive_selected_spectrum
    (susceptibility bareViscosity coupling shell : Real)
    (normalization : UnitAdvectionBareNormalization susceptibility bareViscosity coupling)
    (shellPositive : 0 < shell) :
    (readout susceptibility bareViscosity coupling shell).SourceFormulaAt ∧
      0 < runningCoupling coupling shell ∧ runningCoupling coupling shell < coupling ∧
      0 < zeroFrequencyComponent susceptibility bareViscosity (Real.exp (-shell) / 2) 0 coupling := by
  have susceptibilityPositive : 0 < susceptibility := by
    rw [normalization.2.2]
    exact mul_pos (pow_pos normalization.1 2) (pow_pos normalization.2.1 2)
  have source := the_coupled_zero_frequency_ansatz_has_an_inhabited_source_formula
    susceptibility bareViscosity coupling shell susceptibilityPositive normalization.1 shellPositive
  have running := a_positive_coupling_really_runs_down coupling shell normalization.2.1 shellPositive
  refine ⟨source, running.1, running.2, ?_⟩
  have wavePositive : 0 < Real.exp (-shell) / 2 := by positivity
  have belowCutoff : Real.exp (-shell) / 2 < 1 := by
    have bound := Real.exp_lt_one_iff.mpr (show -shell < 0 by linarith)
    linarith
  have viscosityPositive := the_zero_frequency_viscosity_is_positive_below_the_cutoff
    bareViscosity coupling (Real.exp (-shell) / 2) normalization.1 wavePositive belowCutoff
  exact RenormalizedVelocityResponse.the_dissipative_spectrum_is_strictly_positive _ _ _ _
    ⟨susceptibilityPositive, wavePositive, by simpa using viscosityPositive⟩

end
end TwoDimensionalOneLoopSpectrum

/-!
Printed pp. 738, 744, and 747, equations (3.14)-(3.16), (4.3), and (B2):
response means a variation with respect to forcing. Actual causal kernels
and their Fourier readouts are distinct from the source-specific Model-A
fluctuation-dissipation input. The bare Gaussian construction is not a
reconstruction of an arbitrary interacting response from its real spectrum.
-/

namespace VelocityProbeResponse

open Filter Topology MeasureTheory
open PhysicsLogic.Framework

noncomputable section

def ResponseDerivativeAt (meanVelocity : Real -> Complex) (coefficient : Complex) : Prop :=
  HasDerivAt meanVelocity coefficient 0

/-- The source (3.14)-(3.16) use v_old=zeta*v_new and
f_old=exp(-alpha)*zeta*f_new. The inverse force map is indispensable. -/
def VelocityAndForceReexpressionAt (original reduced : Real -> Complex)
    (fieldWeight timeFactor : Real) : Prop :=
  ∀ᶠ amplitude in 𝓝 (0 : Real),
    original amplitude = fieldWeight • reduced (timeFactor / fieldWeight * amplitude)

set_option backward.isDefEq.respectTransparency false in
theorem both_field_and_force_maps_determine_the_response_weight
    (original reduced : Real -> Complex) (originalResponse reducedResponse : Complex)
    (fieldWeight timeFactor : Real) (fieldNonzero : fieldWeight ≠ 0)
    (originalDerivative : ResponseDerivativeAt original originalResponse)
    (reducedDerivative : ResponseDerivativeAt reduced reducedResponse)
    (reexpression : VelocityAndForceReexpressionAt original reduced fieldWeight timeFactor) :
    originalResponse = timeFactor • reducedResponse := by
  have inputDerivative : HasDerivAt (fun amplitude : Real => timeFactor / fieldWeight * amplitude)
      (timeFactor / fieldWeight) 0 := by
    simpa using (hasDerivAt_id (0 : Real)).const_mul (timeFactor / fieldWeight)
  have derivative := (reducedDerivative.scomp_of_eq 0 inputDerivative (by simp)).const_smul fieldWeight
  have weight : fieldWeight • ((timeFactor / fieldWeight) • reducedResponse) =
      timeFactor • reducedResponse := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [weight] at derivative
  have transported := derivative.congr_of_eventuallyEq reexpression
  exact originalDerivative.unique transported

theorem derivative_level_rescaling_gives_the_viscosity_reexpression
    (original reduced : Real -> Complex) (susceptibility waveNumber frequency waveFactor timeFactor fieldWeight : Real)
    (sourceViscosity targetViscosity : Complex)
    (fieldNonzero : fieldWeight ≠ 0) (timePositive : 0 < timeFactor)
    (admissible : RenormalizedVelocityResponse.DissipativePoint susceptibility waveNumber sourceViscosity)
    (targetFinite : RenormalizedVelocityResponse.denominator
      (waveFactor * waveNumber) (timeFactor * frequency) targetViscosity ≠ 0)
    (originalDerivative : ResponseDerivativeAt original
      (1 / RenormalizedVelocityResponse.denominator waveNumber frequency sourceViscosity))
    (reducedDerivative : ResponseDerivativeAt reduced
      (1 / RenormalizedVelocityResponse.denominator
        (waveFactor * waveNumber) (timeFactor * frequency) targetViscosity))
    (reexpression : VelocityAndForceReexpressionAt original reduced fieldWeight timeFactor) :
    RenormalizedVelocityResponse.ViscosityReexpression sourceViscosity targetViscosity waveFactor timeFactor := by
  have responseWeight := both_field_and_force_maps_determine_the_response_weight
    original reduced _ _ fieldWeight timeFactor fieldNonzero originalDerivative reducedDerivative reexpression
  apply RenormalizedVelocityResponse.full_response_reexpression_identifies_viscosity_at_nonzero_wave_number
    susceptibility waveNumber frequency waveFactor timeFactor sourceViscosity targetViscosity
    admissible timePositive targetFinite
  unfold RenormalizedVelocityResponse.ComplexResponseReexpression RenormalizedVelocityResponse.response
  have weighted := congrArg (fun z : Complex => (susceptibility : Complex) * z) responseWeight
  simpa only [smul_eq_mul, Complex.real_smul, one_div, div_eq_mul_inv, one_mul,
    mul_assoc, mul_left_comm] using weighted

def ModelAFluctuationDissipationAt (susceptibility : Real)
    (correlation : Real) (retardedResponse : Complex) : Prop :=
  (correlation : Complex) = (susceptibility : Complex) *
    (retardedResponse + star retardedResponse)

theorem model_a_fdt_fixes_the_real_spectral_normalization
    (susceptibility correlation : Real) (retardedResponse : Complex)
    (fdt : ModelAFluctuationDissipationAt susceptibility correlation retardedResponse) :
    correlation = 2 * susceptibility * retardedResponse.re := by
  have real := congrArg Complex.re fdt
  simp [Complex.mul_re] at real
  linarith

theorem model_a_fdt_is_exactly_the_real_spectral_normalization
    (susceptibility correlation : Real) (retardedResponse : Complex) :
    ModelAFluctuationDissipationAt susceptibility correlation retardedResponse ↔
      correlation = 2 * susceptibility * retardedResponse.re := by
  constructor
  · exact model_a_fdt_fixes_the_real_spectral_normalization _ _ _
  · intro normalized
    apply Complex.ext
    · simp [Complex.mul_re]
      linarith
    · simp [Complex.mul_im]

theorem model_a_response_and_denominator_give_the_spectral_formula
    (susceptibility correlation waveNumber frequency : Real) (viscosity retardedResponse : Complex)
    (fdt : ModelAFluctuationDissipationAt susceptibility correlation retardedResponse)
    (responseFormula : retardedResponse = 1 /
      RenormalizedVelocityResponse.denominator waveNumber frequency viscosity) :
    correlation = RenormalizedVelocityResponse.spectrum susceptibility waveNumber frequency viscosity := by
  rw [model_a_fdt_fixes_the_real_spectral_normalization susceptibility correlation retardedResponse fdt,
    responseFormula]
  simp [RenormalizedVelocityResponse.spectrum, RenormalizedVelocityResponse.response,
    Complex.div_re]
  ring

/-- The common susceptibility is the Model-A normalization D0/nu0, not
a universal quantum fluctuation-dissipation factor. -/
def ModelANoiseNormalizationAt (noiseStrength bareViscosity susceptibility : Real) : Prop :=
  0 < noiseStrength ∧ 0 < bareViscosity ∧ susceptibility = noiseStrength / bareViscosity

/-- At every retained pair of arguments, both response derivatives and both
Model-A correlation relations are supplied separately from the field/force
map. Eliminating fast modes and justifying this infrared reexpression are
paper-local physical inputs. -/
def ShellProbeCalculationAt (readout : EquationThreeNineFormulaReadout)
    (meanVelocity : Real -> Real -> Real -> Real -> Complex)
    (response : Real -> Real -> Real -> Complex) (fieldWeight susceptibility : Real) : Prop :=
  fieldWeight ≠ 0 ∧ ∀ waveNumber frequency,
    readout.smallWaveNumberAt waveNumber -> readout.smallFrequencyAt frequency ->
      ResponseDerivativeAt (meanVelocity waveNumber frequency readout.bareCouplingValue)
        (response waveNumber frequency readout.bareCouplingValue) ∧
      ResponseDerivativeAt
        (meanVelocity (Real.exp readout.shellParameterValue * waveNumber)
          (Real.exp (readout.timeRescalingValueAt readout.shellParameterValue) * frequency)
          (readout.runningCouplingValueAt readout.shellParameterValue))
        (response (Real.exp readout.shellParameterValue * waveNumber)
          (Real.exp (readout.timeRescalingValueAt readout.shellParameterValue) * frequency)
          (readout.runningCouplingValueAt readout.shellParameterValue)) ∧
      VelocityAndForceReexpressionAt
        (meanVelocity waveNumber frequency readout.bareCouplingValue)
        (meanVelocity (Real.exp readout.shellParameterValue * waveNumber)
          (Real.exp (readout.timeRescalingValueAt readout.shellParameterValue) * frequency)
          (readout.runningCouplingValueAt readout.shellParameterValue))
        fieldWeight (Real.exp (readout.timeRescalingValueAt readout.shellParameterValue)) ∧
      ModelAFluctuationDissipationAt susceptibility
        (readout.velocityCorrelationComponentValueAt waveNumber frequency readout.bareCouplingValue)
        (response waveNumber frequency readout.bareCouplingValue) ∧
      ModelAFluctuationDissipationAt susceptibility
        (readout.velocityCorrelationComponentValueAt
          (Real.exp readout.shellParameterValue * waveNumber)
          (Real.exp (readout.timeRescalingValueAt readout.shellParameterValue) * frequency)
          (readout.runningCouplingValueAt readout.shellParameterValue))
        (response (Real.exp readout.shellParameterValue * waveNumber)
          (Real.exp (readout.timeRescalingValueAt readout.shellParameterValue) * frequency)
          (readout.runningCouplingValueAt readout.shellParameterValue))

theorem actual_force_probe_scaling_and_model_a_fdt_give_equation_three_nine
    (readout : EquationThreeNineFormulaReadout)
    (meanVelocity : Real -> Real -> Real -> Real -> Complex)
    (response : Real -> Real -> Real -> Complex) (fieldWeight susceptibility : Real)
    (domain : readout.FormulaDomainAt)
    (calculation : ShellProbeCalculationAt readout meanVelocity response fieldWeight susceptibility) :
    readout.SourceFormulaAt := by
  refine ⟨domain, ?_⟩
  intro waveNumber frequency smallWave smallFrequency
  obtain ⟨originalDerivative, reducedDerivative, rescaling, originalFDT, reducedFDT⟩ :=
    calculation.2 waveNumber frequency smallWave smallFrequency
  have responseScaling := both_field_and_force_maps_determine_the_response_weight
    _ _ _ _ fieldWeight _ calculation.1 originalDerivative reducedDerivative rescaling
  have realScaling := congrArg Complex.re responseScaling
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at realScaling
  rw [model_a_fdt_fixes_the_real_spectral_normalization _ _ _ originalFDT,
    model_a_fdt_fixes_the_real_spectral_normalization _ _ _ reducedFDT, realScaling]
  ring

theorem the_force_probe_route_exports_actual_observable_transport
    (readout : EquationThreeNineFormulaReadout)
    (meanVelocity : Real -> Real -> Real -> Real -> Complex)
    (response : Real -> Real -> Real -> Complex) (fieldWeight susceptibility : Real)
    (domain : readout.FormulaDomainAt)
    (calculation : ShellProbeCalculationAt readout meanVelocity response fieldWeight susceptibility) :
    readout.spectralTransport.NonvacuousExactAgreementAt readout.bareComponent readout.runningComponent :=
  readout.equation_three_nine_establishes_nonvacuous_observable_transport
    (actual_force_probe_scaling_and_model_a_fdt_give_equation_three_nine
      readout meanVelocity response fieldWeight susceptibility domain calculation)

/-- The linearized transverse mode corresponding to the bare propagator (4.3).
It is used through a past-supported integral, not extended to an advanced
response by reading the exponential at negative delay. -/
def bareResponseKernel (bareViscosity waveNumber delay : Real) : Complex :=
  Complex.exp (-((bareViscosity * waveNumber ^ 2 : Real) : Complex) * delay)

theorem the_bare_retarded_kernel_has_the_source_frequency_response
    (bareViscosity waveNumber frequency : Real)
    (viscosityPositive : 0 < bareViscosity) (wavePositive : 0 < waveNumber) :
    RetardedLinearResponse.NonvacuousFrequencyResponseAt (bareResponseKernel bareViscosity waveNumber) frequency ∧
      RetardedLinearResponse.frequencyResponse (bareResponseKernel bareViscosity waveNumber) frequency =
        1 / RenormalizedVelocityResponse.denominator waveNumber frequency (bareViscosity : Complex) := by
  let exponent : Complex := Complex.I * (frequency : Complex) - (bareViscosity * waveNumber ^ 2 : Real)
  have negative : exponent.re < 0 := by
    dsimp [exponent]
    nlinarith [mul_pos viscosityPositive (sq_pos_of_pos wavePositive)]
  have integrand : (fun delay : Real => Complex.exp (Complex.I * (frequency : Complex) * delay) *
      bareResponseKernel bareViscosity waveNumber delay) =
      (fun delay : Real => Complex.exp (exponent * delay)) := by
    funext delay
    rw [bareResponseKernel, ← Complex.exp_add]
    congr 1
    dsimp [exponent]
    ring
  have formula : RetardedLinearResponse.frequencyResponse (bareResponseKernel bareViscosity waveNumber)
      frequency = 1 / RenormalizedVelocityResponse.denominator waveNumber frequency (bareViscosity : Complex) := by
    unfold RetardedLinearResponse.frequencyResponse
    rw [integrand, integral_exp_mul_complex_Ioi negative]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have denominator : RenormalizedVelocityResponse.denominator waveNumber frequency (bareViscosity : Complex) =
        -exponent := by
      simp only [RenormalizedVelocityResponse.denominator, exponent, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    rw [denominator]
    simp [div_eq_mul_inv]
  refine ⟨⟨?_, ?_⟩, formula⟩
  · unfold RetardedLinearResponse.IntegrableFrequencyResponseAt
    rw [integrand]
    exact integrableOn_exp_mul_complex_Ioi negative 0
  · rw [formula]
    exact div_ne_zero one_ne_zero
      (RenormalizedVelocityResponse.a_dissipative_nonzero_wave_number_has_a_finite_response
        1 waveNumber frequency (bareViscosity : Complex) ⟨by norm_num, wavePositive, viscosityPositive⟩)

set_option backward.isDefEq.respectTransparency false in
theorem a_nonzero_bare_impulse_realizes_shared_retarded_response
    (bareViscosity waveNumber amplitude sourceTime responseTime : Real)
    (amplitudeNonzero : amplitude ≠ 0) (past : sourceTime < responseTime) :
    RetardedLinearResponse.NonvacuousImpulseResponseAt
      (bareResponseKernel bareViscosity waveNumber) amplitude sourceTime responseTime ∧
      (RetardedLinearResponse.impulseCausalityContext (bareResponseKernel bareViscosity waveNumber)
        amplitude sourceTime).RetardedResponseAt () () () () () := by
  have active : RetardedLinearResponse.NonvacuousImpulseResponseAt
      (bareResponseKernel bareViscosity waveNumber) amplitude sourceTime responseTime := by
    refine ⟨ne_of_lt past, ?_⟩
    rw [RetardedLinearResponse.impulseResponse,
      RetardedLinearResponse.the_dirac_probe_evaluates_the_past_response_kernel, if_pos past.le]
    exact smul_ne_zero amplitudeNonzero (Complex.exp_ne_zero _)
  exact ⟨active, RetardedLinearResponse.a_nonvacuous_impulse_readout_realizes_retarded_response
    _ amplitude sourceTime responseTime active⟩

theorem the_bare_noise_and_viscosity_formulas_obey_the_model_a_fdt
    (noiseStrength bareViscosity waveNumber frequency : Real)
    (viscosityPositive : 0 < bareViscosity) (wavePositive : 0 < waveNumber) :
    ModelAFluctuationDissipationAt (noiseStrength / bareViscosity)
      (EquationThreeNineFormulaReadout.gaussianComponent noiseStrength bareViscosity waveNumber frequency)
      (RetardedLinearResponse.frequencyResponse (bareResponseKernel bareViscosity waveNumber) frequency) := by
  rw [model_a_fdt_is_exactly_the_real_spectral_normalization,
    (the_bare_retarded_kernel_has_the_source_frequency_response
    bareViscosity waveNumber frequency viscosityPositive wavePositive).2]
  have bareNonzero : bareViscosity ≠ 0 := ne_of_gt viscosityPositive
  have spectrum : EquationThreeNineFormulaReadout.gaussianComponent noiseStrength bareViscosity waveNumber frequency =
      RenormalizedVelocityResponse.spectrum (noiseStrength / bareViscosity)
        waveNumber frequency (bareViscosity : Complex) := by
    rw [RenormalizedVelocityResponse.the_spectrum_keeps_the_dissipative_and_dispersive_parts]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_sub, neg_sq,
      EquationThreeNineFormulaReadout.gaussianComponent]
    have sameDenominator : (waveNumber ^ 2 * bareViscosity) ^ 2 + frequency ^ 2 =
        frequency ^ 2 + bareViscosity ^ 2 * waveNumber ^ 4 := by ring
    rw [sameDenominator]
    congr 1
    field_simp [bareNonzero]
  rw [spectrum]
  simp only [RenormalizedVelocityResponse.spectrum, RenormalizedVelocityResponse.response,
    Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    zero_mul, zero_div, add_zero, one_mul]
  ring

theorem normalized_bare_noise_gives_a_nonzero_causal_response_and_positive_spectrum
    (noiseStrength bareViscosity susceptibility waveNumber frequency : Real)
    (normalization : ModelANoiseNormalizationAt noiseStrength bareViscosity susceptibility)
    (wavePositive : 0 < waveNumber) :
    RetardedLinearResponse.NonvacuousFrequencyResponseAt (bareResponseKernel bareViscosity waveNumber) frequency ∧
      ModelAFluctuationDissipationAt susceptibility
        (EquationThreeNineFormulaReadout.gaussianComponent noiseStrength bareViscosity waveNumber frequency)
        (RetardedLinearResponse.frequencyResponse (bareResponseKernel bareViscosity waveNumber) frequency) ∧
      0 < EquationThreeNineFormulaReadout.gaussianComponent noiseStrength bareViscosity waveNumber frequency := by
  refine ⟨(the_bare_retarded_kernel_has_the_source_frequency_response
    bareViscosity waveNumber frequency normalization.2.1 wavePositive).1, ?_, ?_⟩
  · rw [normalization.2.2]
    exact the_bare_noise_and_viscosity_formulas_obey_the_model_a_fdt
      noiseStrength bareViscosity waveNumber frequency normalization.2.1 wavePositive
  · unfold EquationThreeNineFormulaReadout.gaussianComponent
    exact div_pos (mul_pos (mul_pos (by norm_num) normalization.1) (pow_pos wavePositive _))
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (pow_pos normalization.2.1 _) (pow_pos wavePositive _)))

/-- A Gaussian, zero-coupling channel. Its response is computed from the
positive-time kernel, not supplied by the correlation homogeneity law. -/
def gaussianResponseFamily (waveNumber frequency _coupling : Real) : Complex :=
  RetardedLinearResponse.frequencyResponse (bareResponseKernel 1 waveNumber) frequency

def gaussianMeanVelocityFamily (waveNumber frequency coupling amplitude : Real) : Complex :=
  amplitude • gaussianResponseFamily waveNumber frequency coupling

set_option backward.isDefEq.respectTransparency false in
theorem the_gaussian_kernel_realizes_both_field_and_force_rescaling :
    ShellProbeCalculationAt EquationThreeNineFormulaReadout.gaussianShellReadout
      gaussianMeanVelocityFamily gaussianResponseFamily 8 1 := by
  have waveFactor : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have timeFactor : Real.exp (2 * Real.log 2) = 4 := by
    rw [two_mul, Real.exp_add, waveFactor]
    norm_num
  refine ⟨by norm_num, ?_⟩
  intro waveNumber frequency waveDomain _frequencyDomain
  have wavePositive : 0 < waveNumber := waveDomain.1
  have scaledPositive : 0 < 2 * waveNumber := by positivity
  simp only [EquationThreeNineFormulaReadout.gaussianShellReadout, waveFactor, timeFactor]
  have responseScaling : gaussianResponseFamily waveNumber frequency 0 =
      (4 : Real) • gaussianResponseFamily (2 * waveNumber) (4 * frequency) 0 := by
    unfold gaussianResponseFamily
    rw [(the_bare_retarded_kernel_has_the_source_frequency_response
      1 waveNumber frequency (by norm_num) wavePositive).2,
      (the_bare_retarded_kernel_has_the_source_frequency_response
        1 (2 * waveNumber) (4 * frequency) (by norm_num) scaledPositive).2]
    have scaled := RenormalizedVelocityResponse.viscosity_reexpression_scales_the_full_response
      1 waveNumber frequency 2 4 1 1 ⟨by norm_num, wavePositive, by norm_num⟩
      (by norm_num) (by norm_num [RenormalizedVelocityResponse.ViscosityReexpression])
    simpa only [RenormalizedVelocityResponse.ComplexResponseReexpression,
      RenormalizedVelocityResponse.response, Complex.ofReal_one, Complex.real_smul] using scaled
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [ResponseDerivativeAt, gaussianMeanVelocityFamily, one_smul] using
      (hasDerivAt_id (0 : Real)).smul_const (gaussianResponseFamily waveNumber frequency 0)
  · simpa only [ResponseDerivativeAt, gaussianMeanVelocityFamily, one_smul] using
      (hasDerivAt_id (0 : Real)).smul_const (gaussianResponseFamily (2 * waveNumber) (4 * frequency) 0)
  · apply Filter.Eventually.of_forall
    intro amplitude
    simp only [gaussianMeanVelocityFamily, responseScaling, smul_smul]
    congr 1
    ring
  · simpa only [gaussianResponseFamily, div_one] using
      the_bare_noise_and_viscosity_formulas_obey_the_model_a_fdt
        1 1 waveNumber frequency (by norm_num) wavePositive
  · simpa only [gaussianResponseFamily, div_one] using
      the_bare_noise_and_viscosity_formulas_obey_the_model_a_fdt
        1 1 (2 * waveNumber) (4 * frequency) (by norm_num) scaledPositive

set_option backward.isDefEq.respectTransparency false in
theorem the_gaussian_force_probe_route_has_an_inhabited_nonzero_spectral_readout :
    EquationThreeNineFormulaReadout.gaussianShellReadout.SourceFormulaAt ∧
      EquationThreeNineFormulaReadout.gaussianShellReadout.spectralTransport.NonvacuousExactAgreementAt
        EquationThreeNineFormulaReadout.gaussianShellReadout.bareComponent
        EquationThreeNineFormulaReadout.gaussianShellReadout.runningComponent ∧
      gaussianResponseFamily (1 / 8) 0 0 = 64 ∧
      EquationThreeNineFormulaReadout.gaussianComponent 1 1 (1 / 8) 0 = 128 := by
  have domain : EquationThreeNineFormulaReadout.gaussianShellReadout.FormulaDomainAt :=
    ⟨Real.log_pos (by norm_num),
      by norm_num [EquationThreeNineFormulaReadout.gaussianShellReadout],
      by norm_num [EquationThreeNineFormulaReadout.gaussianShellReadout]⟩
  refine ⟨actual_force_probe_scaling_and_model_a_fdt_give_equation_three_nine
    _ _ _ 8 1 domain the_gaussian_kernel_realizes_both_field_and_force_rescaling,
    the_force_probe_route_exports_actual_observable_transport
      _ _ _ 8 1 domain the_gaussian_kernel_realizes_both_field_and_force_rescaling, ?_, ?_⟩
  · unfold gaussianResponseFamily
    rw [(the_bare_retarded_kernel_has_the_source_frequency_response 1 (1 / 8) 0
      (by norm_num) (by norm_num)).2]
    norm_num [RenormalizedVelocityResponse.denominator]
  · norm_num [EquationThreeNineFormulaReadout.gaussianComponent]

namespace Countermodels

def linearProbe (coefficient : Complex) (amplitude : Real) : Complex := amplitude • coefficient

theorem a_linear_probe_has_its_actual_response_derivative (coefficient : Complex) :
    ResponseDerivativeAt (linearProbe coefficient) coefficient := by
  simpa only [ResponseDerivativeAt, linearProbe, one_smul] using
    (hasDerivAt_id (0 : Real)).smul_const coefficient

set_option backward.isDefEq.respectTransparency false in
theorem velocity_rescaling_without_the_force_map_does_not_give_the_response_weight :
    (∀ amplitude, linearProbe 2 amplitude = (2 : Real) • linearProbe 1 amplitude) ∧
      ResponseDerivativeAt (linearProbe 2) 2 ∧ ResponseDerivativeAt (linearProbe 1) 1 ∧
      ¬VelocityAndForceReexpressionAt (linearProbe 2) (linearProbe 1) 2 4 := by
  refine ⟨?_, a_linear_probe_has_its_actual_response_derivative 2,
    a_linear_probe_has_its_actual_response_derivative 1, ?_⟩
  · intro amplitude
    simp [linearProbe, Complex.real_smul]
    ring
  · intro wrongMap
    have wrong := both_field_and_force_maps_determine_the_response_weight
      (linearProbe 2) (linearProbe 1) 2 1 2 4 (by norm_num)
      (a_linear_probe_has_its_actual_response_derivative 2)
      (a_linear_probe_has_its_actual_response_derivative 1) wrongMap
    norm_num at wrong

set_option backward.isDefEq.respectTransparency false in
theorem fixed_retarded_response_does_not_fix_the_noise_spectrum :
    RetardedLinearResponse.NonvacuousFrequencyResponseAt (bareResponseKernel 1 1) 0 ∧
      ModelAFluctuationDissipationAt 1 (EquationThreeNineFormulaReadout.gaussianComponent 1 1 1 0)
        (RetardedLinearResponse.frequencyResponse (bareResponseKernel 1 1) 0) ∧
      ModelAFluctuationDissipationAt 2 (EquationThreeNineFormulaReadout.gaussianComponent 2 1 1 0)
        (RetardedLinearResponse.frequencyResponse (bareResponseKernel 1 1) 0) ∧
      EquationThreeNineFormulaReadout.gaussianComponent 1 1 1 0 ≠
        EquationThreeNineFormulaReadout.gaussianComponent 2 1 1 0 := by
  refine ⟨(the_bare_retarded_kernel_has_the_source_frequency_response 1 1 0 (by norm_num) (by norm_num)).1,
    ?_, ?_, ?_⟩
  · simpa using the_bare_noise_and_viscosity_formulas_obey_the_model_a_fdt 1 1 1 0 (by norm_num) (by norm_num)
  · simpa using the_bare_noise_and_viscosity_formulas_obey_the_model_a_fdt 2 1 1 0 (by norm_num) (by norm_num)
  · norm_num [EquationThreeNineFormulaReadout.gaussianComponent]

end Countermodels

end
end VelocityProbeResponse

/-!
Printed p. 744, (4.11)-(4.12): the self-consistent d=2 zero-frequency equation
contains a higher-order remainder. Only its explicit zero-remainder truncation
has the exact leading-log solution below. Continuity, positivity, the cutoff
boundary, and any uniform error budget remain visible inputs. This does not
supply an all-order stochastic-fluid solution or interpret the printed order
symbol as a uniform numerical bound.
-/

namespace SelfConsistentViscosity

open Set

noncomputable section

/-- The displayed differential input (4.11) retains its higher-order term.
No uniform estimate is inferred from the source's order notation. -/
def DifferentialEquationAt (viscosity remainder : Real -> Real)
    (susceptibility waveNumber : Real) : Prop :=
  HasDerivAt viscosity
    (-susceptibility / (16 * Real.pi * waveNumber * viscosity waveNumber) +
      remainder waveNumber) waveNumber

def logarithmicBalance (viscosity : Real -> Real) (susceptibility waveNumber : Real) : Real :=
  viscosity waveNumber ^ 2 + susceptibility / (8 * Real.pi) * Real.log waveNumber

def RemainderBoundaryProblem (viscosity remainder : Real -> Real)
    (susceptibility bareViscosity cutoff : Real) : Prop :=
  0 < cutoff ∧ 0 < bareViscosity ∧ viscosity cutoff = bareViscosity ∧
    ContinuousOn viscosity (Ioc 0 cutoff) ∧
    (∀ waveNumber ∈ Ioc 0 cutoff, 0 < viscosity waveNumber) ∧
    ∀ waveNumber ∈ Ioo 0 cutoff,
      DifferentialEquationAt viscosity remainder susceptibility waveNumber

/-- Only this explicitly truncated problem has the exact leading-log solution. -/
def LeadingBoundaryProblem (viscosity : Real -> Real)
    (susceptibility bareViscosity cutoff : Real) : Prop :=
  RemainderBoundaryProblem viscosity (fun _ => 0) susceptibility bareViscosity cutoff

def leadingLogViscosity (susceptibility bareViscosity cutoff waveNumber : Real) : Real :=
  bareViscosity * Real.sqrt
    (1 + susceptibility / (8 * Real.pi * bareViscosity ^ 2) * Real.log (cutoff / waveNumber))

theorem the_logarithmic_balance_retains_the_differential_remainder
    (viscosity remainder : Real -> Real) (susceptibility waveNumber : Real)
    (wavePositive : 0 < waveNumber) (viscosityPositive : 0 < viscosity waveNumber)
    (equation : DifferentialEquationAt viscosity remainder susceptibility waveNumber) :
    HasDerivAt (logarithmicBalance viscosity susceptibility)
      (2 * viscosity waveNumber * remainder waveNumber) waveNumber := by
  have derived := (equation.pow 2).add
    ((Real.hasDerivAt_log (ne_of_gt wavePositive)).const_mul
      (susceptibility / (8 * Real.pi)))
  convert derived using 1
  dsimp
  field_simp
  ring

theorem the_zero_remainder_boundary_problem_determines_the_squared_viscosity
    (viscosity : Real -> Real) (susceptibility bareViscosity cutoff waveNumber : Real)
    (problem : LeadingBoundaryProblem viscosity susceptibility bareViscosity cutoff)
    (wavePositive : 0 < waveNumber) (belowCutoff : waveNumber ≤ cutoff) :
    viscosity waveNumber ^ 2 = bareViscosity ^ 2 +
      susceptibility / (8 * Real.pi) * Real.log (cutoff / waveNumber) := by
  have continuousBalance : ContinuousOn (logarithmicBalance viscosity susceptibility)
      (Icc waveNumber cutoff) := by
    have continuousViscosity : ContinuousOn viscosity (Icc waveNumber cutoff) :=
      problem.2.2.2.1.mono (fun _ hx => ⟨lt_of_lt_of_le wavePositive hx.1, hx.2⟩)
    have continuousLog : ContinuousOn Real.log (Icc waveNumber cutoff) :=
      Real.continuousOn_log.mono (fun _ hx =>
        ne_of_gt (lt_of_lt_of_le wavePositive hx.1))
    exact (continuousViscosity.pow 2).add (continuousOn_const.mul continuousLog)
  have zeroDerivative : ∀ x ∈ Ico waveNumber cutoff,
      HasDerivWithinAt (logarithmicBalance viscosity susceptibility) 0 (Ici x) x := by
    intro x hx
    have positive := lt_of_lt_of_le wavePositive hx.1
    have derivative := the_logarithmic_balance_retains_the_differential_remainder
      viscosity (fun _ => 0) susceptibility x positive
      (problem.2.2.2.2.1 x ⟨positive, hx.2.le⟩)
      (problem.2.2.2.2.2 x ⟨positive, hx.2⟩)
    simpa only [mul_zero] using derivative.hasDerivWithinAt (s := Ici x)
  have balance := constant_of_has_deriv_right_zero continuousBalance zeroDerivative
    cutoff ⟨belowCutoff, le_rfl⟩
  unfold logarithmicBalance at balance
  rw [problem.2.2.1] at balance
  rw [Real.log_div (ne_of_gt problem.1) (ne_of_gt wavePositive)]
  linarith

theorem positive_viscosity_selects_the_source_square_root_branch
    (viscosity : Real -> Real) (susceptibility bareViscosity cutoff waveNumber : Real)
    (problem : LeadingBoundaryProblem viscosity susceptibility bareViscosity cutoff)
    (wavePositive : 0 < waveNumber) (belowCutoff : waveNumber ≤ cutoff) :
    viscosity waveNumber = leadingLogViscosity susceptibility bareViscosity cutoff waveNumber := by
  have squared := the_zero_remainder_boundary_problem_determines_the_squared_viscosity
    viscosity susceptibility bareViscosity cutoff waveNumber problem wavePositive belowCutoff
  have bareNonzero : bareViscosity ≠ 0 := ne_of_gt problem.2.1
  have ratio : 1 + susceptibility / (8 * Real.pi * bareViscosity ^ 2) *
      Real.log (cutoff / waveNumber) = (viscosity waveNumber / bareViscosity) ^ 2 := by
    rw [div_pow, squared]
    field_simp [bareNonzero]
  unfold leadingLogViscosity
  rw [ratio, Real.sqrt_sq (div_nonneg
    (problem.2.2.2.2.1 waveNumber ⟨wavePositive, belowCutoff⟩).le problem.2.1.le)]
  field_simp [bareNonzero]

theorem the_source_leading_log_normalization_recovers_the_running_ansatz
    (susceptibility bareViscosity coupling waveNumber : Real)
    (normalization : TwoDimensionalOneLoopSpectrum.UnitAdvectionBareNormalization
      susceptibility bareViscosity coupling) :
    leadingLogViscosity susceptibility bareViscosity 1 waveNumber =
      TwoDimensionalOneLoopSpectrum.viscosityAtZeroFrequency bareViscosity coupling waveNumber := by
  unfold leadingLogViscosity TwoDimensionalOneLoopSpectrum.viscosityAtZeroFrequency
    TwoDimensionalOneLoopSpectrum.couplingCoordinate
  rw [normalization.2.2]
  have bareNonzero : bareViscosity ≠ 0 := ne_of_gt normalization.1
  congr 2
  field_simp [bareNonzero]
  ring

theorem a_nonzero_remainder_prevents_the_leading_differential_equation
    (viscosity remainder : Real -> Real) (susceptibility waveNumber : Real)
    (equation : DifferentialEquationAt viscosity remainder susceptibility waveNumber)
    (nonzero : remainder waveNumber ≠ 0) :
    ¬DifferentialEquationAt viscosity (fun _ => 0) susceptibility waveNumber := by
  intro leading
  have same := equation.unique leading
  exact nonzero (by linarith)

theorem the_truncated_source_route_identifies_the_running_zero_frequency_viscosity
    (viscosity : Real -> Real) (susceptibility bareViscosity coupling waveNumber : Real)
    (problem : LeadingBoundaryProblem viscosity susceptibility bareViscosity 1)
    (normalization : TwoDimensionalOneLoopSpectrum.UnitAdvectionBareNormalization
      susceptibility bareViscosity coupling)
    (wavePositive : 0 < waveNumber) (belowCutoff : waveNumber ≤ 1) :
    viscosity waveNumber =
      TwoDimensionalOneLoopSpectrum.viscosityAtZeroFrequency bareViscosity coupling waveNumber := by
  rw [positive_viscosity_selects_the_source_square_root_branch
    viscosity susceptibility bareViscosity 1 waveNumber problem wavePositive belowCutoff]
  exact the_source_leading_log_normalization_recovers_the_running_ansatz
    susceptibility bareViscosity coupling waveNumber normalization

/-- This supplied uniform budget is stronger than unquantified order notation. -/
def UniformWeightedRemainderAt (viscosity remainder : Real -> Real)
    (lower cutoff budget : Real) : Prop :=
  0 ≤ budget ∧ ∀ waveNumber ∈ Ico lower cutoff,
    |2 * viscosity waveNumber * remainder waveNumber| ≤ budget

theorem a_supplied_remainder_budget_bounds_the_squared_viscosity_error
    (viscosity remainder : Real -> Real)
    (susceptibility bareViscosity cutoff waveNumber budget : Real)
    (problem : RemainderBoundaryProblem viscosity remainder susceptibility bareViscosity cutoff)
    (wavePositive : 0 < waveNumber) (belowCutoff : waveNumber ≤ cutoff)
    (budgetBound : UniformWeightedRemainderAt viscosity remainder waveNumber cutoff budget) :
    |viscosity waveNumber ^ 2 - (bareViscosity ^ 2 +
        susceptibility / (8 * Real.pi) * Real.log (cutoff / waveNumber))| ≤
      budget * (cutoff - waveNumber) := by
  have continuousViscosity : ContinuousOn viscosity (Icc waveNumber cutoff) :=
    problem.2.2.2.1.mono (fun _ hx => ⟨lt_of_lt_of_le wavePositive hx.1, hx.2⟩)
  have continuousLog : ContinuousOn Real.log (Icc waveNumber cutoff) :=
    Real.continuousOn_log.mono (fun _ hx => ne_of_gt (lt_of_lt_of_le wavePositive hx.1))
  have continuousBalance : ContinuousOn (logarithmicBalance viscosity susceptibility)
      (Icc waveNumber cutoff) :=
    (continuousViscosity.pow 2).add (continuousOn_const.mul continuousLog)
  have derivative : ∀ x ∈ Ico waveNumber cutoff,
      HasDerivWithinAt (logarithmicBalance viscosity susceptibility)
        (2 * viscosity x * remainder x) (Ici x) x := by
    intro x hx
    have positive := lt_of_lt_of_le wavePositive hx.1
    exact (the_logarithmic_balance_retains_the_differential_remainder
      viscosity remainder susceptibility x positive
      (problem.2.2.2.2.1 x ⟨positive, hx.2.le⟩)
      (problem.2.2.2.2.2 x ⟨positive, hx.2⟩)).hasDerivWithinAt
  have bound := norm_image_sub_le_of_norm_deriv_right_le_segment continuousBalance derivative
    (fun x hx => by simpa only [Real.norm_eq_abs] using budgetBound.2 x hx)
    cutoff ⟨belowCutoff, le_rfl⟩
  rw [Real.norm_eq_abs, abs_sub_comm] at bound
  have difference : logarithmicBalance viscosity susceptibility waveNumber -
      logarithmicBalance viscosity susceptibility cutoff =
      viscosity waveNumber ^ 2 - (bareViscosity ^ 2 +
        susceptibility / (8 * Real.pi) * Real.log (cutoff / waveNumber)) := by
    unfold logarithmicBalance
    rw [problem.2.2.1, Real.log_div (ne_of_gt problem.1) (ne_of_gt wavePositive)]
    ring
  rwa [difference] at bound

def constantViscosityDiagnostic (_waveNumber : Real) : Real := 1

theorem positive_viscosity_with_a_retained_remainder_does_not_satisfy_the_truncation :
    0 < constantViscosityDiagnostic 1 ∧
      DifferentialEquationAt constantViscosityDiagnostic (fun _ => 1) (16 * Real.pi) 1 ∧
      ¬DifferentialEquationAt constantViscosityDiagnostic (fun _ => 0) (16 * Real.pi) 1 := by
  have equation : DifferentialEquationAt constantViscosityDiagnostic (fun _ => 1)
      (16 * Real.pi) 1 := by
    simpa [DifferentialEquationAt, constantViscosityDiagnostic, Real.pi_ne_zero]
      using hasDerivAt_const (1 : Real) (1 : Real)
  exact ⟨by norm_num [constantViscosityDiagnostic], equation,
    a_nonzero_remainder_prevents_the_leading_differential_equation
      constantViscosityDiagnostic (fun _ => 1) (16 * Real.pi) 1 equation (by norm_num)⟩

theorem positive_bare_viscosity_and_nonnegative_noise_give_a_positive_radicand
    (susceptibility bareViscosity cutoff waveNumber : Real)
    (noiseNonnegative : 0 ≤ susceptibility) (barePositive : 0 < bareViscosity)
    (wavePositive : 0 < waveNumber) (belowCutoff : waveNumber ≤ cutoff) :
    0 < 1 + susceptibility / (8 * Real.pi * bareViscosity ^ 2) *
      Real.log (cutoff / waveNumber) := by
  have logarithm : 0 ≤ Real.log (cutoff / waveNumber) :=
    Real.log_nonneg ((one_le_div wavePositive).mpr belowCutoff)
  have correction : 0 ≤ susceptibility / (8 * Real.pi * bareViscosity ^ 2) *
      Real.log (cutoff / waveNumber) := mul_nonneg (by positivity) logarithm
  linarith

theorem the_leading_log_function_satisfies_the_truncated_differential_equation
    (susceptibility bareViscosity cutoff waveNumber : Real)
    (noiseNonnegative : 0 ≤ susceptibility) (barePositive : 0 < bareViscosity)
    (wavePositive : 0 < waveNumber) (belowCutoff : waveNumber ≤ cutoff) :
    DifferentialEquationAt (leadingLogViscosity susceptibility bareViscosity cutoff)
      (fun _ => 0) susceptibility waveNumber := by
  have cutoffPositive : 0 < cutoff := lt_of_lt_of_le wavePositive belowCutoff
  have bareNonzero : bareViscosity ≠ 0 := ne_of_gt barePositive
  have waveNonzero : waveNumber ≠ 0 := ne_of_gt wavePositive
  have logDerivative := ((hasDerivAt_const waveNumber cutoff).div (hasDerivAt_id waveNumber)
    waveNonzero).log (div_ne_zero (ne_of_gt cutoffPositive) waveNonzero)
  have insideDerivative : HasDerivAt
      (fun x : Real => 1 + susceptibility / (8 * Real.pi * bareViscosity ^ 2) * Real.log (cutoff / x))
      (-susceptibility / (8 * Real.pi * bareViscosity ^ 2 * waveNumber)) waveNumber := by
    convert (logDerivative.const_mul (susceptibility / (8 * Real.pi * bareViscosity ^ 2))).const_add 1 using 1
    dsimp
    field_simp
    ring
  have radicandPositive := positive_bare_viscosity_and_nonnegative_noise_give_a_positive_radicand
    susceptibility bareViscosity cutoff waveNumber noiseNonnegative barePositive wavePositive belowCutoff
  have rootNonzero := ne_of_gt (Real.sqrt_pos.mpr radicandPositive)
  unfold DifferentialEquationAt leadingLogViscosity
  convert (insideDerivative.sqrt (ne_of_gt radicandPositive)).const_mul bareViscosity using 1
  dsimp
  field_simp [bareNonzero, waveNonzero, rootNonzero]
  ring

theorem the_leading_log_boundary_problem_has_an_actual_positive_solution
    (susceptibility bareViscosity cutoff : Real)
    (noiseNonnegative : 0 ≤ susceptibility) (barePositive : 0 < bareViscosity)
    (cutoffPositive : 0 < cutoff) :
    LeadingBoundaryProblem (leadingLogViscosity susceptibility bareViscosity cutoff)
      susceptibility bareViscosity cutoff := by
  refine ⟨cutoffPositive, barePositive, ?_, ?_, ?_, ?_⟩
  · simp [leadingLogViscosity, ne_of_gt cutoffPositive]
  · intro waveNumber domain
    have wavePositive : 0 < waveNumber := domain.1
    apply ContinuousAt.continuousWithinAt
    unfold leadingLogViscosity
    fun_prop (disch := positivity)
  · intro waveNumber domain
    exact mul_pos barePositive (Real.sqrt_pos.mpr
      (positive_bare_viscosity_and_nonnegative_noise_give_a_positive_radicand
        susceptibility bareViscosity cutoff waveNumber noiseNonnegative barePositive domain.1 domain.2))
  · intro waveNumber domain
    exact the_leading_log_function_satisfies_the_truncated_differential_equation
      susceptibility bareViscosity cutoff waveNumber noiseNonnegative barePositive domain.1 domain.2.le

end
end SelfConsistentViscosity


end PhysicsLogic.Papers.ForsterNelsonStephen1977
