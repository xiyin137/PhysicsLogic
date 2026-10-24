import PhysicsLogic.Framework.CollisionlessKineticPoisson
import PhysicsLogic.Paradigm.Dynamics
import PhysicsLogic.Paradigm.ResponseCausality
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Landau 1946 Plasma Damping

This module parses L. Landau's *On the Vibrations of the Electronic Plasma*,
Journal of Physics (USSR) 10 (1946), 25-34.

The paper solves a collisionless linearized initial-value problem, deforms
complex contours to determine late-time behavior, and finds damping of the
collective electric field while the velocity-resolved distribution retains
undamped oscillations. It separately studies penetration of a monochromatic
longitudinal field into a plasma half-space.

Transform inversion and analytic domains, contour analysis, asymptotic
calculations, and imported frequency input remain explicit hypotheses.
The same source data now derive unique admissible Fourier-mode evolution;
global determinism is not a separate input. No entropy increase, collisional
relaxation, or microscopic irreversibility is inferred.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LandauDamping1946

open PhysicsLogic.Paradigm.Dynamics
open PhysicsLogic.Paradigm.ResponseCausality
open PhysicsLogic.Framework

universe u

inductive InitialValueProtocol where
  | oneSidedOperationalMethod
deriving DecidableEq, Repr

/-- Landau's fixed-ion kinetic/Poisson and one-sided initial-value source. -/
inductive LandauCollisionlessKineticPoissonDerivation where
  | fixedIonLinearizedFourierKineticPoissonAndOneSidedInitialValue

structure Landau1946Types where
  Plasma : Type u
  Time : Type u
  IonBackground : Type u
  Distribution : Type u
  Potential : Type u
  ElectricField : Type u
  WaveVector : Type u
  Velocity : Type u
  Transform : Type u
  Contour : Type u
  Pole : Type u
  Frequency : Type u
  Decrement : Type u
  Scale : Type u
  Boundary : Type u
  ExternalField : Type u
  DielectricValue : Type u
  PenetrationProfile : Type u
  Regime : Type u

/-- The three actual Cartesian velocity coordinates in equations (1)-(9). -/
abbrev CartesianVelocity := Fin 3 -> Real

/-- The homogeneous Maxwellian and one selected spatial Fourier component.
The electron charge is signed; the stationary positive background cancels
its equilibrium charge. -/
structure KineticFormulaReadout where
  particle : ElectrostaticKinetic.Species
  waveNumber : Real
  numberDensity : Real
  thermalEnergy : Real
  distribution : Real -> CartesianVelocity -> Complex
  potential : Real -> Complex

namespace KineticFormulaReadout

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped BigOperators

def velocityVector (longitudinal transverseY transverseZ : Real) : CartesianVelocity :=
  ![longitudinal, transverseY, transverseZ]

def equilibrium (readout : KineticFormulaReadout) (velocity : CartesianVelocity) : Real :=
  readout.numberDensity *
    Real.sqrt (readout.particle.mass / (2 * Real.pi * readout.thermalEnergy)) ^ 3 *
      Real.exp (-(readout.particle.mass * ∑ i, velocity i ^ 2) /
        (2 * readout.thermalEnergy))

def longitudinalMode (readout : KineticFormulaReadout)
    (transverseY transverseZ : Real) : ElectrostaticKinetic.FourierKineticMode where
  particle := readout.particle
  waveNumber := readout.waveNumber
  equilibrium := fun longitudinal =>
    readout.equilibrium (velocityVector longitudinal transverseY transverseZ)
  distribution := fun time longitudinal =>
    readout.distribution time (velocityVector longitudinal transverseY transverseZ)
  potential := readout.potential

/-- Page 29 discusses this transverse-velocity integral, not a single
three-dimensional velocity slice. Integrability is required separately. -/
def longitudinalDistribution (readout : KineticFormulaReadout)
    (time longitudinal : Real) : Complex :=
  ∫ transverse : Fin 2 -> Real,
    readout.distribution time (velocityVector longitudinal (transverse 0) (transverse 1))

def longitudinalEquilibrium (readout : KineticFormulaReadout) (longitudinal : Real) : Real :=
  ∫ transverse : Fin 2 -> Real,
    readout.equilibrium (velocityVector longitudinal (transverse 0) (transverse 1))

def longitudinalPole (readout : KineticFormulaReadout) (longitudinal : Real) : Complex :=
  -Complex.I * ((readout.waveNumber * longitudinal : Real) : Complex)

theorem fourier_electric_field_is_negative_spatial_derivative
    (readout : KineticFormulaReadout) (time position : Real) :
    ElectrostaticKinetic.fourierPhase readout.waveNumber position *
        (-Complex.I * (readout.waveNumber : Complex) * readout.potential time) =
      -deriv (fun x => ElectrostaticKinetic.fourierPhase readout.waveNumber x *
        readout.potential time) position := by
  rw [((ElectrostaticKinetic.fourier_phase_has_derivative readout.waveNumber position).mul_const
    (readout.potential time)).deriv]
  ring

/-- The numerator in the transverse-integrated equation (8), p. 29. -/
def longitudinalNumerator (readout : KineticFormulaReadout)
    (potentialTransform : Complex -> Complex) (longitudinal : Real)
    (parameter : Complex) : Complex :=
  readout.longitudinalDistribution 0 longitudinal +
    Complex.I * (readout.waveNumber : Complex) *
      ((readout.particle.charge / readout.particle.mass : Real) : Complex) *
        potentialTransform parameter *
          ((deriv readout.longitudinalEquilibrium longitudinal : Real) : Complex)

def longitudinalResidue (readout : KineticFormulaReadout)
    (potentialTransform : Complex -> Complex) (longitudinal : Real) : Complex :=
  readout.longitudinalNumerator potentialTransform longitudinal (readout.longitudinalPole longitudinal)

def longitudinalResolvent (readout : KineticFormulaReadout)
    (potentialTransform : Complex -> Complex) (longitudinal : Real)
    (parameter : Complex) : Complex :=
  readout.longitudinalNumerator potentialTransform longitudinal parameter /
    (parameter - readout.longitudinalPole longitudinal)

theorem longitudinal_resolvent_has_residue (readout : KineticFormulaReadout)
    (potentialTransform : Complex -> Complex) (longitudinal : Real)
    (regular : ContinuousAt (readout.longitudinalNumerator potentialTransform longitudinal)
      (readout.longitudinalPole longitudinal)) :
    Filter.Tendsto (fun parameter => (parameter - readout.longitudinalPole longitudinal) *
      readout.longitudinalResolvent potentialTransform longitudinal parameter)
      (nhdsWithin (readout.longitudinalPole longitudinal)
        {readout.longitudinalPole longitudinal}ᶜ)
      (nhds (readout.longitudinalResidue potentialTransform longitudinal)) := by
  refine (regular.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with parameter different
  change parameter ≠ readout.longitudinalPole longitudinal at different
  dsimp [longitudinalResolvent]
  field_simp [sub_ne_zero.mpr different]

/-- The half-line integral is the actual Laplace transform of the marginal.
The continuation to the moving pole is a separate mathematical obligation. -/
def MarginalLaplaceEquationAt (readout : KineticFormulaReadout)
    (potentialTransform : Complex -> Complex) : Prop :=
  ∀ parameter : Complex, 0 < parameter.re -> ∀ longitudinal : Real,
    IntegrableOn (fun time : Real => readout.longitudinalDistribution time longitudinal *
      Complex.exp (-parameter * (time : Complex))) (Set.Ici 0) /\
    (∫ time : Real in Set.Ici 0, readout.longitudinalDistribution time longitudinal *
      Complex.exp (-parameter * (time : Complex))) =
        readout.longitudinalResolvent potentialTransform longitudinal parameter

/-- The entire function on pp. 26-27 extends the actual reduced initial
datum. Entirety alone supplies neither contour growth estimates nor residues. -/
def EntireInitialMarginalExtensionAt (readout : KineticFormulaReadout)
    (extension : Complex -> Complex) : Prop :=
  (∀ longitudinal : Real, Integrable (fun transverse : Fin 2 -> Real =>
    readout.distribution 0 (velocityVector longitudinal (transverse 0) (transverse 1)))) /\
    (∀ parameter : Complex, AnalyticAt Complex extension parameter) /\
      ∀ longitudinal : Real,
        extension (longitudinal : Complex) = readout.longitudinalDistribution 0 longitudinal

def EntireInitialMarginalAt (readout : KineticFormulaReadout) : Prop :=
  ∃ extension : Complex -> Complex, readout.EntireInitialMarginalExtensionAt extension

/-- Equilibrium parameters alone, independent of initial-value evolution or
the half-space boundary problem. Thermal energy is the source's kappa T. -/
def EquilibriumPhysicalAt (readout : KineticFormulaReadout) : Prop :=
  readout.particle.charge < 0 /\ readout.particle.Physical /\
    0 < readout.numberDensity /\ 0 < readout.thermalEnergy

def chargeDensityCoupling (readout : KineticFormulaReadout) : Real :=
  4 * Real.pi * readout.numberDensity * readout.particle.charge ^ 2

def plasmaFrequency (readout : KineticFormulaReadout) : Real :=
  Real.sqrt (readout.chargeDensityCoupling / readout.particle.mass)

def debyeLength (readout : KineticFormulaReadout) : Real :=
  Real.sqrt (readout.thermalEnergy / readout.chargeDensityCoupling)

def thermalSpeed (readout : KineticFormulaReadout) : Real :=
  Real.sqrt (readout.thermalEnergy / readout.particle.mass)

def PhysicalScaleValuesAt (readout : KineticFormulaReadout)
    (frequency length : Real) : Prop :=
  readout.EquilibriumPhysicalAt /\ frequency = readout.plasmaFrequency /\
    length = readout.debyeLength

theorem charge_density_coupling_positive (readout : KineticFormulaReadout)
    (physical : readout.EquilibriumPhysicalAt) : 0 < readout.chargeDensityCoupling := by
  exact mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) physical.2.2.1)
    (sq_pos_of_ne_zero (ne_of_lt physical.1))

theorem plasma_scales_positive (readout : KineticFormulaReadout)
    (physical : readout.EquilibriumPhysicalAt) :
    0 < readout.plasmaFrequency /\ 0 < readout.debyeLength /\ 0 < readout.thermalSpeed := by
  have coupling := readout.charge_density_coupling_positive physical
  exact ⟨Real.sqrt_pos.2 (div_pos coupling physical.2.1),
    Real.sqrt_pos.2 (div_pos physical.2.2.2 coupling),
    Real.sqrt_pos.2 (div_pos physical.2.2.2 physical.2.1)⟩

theorem plasma_frequency_squared (readout : KineticFormulaReadout)
    (physical : readout.EquilibriumPhysicalAt) :
    readout.plasmaFrequency ^ 2 = readout.chargeDensityCoupling / readout.particle.mass :=
  Real.sq_sqrt (div_pos (readout.charge_density_coupling_positive physical) physical.2.1).le

theorem debye_length_squared (readout : KineticFormulaReadout)
    (physical : readout.EquilibriumPhysicalAt) :
    readout.debyeLength ^ 2 = readout.thermalEnergy / readout.chargeDensityCoupling :=
  Real.sq_sqrt (div_pos physical.2.2.2 (readout.charge_density_coupling_positive physical)).le

theorem plasma_frequency_times_debye_length (readout : KineticFormulaReadout)
    (physical : readout.EquilibriumPhysicalAt) :
    readout.plasmaFrequency * readout.debyeLength = readout.thermalSpeed := by
  have coupling := readout.charge_density_coupling_positive physical
  unfold plasmaFrequency debyeLength thermalSpeed
  rw [← Real.sqrt_mul (div_pos coupling physical.2.1).le]
  congr 1
  field_simp [ne_of_gt coupling, ne_of_gt physical.2.1]

def PhysicalDomainAt (readout : KineticFormulaReadout) : Prop :=
  readout.particle.charge < 0 /\ readout.particle.Physical /\
    readout.waveNumber ≠ 0 /\ 0 < readout.numberDensity /\ 0 < readout.thermalEnergy

theorem physical_domain_retains_equilibrium (readout : KineticFormulaReadout)
    (physical : readout.PhysicalDomainAt) : readout.EquilibriumPhysicalAt :=
  ⟨physical.1, physical.2.1, physical.2.2.2⟩

/-- Gaussian normalization is explicit imported mathematics. It is not inferred
from the name of the equilibrium distribution. -/
def EquilibriumNormalizationAt (readout : KineticFormulaReadout) : Prop :=
  Integrable readout.equilibrium /\
    (∀ velocity, 0 <= readout.equilibrium velocity) /\
      (∫ velocity : CartesianVelocity, readout.equilibrium velocity) = readout.numberDensity

/-- Original equation (4), at every actual velocity and nonnegative time. -/
def EquationFourAt (readout : KineticFormulaReadout) : Prop :=
  ∀ time longitudinal transverseY transverseZ, 0 <= time ->
    (readout.longitudinalMode transverseY transverseZ).KineticAt time longitudinal

/-- Original equation (5), retaining the three-dimensional charge integral. -/
def EquationFiveAt (readout : KineticFormulaReadout) : Prop :=
  ∀ time, 0 <= time ->
    Integrable (readout.distribution time) /\
      ((readout.waveNumber ^ 2 : Real) : Complex) * readout.potential time =
        ((4 * Real.pi * readout.particle.charge : Real) : Complex) *
          ∫ velocity : CartesianVelocity, readout.distribution time velocity

def SourceFormulaAt (readout : KineticFormulaReadout) : Prop :=
  readout.PhysicalDomainAt /\ readout.EquilibriumNormalizationAt /\
    readout.EquationFourAt /\ readout.EquationFiveAt

theorem source_equation_four_is_the_actual_spatial_fourier_equation
    (readout : KineticFormulaReadout) (source : readout.SourceFormulaAt)
    (time position longitudinal transverseY transverseZ : Real)
    (timeNonnegative : 0 <= time) :
    ElectrostaticKinetic.complexLinearizedResidual readout.particle
        (readout.longitudinalMode transverseY transverseZ).equilibrium
        (ElectrostaticKinetic.fourierDistribution readout.waveNumber
          (readout.longitudinalMode transverseY transverseZ).distribution)
        (ElectrostaticKinetic.fourierPotential readout.waveNumber readout.potential)
          time position longitudinal = 0 := by
  have kinetic := source.2.2.1 time longitudinal transverseY transverseZ timeNonnegative
  exact ((readout.longitudinalMode transverseY transverseZ)
    |>.kinetic_mode_iff_actual_linearized_equation time position longitudinal
      kinetic.2.2.2.1).2 kinetic.2.2.2.2

theorem source_equilibrium_is_neutralized_by_the_fixed_ion_charge
    (readout : KineticFormulaReadout) (source : readout.SourceFormulaAt) :
    -readout.particle.charge * readout.numberDensity +
      readout.particle.charge *
        (∫ velocity : CartesianVelocity, readout.equilibrium velocity) = 0 := by
  rw [source.2.1.2.2]
  ring

theorem source_equation_five_is_the_actual_spatial_poisson_equation
    (readout : KineticFormulaReadout) (source : readout.SourceFormulaAt)
    (time position : Real) (timeNonnegative : 0 <= time) :
    deriv (deriv (fun x => ElectrostaticKinetic.fourierPhase readout.waveNumber x *
      readout.potential time)) position =
        -((4 * Real.pi * readout.particle.charge : Real) : Complex) *
          (∫ velocity : CartesianVelocity,
            ElectrostaticKinetic.fourierPhase readout.waveNumber position *
              readout.distribution time velocity) :=
  (ElectrostaticKinetic.fourier_poisson_equation_iff readout.particle.charge
    readout.waveNumber position (readout.distribution time) (readout.potential time)).2
      (source.2.2.2 time timeNonnegative).2

/-- A source-domain witness with a genuine normalized three-dimensional
Maxwellian. The disturbance is zero, as allowed by arbitrary initial data. -/
def normalizedEquilibriumControl : KineticFormulaReadout where
  particle := ⟨-1, 2 * Real.pi⟩
  waveNumber := 1
  numberDensity := 1
  thermalEnergy := 1
  distribution := fun _ _ => 0
  potential := fun _ => 0

theorem normalized_equilibrium_is_product_gaussian :
    normalizedEquilibriumControl.equilibrium =
      fun velocity => ∏ i : Fin 3, Real.exp (-Real.pi * velocity i ^ 2) := by
  funext velocity
  have piNe : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  simp [equilibrium, normalizedEquilibriumControl, piNe, ← Real.exp_sum,
    ← Finset.mul_sum]
  ring

theorem normalized_maxwellian_control_realizes_source_equations :
    normalizedEquilibriumControl.SourceFormulaAt := by
  have gaussianIntegral : (∫ v : Real, Real.exp (-Real.pi * v ^ 2)) = 1 := by
    rw [integral_gaussian]
    simp [ne_of_gt Real.pi_pos]
  have gaussianIntegrable : Integrable (fun v : Real => Real.exp (-Real.pi * v ^ 2)) :=
    integrable_exp_neg_mul_sq Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [PhysicalDomainAt, normalizedEquilibriumControl,
      ElectrostaticKinetic.Species.Physical, Real.pi_pos]
  · refine ⟨?_, ?_, ?_⟩
    · rw [normalized_equilibrium_is_product_gaussian]
      exact Integrable.fintype_prod (fun _ : Fin 3 => gaussianIntegrable)
    · intro velocity
      rw [normalized_equilibrium_is_product_gaussian]
      exact Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)
    · rw [normalized_equilibrium_is_product_gaussian]
      change (∫ velocity : Fin 3 -> Real,
        ∏ i : Fin 3, Real.exp (-Real.pi * velocity i ^ 2)) = (1 : Real)
      calc
        _ = (∫ v : Real, Real.exp (-Real.pi * v ^ 2)) ^ Fintype.card (Fin 3) :=
          integral_fintype_prod_volume_eq_pow (ι := Fin 3)
            (fun v : Real => Real.exp (-Real.pi * v ^ 2))
        _ = 1 := by rw [gaussianIntegral]; norm_num
  · intro time longitudinal transverseY transverseZ _timeNonnegative
    refine ⟨?_, by norm_num [longitudinalMode, normalizedEquilibriumControl], ?_,
      differentiableAt_const _, ?_⟩
    · norm_num [ElectrostaticKinetic.Species.Physical, longitudinalMode,
        normalizedEquilibriumControl, Real.pi_pos]
    · dsimp [longitudinalMode, equilibrium, velocityVector, normalizedEquilibriumControl]
      simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.sum_univ_zero, add_zero]
      fun_prop
    · simp [ElectrostaticKinetic.FourierKineticMode.residual, longitudinalMode,
        normalizedEquilibriumControl]
  · intro time _timeNonnegative
    exact ⟨integrable_zero _ _ _, by simp [normalizedEquilibriumControl]⟩

theorem normalized_maxwellian_initial_marginal_is_entire :
    normalizedEquilibriumControl.EntireInitialMarginalAt := by
  refine ⟨fun _ => 0, ?_, fun _ => analyticAt_const, ?_⟩
  · intro longitudinal
    exact integrable_zero _ _ _
  · intro longitudinal
    simp [longitudinalDistribution, normalizedEquilibriumControl]

theorem entire_extension_needs_actual_initial_values :
    (normalizedEquilibriumControl.SourceFormulaAt /\
      ∀ parameter : Complex, AnalyticAt Complex (fun _ : Complex => (1 : Complex)) parameter) /\
    ¬normalizedEquilibriumControl.EntireInitialMarginalExtensionAt (fun _ => 1) := by
  refine ⟨⟨normalized_maxwellian_control_realizes_source_equations,
    fun _ => analyticAt_const⟩, ?_⟩
  intro extension
  have initialValue := extension.2.2 0
  norm_num [longitudinalDistribution, normalizedEquilibriumControl] at initialValue

theorem normalized_plasma_frequency_squared :
    normalizedEquilibriumControl.plasmaFrequency ^ 2 = 2 := by
  rw [plasma_frequency_squared _ (physical_domain_retains_equilibrium _
    normalized_maxwellian_control_realizes_source_equations.1)]
  norm_num [chargeDensityCoupling, normalizedEquilibriumControl]
  field_simp
  norm_num

theorem positive_scale_labels_do_not_calibrate_the_maxwellian :
    (normalizedEquilibriumControl.SourceFormulaAt /\ (0 : Real) < 1) /\
      ¬normalizedEquilibriumControl.PhysicalScaleValuesAt 1 1 := by
  refine ⟨⟨normalized_maxwellian_control_realizes_source_equations, by norm_num⟩, ?_⟩
  intro calibration
  have frequency := normalized_plasma_frequency_squared
  rw [← calibration.2.1] at frequency
  norm_num at frequency

end
end KineticFormulaReadout

namespace Wavelength

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology

/-- All wavelength limits vary the actual wave number at fixed Maxwellian
parameters. These are the printed estimates, not exact dispersion roots. -/
def longFrequencyEstimate (readout : KineticFormulaReadout) (waveNumber : Real) : Real :=
  readout.plasmaFrequency *
    (1 + (3 / 2 : Real) * readout.debyeLength ^ 2 * waveNumber ^ 2)

def longDecrementEstimate (readout : KineticFormulaReadout) (waveNumber : Real) : Real :=
  readout.plasmaFrequency * Real.sqrt (Real.pi / 8) *
    (1 / (waveNumber * readout.debyeLength) ^ 3) *
      Real.exp (-1 / (2 * (waveNumber * readout.debyeLength) ^ 2))

def longWaveFilter : Filter Real := nhdsWithin 0 (Set.Ioi 0)

/-- A precise suppression statement for the actual equation-(17) function.
Its technical limit calculation may remain an explicit mathematical input. -/
def LongWaveSuppressionAt (readout : KineticFormulaReadout) : Prop :=
  ∀ power : Nat, Tendsto (fun waveNumber =>
    longDecrementEstimate readout waveNumber / waveNumber ^ power) longWaveFilter (nhds 0)

def LongWaveSuppressionCalculationAt (readout : KineticFormulaReadout) : Prop :=
  readout.EquilibriumPhysicalAt -> LongWaveSuppressionAt readout

def LongWaveLimitsAt (readout : KineticFormulaReadout) : Prop :=
  Tendsto (longFrequencyEstimate readout) longWaveFilter (nhds readout.plasmaFrequency) /\
    Tendsto (longDecrementEstimate readout) longWaveFilter (nhds 0) /\
    Tendsto (fun waveNumber => longDecrementEstimate readout waveNumber /
      longFrequencyEstimate readout waveNumber) longWaveFilter (nhds 0) /\
    LongWaveSuppressionAt readout

theorem long_frequency_tends_to_plasma_frequency (readout : KineticFormulaReadout) :
    Tendsto (longFrequencyEstimate readout) longWaveFilter (nhds readout.plasmaFrequency) := by
  have continuous : Continuous (longFrequencyEstimate readout) := by
    unfold longFrequencyEstimate
    fun_prop
  have limit : Tendsto (longFrequencyEstimate readout) (nhds (0 : Real))
      (nhds (longFrequencyEstimate readout 0)) := continuous.continuousAt.tendsto
  have atZero : longFrequencyEstimate readout 0 = readout.plasmaFrequency := by
    simp [longFrequencyEstimate]
  simpa only [atZero] using limit.mono_left nhdsWithin_le_nhds

theorem long_wave_suppression_gives_small_relative_damping (readout : KineticFormulaReadout)
    (physical : readout.EquilibriumPhysicalAt) (suppression : LongWaveSuppressionAt readout) :
    LongWaveLimitsAt readout := by
  have frequency := long_frequency_tends_to_plasma_frequency readout
  have decrement : Tendsto (longDecrementEstimate readout) longWaveFilter (nhds 0) := by
    simpa only [pow_zero, div_one] using suppression 0
  have relative := decrement.div frequency (ne_of_gt (readout.plasma_scales_positive physical).1)
  exact ⟨frequency, decrement, by simpa only [zero_div] using relative, suppression⟩

def leadingFrequencyEstimate (readout : KineticFormulaReadout) : Real -> Real :=
  fun _ => readout.plasmaFrequency

/-- This context compares two retained frequency estimates. Its validity
domain is not a claim of empirical adequacy or exact Vlasov-field accuracy. -/
def frequencyApproximationContext (readout : KineticFormulaReadout) :
    PhysicsLogic.Paradigm.ScaleAndRegime.ApproximationContext
      (Real -> Real) (Set Real) Real Real Real where
  predictions :=
    { observableIn := fun waveNumber region => waveNumber ∈ region
      predicts := fun description waveNumber value => value = description waveNumber }
  validity :=
    { validAt := fun description region =>
        readout.EquilibriumPhysicalAt /\ region.Nonempty /\
          (description = leadingFrequencyEstimate readout ∨ description = longFrequencyEstimate readout) /\
          ∀ waveNumber ∈ region, 0 < waveNumber /\ waveNumber * readout.debyeLength < 1 }
  agreesWithin := fun accuracy approximate target =>
    0 <= accuracy /\ |approximate - target| <= accuracy * |target|

def frequencyComparisonCutoff (readout : KineticFormulaReadout) (accuracy : Real) : Real :=
  min (1 / readout.debyeLength) (Real.sqrt ((2 / 3 : Real) * accuracy) / readout.debyeLength)

theorem frequency_comparison_cutoff_is_positive_and_controls_correction
    (readout : KineticFormulaReadout) (physical : readout.EquilibriumPhysicalAt)
    (accuracy : Real) (positive : 0 < accuracy) :
    0 < frequencyComparisonCutoff readout accuracy /\
      frequencyComparisonCutoff readout accuracy * readout.debyeLength <= 1 /\
      (3 / 2 : Real) * (readout.debyeLength * frequencyComparisonCutoff readout accuracy) ^ 2 <= accuracy := by
  have lengthPositive := (readout.plasma_scales_positive physical).2.1
  have radicand : 0 < (2 / 3 : Real) * accuracy := mul_pos (by norm_num) positive
  have cutoffPositive : 0 < frequencyComparisonCutoff readout accuracy :=
    lt_min (div_pos (by norm_num) lengthPositive) (div_pos (Real.sqrt_pos.2 radicand) lengthPositive)
  have branch : frequencyComparisonCutoff readout accuracy * readout.debyeLength <= 1 :=
    (le_div_iff₀ lengthPositive).1 (min_le_left _ _)
  have correction : frequencyComparisonCutoff readout accuracy * readout.debyeLength <=
      Real.sqrt ((2 / 3 : Real) * accuracy) := (le_div_iff₀ lengthPositive).1 (min_le_right _ _)
  have square := (sq_le_sq₀ (mul_pos cutoffPositive lengthPositive).le
    (Real.sqrt_nonneg ((2 / 3 : Real) * accuracy))).2 correction
  rw [Real.sq_sqrt radicand.le] at square
  exact ⟨cutoffPositive, branch, by nlinarith only [square]⟩

theorem long_frequency_strictly_exceeds_leading (readout : KineticFormulaReadout)
    (physical : readout.EquilibriumPhysicalAt) (waveNumber : Real) (positive : 0 < waveNumber) :
    leadingFrequencyEstimate readout waveNumber < longFrequencyEstimate readout waveNumber := by
  have frequencyPositive := (readout.plasma_scales_positive physical).1
  have lengthPositive := (readout.plasma_scales_positive physical).2.1
  have correction : 0 < (3 / 2 : Real) * readout.debyeLength ^ 2 * waveNumber ^ 2 := by positivity
  simpa only [leadingFrequencyEstimate, longFrequencyEstimate, mul_one] using
    mul_lt_mul_of_pos_left (lt_add_of_pos_right (1 : Real) correction) frequencyPositive

theorem long_wave_frequency_estimates_realize_controlled_approximation
    (readout : KineticFormulaReadout) (physical : readout.EquilibriumPhysicalAt)
    (accuracy : Real) (positive : 0 < accuracy) :
    (frequencyApproximationContext readout).ControlledApproximation
      (longFrequencyEstimate readout) (leadingFrequencyEstimate readout)
      (Set.Ioo 0 (frequencyComparisonCutoff readout accuracy)) (fun waveNumber => 0 < waveNumber) accuracy := by
  have bounds := frequency_comparison_cutoff_is_positive_and_controls_correction readout physical accuracy positive
  have lengthPositive := (readout.plasma_scales_positive physical).2.1
  have frequencyPositive := (readout.plasma_scales_positive physical).1
  have halfInside : frequencyComparisonCutoff readout accuracy / 2 ∈
      Set.Ioo 0 (frequencyComparisonCutoff readout accuracy) := ⟨by linarith [bounds.1], by linarith [bounds.1]⟩
  have valid (description : Real -> Real)
      (selection : description = leadingFrequencyEstimate readout ∨ description = longFrequencyEstimate readout) :
      (frequencyApproximationContext readout).validity.validAt description
        (Set.Ioo 0 (frequencyComparisonCutoff readout accuracy)) := by
    refine ⟨physical, ⟨_, halfInside⟩, selection, ?_⟩
    intro waveNumber inside
    exact ⟨inside.1, (mul_lt_mul_of_pos_right inside.2 lengthPositive).trans_le bounds.2.1⟩
  refine ⟨valid _ (Or.inr rfl), valid _ (Or.inl rfl), ?_, ?_⟩
  · exact ⟨_, readout.plasmaFrequency, halfInside.1, halfInside, rfl⟩
  · intro waveNumber _positiveWave inside target prediction
    change waveNumber ∈ Set.Ioo 0 (frequencyComparisonCutoff readout accuracy) at inside
    change target = readout.plasmaFrequency at prediction
    subst target
    refine ⟨longFrequencyEstimate readout waveNumber, rfl, positive.le, ?_⟩
    have square := (sq_le_sq₀ (mul_pos lengthPositive inside.1).le
      (mul_pos lengthPositive bounds.1).le).2 (mul_le_mul_of_nonneg_left inside.2.le lengthPositive.le)
    have correction := (mul_le_mul_of_nonneg_left square (by norm_num : (0 : Real) <= 3 / 2)).trans bounds.2.2
    have difference : longFrequencyEstimate readout waveNumber - readout.plasmaFrequency =
        readout.plasmaFrequency * ((3 / 2 : Real) * (readout.debyeLength * waveNumber) ^ 2) := by
      unfold longFrequencyEstimate
      ring
    rw [difference, abs_of_nonneg (by positivity), abs_of_pos frequencyPositive]
    simpa only [mul_comm accuracy readout.plasmaFrequency] using
      mul_le_mul_of_nonneg_left correction frequencyPositive.le

theorem controlled_frequency_comparison_has_a_matched_prediction
    (readout : KineticFormulaReadout) (physical : readout.EquilibriumPhysicalAt)
    (accuracy : Real) (positive : 0 < accuracy) :
    ∃ waveNumber target approximate,
      0 < waveNumber /\ waveNumber < frequencyComparisonCutoff readout accuracy /\
      target = readout.plasmaFrequency /\ approximate = longFrequencyEstimate readout waveNumber /\
      |approximate - target| <= accuracy * |target| := by
  obtain ⟨waveNumber, target, approximate, selected, inside, targetPrediction, approximatePrediction, agreement⟩ :=
    PhysicsLogic.Paradigm.ScaleAndRegime.controlled_approximation_contains_matched_prediction
      (frequencyApproximationContext readout) _ _ _ _ _
      (long_wave_frequency_estimates_realize_controlled_approximation readout physical accuracy positive)
  exact ⟨waveNumber, target, approximate, selected, inside.2,
    targetPrediction, approximatePrediction, agreement.2⟩

theorem controlled_frequency_comparison_is_not_exact_agreement
    (readout : KineticFormulaReadout) (physical : readout.EquilibriumPhysicalAt)
    (accuracy : Real) (positive : 0 < accuracy) :
    (frequencyApproximationContext readout).ControlledApproximation
        (longFrequencyEstimate readout) (leadingFrequencyEstimate readout)
        (Set.Ioo 0 (frequencyComparisonCutoff readout accuracy)) (fun waveNumber => 0 < waveNumber) accuracy /\
      ¬(frequencyApproximationContext readout).predictions.SamePredictionsAt
        (longFrequencyEstimate readout) (leadingFrequencyEstimate readout)
        (Set.Ioo 0 (frequencyComparisonCutoff readout accuracy)) (fun waveNumber => 0 < waveNumber) := by
  refine ⟨long_wave_frequency_estimates_realize_controlled_approximation readout physical accuracy positive, ?_⟩
  intro agreement
  have cutoffPositive := (frequency_comparison_cutoff_is_positive_and_controls_correction
    readout physical accuracy positive).1
  have halfInside : frequencyComparisonCutoff readout accuracy / 2 ∈
      Set.Ioo 0 (frequencyComparisonCutoff readout accuracy) := ⟨by linarith, by linarith⟩
  have same : leadingFrequencyEstimate readout (frequencyComparisonCutoff readout accuracy / 2) =
      longFrequencyEstimate readout (frequencyComparisonCutoff readout accuracy / 2) :=
    (agreement _ halfInside.1 halfInside _).2 rfl
  exact (ne_of_lt (long_frequency_strictly_exceeds_leading readout physical _ halfInside.1)) same

def shortFrequencyEstimate (readout : KineticFormulaReadout) (xi : Real -> Real)
    (waveNumber : Real) : Real :=
  Real.pi * readout.thermalSpeed * waveNumber / xi waveNumber

def shortDecrementEstimate (readout : KineticFormulaReadout) (xi : Real -> Real)
    (waveNumber : Real) : Real :=
  readout.thermalSpeed * waveNumber * xi waveNumber

def ShortWaveXiEquationFamilyAt (readout : KineticFormulaReadout) (xi : Real -> Real) : Prop :=
  ∀ᶠ waveNumber in atTop, 1 < waveNumber * readout.debyeLength /\ 0 < xi waveNumber /\
    xi waveNumber * Real.exp (xi waveNumber ^ 2 / 2) =
      (waveNumber * readout.debyeLength) ^ 2 / Real.sqrt (2 * Real.pi)

/-- Explicit auxiliary-function analysis of equation (19). The coefficient
four refines the printed logarithmic scaling of this implicit approximate
equation; it is not a claim about exact dispersion roots. -/
def ShortWaveXiLimitsAt (readout : KineticFormulaReadout) (xi : Real -> Real) : Prop :=
  Tendsto xi atTop atTop /\
    Tendsto (fun waveNumber => waveNumber / xi waveNumber) atTop atTop /\
    Tendsto (fun waveNumber => xi waveNumber ^ 2 /
      Real.log (waveNumber * readout.debyeLength)) atTop (nhds 4)

def ShortWaveXiLimitCalculationAt (readout : KineticFormulaReadout) (xi : Real -> Real) : Prop :=
  readout.EquilibriumPhysicalAt -> ShortWaveXiEquationFamilyAt readout xi ->
    ShortWaveXiLimitsAt readout xi

def ShortWaveLimitsAt (readout : KineticFormulaReadout) (xi : Real -> Real) : Prop :=
  Tendsto (shortFrequencyEstimate readout xi) atTop atTop /\
    Tendsto (shortDecrementEstimate readout xi) atTop atTop /\
    Tendsto (fun waveNumber => shortFrequencyEstimate readout xi waveNumber / waveNumber)
      atTop (nhds 0) /\
    Tendsto (fun waveNumber => shortDecrementEstimate readout xi waveNumber / waveNumber)
      atTop atTop /\
    Tendsto (fun waveNumber => shortFrequencyEstimate readout xi waveNumber /
      shortDecrementEstimate readout xi waveNumber) atTop (nhds 0) /\
    (∀ᶠ waveNumber in atTop,
      shortFrequencyEstimate readout xi waveNumber < shortDecrementEstimate readout xi waveNumber) /\
    Tendsto (fun waveNumber => shortDecrementEstimate readout xi waveNumber /
      (shortFrequencyEstimate readout xi waveNumber * Real.log (waveNumber * readout.debyeLength)))
      atTop (nhds (4 / Real.pi))

theorem short_wave_rates_positive (readout : KineticFormulaReadout) (xi : Real -> Real)
    (physical : readout.EquilibriumPhysicalAt) (waveNumber : Real)
    (wavePositive : 0 < waveNumber) (xiPositive : 0 < xi waveNumber) :
    0 < shortFrequencyEstimate readout xi waveNumber /\
      0 < shortDecrementEstimate readout xi waveNumber := by
  have speed := (readout.plasma_scales_positive physical).2.2
  exact ⟨div_pos (mul_pos (mul_pos Real.pi_pos speed) wavePositive) xiPositive,
    mul_pos (mul_pos speed wavePositive) xiPositive⟩

theorem short_frequency_over_wave_number (readout : KineticFormulaReadout) (xi : Real -> Real)
    (waveNumber : Real) (nonzero : waveNumber ≠ 0) :
    shortFrequencyEstimate readout xi waveNumber / waveNumber =
      Real.pi * readout.thermalSpeed * (xi waveNumber)⁻¹ := by
  unfold shortFrequencyEstimate
  by_cases xiZero : xi waveNumber = 0
  · simp [xiZero]
  · field_simp

theorem short_decrement_over_wave_number (readout : KineticFormulaReadout) (xi : Real -> Real)
    (waveNumber : Real) (nonzero : waveNumber ≠ 0) :
    shortDecrementEstimate readout xi waveNumber / waveNumber =
      readout.thermalSpeed * xi waveNumber := by
  unfold shortDecrementEstimate
  field_simp

theorem short_frequency_over_decrement (readout : KineticFormulaReadout) (xi : Real -> Real)
    (physical : readout.EquilibriumPhysicalAt) (waveNumber : Real)
    (waveNonzero : waveNumber ≠ 0) (xiNonzero : xi waveNumber ≠ 0) :
    shortFrequencyEstimate readout xi waveNumber / shortDecrementEstimate readout xi waveNumber =
      Real.pi * ((xi waveNumber)⁻¹ * (xi waveNumber)⁻¹) := by
  have speedNonzero := ne_of_gt (readout.plasma_scales_positive physical).2.2
  unfold shortFrequencyEstimate shortDecrementEstimate
  field_simp

theorem short_decrement_over_frequency_logarithm (readout : KineticFormulaReadout)
    (xi : Real -> Real) (physical : readout.EquilibriumPhysicalAt) (waveNumber : Real)
    (waveNonzero : waveNumber ≠ 0) (xiNonzero : xi waveNumber ≠ 0) :
    shortDecrementEstimate readout xi waveNumber /
        (shortFrequencyEstimate readout xi waveNumber * Real.log (waveNumber * readout.debyeLength)) =
      (xi waveNumber ^ 2 / Real.log (waveNumber * readout.debyeLength)) / Real.pi := by
  have speedNonzero := ne_of_gt (readout.plasma_scales_positive physical).2.2
  unfold shortFrequencyEstimate shortDecrementEstimate
  by_cases logarithmZero : Real.log (waveNumber * readout.debyeLength) = 0
  · simp [logarithmZero]
  · field_simp

theorem short_wave_auxiliary_limits_give_observable_hierarchy (readout : KineticFormulaReadout)
    (xi : Real -> Real) (physical : readout.EquilibriumPhysicalAt)
    (auxiliary : ShortWaveXiLimitsAt readout xi) : ShortWaveLimitsAt readout xi := by
  have speed := (readout.plasma_scales_positive physical).2.2
  have xiInverse := tendsto_inv_atTop_zero.comp auxiliary.1
  have positive : ∀ᶠ waveNumber : Real in atTop, 0 < waveNumber /\ 0 < xi waveNumber :=
    (eventually_gt_atTop 0).and (auxiliary.1.eventually (eventually_gt_atTop 0))
  have frequency : Tendsto (shortFrequencyEstimate readout xi) atTop atTop := by
    unfold shortFrequencyEstimate
    simpa only [mul_div_assoc] using
      auxiliary.2.1.const_mul_atTop (mul_pos Real.pi_pos speed)
  have decrement : Tendsto (shortDecrementEstimate readout xi) atTop atTop := by
    unfold shortDecrementEstimate
    simpa only [id_eq, mul_assoc] using
      (tendsto_id.atTop_mul_atTop₀ auxiliary.1).const_mul_atTop speed
  have frequencyPerWave : Tendsto
      (fun waveNumber => shortFrequencyEstimate readout xi waveNumber / waveNumber) atTop (nhds 0) := by
    have limit : Tendsto (fun waveNumber =>
        Real.pi * readout.thermalSpeed * (xi waveNumber)⁻¹) atTop (nhds 0) := by
      simpa only [mul_zero] using xiInverse.const_mul (Real.pi * readout.thermalSpeed)
    apply limit.congr'
    filter_upwards [positive] with waveNumber h
    exact (short_frequency_over_wave_number readout xi waveNumber (ne_of_gt h.1)).symm
  have decrementPerWave : Tendsto
      (fun waveNumber => shortDecrementEstimate readout xi waveNumber / waveNumber) atTop atTop := by
    apply (auxiliary.1.const_mul_atTop speed).congr'
    filter_upwards [positive] with waveNumber h
    exact (short_decrement_over_wave_number readout xi waveNumber (ne_of_gt h.1)).symm
  have relative : Tendsto (fun waveNumber => shortFrequencyEstimate readout xi waveNumber /
      shortDecrementEstimate readout xi waveNumber) atTop (nhds 0) := by
    have limit : Tendsto (fun waveNumber =>
        Real.pi * ((xi waveNumber)⁻¹ * (xi waveNumber)⁻¹)) atTop (nhds 0) := by
      simpa only [mul_zero] using (xiInverse.mul xiInverse).const_mul Real.pi
    apply limit.congr'
    filter_upwards [positive] with waveNumber h
    exact (short_frequency_over_decrement readout xi physical waveNumber
      (ne_of_gt h.1) (ne_of_gt h.2)).symm
  have dominance : ∀ᶠ waveNumber in atTop,
      shortFrequencyEstimate readout xi waveNumber < shortDecrementEstimate readout xi waveNumber := by
    filter_upwards [positive, relative.eventually (gt_mem_nhds (by norm_num : (0 : Real) < 1))]
      with waveNumber h ratio
    exact (div_lt_one (short_wave_rates_positive readout xi physical waveNumber h.1 h.2).2).1 ratio
  have logarithmic : Tendsto (fun waveNumber => shortDecrementEstimate readout xi waveNumber /
      (shortFrequencyEstimate readout xi waveNumber * Real.log (waveNumber * readout.debyeLength)))
      atTop (nhds (4 / Real.pi)) := by
    apply (auxiliary.2.2.div_const Real.pi).congr'
    filter_upwards [positive] with waveNumber h
    exact (short_decrement_over_frequency_logarithm readout xi physical waveNumber
      (ne_of_gt h.1) (ne_of_gt h.2)).symm
  exact ⟨frequency, decrement, frequencyPerWave, decrementPerWave, relative, dominance, logarithmic⟩

/-- The p. 29 phase congruence does not distinguish the first odd phase from
higher odd phases. The nearest-root selection is an additional calculation. -/
def PhaseCongruenceAt (readout : KineticFormulaReadout) (frequency decrement waveNumber : Real) : Prop :=
  -Complex.exp (Complex.I *
    ((decrement * frequency / (readout.thermalSpeed ^ 2 * waveNumber ^ 2) : Real) : Complex)) = 1

def PrincipalPhaseAt (readout : KineticFormulaReadout) (frequency decrement waveNumber : Real) : Prop :=
  decrement * frequency = Real.pi * readout.thermalSpeed ^ 2 * waveNumber ^ 2

def oddPhaseValue (branch : Nat) : Real := (2 * (branch : Real) + 1) * Real.pi

def shortBranchFrequencyEstimate (readout : KineticFormulaReadout) (xi : Real -> Real)
    (branch : Nat) (waveNumber : Real) : Real :=
  (2 * (branch : Real) + 1) * shortFrequencyEstimate readout xi waveNumber

theorem every_odd_phase_satisfies_the_complex_congruence (branch : Nat) :
    -Complex.exp (Complex.I * (oddPhaseValue branch : Complex)) = 1 := by
  have split : Complex.I * (oddPhaseValue branch : Complex) =
      (branch : Complex) * (2 * (Real.pi : Complex) * Complex.I) + (Real.pi : Complex) * Complex.I := by
    dsimp [oddPhaseValue]
    push_cast
    ring
  rw [split, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I]
  simp

theorem principal_phase_has_first_phase_ratio (readout : KineticFormulaReadout)
    (physical : readout.EquilibriumPhysicalAt) (frequency decrement waveNumber : Real)
    (waveNonzero : waveNumber ≠ 0) (principal : PrincipalPhaseAt readout frequency decrement waveNumber) :
    decrement * frequency / (readout.thermalSpeed ^ 2 * waveNumber ^ 2) = Real.pi := by
  have speedNonzero := ne_of_gt (readout.plasma_scales_positive physical).2.2
  rw [principal]
  field_simp

theorem principal_phase_satisfies_the_congruence (readout : KineticFormulaReadout)
    (physical : readout.EquilibriumPhysicalAt) (frequency decrement waveNumber : Real)
    (waveNonzero : waveNumber ≠ 0) (principal : PrincipalPhaseAt readout frequency decrement waveNumber) :
    PhaseCongruenceAt readout frequency decrement waveNumber := by
  unfold PhaseCongruenceAt
  rw [principal_phase_has_first_phase_ratio readout physical frequency decrement waveNumber waveNonzero principal]
  simpa only [oddPhaseValue, Nat.cast_zero, mul_zero, zero_add, one_mul] using
    every_odd_phase_satisfies_the_complex_congruence 0

theorem short_branch_has_odd_phase_ratio (readout : KineticFormulaReadout) (xi : Real -> Real)
    (physical : readout.EquilibriumPhysicalAt) (branch : Nat) (waveNumber : Real)
    (waveNonzero : waveNumber ≠ 0) (xiNonzero : xi waveNumber ≠ 0) :
    shortDecrementEstimate readout xi waveNumber * shortBranchFrequencyEstimate readout xi branch waveNumber /
      (readout.thermalSpeed ^ 2 * waveNumber ^ 2) = oddPhaseValue branch := by
  have speedNonzero := ne_of_gt (readout.plasma_scales_positive physical).2.2
  unfold shortDecrementEstimate shortBranchFrequencyEstimate shortFrequencyEstimate oddPhaseValue
  field_simp

theorem every_short_wave_branch_satisfies_phase_congruence (readout : KineticFormulaReadout)
    (xi : Real -> Real) (physical : readout.EquilibriumPhysicalAt) (branch : Nat) (waveNumber : Real)
    (waveNonzero : waveNumber ≠ 0) (xiNonzero : xi waveNumber ≠ 0) :
    PhaseCongruenceAt readout (shortBranchFrequencyEstimate readout xi branch waveNumber)
      (shortDecrementEstimate readout xi waveNumber) waveNumber := by
  unfold PhaseCongruenceAt
  rw [short_branch_has_odd_phase_ratio readout xi physical branch waveNumber waveNonzero xiNonzero]
  exact every_odd_phase_satisfies_the_complex_congruence branch

theorem principal_phase_excludes_every_higher_odd_branch (readout : KineticFormulaReadout)
    (xi : Real -> Real) (physical : readout.EquilibriumPhysicalAt) (branch : Nat) (higher : branch ≠ 0)
    (waveNumber : Real) (waveNonzero : waveNumber ≠ 0) (xiNonzero : xi waveNumber ≠ 0) :
    ¬PrincipalPhaseAt readout (shortBranchFrequencyEstimate readout xi branch waveNumber)
      (shortDecrementEstimate readout xi waveNumber) waveNumber := by
  intro principal
  have first := principal_phase_has_first_phase_ratio readout physical _ _ waveNumber waveNonzero principal
  rw [short_branch_has_odd_phase_ratio readout xi physical branch waveNumber waveNonzero xiNonzero] at first
  have coefficient : 2 * (branch : Real) + 1 = 1 :=
    mul_right_cancel₀ (ne_of_gt Real.pi_pos) (by simpa only [one_mul] using first)
  have branchZero : (branch : Real) = 0 := by linarith
  exact higher (by exact_mod_cast branchZero)

theorem short_frequency_has_principal_phase (readout : KineticFormulaReadout) (xi : Real -> Real)
    (waveNumber : Real) (xiNonzero : xi waveNumber ≠ 0) :
    PrincipalPhaseAt readout (shortFrequencyEstimate readout xi waveNumber)
      (shortDecrementEstimate readout xi waveNumber) waveNumber := by
  unfold PrincipalPhaseAt shortFrequencyEstimate shortDecrementEstimate
  field_simp

theorem odd_branch_dominance_iff_auxiliary_large (readout : KineticFormulaReadout)
    (xi : Real -> Real) (physical : readout.EquilibriumPhysicalAt) (branch : Nat) (waveNumber : Real)
    (wavePositive : 0 < waveNumber) (xiPositive : 0 < xi waveNumber) :
    shortBranchFrequencyEstimate readout xi branch waveNumber < shortDecrementEstimate readout xi waveNumber ↔
      oddPhaseValue branch < xi waveNumber ^ 2 := by
  have productPositive := mul_pos (readout.plasma_scales_positive physical).2.2 wavePositive
  unfold shortBranchFrequencyEstimate shortFrequencyEstimate shortDecrementEstimate
  have regroup : (2 * (branch : Real) + 1) * (Real.pi * readout.thermalSpeed * waveNumber / xi waveNumber) =
      (readout.thermalSpeed * waveNumber) * (oddPhaseValue branch / xi waveNumber) := by
    unfold oddPhaseValue
    ring
  rw [regroup, mul_lt_mul_iff_right₀ productPositive, div_lt_iff₀ xiPositive]
  simp only [pow_two]

/-- Reparameterize the approximate modulus equation by a positive xi value.
This gives concrete finite-k controls without postulating a global inverse. -/
def waveNumberForXi (readout : KineticFormulaReadout) (value : Real) : Real :=
  Real.sqrt (Real.sqrt (2 * Real.pi) * value * Real.exp (value ^ 2 / 2)) / readout.debyeLength

theorem constructed_wave_number_retains_the_modulus_equation (readout : KineticFormulaReadout)
    (physical : readout.EquilibriumPhysicalAt) (value : Real) (positive : 0 < value) :
    0 < waveNumberForXi readout value /\
      value * Real.exp (value ^ 2 / 2) =
        (waveNumberForXi readout value * readout.debyeLength) ^ 2 / Real.sqrt (2 * Real.pi) := by
  have lengthPositive := (readout.plasma_scales_positive physical).2.1
  have factorPositive : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have radicand := mul_pos (mul_pos factorPositive positive) (Real.exp_pos (value ^ 2 / 2))
  have scaled : waveNumberForXi readout value * readout.debyeLength =
      Real.sqrt (Real.sqrt (2 * Real.pi) * value * Real.exp (value ^ 2 / 2)) :=
    div_mul_cancel₀ _ (ne_of_gt lengthPositive)
  refine ⟨div_pos (Real.sqrt_pos.2 radicand) lengthPositive, ?_⟩
  rw [scaled, Real.sq_sqrt radicand.le]
  field_simp

theorem constructed_wave_number_lies_above_debye_threshold (readout : KineticFormulaReadout)
    (physical : readout.EquilibriumPhysicalAt) (value : Real) (large : 1 <= value) :
    1 < waveNumberForXi readout value * readout.debyeLength := by
  have lengthPositive := (readout.plasma_scales_positive physical).2.1
  have factorGreater : 1 < Real.sqrt (2 * Real.pi) := (Real.lt_sqrt (by norm_num)).2 (by nlinarith [Real.pi_gt_three])
  have exponential : 1 <= Real.exp (value ^ 2 / 2) := Real.one_le_exp_iff.2 (by positivity)
  have productGreater : 1 < Real.sqrt (2 * Real.pi) * value * Real.exp (value ^ 2 / 2) := by
    have first : Real.sqrt (2 * Real.pi) <= Real.sqrt (2 * Real.pi) * value :=
      le_mul_of_one_le_right (Real.sqrt_nonneg _) large
    have second : Real.sqrt (2 * Real.pi) * value <=
        Real.sqrt (2 * Real.pi) * value * Real.exp (value ^ 2 / 2) :=
      le_mul_of_one_le_right (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) exponential
    exact factorGreater.trans_le (first.trans second)
  change 1 < (Real.sqrt (Real.sqrt (2 * Real.pi) * value * Real.exp (value ^ 2 / 2)) /
    readout.debyeLength) * readout.debyeLength
  rw [div_mul_cancel₀ _ (ne_of_gt lengthPositive)]
  exact (Real.lt_sqrt (by norm_num)).2 (by simpa only [one_pow] using productGreater)

/-- An algebraic extrapolation of the printed long-wave estimate. This
large-k limit is not asserted to approximate the physical damping rate. -/
theorem extrapolated_long_decrement_tends_to_zero (readout : KineticFormulaReadout)
    (physical : readout.EquilibriumPhysicalAt) :
    Tendsto (longDecrementEstimate readout) atTop (nhds 0) := by
  have lengthPositive := (readout.plasma_scales_positive physical).2.1
  have scaled : Tendsto (fun waveNumber : Real => waveNumber * readout.debyeLength) atTop atTop := by
    simpa only [mul_comm] using
      (tendsto_id : Tendsto (fun waveNumber : Real => waveNumber) atTop atTop).const_mul_atTop lengthPositive
  have inverse : Tendsto (fun waveNumber : Real => (waveNumber * readout.debyeLength)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp scaled
  have cubic : Tendsto (fun waveNumber : Real => 1 / (waveNumber * readout.debyeLength) ^ 3)
      atTop (nhds 0) := by
    simpa only [one_div, inv_pow, zero_pow (by decide : 3 ≠ 0)] using inverse.pow 3
  have exponentEquality : (fun waveNumber : Real => -1 / (2 * (waveNumber * readout.debyeLength) ^ 2)) =
      fun waveNumber => (-1 / 2 : Real) * ((waveNumber * readout.debyeLength)⁻¹) ^ 2 := by
    funext waveNumber
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have exponent : Tendsto (fun waveNumber : Real => -1 / (2 * (waveNumber * readout.debyeLength) ^ 2))
      atTop (nhds 0) := by
    rw [exponentEquality]
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using (inverse.pow 2).const_mul (-1 / 2 : Real)
  have exponential : Tendsto (fun waveNumber : Real => Real.exp (-1 / (2 * (waveNumber * readout.debyeLength) ^ 2)))
      atTop (nhds 1) := by
    simpa only [Real.exp_zero] using (Real.continuous_exp.tendsto (0 : Real)).comp exponent
  unfold longDecrementEstimate
  simpa only [mul_zero, zero_mul] using
    (cubic.const_mul (readout.plasmaFrequency * Real.sqrt (Real.pi / 8))).mul exponential

theorem extrapolated_small_relative_rate_does_not_select_the_long_wave_limit
    (readout : KineticFormulaReadout) (physical : readout.EquilibriumPhysicalAt) :
    Tendsto (fun waveNumber => longDecrementEstimate readout waveNumber / longFrequencyEstimate readout waveNumber)
        atTop (nhds 0) /\
      ¬Tendsto (fun waveNumber : Real => waveNumber * readout.debyeLength) atTop (nhds 0) := by
  have frequencyPositive := (readout.plasma_scales_positive physical).1
  have lengthPositive := (readout.plasma_scales_positive physical).2.1
  have frequencyBound (waveNumber : Real) : readout.plasmaFrequency <= longFrequencyEstimate readout waveNumber := by
    have correction : 0 <= (3 / 2 : Real) * readout.debyeLength ^ 2 * waveNumber ^ 2 := by positivity
    have factor : (1 : Real) <= 1 + (3 / 2 : Real) * readout.debyeLength ^ 2 * waveNumber ^ 2 :=
      le_add_of_nonneg_right correction
    simpa only [longFrequencyEstimate, mul_one] using
      mul_le_mul_of_nonneg_left factor frequencyPositive.le
  have decrementNonnegative : ∀ᶠ waveNumber : Real in atTop, 0 <= longDecrementEstimate readout waveNumber := by
    filter_upwards [eventually_gt_atTop (0 : Real)] with waveNumber positive
    unfold longDecrementEstimate
    positivity
  constructor
  · apply squeeze_zero'
      (decrementNonnegative.mono fun waveNumber nonnegative =>
        div_nonneg nonnegative (frequencyPositive.le.trans (frequencyBound waveNumber)))
      (decrementNonnegative.mono fun waveNumber nonnegative =>
        div_le_div_of_nonneg_left nonnegative frequencyPositive (frequencyBound waveNumber))
    simpa only [zero_div] using (extrapolated_long_decrement_tends_to_zero readout physical).div_const readout.plasmaFrequency
  · intro longWave
    have scaled : Tendsto (fun waveNumber : Real => waveNumber * readout.debyeLength) atTop atTop := by
      simpa only [mul_comm] using
        (tendsto_id : Tendsto (fun waveNumber : Real => waveNumber) atTop atTop).const_mul_atTop lengthPositive
    obtain ⟨waveNumber, large, small⟩ := ((scaled.eventually (eventually_gt_atTop 1)).and
      (longWave.eventually (gt_mem_nhds (by norm_num : (0 : Real) < 1)))).exists
    linarith

namespace Controls

open KineticFormulaReadout

def finiteShortXi : Real -> Real := fun _ => 1

def finiteShortWaveNumber : Real := waveNumberForXi normalizedEquilibriumControl 1

def PhysicalFiniteShortWavePointAt : Prop :=
  normalizedEquilibriumControl.SourceFormulaAt /\ 0 < finiteShortWaveNumber /\
    1 < finiteShortWaveNumber * normalizedEquilibriumControl.debyeLength /\
    Real.exp (1 / 2 : Real) = (finiteShortWaveNumber * normalizedEquilibriumControl.debyeLength) ^ 2 /
      Real.sqrt (2 * Real.pi) /\
    PrincipalPhaseAt normalizedEquilibriumControl
      (shortFrequencyEstimate normalizedEquilibriumControl finiteShortXi finiteShortWaveNumber)
      (shortDecrementEstimate normalizedEquilibriumControl finiteShortXi finiteShortWaveNumber) finiteShortWaveNumber

theorem coarse_short_wave_point_does_not_have_decrement_dominance :
    PhysicalFiniteShortWavePointAt /\
      ¬(shortFrequencyEstimate normalizedEquilibriumControl finiteShortXi finiteShortWaveNumber <
        shortDecrementEstimate normalizedEquilibriumControl finiteShortXi finiteShortWaveNumber) := by
  have physical := normalizedEquilibriumControl.physical_domain_retains_equilibrium
    normalized_maxwellian_control_realizes_source_equations.1
  have constructed := constructed_wave_number_retains_the_modulus_equation
    normalizedEquilibriumControl physical 1 (by norm_num)
  refine ⟨⟨normalized_maxwellian_control_realizes_source_equations, constructed.1,
    constructed_wave_number_lies_above_debye_threshold _ physical 1 (by norm_num),
    by simpa only [finiteShortWaveNumber, one_pow, one_mul] using constructed.2,
    short_frequency_has_principal_phase _ _ _ (by norm_num [finiteShortXi])⟩, ?_⟩
  intro dominance
  have branchDominance : shortBranchFrequencyEstimate normalizedEquilibriumControl finiteShortXi 0 finiteShortWaveNumber <
      shortDecrementEstimate normalizedEquilibriumControl finiteShortXi finiteShortWaveNumber := by
    simpa only [shortBranchFrequencyEstimate, Nat.cast_zero, mul_zero, zero_add, one_mul] using dominance
  have comparison := (odd_branch_dominance_iff_auxiliary_large normalizedEquilibriumControl finiteShortXi
    physical 0 finiteShortWaveNumber constructed.1 (by norm_num [finiteShortXi])).1 branchDominance
  norm_num [oddPhaseValue, finiteShortXi] at comparison
  linarith [Real.pi_gt_three]

def higherPhaseXi : Real -> Real := fun _ => 10

def higherPhaseWaveNumber : Real := waveNumberForXi normalizedEquilibriumControl 10

def PhysicalHigherPhaseControlAt : Prop :=
  normalizedEquilibriumControl.SourceFormulaAt /\ 0 < higherPhaseWaveNumber /\
    1 < higherPhaseWaveNumber * normalizedEquilibriumControl.debyeLength /\
    10 * Real.exp (50 : Real) = (higherPhaseWaveNumber * normalizedEquilibriumControl.debyeLength) ^ 2 /
      Real.sqrt (2 * Real.pi) /\
    PhaseCongruenceAt normalizedEquilibriumControl
      (shortBranchFrequencyEstimate normalizedEquilibriumControl higherPhaseXi 1 higherPhaseWaveNumber)
      (shortDecrementEstimate normalizedEquilibriumControl higherPhaseXi higherPhaseWaveNumber) higherPhaseWaveNumber /\
    shortBranchFrequencyEstimate normalizedEquilibriumControl higherPhaseXi 1 higherPhaseWaveNumber <
      shortDecrementEstimate normalizedEquilibriumControl higherPhaseXi higherPhaseWaveNumber

theorem physical_higher_phase_does_not_select_the_principal_branch :
    PhysicalHigherPhaseControlAt /\
      ¬PrincipalPhaseAt normalizedEquilibriumControl
        (shortBranchFrequencyEstimate normalizedEquilibriumControl higherPhaseXi 1 higherPhaseWaveNumber)
        (shortDecrementEstimate normalizedEquilibriumControl higherPhaseXi higherPhaseWaveNumber) higherPhaseWaveNumber := by
  have physical := normalizedEquilibriumControl.physical_domain_retains_equilibrium
    normalized_maxwellian_control_realizes_source_equations.1
  have constructed := constructed_wave_number_retains_the_modulus_equation
    normalizedEquilibriumControl physical 10 (by norm_num)
  refine ⟨⟨normalized_maxwellian_control_realizes_source_equations, constructed.1,
    constructed_wave_number_lies_above_debye_threshold _ physical 10 (by norm_num),
    by norm_num [higherPhaseWaveNumber] at constructed ⊢; exact constructed.2,
    every_short_wave_branch_satisfies_phase_congruence _ _ physical 1 higherPhaseWaveNumber
      (ne_of_gt constructed.1) (by norm_num [higherPhaseXi]), ?_⟩,
    principal_phase_excludes_every_higher_odd_branch _ _ physical 1 (by decide) higherPhaseWaveNumber
      (ne_of_gt constructed.1) (by norm_num [higherPhaseXi])⟩
  apply (odd_branch_dominance_iff_auxiliary_large _ _ physical 1 higherPhaseWaveNumber
    constructed.1 (by norm_num [higherPhaseXi])).2
  norm_num [oddPhaseValue, higherPhaseXi]
  linarith [Real.pi_lt_four]

def PhysicalFrequencyComparisonAt : Prop :=
  normalizedEquilibriumControl.SourceFormulaAt /\
    (frequencyApproximationContext normalizedEquilibriumControl).ControlledApproximation
      (longFrequencyEstimate normalizedEquilibriumControl) (leadingFrequencyEstimate normalizedEquilibriumControl)
      (Set.Ioo 0 (frequencyComparisonCutoff normalizedEquilibriumControl 1)) (fun waveNumber => 0 < waveNumber) 1

def ExactFrequencyComparisonAt : Prop :=
  (frequencyApproximationContext normalizedEquilibriumControl).predictions.SamePredictionsAt
    (longFrequencyEstimate normalizedEquilibriumControl) (leadingFrequencyEstimate normalizedEquilibriumControl)
    (Set.Ioo 0 (frequencyComparisonCutoff normalizedEquilibriumControl 1)) (fun waveNumber => 0 < waveNumber)

theorem physical_frequency_approximation_does_not_give_exact_agreement :
    PhysicalFrequencyComparisonAt /\ ¬ExactFrequencyComparisonAt := by
  have physical := normalizedEquilibriumControl.physical_domain_retains_equilibrium
    normalized_maxwellian_control_realizes_source_equations.1
  have comparison := controlled_frequency_comparison_is_not_exact_agreement
    normalizedEquilibriumControl physical 1 (by norm_num)
  exact ⟨⟨normalized_maxwellian_control_realizes_source_equations, comparison.1⟩, comparison.2⟩

def growingFrequency (waveNumber : Real) : Real := 2 * normalizedEquilibriumControl.thermalSpeed * waveNumber

def growingDecrement (waveNumber : Real) : Real := normalizedEquilibriumControl.thermalSpeed * waveNumber

def PhysicalGrowingRatesAt : Prop :=
  normalizedEquilibriumControl.SourceFormulaAt /\
    Tendsto growingFrequency atTop atTop /\ Tendsto growingDecrement atTop atTop

theorem unbounded_rate_growth_does_not_give_eventual_decrement_dominance :
    PhysicalGrowingRatesAt /\ ¬(∀ᶠ waveNumber in atTop, growingFrequency waveNumber < growingDecrement waveNumber) := by
  have physical := normalizedEquilibriumControl.physical_domain_retains_equilibrium
    normalized_maxwellian_control_realizes_source_equations.1
  have speed := (normalizedEquilibriumControl.plasma_scales_positive physical).2.2
  refine ⟨⟨normalized_maxwellian_control_realizes_source_equations,
    (tendsto_id : Tendsto (fun waveNumber : Real => waveNumber) atTop atTop).const_mul_atTop (mul_pos (by norm_num) speed),
    (tendsto_id : Tendsto (fun waveNumber : Real => waveNumber) atTop atTop).const_mul_atTop speed⟩, ?_⟩
  intro dominance
  obtain ⟨waveNumber, positive, dominance⟩ := ((eventually_gt_atTop (0 : Real)).and dominance).exists
  have product := mul_pos speed positive
  dsimp [growingFrequency, growingDecrement] at dominance
  linarith

def PhysicalExtrapolatedSmallRelativeRateAt : Prop :=
  normalizedEquilibriumControl.SourceFormulaAt /\
    Tendsto (fun waveNumber => longDecrementEstimate normalizedEquilibriumControl waveNumber /
      longFrequencyEstimate normalizedEquilibriumControl waveNumber) atTop (nhds 0)

theorem small_extrapolated_relative_damping_does_not_select_long_wavelengths :
    PhysicalExtrapolatedSmallRelativeRateAt /\
      ¬Tendsto (fun waveNumber : Real => waveNumber * normalizedEquilibriumControl.debyeLength) atTop (nhds 0) := by
  have physical := normalizedEquilibriumControl.physical_domain_retains_equilibrium
    normalized_maxwellian_control_realizes_source_equations.1
  have separation := extrapolated_small_relative_rate_does_not_select_the_long_wave_limit
    normalizedEquilibriumControl physical
  exact ⟨⟨normalized_maxwellian_control_realizes_source_equations, separation.1⟩, separation.2⟩

end Controls

end
end Wavelength

namespace LateTime

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology

/-- A contour estimate with an explicit positive decay rate. This upper bound
alone does not assert that the rate is optimal or that the field is nonzero. -/
def ExponentialEnvelope (signal : Real -> Complex) (decrement : Real) : Prop :=
  0 < decrement /\ ∃ bound : Real, 0 <= bound /\
    ∀ᶠ time in atTop, ‖signal time‖ <= bound * Real.exp (-decrement * time)

theorem exponential_envelope_tends_to_zero
    {signal : Real -> Complex} {decrement : Real}
    (estimate : ExponentialEnvelope signal decrement) :
    Tendsto signal atTop (nhds 0) := by
  rcases estimate with ⟨positive, bound, _boundNonnegative, estimate⟩
  have scaled : Tendsto (fun time : Real => decrement * time) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos positive).2 tendsto_id
  have decay := Real.tendsto_exp_neg_atTop_nhds_zero.comp scaled
  exact squeeze_zero_norm' estimate (by simpa [neg_mul] using decay.const_mul bound)

theorem exponential_envelope_const_mul
    {signal : Real -> Complex} {decrement : Real}
    (estimate : ExponentialEnvelope signal decrement) (factor : Complex) :
    ExponentialEnvelope (fun time => factor * signal time) decrement := by
  rcases estimate with ⟨positive, bound, boundNonnegative, estimate⟩
  refine ⟨positive, ‖factor‖ * bound, mul_nonneg (norm_nonneg _) boundNonnegative, ?_⟩
  exact estimate.mono fun time h => by
    simpa [norm_mul, mul_assoc] using mul_le_mul_of_nonneg_left h (norm_nonneg factor)

/-- A normalized estimated mode, not the selected kinetic solution. Equations
(16)-(20) specify its approximate rates but do not bound its field error. -/
def dampedMode (frequency decrement time : Real) : Complex :=
  (Real.exp (-decrement * time) : Complex) *
    ElectrostaticKinetic.fourierPhase (-frequency) time

theorem damped_mode_norm (frequency decrement time : Real) :
    ‖dampedMode frequency decrement time‖ = Real.exp (-decrement * time) := by
  simp only [dampedMode, norm_mul, ElectrostaticKinetic.fourier_phase_norm,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_one]

theorem damped_mode_has_envelope (frequency decrement : Real) (positive : 0 < decrement) :
    ExponentialEnvelope (dampedMode frequency decrement) decrement := by
  refine ⟨positive, 1, by norm_num, Eventually.of_forall fun time => ?_⟩
  rw [damped_mode_norm, one_mul]

theorem exponential_envelope_add {left right : Real -> Complex} {decrement : Real}
    (leftEstimate : ExponentialEnvelope left decrement)
    (rightEstimate : ExponentialEnvelope right decrement) :
    ExponentialEnvelope (fun time => left time + right time) decrement := by
  rcases leftEstimate with ⟨positive, leftBound, leftNonnegative, leftEstimate⟩
  rcases rightEstimate with ⟨_positive, rightBound, rightNonnegative, rightEstimate⟩
  refine ⟨positive, leftBound + rightBound, add_nonneg leftNonnegative rightNonnegative, ?_⟩
  filter_upwards [leftEstimate, rightEstimate] with time leftEstimate rightEstimate
  exact (norm_add_le _ _).trans (by
    simpa only [add_mul] using add_le_add leftEstimate rightEstimate)

/-- A bound for the estimated mode transfers only with a separate bound for
the actual signal minus that mode. This is not supplied by a rate formula. -/
theorem estimated_mode_error_yields_envelope (frequency decrement : Real)
    (coefficient : Complex) (signal : Real -> Complex)
    (error : ExponentialEnvelope (fun time =>
      signal time - coefficient * dampedMode frequency decrement time) decrement) :
    ExponentialEnvelope signal decrement := by
  have estimate := exponential_envelope_const_mul
    (damped_mode_has_envelope frequency decrement error.1) coefficient
  have combined := exponential_envelope_add estimate error
  convert combined using 1
  ext time
  ring

def logarithmicDecayRate (signal : Real -> Complex) : Real :=
  -deriv (fun time => Real.log ‖signal time‖) 0

theorem damped_mode_logarithmic_decay_rate (frequency decrement : Real) :
    logarithmicDecayRate (dampedMode frequency decrement) = decrement := by
  unfold logarithmicDecayRate
  have logarithm : (fun time => Real.log ‖dampedMode frequency decrement time‖) =
      fun time => -decrement * time := by
    funext time
    rw [damped_mode_norm, Real.log_exp]
  have derivative : HasDerivAt (fun time : Real => -decrement * time) (-decrement) 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : Real)).const_mul (-decrement)
  rw [logarithm, derivative.deriv, neg_neg]

/-- Even an arbitrarily small rate error can invalidate an eventual envelope
at the estimated rate. Both functions here are actual smooth damped modes. -/
theorem slower_mode_has_no_faster_envelope (frequency decrement estimatedDecrement : Real)
    (faster : decrement < estimatedDecrement) :
    ¬ExponentialEnvelope (dampedMode frequency decrement) estimatedDecrement := by
  rintro ⟨_positive, bound, _nonnegative, estimate⟩
  have growth : Tendsto (fun time : Real => Real.exp ((estimatedDecrement - decrement) * time))
      atTop atTop := Real.tendsto_exp_atTop.comp
    ((tendsto_const_mul_atTop_of_pos (sub_pos.mpr faster)).2 tendsto_id)
  obtain ⟨time, large, estimate⟩ :=
    ((growth.eventually (eventually_gt_atTop bound)).and estimate).exists
  rw [damped_mode_norm] at estimate
  have scaled := mul_le_mul_of_nonneg_right estimate (Real.exp_pos (estimatedDecrement * time)).le
  have left : Real.exp (-decrement * time) * Real.exp (estimatedDecrement * time) =
      Real.exp ((estimatedDecrement - decrement) * time) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have right : bound * Real.exp (-estimatedDecrement * time) *
      Real.exp (estimatedDecrement * time) = bound := by
    rw [mul_assoc, ← Real.exp_add]
    have cancellation : -estimatedDecrement * time + estimatedDecrement * time = 0 := by ring
    rw [cancellation, Real.exp_zero, mul_one]
  rw [left, right] at scaled
  exact (not_le_of_gt large) scaled

theorem arbitrarily_close_decay_rates_do_not_supply_an_exact_envelope
    (error : Real) (positive : 0 < error) :
    (ExponentialEnvelope (dampedMode 1 1) 1 /\
      ExponentialEnvelope (dampedMode 1 (1 + error)) (1 + error) /\
      |logarithmicDecayRate (dampedMode 1 (1 + error)) -
        logarithmicDecayRate (dampedMode 1 1)| = error) /\
    ¬ExponentialEnvelope (dampedMode 1 1) (1 + error) := by
  refine ⟨⟨damped_mode_has_envelope 1 1 (by norm_num),
    damped_mode_has_envelope 1 (1 + error) (by linarith), ?_⟩,
    slower_mode_has_no_faster_envelope 1 1 (1 + error) (by linarith)⟩
  rw [damped_mode_logarithmic_decay_rate, damped_mode_logarithmic_decay_rate]
  simpa only [add_sub_cancel_left] using abs_of_pos positive

/-- The p. 29 remainder tends to zero. At zero frequency the leading term is
constant; nonzero coefficient means persistence, not necessarily oscillation. -/
def AsymptoticPhase (signal : Real -> Complex) (frequency : Real)
    (coefficient : Complex) : Prop :=
  Tendsto (fun time => signal time -
    ElectrostaticKinetic.fourierPhase (-frequency) time * coefficient) atTop (nhds 0)

theorem asymptotic_phase_norm_tends_to_coefficient
    {signal : Real -> Complex} {frequency : Real} {coefficient : Complex}
    (asymptotic : AsymptoticPhase signal frequency coefficient) :
    Tendsto (fun time => ‖signal time‖) atTop (nhds ‖coefficient‖) := by
  have remainder : Tendsto (fun time => signal time -
      ElectrostaticKinetic.fourierPhase (-frequency) time * coefficient)
      atTop (nhds (0 : Complex)) := asymptotic
  have normRemainder : Tendsto (fun time => ‖signal time -
      ElectrostaticKinetic.fourierPhase (-frequency) time * coefficient‖)
      atTop (nhds (0 : Real)) := by simpa only [norm_zero] using remainder.norm
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero (fun _ => dist_nonneg) (fun time => ?_)
    normRemainder
  simpa [Real.dist_eq, norm_mul, ElectrostaticKinetic.fourier_phase_norm] using
    abs_norm_sub_norm_le (signal time)
      (ElectrostaticKinetic.fourierPhase (-frequency) time * coefficient)

theorem nonzero_asymptotic_coefficient_prevents_decay
    {signal : Real -> Complex} {frequency : Real} {coefficient : Complex}
    (asymptotic : AsymptoticPhase signal frequency coefficient)
    (nonzero : coefficient ≠ 0) : ¬Tendsto signal atTop (nhds 0) := by
  intro decay
  have normDecay : Tendsto (fun time => ‖signal time‖) atTop (nhds (0 : Real)) := by
    simpa only [norm_zero] using decay.norm
  have equality : ‖coefficient‖ = 0 := tendsto_nhds_unique
    (asymptotic_phase_norm_tends_to_coefficient asymptotic) normDecay
  exact nonzero (norm_eq_zero.mp equality)

theorem zero_asymptotic_coefficient_gives_decay
    {signal : Real -> Complex} {frequency : Real}
    (asymptotic : AsymptoticPhase signal frequency 0) :
    Tendsto signal atTop (nhds 0) := by
  simpa [AsymptoticPhase] using asymptotic

theorem zero_frequency_leading_phase_is_constant (coefficient : Complex) (time : Real) :
    ElectrostaticKinetic.fourierPhase (-(0 : Real)) time * coefficient = coefficient := by
  simp [ElectrostaticKinetic.fourierPhase]

end
end LateTime

namespace LateTimeControls

noncomputable section
open KineticFormulaReadout

theorem zero_disturbance_numerator_vanishes :
    normalizedEquilibriumControl.longitudinalNumerator (fun _ => 0) 1 = fun _ => 0 := by
  funext parameter
  simp [longitudinalNumerator, longitudinalDistribution, normalizedEquilibriumControl]

/-- A normalized positive Maxwellian is present, but its perturbation is zero.
The candidate denominator still vanishes at p = -i for k = u = 1. -/
def PhysicalCancelledCandidateAt : Prop :=
  normalizedEquilibriumControl.SourceFormulaAt /\
    normalizedEquilibriumControl.longitudinalPole 1 = -Complex.I /\
    (normalizedEquilibriumControl.longitudinalPole 1).re = 0 /\
    normalizedEquilibriumControl.longitudinalPole 1 + Complex.I = 0 /\
    AnalyticAt Complex (normalizedEquilibriumControl.longitudinalNumerator (fun _ => 0) 1)
      (normalizedEquilibriumControl.longitudinalPole 1)

theorem zero_disturbance_retains_the_physical_candidate : PhysicalCancelledCandidateAt := by
  refine ⟨normalized_maxwellian_control_realizes_source_equations,
    by simp [longitudinalPole, normalizedEquilibriumControl],
    by simp [longitudinalPole, normalizedEquilibriumControl],
    by simp [longitudinalPole, normalizedEquilibriumControl], ?_⟩
  rw [zero_disturbance_numerator_vanishes]
  exact analyticAt_const

theorem zero_disturbance_has_zero_residue :
    normalizedEquilibriumControl.longitudinalResidue (fun _ => 0) 1 = 0 := by
  simp [longitudinalResidue, longitudinalNumerator, longitudinalDistribution,
    normalizedEquilibriumControl]

theorem zero_disturbance_marginal_decays :
    Filter.Tendsto (fun time => normalizedEquilibriumControl.longitudinalDistribution time 1)
      Filter.atTop (nhds 0) := by
  simp [longitudinalDistribution, normalizedEquilibriumControl]

theorem denominator_zero_does_not_establish_an_uncancelled_residue :
    PhysicalCancelledCandidateAt /\
      ¬(normalizedEquilibriumControl.longitudinalResidue (fun _ => 0) 1 ≠ 0) :=
  ⟨zero_disturbance_retains_the_physical_candidate, fun nonzero =>
    nonzero zero_disturbance_has_zero_residue⟩

theorem denominator_zero_does_not_establish_marginal_nondecay :
    PhysicalCancelledCandidateAt /\
      ¬(¬Filter.Tendsto (fun time => normalizedEquilibriumControl.longitudinalDistribution time 1)
        Filter.atTop (nhds 0)) :=
  ⟨zero_disturbance_retains_the_physical_candidate, fun nondecay =>
    nondecay zero_disturbance_marginal_decays⟩

end
end LateTimeControls

/-!
Value-level content of Landau's original equations (6)-(10). The readout
separates the one-sided transform, inverse contour integral, velocity-space
integral, reduced longitudinal integral, initial datum, equilibrium
derivative, transformed distribution, and transformed potential. Time and
velocity integrations are actual Lebesgue integrals, and the inverse uses
finite vertical contours and their limit. Exact integration-by-parts,
inversion, and transverse-reduction outputs remain explicit analytic inputs.
-/
namespace OperationalIntegrals

noncomputable section

open MeasureTheory Set Filter

def laplaceIntegrand (signal : Real -> Complex) (parameter : Complex)
    (time : Real) : Complex := signal time * Complex.exp (-parameter * time)

def LaplaceExistsAt (signal : Real -> Complex) (parameter : Complex) : Prop :=
  IntegrableOn (laplaceIntegrand signal parameter) (Ici 0)

def laplaceValue (signal : Real -> Complex) (parameter : Complex) : Complex :=
  ∫ time in Ici (0 : Real), laplaceIntegrand signal parameter time

theorem laplace_integrability_depends_only_on_the_future
    (left right : Real -> Complex) (agree : ∀ time, 0 <= time -> left time = right time)
    (parameter : Complex) : LaplaceExistsAt left parameter ↔ LaplaceExistsAt right parameter := by
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ici] with time future
  simp only [laplaceIntegrand, agree time future]

theorem actual_laplace_values_depend_only_on_the_future
    (left right : Real -> Complex) (agree : ∀ time, 0 <= time -> left time = right time)
    (parameter : Complex) : laplaceValue left parameter = laplaceValue right parameter := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with time future
  simp only [laplaceIntegrand, agree time future]

theorem constant_amplitudes_preserve_laplace_integrability
    (signal : Real -> Complex) (parameter amplitude : Complex)
    (defined : LaplaceExistsAt signal parameter) :
    LaplaceExistsAt (fun time => amplitude * signal time) parameter := by
  change Integrable (fun time : Real => amplitude * signal time * Complex.exp (-parameter * time))
    (volume.restrict (Ici 0))
  have integrable : Integrable (fun time : Real => signal time * Complex.exp (-parameter * time))
      (volume.restrict (Ici 0)) := defined
  simpa only [mul_assoc] using integrable.const_mul amplitude

theorem actual_laplace_values_respect_constant_amplitudes
    (signal : Real -> Complex) (parameter amplitude : Complex) :
    laplaceValue (fun time => amplitude * signal time) parameter = amplitude * laplaceValue signal parameter := by
  simp only [laplaceValue, laplaceIntegrand, mul_assoc]
  exact integral_const_mul amplitude _

def verticalContourIntegral (sigma radius : Real) (integrand : Complex -> Complex) : Complex :=
  ∫ coordinate in -radius..radius,
    integrand ((sigma : Complex) + Complex.I * coordinate) * Complex.I

def bromwichApproximation (transform : Complex -> Complex)
    (sigma time radius : Real) : Complex :=
  1 / (2 * (Real.pi : Complex) * Complex.I) *
    verticalContourIntegral sigma radius (fun parameter =>
      transform parameter * Complex.exp (parameter * time))

def FiniteContourIntegrableAt (transform : Complex -> Complex)
    (sigma time : Real) : Prop :=
  ∀ radius : Real, 0 < radius -> IntervalIntegrable
    (fun coordinate : Real =>
      transform ((sigma : Complex) + Complex.I * coordinate) *
        Complex.exp (((sigma : Complex) + Complex.I * coordinate) * time) * Complex.I)
    volume (-radius) radius

def PositiveTimeInversionAt (signal : Real -> Complex)
    (transform : Complex -> Complex) (sigma : Real) : Prop :=
  0 < sigma ∧ ∀ time, 0 < time ->
    FiniteContourIntegrableAt transform sigma time ∧
      Tendsto (bromwichApproximation transform sigma time) atTop (nhds (signal time))

/-- A fixed-velocity free-streaming phase. The following domain and inversion
controls are transform diagnostics, not full Maxwellian/Poisson solutions. -/
def ballisticPhase (frequency time : Real) : Complex :=
  Complex.exp (-Complex.I * (frequency : Complex) * time)

theorem ballistic_integrand_is_a_single_exponential
    (frequency : Real) (parameter : Complex) (time : Real) :
    laplaceIntegrand (ballisticPhase frequency) parameter time =
      Complex.exp ((-parameter - Complex.I * (frequency : Complex)) * time) := by
  unfold laplaceIntegrand ballisticPhase
  rw [← Complex.exp_add]
  congr 1
  ring

theorem ballistic_laplace_exists_on_the_right
    (frequency : Real) (parameter : Complex) (right : 0 < parameter.re) :
    LaplaceExistsAt (ballisticPhase frequency) parameter := by
  have decay : (-parameter - Complex.I * (frequency : Complex)).re < 0 := by
    simpa using (neg_neg_of_pos right)
  change IntegrableOn (fun time => laplaceIntegrand (ballisticPhase frequency) parameter time) (Ici 0)
  simp_rw [ballistic_integrand_is_a_single_exponential]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_complex_Ioi decay 0

theorem ballistic_laplace_is_the_actual_resolvent
    (frequency : Real) (parameter : Complex) (right : 0 < parameter.re) :
    laplaceValue (ballisticPhase frequency) parameter =
      1 / (parameter + Complex.I * (frequency : Complex)) := by
  have decay : (-parameter - Complex.I * (frequency : Complex)).re < 0 := by
    simpa using (neg_neg_of_pos right)
  unfold laplaceValue
  simp_rw [ballistic_integrand_is_a_single_exponential]
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_complex_Ioi decay]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show -parameter - Complex.I * (frequency : Complex) =
    -(parameter + Complex.I * (frequency : Complex)) by ring]
  exact neg_div_neg_eq _ _

theorem inverse_resolvent_decomposes_on_the_vertical_line (coordinate : Real) :
    (1 : Complex) / (1 + Complex.I * coordinate) =
      ((1 / (1 + coordinate ^ 2) : Real) : Complex) -
        ((coordinate / (1 + coordinate ^ 2) : Real) : Complex) * Complex.I := by
  apply Complex.ext <;>
    simp [Complex.div_re, Complex.div_im, Complex.normSq_apply, pow_two]
  field_simp

theorem the_odd_vertical_part_cancels (radius : Real) :
    (∫ coordinate in -radius..radius, coordinate / (1 + coordinate ^ 2)) = 0 := by
  have reflected := intervalIntegral.integral_comp_neg
    (f := fun coordinate : Real => coordinate / (1 + coordinate ^ 2))
    (a := -radius) (b := radius)
  simp only [neg_neg, neg_sq, neg_div, intervalIntegral.integral_neg] at reflected
  linarith

set_option backward.isDefEq.respectTransparency false in
theorem the_constant_signal_bromwich_cut_at_zero (radius : Real) :
    bromwichApproximation (fun parameter => 1 / parameter) 1 0 radius =
      ((Real.arctan radius / Real.pi : Real) : Complex) := by
  have realContinuous : Continuous (fun coordinate : Real => 1 / (1 + coordinate ^ 2)) :=
    continuous_const.div (by fun_prop) (fun coordinate => by positivity)
  have oddContinuous : Continuous (fun coordinate : Real => coordinate / (1 + coordinate ^ 2)) :=
    continuous_id.div (by fun_prop) (fun coordinate => by positivity)
  have firstIntegral : IntervalIntegrable
      (fun coordinate : Real => ((1 / (1 + coordinate ^ 2) : Real) : Complex))
      volume (-radius) radius :=
    (Complex.continuous_ofReal.comp realContinuous).intervalIntegrable _ _
  have secondIntegral : IntervalIntegrable
      (fun coordinate : Real => ((coordinate / (1 + coordinate ^ 2) : Real) : Complex) * Complex.I)
      volume (-radius) radius :=
    ((Complex.continuous_ofReal.comp oddContinuous).mul continuous_const).intervalIntegrable _ _
  have integralValue : (∫ coordinate in -radius..radius,
      (1 : Complex) / (1 + Complex.I * coordinate)) = (2 * Real.arctan radius : Real) := by
    simp_rw [inverse_resolvent_decomposes_on_the_vertical_line]
    rw [intervalIntegral.integral_sub firstIntegral secondIntegral,
      intervalIntegral.integral_mul_const Complex.I,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      the_odd_vertical_part_cancels, integral_one_div_one_add_sq]
    simp [Real.arctan_neg, two_mul]
  unfold bromwichApproximation verticalContourIntegral
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_one]
  rw [intervalIntegral.integral_mul_const (𝕜 := Complex) Complex.I, integralValue]
  push_cast
  field_simp

theorem the_constant_signal_bromwich_endpoint_is_half :
    Tendsto (bromwichApproximation (fun parameter => 1 / parameter) 1 0)
      atTop (nhds (1 / 2 : Complex)) := by
  have realLimit :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).div_const Real.pi
  have target : (Real.pi / 2) / Real.pi = (1 / 2 : Real) := by
    field_simp
  rw [target] at realLimit
  have complexLimit := (Complex.continuous_ofReal.tendsto (1 / 2 : Real)).comp realLimit
  convert complexLimit using 1
  · funext radius
    exact the_constant_signal_bromwich_cut_at_zero radius
  · norm_num

theorem the_endpoint_limit_is_not_the_initial_value :
    ballisticPhase 0 0 = 1 ∧
      ¬Tendsto (bromwichApproximation (fun parameter => 1 / parameter) 1 0)
        atTop (nhds (ballisticPhase 0 0)) := by
  have initial : ballisticPhase 0 0 = 1 := by simp [ballisticPhase]
  refine ⟨initial, ?_⟩
  intro endpoint
  have impossible := tendsto_nhds_unique the_constant_signal_bromwich_endpoint_is_half endpoint
  rw [initial] at impossible
  norm_num at impossible

theorem the_continued_resolvent_is_not_a_left_half_plane_time_integral :
    (∀ parameter : Complex, 0 < parameter.re ->
      LaplaceExistsAt (ballisticPhase 0) parameter ∧
        laplaceValue (ballisticPhase 0) parameter = 1 / parameter) ∧
      ¬LaplaceExistsAt (ballisticPhase 0) (-1) ∧
        (1 / (-1 : Complex) : Complex) = -1 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro parameter right
    exact ⟨ballistic_laplace_exists_on_the_right 0 parameter right,
      by simpa using ballistic_laplace_is_the_actual_resolvent 0 parameter right⟩
  · intro defined
    have exponential : IntegrableOn (fun time : Real => Real.exp time) (Ici 0) := by
      simpa [LaplaceExistsAt, laplaceIntegrand, ballisticPhase, Complex.norm_exp]
        using defined.norm
    have constant : IntegrableOn (fun _ : Real => (1 : Real)) (Ici 0) :=
      exponential.mono' continuous_const.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with time future
        simpa using (Real.one_le_exp_iff.mpr future))
    simp [integrableOn_const_iff] at constant

theorem the_vertical_inverse_integrand_is_not_absolutely_integrable :
    ¬Integrable (fun coordinate : Real =>
      (1 : Complex) / (1 + Complex.I * coordinate) * Complex.I) := by
  intro integrable
  have realPart : (fun coordinate : Real =>
      ((1 : Complex) / (1 + Complex.I * coordinate) * Complex.I).re) =
      fun coordinate => coordinate / (1 + coordinate ^ 2) := by
    funext coordinate
    rw [inverse_resolvent_decomposes_on_the_vertical_line]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, add_zero, mul_one, sub_zero, zero_sub, neg_neg]
  have realIntegrable : Integrable (fun coordinate : Real => coordinate / (1 + coordinate ^ 2)) := by
    rw [← realPart]
    exact integrable.re
  have tail : IntegrableOn (fun coordinate : Real => 2 * (coordinate / (1 + coordinate ^ 2)))
      (Ioi 1) := realIntegrable.integrableOn.const_mul 2
  have impossible : IntegrableOn (fun coordinate : Real => coordinate⁻¹) (Ioi 1) :=
    tail.mono' (by fun_prop) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with coordinate beyond
      have greater : 1 < coordinate := beyond
      have positive : 0 < coordinate := lt_trans (by norm_num) beyond
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr positive), inv_eq_one_div, ← mul_div_assoc]
      apply (div_le_div_iff₀ positive (by positivity : 0 < 1 + coordinate ^ 2)).mpr
      nlinarith [sq_nonneg (coordinate - 1)])
  exact not_integrableOn_Ioi_inv impossible

theorem the_constant_signal_has_genuine_finite_contour_integrals :
    FiniteContourIntegrableAt (fun parameter => 1 / parameter) 1 0 := by
  have denominator : ∀ coordinate : Real, (1 : Complex) + Complex.I * coordinate ≠ 0 := by
    intro coordinate zero
    have realPart := congrArg Complex.re zero
    norm_num at realPart
  intro radius _positive
  simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, Complex.exp_zero, mul_one]
  exact ((continuous_const.div (by fun_prop) denominator).mul
    (continuous_const : Continuous (fun _ : Real => Complex.I))).intervalIntegrable _ _

theorem the_reciprocal_continuation_is_analytic_at_minus_one :
    AnalyticAt Complex (fun parameter : Complex => 1 / parameter) (-1) :=
  analyticAt_const.div analyticAt_id (by norm_num)

theorem a_totalized_integral_value_is_not_an_analytic_continuation :
    laplaceValue (ballisticPhase 0) (-1) = 0 ∧ (1 / (-1 : Complex)) ≠ laplaceValue (ballisticPhase 0) (-1) := by
  have missing := the_continued_resolvent_is_not_a_left_half_plane_time_integral.2.1
  have zero : laplaceValue (ballisticPhase 0) (-1) = 0 := integral_undef missing
  exact ⟨zero, by rw [zero]; norm_num⟩

def zeroTimeFunctional (_integrand : Real -> Complex) : Complex := 0

def FutureSupportedFunctionalAt (functional : (Real -> Complex) -> Complex) : Prop :=
  ∀ left right, (∀ time, 0 <= time -> left time = right time) -> functional left = functional right

theorem future_support_does_not_identify_the_actual_laplace_integral :
    FutureSupportedFunctionalAt zeroTimeFunctional ∧
      LaplaceExistsAt (ballisticPhase 0) 1 ∧
        zeroTimeFunctional (laplaceIntegrand (ballisticPhase 0) 1) ≠ laplaceValue (ballisticPhase 0) 1 := by
  refine ⟨fun _ _ _ => rfl, ballistic_laplace_exists_on_the_right 0 1 (by norm_num), ?_⟩
  rw [ballistic_laplace_is_the_actual_resolvent 0 1 (by norm_num)]
  norm_num [zeroTimeFunctional]


end

end OperationalIntegrals

structure OperationalTransformFormulaReadout
    (Time Velocity : Type u) where
  timeCoordinateValueAt : Time -> Real
  timeAtReal : Real -> Time
  velocityAtCartesian : CartesianVelocity -> Velocity
  velocityXValueAt : Velocity -> Real
  waveNumberValue : Real
  electronChargeValue : Real
  electronMassValue : Real
  inverseContourRealPart : Real
  evolvedDistributionValueAt : Velocity -> Time -> Complex
  initialDistributionValueAt : Velocity -> Complex
  equilibriumDerivativeValueAt : Velocity -> Complex
  transformedDistributionValueAt : Complex -> Velocity -> Complex
  transformedPotentialValueAt : Complex -> Complex
  reducedInitialDistributionValueAt : Real -> Complex
  reducedEquilibriumDerivativeValueAt : Real -> Complex

namespace OperationalTransformFormulaReadout

open MeasureTheory Set Filter

variable {Time Velocity : Type u}

/-- Every physical future time is represented with its actual coordinate.
No negative-time history or injectivity of paper labels is required. -/
def FutureTimeCoordinatesAt (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  ∀ time : Real, 0 <= time -> readout.timeCoordinateValueAt (readout.timeAtReal time) = time

def CartesianVelocityCoordinatesAt
    (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  ∀ velocity : CartesianVelocity,
    readout.velocityXValueAt (readout.velocityAtCartesian velocity) = velocity 0

noncomputable def oneSidedTimeIntegralValue
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (integrand : Time -> Complex) : Complex :=
  ∫ time in Ici (0 : Real), integrand (readout.timeAtReal time)

noncomputable def inverseContourIntegralValueAt
    (_readout : OperationalTransformFormulaReadout Time Velocity)
    (sigma radius : Real) (integrand : Complex -> Complex) : Complex :=
  OperationalIntegrals.verticalContourIntegral sigma radius integrand

noncomputable def velocityIntegralValue
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (integrand : Velocity -> Complex) : Complex :=
  ∫ velocity : CartesianVelocity, integrand (readout.velocityAtCartesian velocity)

noncomputable def realLineIntegralValue
    (_readout : OperationalTransformFormulaReadout Time Velocity)
    (integrand : Real -> Complex) : Complex := ∫ velocity : Real, integrand velocity

def timeSignalAt (readout : OperationalTransformFormulaReadout Time Velocity)
    (velocity : Velocity) (time : Real) : Complex :=
  readout.evolvedDistributionValueAt velocity (readout.timeAtReal time)

def InitialDatumAt (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  ∀ velocity, readout.timeSignalAt velocity 0 = readout.initialDistributionValueAt velocity

/-- Landau initially defines the operational transform only for `Re(p) > 0`. -/
def RightHalfPlaneAt
    (_readout : OperationalTransformFormulaReadout Time Velocity)
    (laplaceParameter : Complex) : Prop :=
  0 < laplaceParameter.re

/-- The inverse contour in equation (7) lies at `Re(p) = sigma > 0`. -/
def PositiveInverseContourAt
    (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  0 < readout.inverseContourRealPart

/-- The actual equation-(6) integral only samples nonnegative physical times. -/
def OneSidedIntegralUsesNonnegativeTimesAt
    (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  forall left right,
    (forall time,
      0 <= readout.timeCoordinateValueAt time ->
        left time = right time) ->
      readout.oneSidedTimeIntegralValue left =
        readout.oneSidedTimeIntegralValue right

/-- Each finite inverse contour is parameterized by `p = sigma + i y`,
with the orientation `dp = i dy`. The improper limit is separate. -/
def InverseContourIsVerticalAt
    (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  forall radius integrand,
    readout.inverseContourIntegralValueAt
        readout.inverseContourRealPart radius integrand =
      ∫ imaginaryCoordinate in -radius..radius,
          integrand
              ((readout.inverseContourRealPart : Complex) +
                Complex.I * (imaginaryCoordinate : Complex)) *
            Complex.I

theorem actual_time_integration_uses_only_future_coordinates
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (coordinates : readout.FutureTimeCoordinatesAt) :
    readout.OneSidedIntegralUsesNonnegativeTimesAt := by
  intro left right agree
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with time future
  apply agree
  rw [coordinates time future]
  exact future

theorem the_actual_truncated_inverse_contour_is_vertical
    (readout : OperationalTransformFormulaReadout Time Velocity) :
    readout.InverseContourIsVerticalAt := fun _ _ => rfl

/-- The displayed quotient formulas require nonzero wave number and electron
mass; these are explicit source-domain hypotheses rather than totalized-
division accidents. -/
def NonzeroPhysicalConstantsAt
    (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  readout.waveNumberValue ≠ 0 ∧ readout.electronMassValue ≠ 0

noncomputable def kineticDenominatorValueAt
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (laplaceParameter : Complex) (velocity : Velocity) : Complex :=
  laplaceParameter +
    Complex.I *
      ((readout.waveNumberValue * readout.velocityXValueAt velocity : Real) :
        Complex)

noncomputable def reducedKineticDenominatorValueAt
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (laplaceParameter : Complex) (longitudinalVelocity : Real) : Complex :=
  laplaceParameter +
    Complex.I *
      ((readout.waveNumberValue * longitudinalVelocity : Real) : Complex)

noncomputable def couplingCoefficientValue
    (readout : OperationalTransformFormulaReadout Time Velocity) : Complex :=
  Complex.I * (readout.waveNumberValue : Complex) *
    ((readout.electronChargeValue / readout.electronMassValue : Real) : Complex)

noncomputable def transformedDistributionNumeratorValueAt
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (laplaceParameter : Complex) (velocity : Velocity) : Complex :=
  readout.initialDistributionValueAt velocity +
    readout.couplingCoefficientValue *
        readout.transformedPotentialValueAt laplaceParameter *
          readout.equilibriumDerivativeValueAt velocity

noncomputable def threeDimensionalPotentialNumeratorValueAt
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (laplaceParameter : Complex) : Complex :=
  readout.velocityIntegralValue
    (fun velocity =>
      readout.initialDistributionValueAt velocity /
        readout.kineticDenominatorValueAt laplaceParameter velocity)

noncomputable def threeDimensionalPotentialDenominatorValueAt
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (laplaceParameter : Complex) : Complex :=
  1 -
    ((4 * Real.pi : Real) : Complex) * Complex.I *
      ((readout.electronChargeValue ^ 2 : Real) : Complex) /
        ((readout.waveNumberValue * readout.electronMassValue : Real) :
          Complex) *
      readout.velocityIntegralValue
        (fun velocity =>
          readout.equilibriumDerivativeValueAt velocity /
            readout.kineticDenominatorValueAt laplaceParameter velocity)

noncomputable def reducedPotentialNumeratorValueAt
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (laplaceParameter : Complex) : Complex :=
  readout.realLineIntegralValue
    (fun longitudinalVelocity =>
      readout.reducedInitialDistributionValueAt longitudinalVelocity /
        readout.reducedKineticDenominatorValueAt
          laplaceParameter longitudinalVelocity)

noncomputable def reducedPotentialDenominatorValueAt
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (laplaceParameter : Complex) : Complex :=
  1 -
    ((4 * Real.pi : Real) : Complex) * Complex.I *
      ((readout.electronChargeValue ^ 2 : Real) : Complex) /
        ((readout.waveNumberValue * readout.electronMassValue : Real) :
          Complex) *
      readout.realLineIntegralValue
        (fun longitudinalVelocity =>
          readout.reducedEquilibriumDerivativeValueAt longitudinalVelocity /
            readout.reducedKineticDenominatorValueAt
              laplaceParameter longitudinalVelocity)

noncomputable def potentialPrefactorValue
    (readout : OperationalTransformFormulaReadout Time Velocity) : Complex :=
  ((4 * Real.pi * readout.electronChargeValue : Real) : Complex) /
    ((readout.waveNumberValue ^ 2 : Real) : Complex)

/--
Original p. 26, equation (6):
`f_p(v) = integral_0^infinity f(v,t) exp(-p t) dt`.
-/
def EquationSixOneSidedTransformAt
    (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  readout.FutureTimeCoordinatesAt ∧
    ∀ laplaceParameter velocity, readout.RightHalfPlaneAt laplaceParameter ->
      OperationalIntegrals.LaplaceExistsAt (readout.timeSignalAt velocity) laplaceParameter ∧
        readout.transformedDistributionValueAt laplaceParameter velocity =
          OperationalIntegrals.laplaceValue (readout.timeSignalAt velocity) laplaceParameter

/--
Original p. 26, equation (7):
`f(v,t) = (1/(2 pi i)) integral f_p(v) exp(p t) dp`
along the vertical line `Re(p) = sigma > 0`. The formal reconstruction uses
the symmetric truncated-contour limit at positive times. The initial value
is supplied separately; the paper does not state an endpoint half-value rule.
-/
def EquationSevenInverseTransformAt
    (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  ∀ velocity time, 0 < readout.timeCoordinateValueAt time ->
    OperationalIntegrals.FiniteContourIntegrableAt
        (fun parameter => readout.transformedDistributionValueAt parameter velocity)
        readout.inverseContourRealPart (readout.timeCoordinateValueAt time) ∧
      Tendsto (OperationalIntegrals.bromwichApproximation
        (fun parameter => readout.transformedDistributionValueAt parameter velocity)
        readout.inverseContourRealPart (readout.timeCoordinateValueAt time))
        atTop (nhds (readout.evolvedDistributionValueAt velocity time))

/--
Original p. 26, equation (8):
`f_p(v) = (p + i k v_x)^(-1)
  {g(v) + i k (e/m) phi_p (partial f_0 / partial v_x)}`.
-/
def EquationEightTransformedDistributionAt
    (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  forall laplaceParameter velocity,
    readout.RightHalfPlaneAt laplaceParameter ->
      readout.kineticDenominatorValueAt laplaceParameter velocity ≠ 0 ->
        readout.transformedDistributionValueAt laplaceParameter velocity =
          1 / readout.kineticDenominatorValueAt laplaceParameter velocity *
            readout.transformedDistributionNumeratorValueAt
              laplaceParameter velocity

/--
Original p. 26, equation (9): the transformed potential is the initial-data
velocity integral divided by the dielectric denominator before the transverse
velocity integrations are performed.
-/
def EquationNineThreeDimensionalPotentialAt
    (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  forall laplaceParameter,
    readout.RightHalfPlaneAt laplaceParameter ->
      readout.threeDimensionalPotentialDenominatorValueAt
          laplaceParameter ≠ 0 ->
        readout.transformedPotentialValueAt laplaceParameter =
          readout.potentialPrefactorValue *
            readout.threeDimensionalPotentialNumeratorValueAt
                laplaceParameter /
              readout.threeDimensionalPotentialDenominatorValueAt
                laplaceParameter

/-- Reduced initial data and the reduced equilibrium derivative are actual
transverse velocity integrals, not independent functions with matching names. -/
def ReducedVelocityMarginalsAt
    (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  ∀ longitudinal : Real,
    Integrable (fun transverse : Fin 2 -> Real => readout.initialDistributionValueAt
      (readout.velocityAtCartesian
        (KineticFormulaReadout.velocityVector longitudinal (transverse 0) (transverse 1)))) ∧
    readout.reducedInitialDistributionValueAt longitudinal =
      ∫ transverse : Fin 2 -> Real, readout.initialDistributionValueAt
        (readout.velocityAtCartesian
          (KineticFormulaReadout.velocityVector longitudinal (transverse 0) (transverse 1))) ∧
    Integrable (fun transverse : Fin 2 -> Real => readout.equilibriumDerivativeValueAt
      (readout.velocityAtCartesian
        (KineticFormulaReadout.velocityVector longitudinal (transverse 0) (transverse 1)))) ∧
    readout.reducedEquilibriumDerivativeValueAt longitudinal =
      ∫ transverse : Fin 2 -> Real, readout.equilibriumDerivativeValueAt
        (readout.velocityAtCartesian
          (KineticFormulaReadout.velocityVector longitudinal (transverse 0) (transverse 1)))

/-- Transverse integration turns equation (9) into (10) on the raw
right-half-plane domain. Fubini/interchange remains an exact analytic input. -/
def TransverseVelocityReductionAt
    (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  readout.ReducedVelocityMarginalsAt ∧
  ∀ laplaceParameter, readout.RightHalfPlaneAt laplaceParameter ->
    readout.threeDimensionalPotentialNumeratorValueAt laplaceParameter =
        readout.reducedPotentialNumeratorValueAt laplaceParameter /\
      readout.threeDimensionalPotentialDenominatorValueAt laplaceParameter =
        readout.reducedPotentialDenominatorValueAt laplaceParameter

/--
Original p. 26, equation (10): after `u = v_x`, the potential uses the
one-dimensional integrals of `g(u)/(p+i k u)` and
`(d f_0/du)/(p+i k u)`.
-/
def EquationTenReducedPotentialAt
    (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  forall laplaceParameter,
    readout.RightHalfPlaneAt laplaceParameter ->
      readout.reducedPotentialDenominatorValueAt laplaceParameter ≠ 0 ->
        readout.transformedPotentialValueAt laplaceParameter =
          readout.potentialPrefactorValue *
            readout.reducedPotentialNumeratorValueAt laplaceParameter /
              readout.reducedPotentialDenominatorValueAt laplaceParameter

/-- Integrability of the actual Cartesian and longitudinal quotient integrands
is required on the raw transform domain, not silently inferred from a value
returned by Lean's totalized integral. -/
def VelocityIntegralsDefinedAt (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  ∀ parameter, readout.RightHalfPlaneAt parameter ->
    Integrable (fun velocity : CartesianVelocity =>
      readout.initialDistributionValueAt (readout.velocityAtCartesian velocity) /
        readout.kineticDenominatorValueAt parameter (readout.velocityAtCartesian velocity)) ∧
    Integrable (fun velocity : CartesianVelocity =>
      readout.equilibriumDerivativeValueAt (readout.velocityAtCartesian velocity) /
        readout.kineticDenominatorValueAt parameter (readout.velocityAtCartesian velocity)) ∧
    Integrable (fun velocity : Real => readout.reducedInitialDistributionValueAt velocity /
      readout.reducedKineticDenominatorValueAt parameter velocity) ∧
    Integrable (fun velocity : Real => readout.reducedEquilibriumDerivativeValueAt velocity /
      readout.reducedKineticDenominatorValueAt parameter velocity)

/-- The exact output retains genuine integration domains and the initial
datum in addition to equations (6)-(10). -/
def EquationsSixThroughTenAt
    (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  readout.PositiveInverseContourAt /\
    readout.OneSidedIntegralUsesNonnegativeTimesAt /\
      readout.InverseContourIsVerticalAt /\
        readout.NonzeroPhysicalConstantsAt /\
          readout.EquationSixOneSidedTransformAt /\
            readout.EquationSevenInverseTransformAt /\
              readout.EquationEightTransformedDistributionAt /\
                readout.EquationNineThreeDimensionalPotentialAt /\
                  readout.TransverseVelocityReductionAt /\
                    readout.EquationTenReducedPotentialAt ∧
                      readout.InitialDatumAt ∧ readout.CartesianVelocityCoordinatesAt ∧
                        readout.VelocityIntegralsDefinedAt

/-- The integration-by-parts output printed below equation (7). The derivative
is that of the actual time signal, with positive-time differentiability and
its own Laplace integrability obligation. -/
def TimeDerivativeTransformCalculationAt
    (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  (∀ velocity, DifferentiableOn Real (readout.timeSignalAt velocity) (Ioi 0)) ∧
    ∀ parameter velocity, readout.RightHalfPlaneAt parameter ->
      OperationalIntegrals.LaplaceExistsAt (deriv (readout.timeSignalAt velocity)) parameter ∧
        OperationalIntegrals.laplaceValue (deriv (readout.timeSignalAt velocity)) parameter =
          parameter * readout.transformedDistributionValueAt parameter velocity -
            readout.initialDistributionValueAt velocity

/-- Multiplying equation (4) by the Laplace kernel and integrating. Linearity,
the potential transform, and exchanging the velocity/time integrals remain
explicit analytic inputs; neither quotient (8) nor (9) is assumed here. -/
def IntegratedKineticEquationAt
    (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  ∀ parameter velocity, readout.RightHalfPlaneAt parameter ->
    OperationalIntegrals.laplaceValue (deriv (readout.timeSignalAt velocity)) parameter +
      Complex.I * ((readout.waveNumberValue * readout.velocityXValueAt velocity : Real) : Complex) *
        readout.transformedDistributionValueAt parameter velocity -
      readout.couplingCoefficientValue * readout.transformedPotentialValueAt parameter *
        readout.equilibriumDerivativeValueAt velocity = 0

/-- The transformed equation (5), before solving for the potential. -/
def TransformedPoissonEquationAt
    (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  ∀ parameter, readout.RightHalfPlaneAt parameter ->
    ((readout.waveNumberValue ^ 2 : Real) : Complex) *
      readout.transformedPotentialValueAt parameter =
        ((4 * Real.pi * readout.electronChargeValue : Real) : Complex) *
          readout.velocityIntegralValue
            (fun velocity => readout.transformedDistributionValueAt parameter velocity)

/-- Lower operational inputs. Equations (8)-(10) are derived downstream,
while inversion, integration by parts, and transverse integration retain
their exact imported analytic content. -/
def CalculationInputsAt (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  readout.PositiveInverseContourAt ∧ readout.NonzeroPhysicalConstantsAt ∧
    readout.EquationSixOneSidedTransformAt ∧ readout.EquationSevenInverseTransformAt ∧
    readout.InitialDatumAt ∧ readout.CartesianVelocityCoordinatesAt ∧
    readout.TimeDerivativeTransformCalculationAt ∧ readout.IntegratedKineticEquationAt ∧
    readout.TransformedPoissonEquationAt ∧ readout.VelocityIntegralsDefinedAt ∧
      readout.TransverseVelocityReductionAt

theorem the_kinetic_denominator_cannot_vanish_in_the_right_half_plane
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (parameter : Complex) (velocity : Velocity) (right : readout.RightHalfPlaneAt parameter) :
    readout.kineticDenominatorValueAt parameter velocity ≠ 0 := by
  intro zero
  have realPart := congrArg Complex.re zero
  simp [kineticDenominatorValueAt] at realPart
  exact (ne_of_gt right) realPart

theorem integration_by_parts_and_the_kinetic_equation_yield_equation_eight
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (parts : readout.TimeDerivativeTransformCalculationAt)
    (kinetic : readout.IntegratedKineticEquationAt) :
    readout.EquationEightTransformedDistributionAt := by
  intro parameter velocity right nonzero
  have balance := kinetic parameter velocity right
  rw [(parts.2 parameter velocity right).2] at balance
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  apply (eq_div_iff nonzero).mpr
  dsimp [kineticDenominatorValueAt, transformedDistributionNumeratorValueAt]
  linear_combination balance

set_option backward.isDefEq.respectTransparency false in
theorem equation_eight_has_an_actual_integrable_velocity_average
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (eight : readout.EquationEightTransformedDistributionAt)
    (domains : readout.VelocityIntegralsDefinedAt)
    (parameter : Complex) (right : readout.RightHalfPlaneAt parameter) :
    Integrable (fun velocity : CartesianVelocity =>
      readout.transformedDistributionValueAt parameter (readout.velocityAtCartesian velocity)) ∧
    readout.velocityIntegralValue
        (fun velocity => readout.transformedDistributionValueAt parameter velocity) =
      readout.threeDimensionalPotentialNumeratorValueAt parameter +
        (readout.couplingCoefficientValue * readout.transformedPotentialValueAt parameter) *
          readout.velocityIntegralValue (fun velocity =>
            readout.equilibriumDerivativeValueAt velocity /
              readout.kineticDenominatorValueAt parameter velocity) := by
  have pointwise : ∀ velocity,
      readout.transformedDistributionValueAt parameter velocity =
        readout.initialDistributionValueAt velocity / readout.kineticDenominatorValueAt parameter velocity +
        (readout.couplingCoefficientValue * readout.transformedPotentialValueAt parameter) *
          (readout.equilibriumDerivativeValueAt velocity / readout.kineticDenominatorValueAt parameter velocity) := by
    intro velocity
    rw [eight parameter velocity right
      (readout.the_kinetic_denominator_cannot_vanish_in_the_right_half_plane parameter velocity right)]
    dsimp [transformedDistributionNumeratorValueAt]
    ring
  have initialIntegrable := (domains parameter right).1
  have equilibriumIntegrable := (domains parameter right).2.1
  constructor
  · simp_rw [pointwise]
    exact initialIntegrable.add (equilibriumIntegrable.const_mul _)
  · dsimp [velocityIntegralValue, threeDimensionalPotentialNumeratorValueAt]
    simp_rw [pointwise]
    rw [integral_add initialIntegrable (equilibriumIntegrable.const_mul
      (readout.couplingCoefficientValue * readout.transformedPotentialValueAt parameter)),
      integral_const_mul]

theorem the_dielectric_coefficient_is_the_poisson_kinetic_product
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (constants : readout.NonzeroPhysicalConstantsAt) (parameter : Complex) :
    readout.threeDimensionalPotentialDenominatorValueAt parameter =
      1 - readout.potentialPrefactorValue * readout.couplingCoefficientValue *
        readout.velocityIntegralValue (fun velocity =>
          readout.equilibriumDerivativeValueAt velocity /
            readout.kineticDenominatorValueAt parameter velocity) := by
  have waveNonzero : (readout.waveNumberValue : Complex) ≠ 0 := by exact_mod_cast constants.1
  have massNonzero : (readout.electronMassValue : Complex) ≠ 0 := by exact_mod_cast constants.2
  dsimp [threeDimensionalPotentialDenominatorValueAt, potentialPrefactorValue, couplingCoefficientValue]
  push_cast
  field_simp

theorem equation_eight_and_poisson_yield_equation_nine
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (constants : readout.NonzeroPhysicalConstantsAt)
    (eight : readout.EquationEightTransformedDistributionAt)
    (poisson : readout.TransformedPoissonEquationAt)
    (domains : readout.VelocityIntegralsDefinedAt) :
    readout.EquationNineThreeDimensionalPotentialAt := by
  intro parameter right denominatorNonzero
  have balance := poisson parameter right
  rw [(readout.equation_eight_has_an_actual_integrable_velocity_average eight domains parameter right).2]
    at balance
  have waveNonzero : ((readout.waveNumberValue ^ 2 : Real) : Complex) ≠ 0 := by
    exact_mod_cast (pow_ne_zero 2 constants.1)
  have normalized : readout.transformedPotentialValueAt parameter =
      readout.potentialPrefactorValue *
        (readout.threeDimensionalPotentialNumeratorValueAt parameter +
          (readout.couplingCoefficientValue * readout.transformedPotentialValueAt parameter) *
            readout.velocityIntegralValue (fun velocity =>
              readout.equilibriumDerivativeValueAt velocity /
                readout.kineticDenominatorValueAt parameter velocity)) := by
    dsimp [potentialPrefactorValue]
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff waveNonzero).mpr (by simpa only [mul_comm] using balance)
  apply (eq_div_iff denominatorNonzero).mpr
  rw [readout.the_dielectric_coefficient_is_the_poisson_kinetic_product constants parameter]
  linear_combination normalized

/-- Equation (10) is reconstructed from equation (9) and the explicit
transverse-velocity reduction; it is not a second unrelated potential label. -/
theorem equation_nine_and_transverse_reduction_yield_equation_ten
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (equationNine : readout.EquationNineThreeDimensionalPotentialAt)
    (reduction : readout.TransverseVelocityReductionAt) :
    readout.EquationTenReducedPotentialAt := by
  intro laplaceParameter rightHalfPlane reducedDenominatorNonzero
  have reduced := reduction.2 laplaceParameter rightHalfPlane
  have threeDimensionalDenominatorNonzero :
      readout.threeDimensionalPotentialDenominatorValueAt
          laplaceParameter ≠ 0 := by
    rw [reduced.2]
    exact reducedDenominatorNonzero
  have source :=
    equationNine laplaceParameter rightHalfPlane
      threeDimensionalDenominatorNonzero
  rw [reduced.1, reduced.2] at source
  exact source

theorem lower_operational_inputs_derive_equations_six_through_ten
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (inputs : readout.CalculationInputsAt) : readout.EquationsSixThroughTenAt := by
  rcases inputs with ⟨positive, constants, six, seven, initial, coordinates,
    parts, kinetic, poisson, domains, reduction⟩
  have eight := readout.integration_by_parts_and_the_kinetic_equation_yield_equation_eight parts kinetic
  have nine := readout.equation_eight_and_poisson_yield_equation_nine constants eight poisson domains
  exact ⟨positive, readout.actual_time_integration_uses_only_future_coordinates six.1,
    readout.the_actual_truncated_inverse_contour_is_vertical, constants, six, seven,
    eight, nine, reduction,
    readout.equation_nine_and_transverse_reduction_yield_equation_ten nine reduction,
    initial, coordinates, domains⟩

theorem equation_six_is_the_physical_one_sided_time_integral
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (six : readout.EquationSixOneSidedTransformAt)
    (parameter : Complex) (velocity : Velocity) (right : readout.RightHalfPlaneAt parameter) :
    readout.transformedDistributionValueAt parameter velocity =
      readout.oneSidedTimeIntegralValue (fun time =>
        readout.evolvedDistributionValueAt velocity time *
          Complex.exp (-parameter * (readout.timeCoordinateValueAt time : Complex))) := by
  rw [(six.2 parameter velocity right).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with time future
  simp only [OperationalIntegrals.laplaceIntegrand, timeSignalAt, six.1 time future]

namespace Countermodels

/-- A named operational-transform output does not itself retain equations
(6)-(10). -/
def NamedOperationalTransformOutputAt
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (laplaceParameter : Complex) (velocity : Velocity) : Prop :=
  readout.RightHalfPlaneAt laplaceParameter /\
    readout.PositiveInverseContourAt /\
      readout.NonzeroPhysicalConstantsAt /\
        readout.transformedDistributionValueAt laplaceParameter velocity = 1

def wrongNamedOperationalTransformOutput :
    OperationalTransformFormulaReadout Real Real where
  timeCoordinateValueAt := fun time => time
  timeAtReal := id
  velocityAtCartesian := fun velocity => velocity 0
  velocityXValueAt := fun velocity => velocity
  waveNumberValue := 1
  electronChargeValue := 1
  electronMassValue := 1
  inverseContourRealPart := 1
  evolvedDistributionValueAt := fun _ _ => 0
  initialDistributionValueAt := fun _ => 0
  equilibriumDerivativeValueAt := fun _ => 0
  transformedDistributionValueAt := fun _ _ => 1
  transformedPotentialValueAt := fun _ => 0
  reducedInitialDistributionValueAt := fun _ => 0
  reducedEquilibriumDerivativeValueAt := fun _ => 0

theorem named_operational_transform_output_does_not_supply_equations_six_through_ten :
    NamedOperationalTransformOutputAt
        wrongNamedOperationalTransformOutput (1 : Complex) 0 /\
      Not wrongNamedOperationalTransformOutput.EquationsSixThroughTenAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedOperationalTransformOutputAt, RightHalfPlaneAt,
      PositiveInverseContourAt, NonzeroPhysicalConstantsAt,
      wrongNamedOperationalTransformOutput]
  intro formulas
  have equationSix :=
    (formulas.2.2.2.2.1.2 (1 : Complex) 0 (by
      norm_num [RightHalfPlaneAt])
    ).2
  norm_num [EquationSixOneSidedTransformAt,
    OperationalIntegrals.laplaceValue, OperationalIntegrals.laplaceIntegrand,
    timeSignalAt, wrongNamedOperationalTransformOutput] at equationSix

end Countermodels

end OperationalTransformFormulaReadout

/-!
Original p. 26, equations (5)-(10): the same initial Fourier datum and
equilibrium data determine one admissible mode reconstruction. Inversion and
nonvanishing on the chosen contour remain explicit analytic domains. This
does not identify a selected mode with every physical degree of freedom.
-/
noncomputable section

open MeasureTheory Set Filter

namespace OperationalIntegrals

theorem equal_transforms_on_the_contour_give_equal_inverse_approximations
    (left right : Complex -> Complex) (sigma time : Real)
    (agree : forall coordinate : Real,
      left ((sigma : Complex) + Complex.I * coordinate) =
        right ((sigma : Complex) + Complex.I * coordinate)) :
    bromwichApproximation left sigma time = bromwichApproximation right sigma time := by
  funext radius
  unfold bromwichApproximation verticalContourIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro coordinate _
  dsimp only
  rw [agree coordinate]

theorem a_common_inverse_contour_determines_the_positive_time_value
    (left right : Complex -> Complex) (sigma time : Real) (first second : Complex)
    (agree : forall coordinate : Real,
      left ((sigma : Complex) + Complex.I * coordinate) =
        right ((sigma : Complex) + Complex.I * coordinate))
    (leftLimit : Tendsto (bromwichApproximation left sigma time) atTop (nhds first))
    (rightLimit : Tendsto (bromwichApproximation right sigma time) atTop (nhds second)) :
    first = second := by
  rw [equal_transforms_on_the_contour_give_equal_inverse_approximations left right sigma time agree] at leftLimit
  exact tendsto_nhds_unique leftLimit rightLimit

end OperationalIntegrals


/-- One selected spatial Fourier mode, not a complete state of every mode. -/
@[ext]
structure FourierModeState where
  distribution : CartesianVelocity -> Complex
  potential : Complex

def FourierModeState.electricField (state : FourierModeState) (waveNumber : Real) : Complex :=
  -Complex.I * (waveNumber : Complex) * state.potential

namespace OperationalTransformFormulaReadout

variable {Time Velocity : Type u}

/-- Same source problem and coordinate choices, without any evolved output. -/
def SameInitialValueProblemAt
    (left right : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  left.timeCoordinateValueAt = right.timeCoordinateValueAt /\
    left.timeAtReal = right.timeAtReal /\
    left.velocityAtCartesian = right.velocityAtCartesian /\
    left.velocityXValueAt = right.velocityXValueAt /\
    left.waveNumberValue = right.waveNumberValue /\
    left.electronChargeValue = right.electronChargeValue /\
    left.electronMassValue = right.electronMassValue /\
    left.inverseContourRealPart = right.inverseContourRealPart /\
    left.initialDistributionValueAt = right.initialDistributionValueAt /\
    left.equilibriumDerivativeValueAt = right.equilibriumDerivativeValueAt

theorem same_initial_problem_has_the_same_kinetic_denominator
    (left right : OperationalTransformFormulaReadout Time Velocity)
    (same : left.SameInitialValueProblemAt right) (parameter : Complex) (velocity : Velocity) :
    left.kineticDenominatorValueAt parameter velocity = right.kineticDenominatorValueAt parameter velocity := by
  rcases same with ⟨_time, _timeAt, _cartesian, longitudinal, wave, _charge, _mass, _contour, _initial, _equilibrium⟩
  simp only [kineticDenominatorValueAt, longitudinal, wave]

theorem same_initial_problem_has_the_same_potential_data
    (left right : OperationalTransformFormulaReadout Time Velocity)
    (same : left.SameInitialValueProblemAt right) (parameter : Complex) :
    left.potentialPrefactorValue = right.potentialPrefactorValue /\
      left.threeDimensionalPotentialNumeratorValueAt parameter = right.threeDimensionalPotentialNumeratorValueAt parameter /\
      left.threeDimensionalPotentialDenominatorValueAt parameter = right.threeDimensionalPotentialDenominatorValueAt parameter := by
  rcases same with ⟨_time, _timeAt, cartesian, longitudinal, wave, charge, mass, _contour, initial, equilibrium⟩
  simp [potentialPrefactorValue, threeDimensionalPotentialNumeratorValueAt,
    threeDimensionalPotentialDenominatorValueAt, velocityIntegralValue,
    kineticDenominatorValueAt, cartesian, longitudinal, wave, charge, mass, initial, equilibrium]

theorem equation_nine_determines_the_potential_on_its_nonzero_domain
    (left right : OperationalTransformFormulaReadout Time Velocity)
    (same : left.SameInitialValueProblemAt right)
    (leftEquation : left.EquationNineThreeDimensionalPotentialAt)
    (rightEquation : right.EquationNineThreeDimensionalPotentialAt)
    (parameter : Complex) (positive : 0 < parameter.re)
    (nonzero : left.threeDimensionalPotentialDenominatorValueAt parameter ≠ 0) :
    left.transformedPotentialValueAt parameter = right.transformedPotentialValueAt parameter := by
  obtain ⟨prefactor, numerator, denominator⟩ := left.same_initial_problem_has_the_same_potential_data right same parameter
  have rightNonzero : right.threeDimensionalPotentialDenominatorValueAt parameter ≠ 0 := by
    rwa [denominator] at nonzero
  rw [leftEquation parameter positive nonzero, rightEquation parameter positive rightNonzero,
    prefactor, numerator, denominator]

theorem equation_eight_determines_the_distribution_after_the_potential
    (left right : OperationalTransformFormulaReadout Time Velocity)
    (same : left.SameInitialValueProblemAt right)
    (leftEquation : left.EquationEightTransformedDistributionAt)
    (rightEquation : right.EquationEightTransformedDistributionAt)
    (parameter : Complex) (positive : 0 < parameter.re)
    (potential : left.transformedPotentialValueAt parameter = right.transformedPotentialValueAt parameter)
    (velocity : Velocity) :
    left.transformedDistributionValueAt parameter velocity = right.transformedDistributionValueAt parameter velocity := by
  rw [leftEquation parameter velocity positive
      (left.the_kinetic_denominator_cannot_vanish_in_the_right_half_plane parameter velocity positive),
    rightEquation parameter velocity positive
      (right.the_kinetic_denominator_cannot_vanish_in_the_right_half_plane parameter velocity positive)]
  have denominator := left.same_initial_problem_has_the_same_kinetic_denominator right same parameter velocity
  rcases same with ⟨_time, _timeAt, _cartesian, _longitudinal, wave, charge, mass, _contour, initial, equilibrium⟩
  simp only [denominator, transformedDistributionNumeratorValueAt, couplingCoefficientValue,
    wave, charge, mass, initial, equilibrium, potential]

theorem the_source_inverse_formula_determines_the_actual_future_distribution
    (left right : OperationalTransformFormulaReadout Time Velocity)
    (same : left.SameInitialValueProblemAt right)
    (leftCalculation : left.CalculationInputsAt) (rightCalculation : right.CalculationInputsAt)
    (nonzero : forall coordinate : Real,
      left.threeDimensionalPotentialDenominatorValueAt
        ((left.inverseContourRealPart : Complex) + Complex.I * coordinate) ≠ 0)
    (velocity : Velocity) (time : Time) (future : 0 < left.timeCoordinateValueAt time) :
    left.evolvedDistributionValueAt velocity time = right.evolvedDistributionValueAt velocity time := by
  obtain ⟨leftPositive, _leftPast, _leftVertical, _leftConstants, _leftSix, leftSeven, leftEight, leftNine, _⟩ :=
    left.lower_operational_inputs_derive_equations_six_through_ten leftCalculation
  obtain ⟨_rightPositive, _rightPast, _rightVertical, _rightConstants, _rightSix, rightSeven, rightEight, rightNine, _⟩ :=
    right.lower_operational_inputs_derive_equations_six_through_ten rightCalculation
  have agree : forall coordinate : Real,
      left.transformedDistributionValueAt ((left.inverseContourRealPart : Complex) + Complex.I * coordinate) velocity =
        right.transformedDistributionValueAt ((left.inverseContourRealPart : Complex) + Complex.I * coordinate) velocity := by
    intro coordinate
    have positive : 0 < (((left.inverseContourRealPart : Complex) + Complex.I * coordinate) : Complex).re := by
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] using leftPositive
    exact left.equation_eight_determines_the_distribution_after_the_potential right same leftEight rightEight
      _ positive (left.equation_nine_determines_the_potential_on_its_nonzero_domain right same leftNine rightNine
        _ positive (nonzero coordinate)) velocity
  have sameTime := same.1
  have sameContour := same.2.2.2.2.2.2.2.1
  have rightFuture : 0 < right.timeCoordinateValueAt time := by rwa [sameTime] at future
  have rightLimit := (rightSeven velocity time rightFuture).2
  rw [← sameTime, ← sameContour] at rightLimit
  exact OperationalIntegrals.a_common_inverse_contour_determines_the_positive_time_value
    _ _ _ _ _ _ agree (leftSeven velocity time future).2 rightLimit

/-- The same charge-density moment fixes the Fourier potential by equation (5). -/
def poissonPotentialValueAt (readout : OperationalTransformFormulaReadout Time Velocity)
    (time : Time) : Complex :=
  readout.potentialPrefactorValue * readout.velocityIntegralValue
    (fun velocity => readout.evolvedDistributionValueAt velocity time)

def poissonElectricFieldValueAt (readout : OperationalTransformFormulaReadout Time Velocity)
    (time : Time) : Complex :=
  -Complex.I * (readout.waveNumberValue : Complex) * readout.poissonPotentialValueAt time

/-- The time-domain charge moment exists and closes the actual Fourier potential. -/
def TimeDomainPoissonClosureAt (readout : OperationalTransformFormulaReadout Time Velocity)
    (time : Time) (potential : Complex) : Prop :=
  Integrable (fun velocity : CartesianVelocity =>
    readout.evolvedDistributionValueAt (readout.velocityAtCartesian velocity) time) /\
    ((readout.waveNumberValue ^ 2 : Real) : Complex) * potential =
      ((4 * Real.pi * readout.electronChargeValue : Real) : Complex) *
        readout.velocityIntegralValue (fun velocity => readout.evolvedDistributionValueAt velocity time)

theorem the_actual_poisson_equation_uniquely_fixes_the_potential
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (waveNonzero : readout.waveNumberValue ≠ 0) (time : Time) (potential : Complex)
    (poisson : readout.TimeDomainPoissonClosureAt time potential) :
    potential = readout.poissonPotentialValueAt time := by
  have denominator : ((readout.waveNumberValue ^ 2 : Real) : Complex) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 waveNonzero)
  unfold poissonPotentialValueAt potentialPrefactorValue
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff denominator).2
  simpa only [mul_comm] using poisson.2

theorem the_source_initial_problem_determines_its_poisson_potential
    (left right : OperationalTransformFormulaReadout Time Velocity)
    (same : left.SameInitialValueProblemAt right)
    (leftCalculation : left.CalculationInputsAt) (rightCalculation : right.CalculationInputsAt)
    (nonzero : forall coordinate : Real,
      left.threeDimensionalPotentialDenominatorValueAt
        ((left.inverseContourRealPart : Complex) + Complex.I * coordinate) ≠ 0)
    (time : Time) (future : 0 < left.timeCoordinateValueAt time) :
    left.poissonPotentialValueAt time = right.poissonPotentialValueAt time := by
  have distribution : (fun velocity => left.evolvedDistributionValueAt velocity time) =
      (fun velocity => right.evolvedDistributionValueAt velocity time) := by
    funext velocity
    exact left.the_source_inverse_formula_determines_the_actual_future_distribution right same
      leftCalculation rightCalculation nonzero velocity time future
  have prefactor := (left.same_initial_problem_has_the_same_potential_data right same 0).1
  have cartesian := same.2.2.1
  unfold poissonPotentialValueAt
  rw [prefactor, distribution]
  simp only [velocityIntegralValue, cartesian]

theorem the_source_initial_problem_determines_its_fourier_electric_field
    (left right : OperationalTransformFormulaReadout Time Velocity)
    (same : left.SameInitialValueProblemAt right)
    (leftCalculation : left.CalculationInputsAt) (rightCalculation : right.CalculationInputsAt)
    (nonzero : forall coordinate : Real,
      left.threeDimensionalPotentialDenominatorValueAt
        ((left.inverseContourRealPart : Complex) + Complex.I * coordinate) ≠ 0)
    (time : Time) (future : 0 < left.timeCoordinateValueAt time) :
    left.poissonElectricFieldValueAt time = right.poissonElectricFieldValueAt time := by
  have potential := left.the_source_initial_problem_determines_its_poisson_potential right same
    leftCalculation rightCalculation nonzero time future
  simp only [poissonElectricFieldValueAt, potential, same.2.2.2.2.1]

theorem source_reconstruction_and_poisson_closure_determine_the_physical_field
    (left right : OperationalTransformFormulaReadout Time Velocity)
    (same : left.SameInitialValueProblemAt right)
    (leftCalculation : left.CalculationInputsAt) (rightCalculation : right.CalculationInputsAt)
    (nonzero : forall coordinate : Real,
      left.threeDimensionalPotentialDenominatorValueAt
        ((left.inverseContourRealPart : Complex) + Complex.I * coordinate) ≠ 0)
    (time : Time) (future : 0 < left.timeCoordinateValueAt time)
    (leftPotential rightPotential : Complex)
    (leftPoisson : left.TimeDomainPoissonClosureAt time leftPotential)
    (rightPoisson : right.TimeDomainPoissonClosureAt time rightPotential) :
    -Complex.I * (left.waveNumberValue : Complex) * leftPotential =
      -Complex.I * (right.waveNumberValue : Complex) * rightPotential := by
  rw [left.the_actual_poisson_equation_uniquely_fixes_the_potential leftCalculation.2.1.1
      time leftPotential leftPoisson,
    right.the_actual_poisson_equation_uniquely_fixes_the_potential rightCalculation.2.1.1
      time rightPotential rightPoisson]
  exact left.the_source_initial_problem_determines_its_fourier_electric_field right same
    leftCalculation rightCalculation nonzero time future

/-- The initial state is computed from the supplied distribution and Poisson law. -/
def initialModeState (readout : OperationalTransformFormulaReadout Time Velocity) : FourierModeState where
  distribution := fun velocity => readout.initialDistributionValueAt (readout.velocityAtCartesian velocity)
  potential := readout.potentialPrefactorValue * ∫ velocity : CartesianVelocity,
    readout.initialDistributionValueAt (readout.velocityAtCartesian velocity)

def modeStateAt (readout : OperationalTransformFormulaReadout Time Velocity) (time : Real) : FourierModeState where
  distribution := fun velocity => readout.timeSignalAt (readout.velocityAtCartesian velocity) time
  potential := readout.poissonPotentialValueAt (readout.timeAtReal time)

def InitialDensityDefinedAt (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  Integrable readout.initialModeState.distribution

def ModeDensityDefinedAt (readout : OperationalTransformFormulaReadout Time Velocity) (time : Real) : Prop :=
  Integrable (readout.modeStateAt time).distribution

def ZeroFreeInverseContourAt (readout : OperationalTransformFormulaReadout Time Velocity) : Prop :=
  ∀ coordinate : Real, readout.threeDimensionalPotentialDenominatorValueAt
    ((readout.inverseContourRealPart : Complex) + Complex.I * coordinate) ≠ 0

theorem the_same_initial_problem_is_reflexive
    (readout : OperationalTransformFormulaReadout Time Velocity) :
    readout.SameInitialValueProblemAt readout :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem the_explicit_initial_datum_recovers_the_zero_time_mode
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (datum : readout.InitialDatumAt) :
    readout.modeStateAt 0 = readout.initialModeState := by
  apply FourierModeState.ext
  · funext velocity
    exact datum (readout.velocityAtCartesian velocity)
  · change readout.potentialPrefactorValue *
      (∫ velocity : CartesianVelocity, readout.timeSignalAt (readout.velocityAtCartesian velocity) 0) =
        readout.potentialPrefactorValue * ∫ velocity : CartesianVelocity,
          readout.initialDistributionValueAt (readout.velocityAtCartesian velocity)
    apply congrArg (fun value : Complex => readout.potentialPrefactorValue * value)
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun velocity => datum (readout.velocityAtCartesian velocity))

theorem the_same_initial_problem_has_the_same_initial_mode
    (left right : OperationalTransformFormulaReadout Time Velocity)
    (same : left.SameInitialValueProblemAt right) :
    left.initialModeState = right.initialModeState := by
  have prefactor := (left.same_initial_problem_has_the_same_potential_data right same 0).1
  rcases same with ⟨_time, _timeAt, cartesian, _longitudinal, _wave, _charge, _mass, _contour, initial, _equilibrium⟩
  simp only [initialModeState, prefactor, initial, cartesian]

theorem source_reconstruction_determines_the_actual_mode_state
    (left right : OperationalTransformFormulaReadout Time Velocity)
    (same : left.SameInitialValueProblemAt right)
    (leftCalculation : left.CalculationInputsAt) (rightCalculation : right.CalculationInputsAt)
    (nonzero : left.ZeroFreeInverseContourAt)
    (time : Real) (future : 0 ≤ time) :
    left.modeStateAt time = right.modeStateAt time := by
  rcases eq_or_lt_of_le future with zero | positive
  · rw [← zero,
      left.the_explicit_initial_datum_recovers_the_zero_time_mode leftCalculation.2.2.2.2.1,
      right.the_explicit_initial_datum_recovers_the_zero_time_mode rightCalculation.2.2.2.2.1]
    exact left.the_same_initial_problem_has_the_same_initial_mode right same
  · have coordinates := leftCalculation.2.2.1.1
    have physicalFuture : 0 < left.timeCoordinateValueAt (left.timeAtReal time) := by
      rw [coordinates time future]
      exact positive
    have timeAt := same.2.1
    have cartesian := same.2.2.1
    apply FourierModeState.ext
    · funext velocity
      change left.evolvedDistributionValueAt (left.velocityAtCartesian velocity) (left.timeAtReal time) =
        right.evolvedDistributionValueAt (right.velocityAtCartesian velocity) (right.timeAtReal time)
      rw [← timeAt, ← cartesian]
      exact left.the_source_inverse_formula_determines_the_actual_future_distribution right same
        leftCalculation rightCalculation nonzero _ _ physicalFuture
    · change left.poissonPotentialValueAt (left.timeAtReal time) = right.poissonPotentialValueAt (right.timeAtReal time)
      rw [← timeAt]
      exact left.the_source_initial_problem_determines_its_poisson_potential right same
        leftCalculation rightCalculation nonzero _ physicalFuture

/-- Admissible operational solutions, with both charge-density moments defined.
No independent evolution or uniqueness predicate is supplied by a caller. -/
def modeDynamics (readout : OperationalTransformFormulaReadout Time Velocity) :
    PhysicsLogic.Paradigm.Dynamics.Dynamics FourierModeState Real where
  evolves time initial final := 0 ≤ time ∧ initial = readout.initialModeState ∧
    ∃ candidate : OperationalTransformFormulaReadout Time Velocity,
      readout.SameInitialValueProblemAt candidate ∧ candidate.CalculationInputsAt ∧
        candidate.InitialDensityDefinedAt ∧ candidate.ModeDensityDefinedAt time ∧
          final = candidate.modeStateAt time

theorem an_actual_admissible_readout_supplies_forward_mode_existence
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (calculation : readout.CalculationInputsAt) (initialDensity : readout.InitialDensityDefinedAt)
    (time : Real) (future : 0 ≤ time) (density : readout.ModeDensityDefinedAt time) :
    readout.modeDynamics.evolves time readout.initialModeState (readout.modeStateAt time) :=
  ⟨future, rfl, readout, readout.the_same_initial_problem_is_reflexive, calculation, initialDensity, density, rfl⟩

theorem the_source_reconstruction_derives_selected_mode_determinism
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (calculation : readout.CalculationInputsAt) (nonzero : readout.ZeroFreeInverseContourAt)
    (time : Real) :
    readout.modeDynamics.ForwardDeterministicAt time readout.initialModeState := by
  intro first second firstEvolution secondEvolution
  rcases firstEvolution with ⟨future, _initial, firstReadout, firstSame, firstCalculation, _firstInitial, _firstDensity, firstValue⟩
  rcases secondEvolution with ⟨_future, _initial, secondReadout, secondSame, secondCalculation, _secondInitial, _secondDensity, secondValue⟩
  rw [firstValue, secondValue]
  exact (readout.source_reconstruction_determines_the_actual_mode_state firstReadout firstSame
    calculation firstCalculation nonzero time future).symm.trans
      (readout.source_reconstruction_determines_the_actual_mode_state secondReadout secondSame
        calculation secondCalculation nonzero time future)

theorem actual_source_inputs_establish_nonvacuous_unique_mode_evolution
    (readout : OperationalTransformFormulaReadout Time Velocity)
    (calculation : readout.CalculationInputsAt) (nonzero : readout.ZeroFreeInverseContourAt)
    (initialDensity : readout.InitialDensityDefinedAt)
    (time : Real) (future : 0 ≤ time) (density : readout.ModeDensityDefinedAt time) :
    readout.modeDynamics.UniqueForwardEvolutionAt time readout.initialModeState :=
  PhysicsLogic.Paradigm.Dynamics.forward_existence_and_determinism_at_establish_unique_evolution_at
    readout.modeDynamics time readout.initialModeState
      ⟨readout.modeStateAt time, readout.an_actual_admissible_readout_supplies_forward_mode_existence
        calculation initialDensity time future density⟩
      (readout.the_source_reconstruction_derives_selected_mode_determinism calculation nonzero time)

theorem an_admissible_mode_evolution_retains_both_defined_charge_densities
    (readout : OperationalTransformFormulaReadout Time Velocity) (time : Real) (initial final : FourierModeState)
    (evolution : readout.modeDynamics.evolves time initial final) :
    0 ≤ time ∧ Integrable initial.distribution ∧ Integrable final.distribution := by
  rcases evolution with ⟨future, initialValue, candidate, same, _calculation, initialDensity, density, finalValue⟩
  rw [initialValue, finalValue]
  refine ⟨future, ?_, density⟩
  rw [readout.the_same_initial_problem_has_the_same_initial_mode candidate same]
  exact initialDensity


end OperationalTransformFormulaReadout

end

/-!
Source-scope diagnostics for p. 26. A transform sample is not the whole
inverse contour; a represented Fourier mode is not every spatial mode; and
the zero-wave Poisson equation leaves the constant potential undetermined.
The signal controls are operational examples, while the two-mode profiles
are actual initial electrostatic data, not claimed time-dependent solutions.
-/
namespace InitialValueControls

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter OperationalIntegrals

def decayingSignal (rate time : Real) : Complex := (Real.exp (-rate * time) : Real)

theorem the_decaying_laplace_integrand_is_the_actual_exponential
    (rate : Real) (parameter : Complex) (time : Real) :
    laplaceIntegrand (decayingSignal rate) parameter time =
      Complex.exp ((-parameter - (rate : Complex)) * time) := by
  unfold laplaceIntegrand decayingSignal
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem the_decaying_signal_has_its_actual_laplace_domain
    (rate : Real) (parameter : Complex) (positive : 0 < parameter.re + rate) :
    LaplaceExistsAt (decayingSignal rate) parameter := by
  have decay : (-parameter - (rate : Complex)).re < 0 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
    linarith
  change IntegrableOn (laplaceIntegrand (decayingSignal rate) parameter) (Ici 0)
  have integrand : laplaceIntegrand (decayingSignal rate) parameter =
      fun time : Real => Complex.exp ((-parameter - (rate : Complex)) * time) :=
    funext (the_decaying_laplace_integrand_is_the_actual_exponential rate parameter)
  rw [integrand]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_complex_Ioi decay 0

theorem the_decaying_signal_has_its_actual_resolvent
    (rate : Real) (parameter : Complex) (positive : 0 < parameter.re + rate) :
    laplaceValue (decayingSignal rate) parameter = 1 / (parameter + rate) := by
  have decay : (-parameter - (rate : Complex)).re < 0 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
    linarith
  unfold laplaceValue
  simp_rw [the_decaying_laplace_integrand_is_the_actual_exponential]
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_complex_Ioi decay]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show -parameter - (rate : Complex) = -(parameter + rate) by ring]
  exact neg_div_neg_eq _ _

def firstSignal : Real -> Complex := decayingSignal 1

def secondSignal (time : Real) : Complex :=
  2 * decayingSignal 1 time - 3 * decayingSignal 2 time + 2 * decayingSignal 3 time

theorem the_actual_decaying_signal_is_smooth (rate : Real) : ContDiff Real ⊤ (decayingSignal rate) := by
  exact Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

theorem both_actual_signals_are_smooth :
    ContDiff Real ⊤ firstSignal ∧ ContDiff Real ⊤ secondSignal := by
  constructor
  · exact the_actual_decaying_signal_is_smooth 1
  · exact ((contDiff_const.mul (the_actual_decaying_signal_is_smooth 1)).sub
      (contDiff_const.mul (the_actual_decaying_signal_is_smooth 2))).add
        (contDiff_const.mul (the_actual_decaying_signal_is_smooth 3))

theorem the_second_signal_is_a_real_positive_polynomial_of_the_decay (time : Real) :
    secondSignal time = ((Real.exp (-time) *
      (2 - 3 * Real.exp (-time) + 2 * Real.exp (-time) ^ 2) : Real) : Complex) := by
  have two : Real.exp (-(2 : Real) * time) = Real.exp (-time) ^ 2 := by
    rw [show -(2 : Real) * time = -time + -time by ring, Real.exp_add]
    ring
  have three : Real.exp (-(3 : Real) * time) = Real.exp (-time) ^ 3 := by
    rw [show -(3 : Real) * time = (-time + -time) + -time by ring, Real.exp_add, Real.exp_add]
    ring
  unfold secondSignal decayingSignal
  rw [two, three]
  simp only [neg_one_mul]
  push_cast
  ring

theorem both_signals_are_real_and_strictly_positive (time : Real) :
    0 < (firstSignal time).re ∧ (firstSignal time).im = 0 ∧
      0 < (secondSignal time).re ∧ (secondSignal time).im = 0 := by
  have positive : 0 < Real.exp (-time) := Real.exp_pos _
  have factor : 0 < 2 - 3 * Real.exp (-time) + 2 * Real.exp (-time) ^ 2 := by
    nlinarith [sq_nonneg (Real.exp (-time) - 3 / 4)]
  rw [the_second_signal_is_a_real_positive_polynomial_of_the_decay]
  simp only [firstSignal, decayingSignal, neg_one_mul, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨positive, trivial, mul_pos positive factor, trivial⟩

theorem both_signals_have_the_same_nonzero_initial_value :
    firstSignal 0 = 1 ∧ secondSignal 0 = 1 := by
  simp only [firstSignal, secondSignal, decayingSignal, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
  norm_num

theorem the_second_signal_has_an_actual_laplace_integral :
    LaplaceExistsAt secondSignal 1 := by
  have first : Integrable (laplaceIntegrand (decayingSignal 1) 1) (volume.restrict (Ici 0)) :=
    the_decaying_signal_has_its_actual_laplace_domain 1 1 (by norm_num)
  have second : Integrable (laplaceIntegrand (decayingSignal 2) 1) (volume.restrict (Ici 0)) :=
    the_decaying_signal_has_its_actual_laplace_domain 2 1 (by norm_num)
  have third : Integrable (laplaceIntegrand (decayingSignal 3) 1) (volume.restrict (Ici 0)) :=
    the_decaying_signal_has_its_actual_laplace_domain 3 1 (by norm_num)
  have integrand : laplaceIntegrand secondSignal 1 = fun time =>
      2 * laplaceIntegrand (decayingSignal 1) 1 time -
        3 * laplaceIntegrand (decayingSignal 2) 1 time +
          2 * laplaceIntegrand (decayingSignal 3) 1 time := by
    funext time
    unfold laplaceIntegrand secondSignal
    ring
  change Integrable (laplaceIntegrand secondSignal 1) (volume.restrict (Ici 0))
  rw [integrand]
  exact ((first.const_mul 2).sub (second.const_mul 3)).add (third.const_mul 2)

theorem both_actual_laplace_samples_are_one_half :
    laplaceValue firstSignal 1 = 1 / 2 ∧ laplaceValue secondSignal 1 = 1 / 2 := by
  have first : Integrable (laplaceIntegrand (decayingSignal 1) 1) (volume.restrict (Ici 0)) :=
    the_decaying_signal_has_its_actual_laplace_domain 1 1 (by norm_num)
  have second : Integrable (laplaceIntegrand (decayingSignal 2) 1) (volume.restrict (Ici 0)) :=
    the_decaying_signal_has_its_actual_laplace_domain 2 1 (by norm_num)
  have third : Integrable (laplaceIntegrand (decayingSignal 3) 1) (volume.restrict (Ici 0)) :=
    the_decaying_signal_has_its_actual_laplace_domain 3 1 (by norm_num)
  constructor
  · change laplaceValue (decayingSignal 1) 1 = _
    rw [the_decaying_signal_has_its_actual_resolvent 1 1 (by norm_num)]
    norm_num
  · have integrand : laplaceIntegrand secondSignal 1 = fun time =>
        2 * laplaceIntegrand (decayingSignal 1) 1 time -
          3 * laplaceIntegrand (decayingSignal 2) 1 time +
            2 * laplaceIntegrand (decayingSignal 3) 1 time := by
      funext time
      unfold laplaceIntegrand secondSignal
      ring
    unfold laplaceValue
    rw [integrand]
    have difference : Integrable (fun time =>
        2 * laplaceIntegrand (decayingSignal 1) 1 time - 3 * laplaceIntegrand (decayingSignal 2) 1 time)
        (volume.restrict (Ici 0)) := (first.const_mul 2).sub (second.const_mul 3)
    have addition := integral_add difference (third.const_mul 2)
    have subtraction := integral_sub (first.const_mul 2) (second.const_mul 3)
    rw [addition, subtraction, integral_const_mul, integral_const_mul, integral_const_mul]
    change 2 * laplaceValue (decayingSignal 1) 1 -
      3 * laplaceValue (decayingSignal 2) 1 + 2 * laplaceValue (decayingSignal 3) 1 = _
    rw [the_decaying_signal_has_its_actual_resolvent 1 1 (by norm_num),
      the_decaying_signal_has_its_actual_resolvent 2 1 (by norm_num),
      the_decaying_signal_has_its_actual_resolvent 3 1 (by norm_num)]
    norm_num

theorem the_positive_time_histories_have_different_computed_values :
    firstSignal (Real.log 3) = 1 / 3 ∧ secondSignal (Real.log 3) = 11 / 27 := by
  have exponential : Real.exp (-Real.log (3 : Real)) = 1 / 3 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  constructor
  · simp only [firstSignal, decayingSignal, neg_one_mul, exponential]
    norm_num
  · rw [the_second_signal_is_a_real_positive_polynomial_of_the_decay, exponential]
    norm_num

def SameInitialValueAndLaplaceSampleAt : Prop :=
  ContDiff Real ⊤ firstSignal ∧ ContDiff Real ⊤ secondSignal ∧
    (∀ time, 0 < (firstSignal time).re ∧ (firstSignal time).im = 0 ∧
      0 < (secondSignal time).re ∧ (secondSignal time).im = 0) ∧
    firstSignal 0 = 1 ∧ secondSignal 0 = 1 ∧
    LaplaceExistsAt firstSignal 1 ∧ LaplaceExistsAt secondSignal 1 ∧
    laplaceValue firstSignal 1 = laplaceValue secondSignal 1

theorem one_laplace_sample_and_the_initial_value_do_not_determine_the_history :
    SameInitialValueAndLaplaceSampleAt ∧
      ¬(∀ time : Real, 0 ≤ time -> firstSignal time = secondSignal time) := by
  refine ⟨⟨both_actual_signals_are_smooth.1, both_actual_signals_are_smooth.2,
    both_signals_are_real_and_strictly_positive,
    both_signals_have_the_same_nonzero_initial_value.1, both_signals_have_the_same_nonzero_initial_value.2,
    the_decaying_signal_has_its_actual_laplace_domain 1 1 (by norm_num),
    the_second_signal_has_an_actual_laplace_integral,
    both_actual_laplace_samples_are_one_half.1.trans both_actual_laplace_samples_are_one_half.2.symm⟩, ?_⟩
  intro agrees
  have impossible := agrees (Real.log 3) (Real.log_pos (by norm_num)).le
  rw [the_positive_time_histories_have_different_computed_values.1,
    the_positive_time_histories_have_different_computed_values.2] at impossible
  norm_num at impossible


def equilibriumDensity : CartesianVelocity -> Real :=
  KineticFormulaReadout.normalizedEquilibriumControl.equilibrium

def densityAmplitude : Real := 1 / (4 * Real.pi)

theorem the_initial_comparison_uses_an_actual_normalized_maxwellian :
    Integrable equilibriumDensity ∧ (∫ velocity, equilibriumDensity velocity) = 1 ∧
      ∀ velocity, 0 ≤ equilibriumDensity velocity := by
  have normalized := KineticFormulaReadout.normalized_maxwellian_control_realizes_source_equations.2.1
  exact ⟨normalized.1, normalized.2.2, normalized.2.1⟩

theorem the_computed_density_amplitude_is_small_and_positive :
    0 < densityAmplitude ∧ 2 * densityAmplitude < 1 := by
  have positive : 0 < 4 * Real.pi := by positivity
  have cancellation : densityAmplitude * (4 * Real.pi) = 1 :=
    div_mul_cancel₀ 1 positive.ne'
  refine ⟨by unfold densityAmplitude; positivity, ?_⟩
  have bound : 2 < 4 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [div_pos (by norm_num : (0 : Real) < 1) positive]

def realGaussianMode (weight potential : Real) : FourierModeState where
  distribution := fun velocity => ((weight * equilibriumDensity velocity : Real) : Complex)
  potential := potential

theorem the_gaussian_mode_has_its_actual_charge_density (weight potential : Real) :
    Integrable (realGaussianMode weight potential).distribution ∧
      (∫ velocity, (realGaussianMode weight potential).distribution velocity) = (weight : Complex) := by
  have normalized := the_initial_comparison_uses_an_actual_normalized_maxwellian
  refine ⟨(normalized.1.const_mul weight).ofReal, ?_⟩
  change (∫ velocity, ((weight * equilibriumDensity velocity : Real) : Complex)) = _
  rw [integral_complex_ofReal, integral_const_mul, normalized.2.1, mul_one]

def comparisonModes (extraAmplitude : Real) : Fin 2 -> FourierModeState :=
  ![realGaussianMode (-densityAmplitude) 1,
    realGaussianMode (-extraAmplitude * densityAmplitude) (extraAmplitude / 4)]

def comparisonWaveNumber : Fin 2 -> Real := ![1, 2]

def InitialModePoissonAt (state : FourierModeState) (waveNumber : Real) : Prop :=
  Integrable state.distribution ∧
    ((waveNumber ^ 2 : Real) : Complex) * state.potential =
      ((4 * Real.pi * (-1) : Real) : Complex) * ∫ velocity, state.distribution velocity

theorem both_comparison_modes_obey_the_actual_initial_poisson_equation
    (extraAmplitude : Real) (index : Fin 2) :
    0 < comparisonWaveNumber index ∧
      InitialModePoissonAt (comparisonModes extraAmplitude index) (comparisonWaveNumber index) := by
  have piNonzero := Real.pi_pos.ne'
  have piComplexNonzero : (Real.pi : Complex) ≠ 0 := Complex.ofReal_ne_zero.mpr piNonzero
  fin_cases index
  · refine ⟨by norm_num [comparisonWaveNumber],
      (the_gaussian_mode_has_its_actual_charge_density (-densityAmplitude) 1).1, ?_⟩
    change ((1 ^ 2 : Real) : Complex) * (1 : Complex) =
      ((4 * Real.pi * (-1) : Real) : Complex) *
        ∫ velocity, (realGaussianMode (-densityAmplitude) 1).distribution velocity
    rw [(the_gaussian_mode_has_its_actual_charge_density (-densityAmplitude) 1).2]
    unfold densityAmplitude
    push_cast
    field_simp [piComplexNonzero]
  · refine ⟨by norm_num [comparisonWaveNumber],
      (the_gaussian_mode_has_its_actual_charge_density (-extraAmplitude * densityAmplitude) (extraAmplitude / 4)).1, ?_⟩
    change ((2 ^ 2 : Real) : Complex) * ((extraAmplitude / 4 : Real) : Complex) =
      ((4 * Real.pi * (-1) : Real) : Complex) *
        ∫ velocity, (realGaussianMode (-extraAmplitude * densityAmplitude) (extraAmplitude / 4)).distribution velocity
    rw [(the_gaussian_mode_has_its_actual_charge_density (-extraAmplitude * densityAmplitude) (extraAmplitude / 4)).2]
    unfold densityAmplitude
    push_cast
    field_simp [piComplexNonzero]
    ring

def comparisonPotential (extraAmplitude position : Real) : Real :=
  Real.cos position + extraAmplitude / 4 * Real.cos (2 * position)

def comparisonField (extraAmplitude position : Real) : Real :=
  Real.sin position + extraAmplitude / 2 * Real.sin (2 * position)

def comparisonDistribution (extraAmplitude position : Real) (velocity : CartesianVelocity) : Real :=
  equilibriumDensity velocity *
    (1 - densityAmplitude * Real.cos position - extraAmplitude * densityAmplitude * Real.cos (2 * position))

theorem the_real_profiles_reconstruct_the_actual_two_mode_coefficients
    (extraAmplitude position : Real) (velocity : CartesianVelocity) :
    comparisonPotential extraAmplitude position =
        (comparisonModes extraAmplitude 0).potential.re * Real.cos position +
          (comparisonModes extraAmplitude 1).potential.re * Real.cos (2 * position) ∧
      comparisonField extraAmplitude position =
        (comparisonModes extraAmplitude 0).potential.re * Real.sin position +
          2 * (comparisonModes extraAmplitude 1).potential.re * Real.sin (2 * position) ∧
      comparisonDistribution extraAmplitude position velocity = equilibriumDensity velocity +
        ((comparisonModes extraAmplitude 0).distribution velocity).re * Real.cos position +
          ((comparisonModes extraAmplitude 1).distribution velocity).re * Real.cos (2 * position) := by
  simp only [comparisonPotential, comparisonField, comparisonDistribution,
    comparisonModes, realGaussianMode, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_re, one_mul]
  constructor
  · trivial
  constructor <;> ring

theorem the_actual_potential_gradient_is_the_negative_electric_field
    (extraAmplitude position : Real) :
    HasDerivAt (comparisonPotential extraAmplitude) (-comparisonField extraAmplitude position) position := by
  convert (Real.hasDerivAt_cos position).add
    (((hasDerivAt_id position).const_mul 2).cos.const_mul (extraAmplitude / 4)) using 1
  dsimp [comparisonPotential, comparisonField]
  ring

theorem the_actual_field_gradient_is_the_two_mode_charge_profile
    (extraAmplitude position : Real) :
    HasDerivAt (comparisonField extraAmplitude)
      (Real.cos position + extraAmplitude * Real.cos (2 * position)) position := by
  convert (Real.hasDerivAt_sin position).add
    (((hasDerivAt_id position).const_mul 2).sin.const_mul (extraAmplitude / 2)) using 1
  dsimp [comparisonField]
  ring

theorem the_complete_distribution_has_its_actual_density_integral
    (extraAmplitude position : Real) :
    Integrable (comparisonDistribution extraAmplitude position) ∧
      (∫ velocity, comparisonDistribution extraAmplitude position velocity) =
        1 - densityAmplitude * Real.cos position - extraAmplitude * densityAmplitude * Real.cos (2 * position) := by
  have normalized := the_initial_comparison_uses_an_actual_normalized_maxwellian
  refine ⟨normalized.1.mul_const _, ?_⟩
  change (∫ velocity, equilibriumDensity velocity * _) = _
  rw [integral_mul_const, normalized.2.1, one_mul]

theorem the_small_two_mode_perturbation_keeps_the_full_distribution_nonnegative
    (extraAmplitude : Real) (nonnegative : 0 ≤ extraAmplitude) (small : extraAmplitude ≤ 1)
    (position : Real) (velocity : CartesianVelocity) :
    0 ≤ comparisonDistribution extraAmplitude position velocity := by
  have amplitude := the_computed_density_amplitude_is_small_and_positive
  have first := mul_le_mul_of_nonneg_left (Real.cos_le_one position) amplitude.1.le
  have second := mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * position))
    (mul_nonneg nonnegative amplitude.1.le)
  have extra := mul_le_mul_of_nonneg_right small amplitude.1.le
  have factor : 0 ≤ 1 - densityAmplitude * Real.cos position -
      extraAmplitude * densityAmplitude * Real.cos (2 * position) := by nlinarith
  exact mul_nonneg
    (the_initial_comparison_uses_an_actual_normalized_maxwellian.2.2 velocity) factor

theorem the_real_initial_profiles_obey_poisson_with_the_actual_density_moment
    (extraAmplitude position : Real) :
    Integrable (fun velocity => comparisonDistribution extraAmplitude position velocity - equilibriumDensity velocity) ∧
      HasDerivAt (comparisonField extraAmplitude)
        (4 * Real.pi * (-1) *
          ∫ velocity, comparisonDistribution extraAmplitude position velocity - equilibriumDensity velocity) position := by
  have complete := the_complete_distribution_has_its_actual_density_integral extraAmplitude position
  have normalized := the_initial_comparison_uses_an_actual_normalized_maxwellian
  refine ⟨complete.1.sub normalized.1, ?_⟩
  rw [integral_sub complete.1 normalized.1, complete.2, normalized.2.1]
  have coefficient : 4 * Real.pi * (-1) *
      (1 - densityAmplitude * Real.cos position - extraAmplitude * densityAmplitude * Real.cos (2 * position) - 1) =
        Real.cos position + extraAmplitude * Real.cos (2 * position) := by
    unfold densityAmplitude
    field_simp
    ring
  rw [coefficient]
  exact the_actual_field_gradient_is_the_two_mode_charge_profile extraAmplitude position

def PhysicalTwoModeInitialDataAt (extraAmplitude : Real) : Prop :=
  KineticFormulaReadout.normalizedEquilibriumControl.PhysicalDomainAt ∧
    (∀ index, 0 < comparisonWaveNumber index ∧
      InitialModePoissonAt (comparisonModes extraAmplitude index) (comparisonWaveNumber index)) ∧
    (∀ position, Integrable (comparisonDistribution extraAmplitude position)) ∧
    (∀ position velocity, 0 ≤ comparisonDistribution extraAmplitude position velocity) ∧
    (∀ position, HasDerivAt (comparisonPotential extraAmplitude) (-comparisonField extraAmplitude position) position) ∧
    (∀ position,
      Integrable (fun velocity => comparisonDistribution extraAmplitude position velocity - equilibriumDensity velocity) ∧
        HasDerivAt (comparisonField extraAmplitude)
          (4 * Real.pi * (-1) *
            ∫ velocity, comparisonDistribution extraAmplitude position velocity - equilibriumDensity velocity) position) ∧
    ∀ position velocity,
      comparisonPotential extraAmplitude position =
        (comparisonModes extraAmplitude 0).potential.re * Real.cos position +
          (comparisonModes extraAmplitude 1).potential.re * Real.cos (2 * position) ∧
      comparisonField extraAmplitude position =
        (comparisonModes extraAmplitude 0).potential.re * Real.sin position +
          2 * (comparisonModes extraAmplitude 1).potential.re * Real.sin (2 * position) ∧
      comparisonDistribution extraAmplitude position velocity = equilibriumDensity velocity +
        ((comparisonModes extraAmplitude 0).distribution velocity).re * Real.cos position +
          ((comparisonModes extraAmplitude 1).distribution velocity).re * Real.cos (2 * position)

theorem the_constructed_initial_profiles_have_physical_positive_density_and_poisson_closure
    (extraAmplitude : Real) (nonnegative : 0 ≤ extraAmplitude) (small : extraAmplitude ≤ 1) :
    PhysicalTwoModeInitialDataAt extraAmplitude :=
  ⟨KineticFormulaReadout.normalized_maxwellian_control_realizes_source_equations.1,
    both_comparison_modes_obey_the_actual_initial_poisson_equation extraAmplitude,
    fun position => (the_complete_distribution_has_its_actual_density_integral extraAmplitude position).1,
    the_small_two_mode_perturbation_keeps_the_full_distribution_nonnegative extraAmplitude nonnegative small,
    the_actual_potential_gradient_is_the_negative_electric_field extraAmplitude,
    the_real_initial_profiles_obey_poisson_with_the_actual_density_moment extraAmplitude,
    the_real_profiles_reconstruct_the_actual_two_mode_coefficients extraAmplitude⟩

theorem the_extra_mode_changes_the_actual_field_at_a_computed_position :
    comparisonField 1 (Real.pi / 4) - comparisonField 0 (Real.pi / 4) = 1 / 2 := by
  norm_num [comparisonField, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]

def SameSelectedPhysicalModeAt : Prop :=
  PhysicalTwoModeInitialDataAt 0 ∧ PhysicalTwoModeInitialDataAt 1 ∧
    comparisonModes 0 0 = comparisonModes 1 0

theorem one_selected_fourier_mode_does_not_determine_the_complete_physical_field :
    SameSelectedPhysicalModeAt ∧ ¬(∀ position, comparisonField 0 position = comparisonField 1 position) := by
  refine ⟨⟨the_constructed_initial_profiles_have_physical_positive_density_and_poisson_closure
    0 (by norm_num) (by norm_num),
    the_constructed_initial_profiles_have_physical_positive_density_and_poisson_closure
      1 (by norm_num) (by norm_num), rfl⟩, ?_⟩
  intro agrees
  have difference := the_extra_mode_changes_the_actual_field_at_a_computed_position
  rw [agrees (Real.pi / 4)] at difference
  norm_num at difference

def zeroWaveReadout : OperationalTransformFormulaReadout Real CartesianVelocity where
  timeCoordinateValueAt := id
  timeAtReal := id
  velocityAtCartesian := id
  velocityXValueAt := fun velocity => velocity 0
  waveNumberValue := 0
  electronChargeValue := -1
  electronMassValue := 2 * Real.pi
  inverseContourRealPart := 1
  evolvedDistributionValueAt := fun _ _ => 0
  initialDistributionValueAt := fun _ => 0
  equilibriumDerivativeValueAt := fun velocity =>
    ((-2 * Real.pi * velocity 0 * equilibriumDensity velocity : Real) : Complex)
  transformedDistributionValueAt := fun _ _ => 0
  transformedPotentialValueAt := fun _ => 0
  reducedInitialDistributionValueAt := fun _ => 0
  reducedEquilibriumDerivativeValueAt := fun velocity =>
    ((-2 * Real.pi * velocity * Real.exp (-Real.pi * velocity ^ 2) : Real) : Complex)

theorem every_constant_potential_satisfies_the_actual_zero_wave_poisson_equation
    (potential : Complex) : zeroWaveReadout.TimeDomainPoissonClosureAt 0 potential := by
  refine ⟨integrable_zero _ _ _, ?_⟩
  simp [zeroWaveReadout, OperationalTransformFormulaReadout.velocityIntegralValue]

def PhysicalZeroWaveGaugeComparisonAt : Prop :=
  zeroWaveReadout.waveNumberValue = 0 ∧ zeroWaveReadout.electronChargeValue < 0 ∧
    0 < zeroWaveReadout.electronMassValue ∧
    zeroWaveReadout.TimeDomainPoissonClosureAt 0 0 ∧ zeroWaveReadout.TimeDomainPoissonClosureAt 0 1 ∧
    (realGaussianMode 0 0).electricField zeroWaveReadout.waveNumberValue =
      (realGaussianMode 0 1).electricField zeroWaveReadout.waveNumberValue ∧
    ∀ position : Real, deriv (fun _ : Real => (0 : Complex)) position =
      deriv (fun _ : Real => (1 : Complex)) position

theorem zero_wave_poisson_does_not_fix_the_constant_potential_but_the_fields_agree :
    PhysicalZeroWaveGaugeComparisonAt ∧
      (realGaussianMode 0 0).potential ≠ (realGaussianMode 0 1).potential := by
  refine ⟨⟨rfl, by norm_num [zeroWaveReadout], by dsimp [zeroWaveReadout]; positivity,
    every_constant_potential_satisfies_the_actual_zero_wave_poisson_equation 0,
    every_constant_potential_satisfies_the_actual_zero_wave_poisson_equation 1, ?_, ?_⟩, ?_⟩
  · simp [FourierModeState.electricField, zeroWaveReadout]
  · intro position
    simp
  · norm_num [realGaussianMode]


end

end InitialValueControls

/-!
Paper-local physical data and relation families. The structure carries no
proofs of Landau's calculations or conclusions.
-/
structure PlasmaFramework (T : Landau1946Types) where
  selectedPlasma : T.Plasma
  initialTime : T.Time
  selectedTime : T.Time
  ionBackground : T.IonBackground
  equilibriumDistribution : T.Distribution
  initialPerturbation : T.Distribution
  evolvedPerturbation : T.Distribution
  derivativeDiscontinuousPerturbation : T.Distribution
  selectedPotential : T.Potential
  selectedElectricField : T.ElectricField
  longWaveElectricField : T.ElectricField
  shortWaveElectricField : T.ElectricField
  nonsmoothElectricField : T.ElectricField
  selectedWaveVector : T.WaveVector
  longWaveVector : T.WaveVector
  shortWaveVector : T.WaveVector
  selectedVelocity : T.Velocity
  transformedDistribution : T.Transform
  transformedPotential : T.Transform
  deformedVelocityContour : T.Contour
  shiftedInverseContour : T.Contour
  movingVelocityPole : T.Pole
  dominantFieldPole : T.Pole
  velocityDistributionPole : T.Pole
  longWaveFrequency : T.Frequency
  shortWaveFrequency : T.Frequency
  velocityResolvedFrequency : T.Frequency
  externalFrequency : T.Frequency
  negativeResonanceFrequency : T.Frequency
  positiveResonanceFrequency : T.Frequency
  plasmaFrequency : T.Frequency
  selectedFieldDecrement : T.Decrement
  longWaveDecrement : T.Decrement
  shortWaveDecrement : T.Decrement
  positiveBranchDecrement : T.Decrement
  plasmaScale : T.Scale
  reflectingWall : T.Boundary
  appliedExternalField : T.ExternalField
  selectedDielectricValue : T.DielectricValue
  negativeDielectricValue : T.DielectricValue
  positiveDielectricValue : T.DielectricValue
  generalPenetrationProfile : T.PenetrationProfile
  farDistanceProfile : T.PenetrationProfile
  negativeResonanceProfile : T.PenetrationProfile
  positiveResonanceProfile : T.PenetrationProfile
  collisionlessLinearRegime : T.Regime
  longWaveRegime : T.Regime
  shortWaveRegime : T.Regime
  halfSpaceRegime : T.Regime

  waveNumberValueAt : T.WaveVector → Real
  scaleValueAt : T.Scale → Real
  frequencyValueAt : T.Frequency → Real
  decrementValueAt : T.Decrement → Real
  poleValueAt : T.Pole -> Complex
  potentialAmplitudeValueAt : T.Potential -> Real -> Complex
  electricFieldAmplitudeValueAt : T.Distribution -> T.ElectricField -> Real -> Complex
  longitudinalDistributionValueAt : T.Distribution -> Real -> Real -> Complex
  shortWaveAuxiliaryParameter : Real -> Real
  dielectricValueAt : T.DielectricValue → Real
  externalFieldAmplitudeValueAt : T.ExternalField → Real
  halfSpaceDistributionValueAt : Real → Real → Complex
  penetrationFieldValueAt : T.PenetrationProfile → Real → Complex
  penetrationFieldCorrectionValueAt : T.PenetrationProfile → Real → Complex
  bulkFieldAmplitudeValueAt : T.PenetrationProfile → Real
  halfSpaceKernelValueAt : Real → Complex
  zeroWaveNumberKernelValueAt : T.PenetrationProfile → Real
  halfSpaceFourierIntegralValueAt : (Real → Complex) → Complex
  resonantContourBypassOrientationValueAt : Real → Int
  farDistanceThresholdValueAt : T.PenetrationProfile → Real

  operationalTransformFormulaReadout :
    OperationalTransformFormulaReadout T.Time T.Velocity
  kineticFormulaReadout : KineticFormulaReadout
  cartesianVelocityValueAt : T.Velocity -> CartesianVelocity
  formulaTimeCoordinateRepresentsAt : (T.Time -> Real) -> Prop
  formulaVelocityXRepresentsAt :
    (T.Velocity -> Real) -> T.WaveVector -> Prop
  formulaWaveNumberRepresentsAt : Real -> T.WaveVector -> Prop
  formulaElectronChargeRepresentsAt : Real -> Prop
  formulaElectronMassRepresentsAt : Real -> Prop
  formulaEvolvedDistributionRepresentsAt :
    (T.Velocity -> T.Time -> Complex) ->
      T.Distribution -> T.WaveVector -> Prop
  formulaInitialDistributionRepresentsAt :
    (T.Velocity -> Complex) -> T.Distribution -> T.WaveVector -> Prop
  formulaEquilibriumDerivativeRepresentsAt :
    (T.Velocity -> Complex) -> T.Distribution -> T.WaveVector -> Prop
  formulaTransformedDistributionRepresentsAt :
    (Complex -> T.Velocity -> Complex) ->
      T.Transform -> T.Distribution -> T.WaveVector -> Prop
  formulaTransformedPotentialRepresentsAt :
    (Complex -> Complex) -> T.Transform -> T.Potential -> T.WaveVector -> Prop
  formulaOneSidedTimeIntegralRepresentsAt :
    ((T.Time -> Complex) -> Complex) -> Prop
  formulaInverseContourIntegralRepresentsAt :
    (Real -> Real -> (Complex -> Complex) -> Complex) -> Prop
  formulaVelocityIntegralRepresentsAt :
    ((T.Velocity -> Complex) -> Complex) -> Prop
  formulaReducedInitialDistributionRepresentsAt :
    (Real -> Complex) -> T.Distribution -> T.WaveVector -> Prop
  formulaReducedEquilibriumDerivativeRepresentsAt :
    (Real -> Complex) -> T.Distribution -> T.WaveVector -> Prop
  formulaRealLineIntegralRepresentsAt :
    ((Real -> Complex) -> Complex) -> Prop

  timeNotLaterThan : T.Time → T.Time → Prop
  initialDatumPreparedAt :
    InitialValueProtocol → T.Distribution → T.Plasma → T.Time → T.Regime → Prop
  electricFieldResponsePresentAt :
    T.ElectricField → T.Plasma → T.Time → T.Regime → Prop
  electricFieldDependsOnInitialDatumAt :
    T.ElectricField → InitialValueProtocol → T.Distribution → T.Plasma →
      T.Time → T.Time → T.Regime → Prop
  initialValueKernelSupportsAt :
    T.Plasma → T.Time → T.Time → T.Regime → Prop

  ionsStationaryIn : T.IonBackground → T.Regime → Prop
  electronElectronCollisionsNeglectedIn : T.Regime → Prop
  electronIonCollisionsNeglectedIn : T.Regime → Prop
  perturbationSmallRelativeTo :
    T.Distribution → T.Distribution → T.Regime → Prop
  linearizedKineticEquationSatisfiedBy :
    T.Distribution → T.Potential → T.WaveVector → T.Regime → Prop
  poissonEquationCouples :
    T.Distribution → T.Potential → T.WaveVector → T.Regime → Prop
  spatialFourierComponentsDecoupleIn : T.Regime → Prop
  waveVectorSelectedIn : T.WaveVector → T.Regime → Prop
  normalModeAnsatzAppliedAt : T.WaveVector → Prop
  normalModeVelocityIntegralDivergesAt : T.WaveVector → Prop
  principalValuePrescriptionUnjustifiedAt : T.WaveVector → Prop
  fixedWaveVectorAdmitsNonuniqueFrequency : T.WaveVector → Prop
  normalModesInsufficientForArbitraryInitialData : T.WaveVector → Prop

  laplaceTransformAppliedTo : T.Distribution → T.WaveVector → Prop
  transformedDistributionFormulaDerived :
    T.Transform → T.Distribution → T.WaveVector → Prop
  transformedPotentialFormulaDerived :
    T.Transform → T.Distribution → T.WaveVector → Prop
  velocityContourPassesBelowPole : T.Contour → T.Pole → Prop
  analyticallyContinuedIntoLeftHalfPlane :
    T.Transform → T.Contour → Prop
  inverseTransformContourShiftedLeft : T.Contour → T.Transform → Prop
  nearestSingularityControlsLateTime : T.Pole → T.Transform → Prop

  poleNearestToImaginaryAxis : T.Pole → T.Transform → Prop
  relevantFieldPolesLieInLeftHalfPlane : T.Transform → Prop
  dampingDiffersFromPrincipalValueNormalModeResult :
    T.WaveVector → T.Decrement → Prop

  waveVectorInRegime : T.WaveVector → T.Regime → Prop
  frequencyFormulaObtainedAt : T.Frequency → T.WaveVector → Prop
  frequencyCalculationReusedFromVlasov : T.Frequency → T.WaveVector → Prop
  detailedFrequencyCalculationOmittedInPaper : T.WaveVector → Prop
  decrementFormulaCalculatedAt :
    T.Decrement → T.WaveVector → T.Frequency → Prop
  initialDatumContinuous : T.Distribution → Prop
  initialDatumHasDiscontinuousDerivative : T.Distribution → Prop
  initialDataSingularityCanControlLateTime :
    T.Distribution → T.Pole → Prop
  initialDataSingularityIsPureImaginary : T.Distribution → T.Pole → Prop
  piecewiseLinearReplacementOf :
    T.Distribution → T.Distribution → Prop
  replacementChangesDampingQualitatively :
    T.Distribution → T.Distribution → Prop

  externalFieldMonochromaticLongitudinal :
    T.ExternalField → T.Frequency → Prop
  plasmaOccupiesHalfSpaceIn : T.Regime → Prop
  boundaryIsIdealReflectingWall : T.Boundary → Prop
  transverseFieldProblemExcluded : T.Regime → Prop
  dielectricBoundaryConditionAtInfinity :
    T.ExternalField → T.DielectricValue → T.Regime → Prop
  positiveImaginaryFrequencyPartIntroducedThenRemoved :
    T.Frequency → Prop
  finiteHalfSpaceSolutionSelectedByPrescription :
    T.PenetrationProfile → T.Frequency → Prop
  halfSpaceKineticEquationSolvedFor :
    T.PenetrationProfile → T.ExternalField → Prop
  oddSpatialExtensionAppliedTo : T.PenetrationProfile → Prop
  fourierHalfSpaceSolutionDerived : T.PenetrationProfile → Prop
  resonantVelocityIntegralPresent : T.PenetrationProfile → Prop
  resonantContourFixedByFrequencyPrescription :
    T.PenetrationProfile → T.Frequency → Prop

  firstFarTermClassifiedByDielectricSign :
    T.PenetrationProfile → T.DielectricValue → Prop
  profileHasStretchedExponentialAttenuation :
    T.PenetrationProfile → Prop
  profileHasPeriodicSpatialFactor : T.PenetrationProfile → Prop
  dielectricValueSmallNegative : T.DielectricValue → Prop
  dielectricValueSmallPositive : T.DielectricValue → Prop
  profileApproachesBulkFieldMonotonicallyExponentially :
    T.PenetrationProfile → T.DielectricValue → Prop
  profileDampedSpatiallyOscillatesAroundBulkField :
    T.PenetrationProfile → T.DielectricValue → Prop
  profileHasSmallSpatialDampingDecrement :
    T.PenetrationProfile → T.Decrement → Prop
  generalProfileRequiresNumericalEvaluation :
    T.PenetrationProfile → Prop
  generalProfileNotEvaluatedInClosedFormInPaper :
    T.PenetrationProfile → Prop

namespace PlasmaFramework

variable {T : Landau1946Types}

noncomputable section

def selectedTimeValue (framework : PlasmaFramework T) : Real :=
  framework.operationalTransformFormulaReadout.timeCoordinateValueAt framework.selectedTime

def initialModeState (framework : PlasmaFramework T) : FourierModeState :=
  framework.operationalTransformFormulaReadout.initialModeState

def evolvedModeState (framework : PlasmaFramework T) : FourierModeState :=
  framework.operationalTransformFormulaReadout.modeStateAt framework.selectedTimeValue

def selectedDynamics (framework : PlasmaFramework T) :
    PhysicsLogic.Paradigm.Dynamics.Dynamics FourierModeState Real :=
  framework.operationalTransformFormulaReadout.modeDynamics

def InitialModePrescribedAt (framework : PlasmaFramework T)
    (distribution : T.Distribution) (state : FourierModeState) : Prop :=
  framework.formulaInitialDistributionRepresentsAt
    framework.operationalTransformFormulaReadout.initialDistributionValueAt
      distribution framework.selectedWaveVector ∧ state = framework.initialModeState

end

def shortWaveAuxiliaryParameterValueAt (framework : PlasmaFramework T) (waveVector : T.WaveVector) : Real :=
  framework.shortWaveAuxiliaryParameter (framework.waveNumberValueAt waveVector)

def waveScaleProductBelowUnity (framework : PlasmaFramework T)
    (waveVector : T.WaveVector) (scale : T.Scale) : Prop :=
  0 < framework.waveNumberValueAt waveVector /\ 0 < framework.scaleValueAt scale /\
    framework.waveNumberValueAt waveVector * framework.scaleValueAt scale < 1

noncomputable def shortWaveFrequencyFamily (framework : PlasmaFramework T) : Real -> Real :=
  Wavelength.shortFrequencyEstimate framework.kineticFormulaReadout framework.shortWaveAuxiliaryParameter

noncomputable def shortWaveDecrementFamily (framework : PlasmaFramework T) : Real -> Real :=
  Wavelength.shortDecrementEstimate framework.kineticFormulaReadout framework.shortWaveAuxiliaryParameter

def potentialDampsWithDecrement (framework : PlasmaFramework T)
    (potential : T.Potential) (decrement : T.Decrement) : Prop :=
  LateTime.ExponentialEnvelope (framework.potentialAmplitudeValueAt potential)
    (framework.decrementValueAt decrement)

def electricFieldDampsWithDecrement (framework : PlasmaFramework T)
    (field : T.ElectricField) (decrement : T.Decrement) : Prop :=
  LateTime.ExponentialEnvelope
    (framework.electricFieldAmplitudeValueAt framework.initialPerturbation field)
    (framework.decrementValueAt decrement)

def fieldDampsForInitialDatum (framework : PlasmaFramework T)
    (datum : T.Distribution) (field : T.ElectricField) : Prop :=
  Filter.Tendsto (framework.electricFieldAmplitudeValueAt datum field)
    Filter.atTop (nhds 0)

def velocityDistributionPoleIsPureImaginary (framework : PlasmaFramework T)
    (pole : T.Pole) (waveVector : T.WaveVector) (velocity : T.Velocity) : Prop :=
  framework.poleValueAt pole = -Complex.I *
    ((framework.waveNumberValueAt waveVector * framework.cartesianVelocityValueAt velocity 0 : Real) : Complex)

def velocityResolvedFrequencyIsWaveNumberTimesVelocity (framework : PlasmaFramework T)
    (frequency : T.Frequency) (waveVector : T.WaveVector) (velocity : T.Velocity) : Prop :=
  framework.frequencyValueAt frequency =
    framework.waveNumberValueAt waveVector * framework.cartesianVelocityValueAt velocity 0

def velocityResolvedDistributionHasPersistentPhase (framework : PlasmaFramework T)
    (distribution : T.Distribution) (velocity : T.Velocity) (frequency : T.Frequency) : Prop :=
  ∃ coefficient : Complex, coefficient ≠ 0 /\
    LateTime.AsymptoticPhase
      (fun time => framework.longitudinalDistributionValueAt distribution time
        (framework.cartesianVelocityValueAt velocity 0))
      (framework.frequencyValueAt frequency) coefficient

def velocityResolvedDistributionOscillates (framework : PlasmaFramework T)
    (distribution : T.Distribution) (velocity : T.Velocity) (frequency : T.Frequency) : Prop :=
  framework.frequencyValueAt frequency ≠ 0 /\
    framework.velocityResolvedDistributionHasPersistentPhase distribution velocity frequency

def velocityResolvedDistributionDamps (framework : PlasmaFramework T)
    (distribution : T.Distribution) (velocity : T.Velocity) : Prop :=
  Filter.Tendsto (fun time => framework.longitudinalDistributionValueAt distribution time
    (framework.cartesianVelocityValueAt velocity 0)) Filter.atTop (nhds 0)

/-- Electric-field amplitude is obtained by the actual spatial derivative
of the selected Fourier potential, with no charge or mass factor. -/
def FieldReadoutRepresentsSelectedPhysicsAt (framework : PlasmaFramework T) : Prop :=
  framework.kineticFormulaReadout.waveNumber =
      framework.waveNumberValueAt framework.selectedWaveVector /\
    framework.potentialAmplitudeValueAt framework.selectedPotential =
      framework.kineticFormulaReadout.potential /\
    framework.electricFieldAmplitudeValueAt framework.initialPerturbation
        framework.selectedElectricField = fun time =>
      -Complex.I * (framework.kineticFormulaReadout.waveNumber : Complex) *
        framework.kineticFormulaReadout.potential time

/-- Equations (8)-(10) and p. 29 use genuine transverse marginals, including
the derivative of the reduced Maxwellian. These integrability conditions
exclude a zero value obtained from a nonintegrable Bochner integral. -/
def LongitudinalReadoutRepresentsSelectedPhysicsAt (framework : PlasmaFramework T) : Prop :=
  let kinetic := framework.kineticFormulaReadout
  let operational := framework.operationalTransformFormulaReadout
  kinetic.waveNumber = framework.waveNumberValueAt framework.selectedWaveVector /\
    framework.longitudinalDistributionValueAt framework.evolvedPerturbation =
      kinetic.longitudinalDistribution /\
    operational.reducedInitialDistributionValueAt = kinetic.longitudinalDistribution 0 /\
    operational.reducedEquilibriumDerivativeValueAt =
      (fun longitudinal => ((deriv kinetic.longitudinalEquilibrium longitudinal : Real) : Complex)) /\
    (∀ time longitudinal, 0 <= time -> MeasureTheory.Integrable
      (fun transverse : Fin 2 -> Real => kinetic.distribution time
        (KineticFormulaReadout.velocityVector longitudinal (transverse 0) (transverse 1)))) /\
    (∀ longitudinal, MeasureTheory.Integrable
      (fun transverse : Fin 2 -> Real => kinetic.equilibrium
        (KineticFormulaReadout.velocityVector longitudinal (transverse 0) (transverse 1))) /\
      DifferentiableAt Real kinetic.longitudinalEquilibrium longitudinal)

/-- Equations (1)-(5) and (6)-(10) describe the same physical component,
initial datum, electron charge, and potential. -/
def KineticFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : PlasmaFramework T) : Prop :=
  let kinetic := framework.kineticFormulaReadout
  let operational := framework.operationalTransformFormulaReadout
  kinetic.waveNumber = operational.waveNumberValue /\
    kinetic.particle.charge = operational.electronChargeValue /\
      kinetic.particle.mass = operational.electronMassValue /\
        (∀ velocity, framework.cartesianVelocityValueAt velocity 0 =
          operational.velocityXValueAt velocity) /\
        (∀ time velocity, kinetic.distribution (operational.timeCoordinateValueAt time)
            (framework.cartesianVelocityValueAt velocity) =
          operational.evolvedDistributionValueAt velocity time) /\
        (∀ velocity, kinetic.distribution 0 (framework.cartesianVelocityValueAt velocity) =
          operational.initialDistributionValueAt velocity) /\
        (∀ velocity,
          ((deriv (kinetic.longitudinalMode
            (framework.cartesianVelocityValueAt velocity 1)
            (framework.cartesianVelocityValueAt velocity 2)).equilibrium
              (framework.cartesianVelocityValueAt velocity 0) : Real) : Complex) =
            operational.equilibriumDerivativeValueAt velocity) /\
        (∀ velocity : CartesianVelocity,
          framework.cartesianVelocityValueAt (operational.velocityAtCartesian velocity) = velocity) /\
        (∀ parameter : Complex, 0 < parameter.re ->
          OperationalIntegrals.LaplaceExistsAt kinetic.potential parameter ∧
            operational.transformedPotentialValueAt parameter =
              OperationalIntegrals.laplaceValue kinetic.potential parameter)

def EquationsOneThroughFiveFormulaAt (framework : PlasmaFramework T) : Prop :=
  framework.KineticFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.kineticFormulaReadout.SourceFormulaAt

theorem cartesian_coverage_recovers_the_actual_velocity_integral
    (framework : PlasmaFramework T)
    (represented : framework.KineticFormulaReadoutRepresentsSelectedPhysicsAt)
    (integrand : CartesianVelocity -> Complex) :
    framework.operationalTransformFormulaReadout.velocityIntegralValue
        (fun velocity => integrand (framework.cartesianVelocityValueAt velocity)) =
      ∫ velocity : CartesianVelocity, integrand velocity := by
  rcases represented with ⟨_wave, _charge, _mass, _x, _distribution, _initial, _derivative, covers, _potential⟩
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall (fun velocity => congrArg integrand (covers velocity))

theorem future_operational_signal_is_the_selected_kinetic_distribution
    (framework : PlasmaFramework T)
    (represented : framework.KineticFormulaReadoutRepresentsSelectedPhysicsAt)
    (coordinates : framework.operationalTransformFormulaReadout.FutureTimeCoordinatesAt)
    (velocity : T.Velocity) (time : Real) (future : 0 <= time) :
    framework.operationalTransformFormulaReadout.timeSignalAt velocity time =
      framework.kineticFormulaReadout.distribution time (framework.cartesianVelocityValueAt velocity) := by
  rcases represented with ⟨_wave, _charge, _mass, _x, distribution, _rest⟩
  dsimp [OperationalTransformFormulaReadout.timeSignalAt]
  rw [← distribution, coordinates time future]

noncomputable section

open MeasureTheory

theorem the_initial_mode_distribution_is_the_actual_cartesian_initial_datum
    (framework : PlasmaFramework T)
    (represented : framework.KineticFormulaReadoutRepresentsSelectedPhysicsAt) :
    framework.initialModeState.distribution = framework.kineticFormulaReadout.distribution 0 := by
  rcases represented with ⟨_wave, _charge, _mass, _x, _distribution, initial, _derivative, covers, _potential⟩
  funext velocity
  change framework.operationalTransformFormulaReadout.initialDistributionValueAt
    (framework.operationalTransformFormulaReadout.velocityAtCartesian velocity) = _
  rw [← initial, covers]

theorem the_operational_mode_distribution_is_the_actual_cartesian_time_slice
    (framework : PlasmaFramework T)
    (represented : framework.KineticFormulaReadoutRepresentsSelectedPhysicsAt)
    (coordinates : framework.operationalTransformFormulaReadout.FutureTimeCoordinatesAt)
    (time : Real) (future : 0 ≤ time) :
    (framework.operationalTransformFormulaReadout.modeStateAt time).distribution =
      framework.kineticFormulaReadout.distribution time := by
  have covers := represented.2.2.2.2.2.2.2.1
  funext velocity
  change framework.operationalTransformFormulaReadout.timeSignalAt
    (framework.operationalTransformFormulaReadout.velocityAtCartesian velocity) time = _
  rw [framework.future_operational_signal_is_the_selected_kinetic_distribution
    represented coordinates _ time future, covers]

theorem the_source_initial_slice_has_an_integrable_mode_density
    (framework : PlasmaFramework T) (source : framework.EquationsOneThroughFiveFormulaAt) :
    framework.operationalTransformFormulaReadout.InitialDensityDefinedAt := by
  change Integrable framework.initialModeState.distribution
  rw [framework.the_initial_mode_distribution_is_the_actual_cartesian_initial_datum source.1]
  exact (source.2.2.2.2 0 (le_refl _)).1

theorem the_source_time_slice_has_an_integrable_mode_density
    (framework : PlasmaFramework T) (source : framework.EquationsOneThroughFiveFormulaAt)
    (coordinates : framework.operationalTransformFormulaReadout.FutureTimeCoordinatesAt)
    (time : Real) (future : 0 ≤ time) :
    framework.operationalTransformFormulaReadout.ModeDensityDefinedAt time := by
  change Integrable (framework.operationalTransformFormulaReadout.modeStateAt time).distribution
  rw [framework.the_operational_mode_distribution_is_the_actual_cartesian_time_slice source.1 coordinates time future]
  exact (source.2.2.2.2 time future).1

theorem the_source_kinetic_solution_supplies_time_domain_poisson_closure
    (framework : PlasmaFramework T) (source : framework.EquationsOneThroughFiveFormulaAt)
    (coordinates : framework.operationalTransformFormulaReadout.FutureTimeCoordinatesAt)
    (time : Real) (future : 0 ≤ time) :
    framework.operationalTransformFormulaReadout.TimeDomainPoissonClosureAt
      (framework.operationalTransformFormulaReadout.timeAtReal time)
      (framework.kineticFormulaReadout.potential time) := by
  refine ⟨framework.the_source_time_slice_has_an_integrable_mode_density source coordinates time future, ?_⟩
  change ((framework.operationalTransformFormulaReadout.waveNumberValue ^ 2 : Real) : Complex) *
      framework.kineticFormulaReadout.potential time =
    ((4 * Real.pi * framework.operationalTransformFormulaReadout.electronChargeValue : Real) : Complex) *
      ∫ velocity : CartesianVelocity, (framework.operationalTransformFormulaReadout.modeStateAt time).distribution velocity
  rw [framework.the_operational_mode_distribution_is_the_actual_cartesian_time_slice source.1 coordinates time future,
    ← source.1.1, ← source.1.2.1]
  exact (source.2.2.2.2 time future).2

theorem the_reconstructed_mode_potential_is_the_actual_kinetic_potential
    (framework : PlasmaFramework T) (source : framework.EquationsOneThroughFiveFormulaAt)
    (coordinates : framework.operationalTransformFormulaReadout.FutureTimeCoordinatesAt)
    (time : Real) (future : 0 ≤ time) :
    (framework.operationalTransformFormulaReadout.modeStateAt time).potential =
      framework.kineticFormulaReadout.potential time := by
  have waveNonzero : framework.operationalTransformFormulaReadout.waveNumberValue ≠ 0 := by
    rw [← source.1.1]
    exact source.2.1.2.2.1
  exact (framework.operationalTransformFormulaReadout.the_actual_poisson_equation_uniquely_fixes_the_potential
    waveNonzero _ _ (framework.the_source_kinetic_solution_supplies_time_domain_poisson_closure
      source coordinates time future)).symm

theorem the_reconstructed_mode_field_is_the_actual_selected_field
    (framework : PlasmaFramework T) (source : framework.EquationsOneThroughFiveFormulaAt)
    (field : framework.FieldReadoutRepresentsSelectedPhysicsAt)
    (coordinates : framework.operationalTransformFormulaReadout.FutureTimeCoordinatesAt)
    (time : Real) (future : 0 ≤ time) :
    (framework.operationalTransformFormulaReadout.modeStateAt time).electricField
      framework.operationalTransformFormulaReadout.waveNumberValue =
        framework.electricFieldAmplitudeValueAt framework.initialPerturbation
          framework.selectedElectricField time := by
  unfold FourierModeState.electricField
  rw [framework.the_reconstructed_mode_potential_is_the_actual_kinetic_potential source coordinates time future,
    ← source.1.1, field.2.2]

theorem the_source_data_realize_the_actual_selected_mode_evolution
    (framework : PlasmaFramework T) (source : framework.EquationsOneThroughFiveFormulaAt)
    (calculation : framework.operationalTransformFormulaReadout.CalculationInputsAt)
    (future : 0 ≤ framework.selectedTimeValue) :
    framework.selectedDynamics.evolves framework.selectedTimeValue
      framework.initialModeState framework.evolvedModeState := by
  exact framework.operationalTransformFormulaReadout.an_actual_admissible_readout_supplies_forward_mode_existence
    calculation (framework.the_source_initial_slice_has_an_integrable_mode_density source)
      framework.selectedTimeValue future
        (framework.the_source_time_slice_has_an_integrable_mode_density source
          calculation.2.2.1.1 framework.selectedTimeValue future)

theorem the_source_data_derive_unique_selected_mode_evolution
    (framework : PlasmaFramework T) (source : framework.EquationsOneThroughFiveFormulaAt)
    (calculation : framework.operationalTransformFormulaReadout.CalculationInputsAt)
    (nonzero : framework.operationalTransformFormulaReadout.ZeroFreeInverseContourAt)
    (future : 0 ≤ framework.selectedTimeValue) :
    framework.selectedDynamics.UniqueForwardEvolutionAt framework.selectedTimeValue framework.initialModeState := by
  exact framework.operationalTransformFormulaReadout.actual_source_inputs_establish_nonvacuous_unique_mode_evolution
    calculation nonzero (framework.the_source_initial_slice_has_an_integrable_mode_density source)
      framework.selectedTimeValue future
        (framework.the_source_time_slice_has_an_integrable_mode_density source
          calculation.2.2.1.1 framework.selectedTimeValue future)

end

/-- In Landau's large-wave-number regime the actual decrement dominates. -/
def shortWaveFrequencyBelowDecrement
    (framework : PlasmaFramework T)
    (frequency : T.Frequency) (decrement : T.Decrement)
    (_waveVector : T.WaveVector) : Prop :=
  framework.frequencyValueAt frequency < framework.decrementValueAt decrement

/--
Landau's equation-(6)-(10) readout is tied to the selected wave vector,
initial perturbation, equilibrium distribution, transformed distribution,
transformed potential, and actual integration operations. The abstract
paper objects remain distinct from complex-valued source data until these
bridges are supplied.
-/
def OperationalTransformFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : PlasmaFramework T) : Prop :=
  framework.formulaTimeCoordinateRepresentsAt
      framework.operationalTransformFormulaReadout.timeCoordinateValueAt /\
    framework.operationalTransformFormulaReadout.timeCoordinateValueAt
        framework.initialTime = 0 /\
      framework.formulaVelocityXRepresentsAt
          framework.operationalTransformFormulaReadout.velocityXValueAt
            framework.selectedWaveVector /\
        framework.formulaWaveNumberRepresentsAt
            framework.operationalTransformFormulaReadout.waveNumberValue
              framework.selectedWaveVector /\
          framework.formulaElectronChargeRepresentsAt
              framework.operationalTransformFormulaReadout.electronChargeValue /\
            framework.formulaElectronMassRepresentsAt
                framework.operationalTransformFormulaReadout.electronMassValue /\
              framework.formulaEvolvedDistributionRepresentsAt
                  framework.operationalTransformFormulaReadout.evolvedDistributionValueAt
                  framework.evolvedPerturbation framework.selectedWaveVector /\
                framework.formulaInitialDistributionRepresentsAt
                    framework.operationalTransformFormulaReadout.initialDistributionValueAt
                    framework.initialPerturbation framework.selectedWaveVector /\
                  framework.formulaEquilibriumDerivativeRepresentsAt
                      framework.operationalTransformFormulaReadout.equilibriumDerivativeValueAt
                      framework.equilibriumDistribution
                        framework.selectedWaveVector /\
                    framework.formulaTransformedDistributionRepresentsAt
                        framework.operationalTransformFormulaReadout.transformedDistributionValueAt
                        framework.transformedDistribution
                          framework.initialPerturbation
                            framework.selectedWaveVector /\
                      framework.formulaTransformedPotentialRepresentsAt
                          framework.operationalTransformFormulaReadout.transformedPotentialValueAt
                          framework.transformedPotential
                            framework.selectedPotential
                              framework.selectedWaveVector /\
                        framework.formulaOneSidedTimeIntegralRepresentsAt
                            framework.operationalTransformFormulaReadout.oneSidedTimeIntegralValue /\
                          framework.formulaInverseContourIntegralRepresentsAt
                              framework.operationalTransformFormulaReadout.inverseContourIntegralValueAt /\
                            framework.formulaVelocityIntegralRepresentsAt
                                framework.operationalTransformFormulaReadout.velocityIntegralValue /\
                              framework.formulaReducedInitialDistributionRepresentsAt
                                  framework.operationalTransformFormulaReadout.reducedInitialDistributionValueAt
                                  framework.initialPerturbation
                                    framework.selectedWaveVector /\
                                framework.formulaReducedEquilibriumDerivativeRepresentsAt
                                    framework.operationalTransformFormulaReadout.reducedEquilibriumDerivativeValueAt
                                    framework.equilibriumDistribution
                                      framework.selectedWaveVector /\
                                  framework.formulaRealLineIntegralRepresentsAt
                                    framework.operationalTransformFormulaReadout.realLineIntegralValue

/-- Landau's displayed equations (6)-(10), attached to the selected plasma
quantities rather than stored as a free-standing complex-valued formula. -/
def EquationsSixThroughTenFormulaAt
    (framework : PlasmaFramework T) : Prop :=
  framework.OperationalTransformFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.operationalTransformFormulaReadout.EquationsSixThroughTenAt

/-- Landau's selected initial-data problem as a temporal response context. -/
def toInitialValueResponseCausalityContext
    (framework : PlasmaFramework T) :
    ResponseCausalityContext
      T.Plasma InitialValueProtocol T.Distribution T.ElectricField
        T.Time T.Regime where
  notLaterThan := framework.timeNotLaterThan
  stimulusPresentAt := framework.initialDatumPreparedAt
  responsePresentAt := framework.electricFieldResponsePresentAt
  responseDependsOnAt := framework.electricFieldDependsOnInitialDatumAt
  responseKernelSupportsAt := framework.initialValueKernelSupportsAt

def RetardedInitialValueFieldAt
    (framework : PlasmaFramework T) : Prop :=
  framework.toInitialValueResponseCausalityContext.RetardedResponseAt
    .oneSidedOperationalMethod framework.initialPerturbation
      framework.selectedElectricField framework.selectedPlasma
        framework.collisionlessLinearRegime

/-!
Exact temporal-support output of the one-sided operational transform. The
Laplace integral, transformed formulas, and inverse transform remain imported
as paper-local calculation predicates.

Primary-source anchor: pp. 26-27, equations (6)-(10).
-/
def OneSidedInitialValueKernelCalculation
    (framework : PlasmaFramework T) : Prop :=
  framework.toInitialValueResponseCausalityContext.KernelPastSupportedAt
      framework.selectedPlasma framework.collisionlessLinearRegime ∧
    framework.toInitialValueResponseCausalityContext.KernelRepresentsResponseAt
        .oneSidedOperationalMethod framework.initialPerturbation
          framework.selectedElectricField framework.selectedPlasma
            framework.collisionlessLinearRegime ∧
      framework.initialDatumPreparedAt
          .oneSidedOperationalMethod framework.initialPerturbation
            framework.selectedPlasma framework.initialTime
              framework.collisionlessLinearRegime ∧
        framework.electricFieldResponsePresentAt
            framework.selectedElectricField framework.selectedPlasma
              framework.selectedTime framework.collisionlessLinearRegime ∧
          framework.initialValueKernelSupportsAt
            framework.selectedPlasma framework.initialTime
              framework.selectedTime framework.collisionlessLinearRegime

theorem one_sided_initial_value_kernel_realizes_retarded_field
    (framework : PlasmaFramework T)
    (calculation : framework.OneSidedInitialValueKernelCalculation) :
    framework.RetardedInitialValueFieldAt := by
  apply
    framework.toInitialValueResponseCausalityContext
      |>.retarded_kernel_representation_with_witness_realizes_retarded_response
        .oneSidedOperationalMethod framework.initialPerturbation
          framework.selectedElectricField framework.selectedPlasma
            framework.collisionlessLinearRegime
        calculation.1 calculation.2.1
  exact
    ⟨framework.initialTime, framework.selectedTime,
      calculation.2.2.1, calculation.2.2.2.1,
        calculation.2.2.2.2⟩

def CollisionlessInitialValueSetup
    (framework : PlasmaFramework T) : Prop :=
  framework.ionsStationaryIn
      framework.ionBackground framework.collisionlessLinearRegime ∧
    framework.electronElectronCollisionsNeglectedIn
        framework.collisionlessLinearRegime ∧
      framework.electronIonCollisionsNeglectedIn
          framework.collisionlessLinearRegime ∧
        framework.perturbationSmallRelativeTo
            framework.evolvedPerturbation framework.equilibriumDistribution
              framework.collisionlessLinearRegime ∧
          framework.linearizedKineticEquationSatisfiedBy
              framework.evolvedPerturbation framework.selectedPotential
                framework.selectedWaveVector
                  framework.collisionlessLinearRegime ∧
            framework.poissonEquationCouples
                framework.evolvedPerturbation framework.selectedPotential
                  framework.selectedWaveVector
                    framework.collisionlessLinearRegime ∧
              framework.spatialFourierComponentsDecoupleIn
                  framework.collisionlessLinearRegime ∧
                framework.waveVectorSelectedIn
                    framework.selectedWaveVector
                      framework.collisionlessLinearRegime ∧
                  framework.InitialModePrescribedAt
                    framework.initialPerturbation framework.initialModeState /\
                    framework.EquationsOneThroughFiveFormulaAt

theorem collisionless_initial_value_setup_retains_actual_kinetic_and_poisson_equations
    (framework : PlasmaFramework T)
    (setup : framework.CollisionlessInitialValueSetup) :
    framework.EquationsOneThroughFiveFormulaAt := by
  rcases setup with ⟨_, _, _, _, _, _, _, _, _, formulas⟩
  exact formulas

/--
Landau's actual Fourier wave vector is the shared description. The evolved
electron perturbation, equilibrium electron reference, fixed ion background,
linear kinetic equation, and electron-density Poisson closure stay separate.
-/
def toCollisionlessKineticPoissonContext
    (framework : PlasmaFramework T) :
    CollisionlessKineticPoissonContext
      T.WaveVector T.Plasma T.Distribution T.Potential T.Regime where
  selectedDescription := framework.selectedWaveVector
  selectedPlasma := framework.selectedPlasma
  selectedPrimaryDistribution := framework.evolvedPerturbation
  selectedBackgroundDistribution := framework.equilibriumDistribution
  selectedPotential := framework.selectedPotential
  selectedRegime := framework.collisionlessLinearRegime
  selectedEquationBranch := .linearizedFourierInitialValue
  selectedBackgroundTreatment := .fixedNeutralizingIonBackground
  validity.validAt := fun waveVector regime =>
    framework.waveVectorSelectedIn waveVector regime /\
      framework.spatialFourierComponentsDecoupleIn regime
  descriptionModelsPlasmaAt := fun waveVector plasma regime =>
    waveVector = framework.selectedWaveVector /\
      plasma = framework.selectedPlasma /\
        framework.waveVectorSelectedIn waveVector regime
  equationBranchSupportsBackgroundAt :=
    fun branch background waveVector plasma regime =>
      branch = .linearizedFourierInitialValue /\
        background = .fixedNeutralizingIonBackground /\
          waveVector = framework.selectedWaveVector /\
            plasma = framework.selectedPlasma /\
              regime = framework.collisionlessLinearRegime
  primaryDistributionSelectedAt :=
    fun distribution waveVector plasma regime =>
      distribution = framework.evolvedPerturbation /\
        waveVector = framework.selectedWaveVector /\
          plasma = framework.selectedPlasma /\
            framework.perturbationSmallRelativeTo
              distribution framework.equilibriumDistribution regime
  backgroundDistributionSelectedAt :=
    fun distribution waveVector plasma regime =>
      distribution = framework.equilibriumDistribution /\
        waveVector = framework.selectedWaveVector /\
          plasma = framework.selectedPlasma /\
            framework.ionsStationaryIn framework.ionBackground regime
  electrostaticPotentialSelectedAt :=
    fun potential waveVector plasma regime =>
      potential = framework.selectedPotential /\
        waveVector = framework.selectedWaveVector /\
          plasma = framework.selectedPlasma /\
            framework.waveVectorSelectedIn waveVector regime
  interparticleCollisionsNeglectedAt := fun waveVector plasma regime =>
    waveVector = framework.selectedWaveVector /\
      plasma = framework.selectedPlasma /\
        framework.electronElectronCollisionsNeglectedIn regime /\
          framework.electronIonCollisionsNeglectedIn regime
  collisionlessKineticEquationSatisfiedAt :=
    fun branch distribution reference potential waveVector plasma regime =>
      branch = .linearizedFourierInitialValue /\
        distribution = framework.evolvedPerturbation /\
          reference = framework.equilibriumDistribution /\
            potential = framework.selectedPotential /\
              waveVector = framework.selectedWaveVector /\
                plasma = framework.selectedPlasma /\
                  framework.linearizedKineticEquationSatisfiedBy
                    distribution potential waveVector regime
  electrostaticPoissonClosureSatisfiedAt :=
    fun background distribution reference potential waveVector plasma regime =>
      background = .fixedNeutralizingIonBackground /\
        distribution = framework.evolvedPerturbation /\
          reference = framework.equilibriumDistribution /\
            potential = framework.selectedPotential /\
              waveVector = framework.selectedWaveVector /\
                plasma = framework.selectedPlasma /\
                  framework.poissonEquationCouples
                    distribution potential waveVector regime
  kineticPoissonSelfConsistencyCalculatedAt :=
    fun branch background distribution reference potential waveVector
        plasma regime =>
      branch = .linearizedFourierInitialValue /\
        background = .fixedNeutralizingIonBackground /\
          distribution = framework.evolvedPerturbation /\
            reference = framework.equilibriumDistribution /\
              potential = framework.selectedPotential /\
                waveVector = framework.selectedWaveVector /\
                  plasma = framework.selectedPlasma /\
                    framework.linearizedKineticEquationSatisfiedBy
                        distribution potential waveVector regime /\
                      framework.poissonEquationCouples
                        distribution potential waveVector regime /\
                          framework.EquationsOneThroughFiveFormulaAt

/--
The paper's fixed-ion setup directly supplies both collisionless equations;
no contour deformation, damping, or BGK trapped population is assumed.
-/
theorem
    collisionless_landau_initial_value_setup_realizes_nonvacuous_kinetic_poisson
    (framework : PlasmaFramework T)
    (setup : framework.CollisionlessInitialValueSetup) :
    framework.toCollisionlessKineticPoissonContext
      |>.NonvacuousCollisionlessKineticPoissonAt := by
  obtain ⟨fixedIons, electronCollisions, ionCollisions, smallPerturbation,
      kinetic, poisson, fourierDecoupling, selectedWave,
      _initialDatum, kineticFormulas⟩ := setup
  simp [CollisionlessKineticPoissonContext.NonvacuousCollisionlessKineticPoissonAt,
    CollisionlessKineticPoissonContext.SelectedCollisionlessKineticPlasmaSetupAt,
    CollisionlessKineticPoissonContext.SelectedSelfConsistentCollisionlessKineticPoissonAt,
    CollisionlessKineticPoissonContext.SelectedCollisionlessKineticEquationAt,
    CollisionlessKineticPoissonContext.SelectedElectrostaticPoissonClosureAt,
    toCollisionlessKineticPoissonContext, fixedIons, electronCollisions,
    ionCollisions, smallPerturbation, kinetic, poisson, fourierDecoupling,
    selectedWave, kineticFormulas]

/-- Landau provenance separately requires the actual one-sided formulas. -/
def landauCollisionlessKineticPoissonDerivationObtains
    (framework : PlasmaFramework T) :
    LandauCollisionlessKineticPoissonDerivation -> Prop
  | .fixedIonLinearizedFourierKineticPoissonAndOneSidedInitialValue =>
      framework.CollisionlessInitialValueSetup /\
        framework.EquationsSixThroughTenFormulaAt

def NormalModeFailureAssessment
    (framework : PlasmaFramework T) : Prop :=
  framework.CollisionlessInitialValueSetup →
    framework.normalModeAnsatzAppliedAt framework.selectedWaveVector ∧
      framework.normalModeVelocityIntegralDivergesAt
          framework.selectedWaveVector ∧
        framework.principalValuePrescriptionUnjustifiedAt
            framework.selectedWaveVector ∧
          framework.fixedWaveVectorAdmitsNonuniqueFrequency
              framework.selectedWaveVector ∧
            framework.normalModesInsufficientForArbitraryInitialData
              framework.selectedWaveVector

def NormalModeInsufficiencyResult
    (framework : PlasmaFramework T) : Prop :=
  framework.CollisionlessInitialValueSetup ∧
    framework.normalModeAnsatzAppliedAt framework.selectedWaveVector ∧
      framework.normalModeVelocityIntegralDivergesAt
          framework.selectedWaveVector ∧
        framework.principalValuePrescriptionUnjustifiedAt
            framework.selectedWaveVector ∧
          framework.fixedWaveVectorAdmitsNonuniqueFrequency
              framework.selectedWaveVector ∧
            framework.normalModesInsufficientForArbitraryInitialData
              framework.selectedWaveVector

theorem divergent_normal_mode_integral_does_not_solve_arbitrary_initial_data
    (framework : PlasmaFramework T)
    (setup : framework.CollisionlessInitialValueSetup)
    (assessment : framework.NormalModeFailureAssessment) :
    framework.NormalModeInsufficiencyResult :=
  ⟨setup, assessment setup⟩

def TransformFormulaResult (framework : PlasmaFramework T) : Prop :=
  framework.laplaceTransformAppliedTo
      framework.evolvedPerturbation framework.selectedWaveVector ∧
    framework.transformedDistributionFormulaDerived
        framework.transformedDistribution framework.initialPerturbation
          framework.selectedWaveVector ∧
      framework.transformedPotentialFormulaDerived
          framework.transformedPotential framework.initialPerturbation
            framework.selectedWaveVector ∧
        framework.FieldReadoutRepresentsSelectedPhysicsAt ∧
          framework.EquationsSixThroughTenFormulaAt

/-- The transformed-formula result retains Landau's displayed equations
(6)-(10), not only a named transform calculation. -/
theorem transform_formula_result_retains_equations_six_through_ten
    (framework : PlasmaFramework T)
    (formulas : framework.TransformFormulaResult) :
    framework.EquationsSixThroughTenFormulaAt :=
  formulas.2.2.2.2

/-- The source calculation supplies transform interpretation and lower
integrated equations, not the desired quotient formulas (8)-(10). -/
def TransformCalculationInputs (framework : PlasmaFramework T) : Prop :=
  framework.laplaceTransformAppliedTo
      framework.evolvedPerturbation framework.selectedWaveVector ∧
    framework.transformedDistributionFormulaDerived
      framework.transformedDistribution framework.initialPerturbation framework.selectedWaveVector ∧
    framework.transformedPotentialFormulaDerived
      framework.transformedPotential framework.initialPerturbation framework.selectedWaveVector ∧
    framework.FieldReadoutRepresentsSelectedPhysicsAt ∧
    framework.OperationalTransformFormulaReadoutRepresentsSelectedPhysicsAt ∧
      framework.operationalTransformFormulaReadout.CalculationInputsAt

theorem lower_transform_calculation_derives_the_formula_result
    (framework : PlasmaFramework T) (inputs : framework.TransformCalculationInputs) :
    framework.TransformFormulaResult := by
  rcases inputs with ⟨applied, distribution, potential, field, represents, operational⟩
  exact ⟨applied, distribution, potential, field, represents,
    framework.operationalTransformFormulaReadout.lower_operational_inputs_derive_equations_six_through_ten
      operational⟩

/-- The source supplies actual transform inputs, temporal response support,
a future time, and a regular inverse contour, not an evolution or uniqueness
conclusion. The kinetic/Poisson setup supplies the defined time-slice moments. -/
def LaplaceInitialValueCalculation
    (framework : PlasmaFramework T) : Prop :=
  framework.NormalModeInsufficiencyResult →
    framework.TransformCalculationInputs ∧
      framework.OneSidedInitialValueKernelCalculation ∧
        0 ≤ framework.selectedTimeValue ∧
          framework.operationalTransformFormulaReadout.ZeroFreeInverseContourAt

def InitialValueSolutionResult
    (framework : PlasmaFramework T) : Prop :=
  framework.NormalModeInsufficiencyResult ∧
    framework.TransformFormulaResult ∧
      framework.RetardedInitialValueFieldAt ∧
        framework.selectedDynamics.evolves framework.selectedTimeValue
          framework.initialModeState framework.evolvedModeState ∧
        framework.selectedDynamics.UniqueForwardEvolutionAt
          framework.selectedTimeValue framework.initialModeState

theorem laplace_formulas_establish_nonvacuous_deterministic_evolution
    (framework : PlasmaFramework T)
    (normalModeResult : framework.NormalModeInsufficiencyResult)
    (calculation : framework.LaplaceInitialValueCalculation) :
    framework.InitialValueSolutionResult := by
  rcases calculation normalModeResult with
    ⟨inputs, temporalSupport, future, nonzero⟩
  have formulas := framework.lower_transform_calculation_derives_the_formula_result inputs
  have retarded :=
    framework.one_sided_initial_value_kernel_realizes_retarded_field
      temporalSupport
  have source := framework.collisionless_initial_value_setup_retains_actual_kinetic_and_poisson_equations
    normalModeResult.1
  have operations := inputs.2.2.2.2.2
  have evolution := framework.the_source_data_realize_the_actual_selected_mode_evolution source operations future
  have unique := framework.the_source_data_derive_unique_selected_mode_evolution source operations nonzero future
  exact ⟨normalModeResult, formulas, retarded, evolution, unique⟩

theorem laplace_solution_realizes_retarded_initial_value_field
    (framework : PlasmaFramework T)
    (normalModeResult : framework.NormalModeInsufficiencyResult)
    (calculation : framework.LaplaceInitialValueCalculation) :
    framework.RetardedInitialValueFieldAt :=
  (framework.laplace_formulas_establish_nonvacuous_deterministic_evolution
    normalModeResult calculation).2.2.1

theorem laplace_solution_realizes_nonvacuous_unique_forward_evolution
    (framework : PlasmaFramework T)
    (normalModeResult : framework.NormalModeInsufficiencyResult)
    (calculation : framework.LaplaceInitialValueCalculation) :
    framework.selectedDynamics.UniqueForwardEvolutionAt
      framework.selectedTimeValue framework.initialModeState :=
  (framework.laplace_formulas_establish_nonvacuous_deterministic_evolution
    normalModeResult calculation).2.2.2.2

/-- Finished outputs retain the actual selected distribution and electric
field without reconstructing stronger calculation inputs backward. -/
theorem initial_value_result_retains_the_actual_selected_mode_and_field
    (framework : PlasmaFramework T) (result : framework.InitialValueSolutionResult) :
    framework.selectedDynamics.evolves framework.selectedTimeValue
      framework.initialModeState framework.evolvedModeState ∧
    framework.evolvedModeState.distribution =
      framework.kineticFormulaReadout.distribution framework.selectedTimeValue ∧
    framework.evolvedModeState.electricField framework.operationalTransformFormulaReadout.waveNumberValue =
      framework.electricFieldAmplitudeValueAt framework.initialPerturbation
        framework.selectedElectricField framework.selectedTimeValue := by
  have source := framework.collisionless_initial_value_setup_retains_actual_kinetic_and_poisson_equations result.1.1
  have equations := framework.transform_formula_result_retains_equations_six_through_ten result.2.1
  rcases equations.2 with ⟨_positive, _past, _vertical, _constants, six, _rest⟩
  have evolution := result.2.2.2.1
  have future : 0 ≤ framework.selectedTimeValue := evolution.1
  exact ⟨evolution,
    framework.the_operational_mode_distribution_is_the_actual_cartesian_time_slice
      source.1 six.1 framework.selectedTimeValue future,
    framework.the_reconstructed_mode_field_is_the_actual_selected_field source
      result.2.1.2.2.2.1 six.1 framework.selectedTimeValue future⟩

theorem initial_value_result_identifies_every_admissible_selected_mode
    (framework : PlasmaFramework T) (result : framework.InitialValueSolutionResult)
    (candidate : FourierModeState)
    (evolution : framework.selectedDynamics.evolves framework.selectedTimeValue framework.initialModeState candidate) :
    candidate = framework.evolvedModeState := by
  rcases result.2.2.2.2 with ⟨selected, _exists, unique⟩
  exact (unique candidate evolution).trans (unique framework.evolvedModeState result.2.2.2.1).symm

/-- Raw normal-mode and one-sided-transform inputs expose the source equations
(6)-(10) before any contour continuation or damping conclusion is used. -/
theorem laplace_calculation_retains_equations_six_through_ten
    (framework : PlasmaFramework T)
    (normalModeResult : framework.NormalModeInsufficiencyResult)
    (calculation : framework.LaplaceInitialValueCalculation) :
    framework.EquationsSixThroughTenFormulaAt :=
  framework.transform_formula_result_retains_equations_six_through_ten
    (framework.lower_transform_calculation_derives_the_formula_result
      (calculation normalModeResult).1)

/--
The linear fixed-ion kinetic/Poisson route receives Landau's own one-sided
initial-value source, rather than BGK's stationary energy-orbit derivation.
-/
theorem
    landau_initial_value_inputs_realize_source_structural_kinetic_poisson_explanation
    (framework : PlasmaFramework T)
    (normalModeResult : framework.NormalModeInsufficiencyResult)
    (calculation : framework.LaplaceInitialValueCalculation) :
    framework.toCollisionlessKineticPoissonContext
      |>.SourceStructuralCollisionlessKineticPoissonExplanationAt
        .fixedIonLinearizedFourierKineticPoissonAndOneSidedInitialValue
          framework.landauCollisionlessKineticPoissonDerivationObtains := by
  have setup := normalModeResult.1
  have source :
      framework.landauCollisionlessKineticPoissonDerivationObtains
        .fixedIonLinearizedFourierKineticPoissonAndOneSidedInitialValue :=
    ⟨setup,
      framework.laplace_calculation_retains_equations_six_through_ten
        normalModeResult calculation⟩
  exact
    framework.toCollisionlessKineticPoissonContext
      |>.source_derivation_and_nonvacuous_collisionless_kinetic_poisson_realize_source_structural_explanation
        .fixedIonLinearizedFourierKineticPoissonAndOneSidedInitialValue
          framework.landauCollisionlessKineticPoissonDerivationObtains source
            (framework
              |>.collisionless_landau_initial_value_setup_realizes_nonvacuous_kinetic_poisson
                setup)

/-- Source-sensitive shared reuse retains Landau's printed formulas (6)-(10). -/
theorem
    source_structural_landau_plasma_explanation_retains_printed_operational_formulas
    (framework : PlasmaFramework T)
    (explanation :
      framework.toCollisionlessKineticPoissonContext
        |>.SourceStructuralCollisionlessKineticPoissonExplanationAt
          .fixedIonLinearizedFourierKineticPoissonAndOneSidedInitialValue
            framework.landauCollisionlessKineticPoissonDerivationObtains) :
    framework.EquationsSixThroughTenFormulaAt :=
  (framework.toCollisionlessKineticPoissonContext
    |>.source_structural_collisionless_kinetic_poisson_explanation_exposes_derivation
      explanation).2

def EntireInitialDatumSetup (framework : PlasmaFramework T) : Prop :=
  framework.kineticFormulaReadout.EntireInitialMarginalAt /\
    framework.operationalTransformFormulaReadout.reducedInitialDistributionValueAt =
      framework.kineticFormulaReadout.longitudinalDistribution 0

def AnalyticContinuationCalculation
    (framework : PlasmaFramework T) : Prop :=
  framework.InitialValueSolutionResult →
    framework.EntireInitialDatumSetup →
      framework.velocityContourPassesBelowPole
          framework.deformedVelocityContour framework.movingVelocityPole ∧
        framework.analyticallyContinuedIntoLeftHalfPlane
            framework.transformedPotential
              framework.deformedVelocityContour ∧
          framework.inverseTransformContourShiftedLeft
              framework.shiftedInverseContour
                framework.transformedPotential ∧
            framework.nearestSingularityControlsLateTime
              framework.dominantFieldPole framework.transformedPotential

def AnalyticContinuationResult
    (framework : PlasmaFramework T) : Prop :=
  framework.InitialValueSolutionResult ∧
    framework.EntireInitialDatumSetup ∧
      framework.velocityContourPassesBelowPole
          framework.deformedVelocityContour framework.movingVelocityPole ∧
        framework.analyticallyContinuedIntoLeftHalfPlane
            framework.transformedPotential
              framework.deformedVelocityContour ∧
          framework.inverseTransformContourShiftedLeft
              framework.shiftedInverseContour
                framework.transformedPotential ∧
            framework.nearestSingularityControlsLateTime
              framework.dominantFieldPole framework.transformedPotential

theorem entire_initial_data_and_deformed_contour_determine_late_time_pole
    (framework : PlasmaFramework T)
    (initialValue : framework.InitialValueSolutionResult)
    (entire : framework.EntireInitialDatumSetup)
    (calculation : framework.AnalyticContinuationCalculation) :
    framework.AnalyticContinuationResult :=
  ⟨initialValue, entire, calculation initialValue entire⟩

theorem analytic_result_retains_an_entire_extension_of_the_actual_marginal
    (framework : PlasmaFramework T) (result : framework.AnalyticContinuationResult) :
    ∃ extension : Complex -> Complex,
      framework.kineticFormulaReadout.EntireInitialMarginalExtensionAt extension /\
        framework.operationalTransformFormulaReadout.reducedInitialDistributionValueAt =
          framework.kineticFormulaReadout.longitudinalDistribution 0 := by
  obtain ⟨extension, entire⟩ := result.2.1.1
  exact ⟨extension, entire, result.2.1.2⟩

/-- The contour estimate is imported analysis, not an implication from pole
location alone. Its exponent is the real part of the selected field pole. -/
def CollectivePoleEstimateAt (framework : PlasmaFramework T) : Prop :=
  framework.FieldReadoutRepresentsSelectedPhysicsAt /\
    (framework.poleValueAt framework.dominantFieldPole).re < 0 /\
    framework.decrementValueAt framework.selectedFieldDecrement =
      -(framework.poleValueAt framework.dominantFieldPole).re /\
    ∃ bound : Real, 0 <= bound /\ ∀ᶠ time in Filter.atTop,
      ‖framework.kineticFormulaReadout.potential time‖ <=
        bound * Real.exp ((framework.poleValueAt framework.dominantFieldPole).re * time)

def CollectiveFieldDampingCalculation
    (framework : PlasmaFramework T) : Prop :=
  framework.AnalyticContinuationResult →
    framework.CollectivePoleEstimateAt /\
    framework.poleNearestToImaginaryAxis
        framework.dominantFieldPole framework.transformedPotential ∧
      framework.relevantFieldPolesLieInLeftHalfPlane framework.transformedPotential ∧
      framework.dampingDiffersFromPrincipalValueNormalModeResult
        framework.selectedWaveVector framework.selectedFieldDecrement

def CollectiveFieldDampingResult
    (framework : PlasmaFramework T) : Prop :=
  framework.AnalyticContinuationResult ∧
    framework.CollectivePoleEstimateAt /\
    framework.poleNearestToImaginaryAxis
        framework.dominantFieldPole framework.transformedPotential ∧
      framework.relevantFieldPolesLieInLeftHalfPlane
          framework.transformedPotential ∧
        framework.potentialDampsWithDecrement
            framework.selectedPotential framework.selectedFieldDecrement ∧
          framework.electricFieldDampsWithDecrement
              framework.selectedElectricField
                framework.selectedFieldDecrement ∧
            framework.fieldDampsForInitialDatum
                framework.initialPerturbation
                  framework.selectedElectricField ∧
              framework.dampingDiffersFromPrincipalValueNormalModeResult
                framework.selectedWaveVector framework.selectedFieldDecrement

theorem left_half_plane_pole_yields_collective_field_damping
    (framework : PlasmaFramework T)
    (continuation : framework.AnalyticContinuationResult)
    (calculation : framework.CollectiveFieldDampingCalculation) :
    framework.CollectiveFieldDampingResult := by
  obtain ⟨source, nearest, leftHalfPlane, distinction⟩ := calculation continuation
  refine ⟨continuation, source, nearest, leftHalfPlane, ?_⟩
  rcases source with ⟨calibration, negative, decrement, bound, nonnegative, estimate⟩
  have potentialEstimate : LateTime.ExponentialEnvelope framework.kineticFormulaReadout.potential
      (framework.decrementValueAt framework.selectedFieldDecrement) := by
    refine ⟨by rw [decrement]; linarith, bound, nonnegative, ?_⟩
    simpa only [decrement, neg_neg] using estimate
  have potentialDamps : framework.potentialDampsWithDecrement
      framework.selectedPotential framework.selectedFieldDecrement := by
    unfold potentialDampsWithDecrement
    rw [calibration.2.1]
    exact potentialEstimate
  have fieldEstimate : framework.electricFieldDampsWithDecrement
      framework.selectedElectricField framework.selectedFieldDecrement := by
    unfold electricFieldDampsWithDecrement
    rw [calibration.2.2]
    exact LateTime.exponential_envelope_const_mul potentialEstimate
      (-Complex.I * (framework.kineticFormulaReadout.waveNumber : Complex))
  exact ⟨potentialDamps, fieldEstimate,
    LateTime.exponential_envelope_tends_to_zero fieldEstimate, distinction⟩

theorem collective_damping_retains_actual_fourier_electric_field_limit
    (framework : PlasmaFramework T) (result : framework.CollectiveFieldDampingResult) :
    Filter.Tendsto (fun time => -Complex.I * (framework.kineticFormulaReadout.waveNumber : Complex) *
      framework.kineticFormulaReadout.potential time) Filter.atTop (nhds 0) := by
  have decay : framework.fieldDampsForInitialDatum framework.initialPerturbation
      framework.selectedElectricField := result.2.2.2.2.2.2.1
  unfold fieldDampsForInitialDatum at decay
  simpa only [result.2.1.1.2.2] using decay

theorem collective_damping_retains_actual_spatial_electric_field_limit
    (framework : PlasmaFramework T) (result : framework.CollectiveFieldDampingResult)
    (position : Real) :
    Filter.Tendsto (fun time => -deriv (fun x =>
      ElectrostaticKinetic.fourierPhase framework.kineticFormulaReadout.waveNumber x *
        framework.kineticFormulaReadout.potential time) position) Filter.atTop (nhds 0) := by
  have spatial := (framework.collective_damping_retains_actual_fourier_electric_field_limit result)
    |>.const_mul (ElectrostaticKinetic.fourierPhase framework.kineticFormulaReadout.waveNumber position)
  simpa only [mul_zero] using spatial.congr (fun time =>
    framework.kineticFormulaReadout.fourier_electric_field_is_negative_spatial_derivative time position)

/-- The same Maxwellian fixes both scales in the initial-value and half-space
branches. This condition imposes no initial-value evolution on the latter. -/
def PlasmaScaleCalibrationAt (framework : PlasmaFramework T) (scale : T.Scale) : Prop :=
  framework.kineticFormulaReadout.PhysicalScaleValuesAt
    (framework.frequencyValueAt framework.plasmaFrequency) (framework.scaleValueAt scale)

theorem calibrated_plasma_scales_retain_source_values (framework : PlasmaFramework T)
    (scale : T.Scale) (calibration : framework.PlasmaScaleCalibrationAt scale) :
    (framework.frequencyValueAt framework.plasmaFrequency) ^ 2 =
        framework.kineticFormulaReadout.chargeDensityCoupling /
          framework.kineticFormulaReadout.particle.mass /\
      (framework.scaleValueAt scale) ^ 2 = framework.kineticFormulaReadout.thermalEnergy /
        framework.kineticFormulaReadout.chargeDensityCoupling /\
      framework.frequencyValueAt framework.plasmaFrequency * framework.scaleValueAt scale =
        framework.kineticFormulaReadout.thermalSpeed := by
  rw [calibration.2.1, calibration.2.2]
  exact ⟨framework.kineticFormulaReadout.plasma_frequency_squared calibration.1,
    framework.kineticFormulaReadout.debye_length_squared calibration.1,
    framework.kineticFormulaReadout.plasma_frequency_times_debye_length calibration.1⟩

noncomputable def wavelengthModeEstimate (framework : PlasmaFramework T)
    (frequency : T.Frequency) (decrement : T.Decrement) : Real -> Complex :=
  LateTime.dampedMode (framework.frequencyValueAt frequency) (framework.decrementValueAt decrement)

def WavelengthApproximationErrorAt (framework : PlasmaFramework T)
    (frequency : T.Frequency) (decrement : T.Decrement) (coefficient : Complex) : Prop :=
  LateTime.ExponentialEnvelope (fun time =>
    -Complex.I * (framework.kineticFormulaReadout.waveNumber : Complex) *
      framework.kineticFormulaReadout.potential time -
        coefficient * framework.wavelengthModeEstimate frequency decrement time)
    (framework.decrementValueAt decrement)

theorem wavelength_error_control_yields_actual_field_envelope (framework : PlasmaFramework T)
    (frequency : T.Frequency) (decrement : T.Decrement) (coefficient : Complex)
    (error : framework.WavelengthApproximationErrorAt frequency decrement coefficient) :
    LateTime.ExponentialEnvelope (fun time =>
      -Complex.I * (framework.kineticFormulaReadout.waveNumber : Complex) *
        framework.kineticFormulaReadout.potential time) (framework.decrementValueAt decrement) :=
  LateTime.estimated_mode_error_yields_envelope _ _ coefficient _ error

def LongWaveSetup (framework : PlasmaFramework T) : Prop :=
  framework.waveVectorInRegime
      framework.longWaveVector framework.longWaveRegime ∧
    framework.waveScaleProductBelowUnity
      framework.longWaveVector framework.plasmaScale

/--
The common positive-value branch for Landau's p. 28 long-wave estimates.
Here `plasmaFrequency` is the uncorrected `ω₀`, while `longWaveFrequency`
below is the estimated `ω` of equation (16). The coarse ka < 1 condition is
not the source's stronger ka << 1 qualification or an accuracy bound.
-/
def longWaveFormulaDomainAt
    (framework : PlasmaFramework T)
    (waveVector : T.WaveVector) (scale : T.Scale) : Prop :=
  0 < framework.frequencyValueAt framework.plasmaFrequency ∧
    0 < framework.waveNumberValueAt waveVector ∧
      0 < framework.scaleValueAt scale ∧
        framework.waveNumberValueAt waveVector *
          framework.scaleValueAt scale < 1 /\ framework.PlasmaScaleCalibrationAt scale

/--
Original p. 28, Eq. (16): the imported Vlasov frequency calculation retains
the first long-wave correction to the plasma frequency.
-/
def equationSixteenLongWaveFrequencyValueAt
    (framework : PlasmaFramework T)
    (frequency : T.Frequency) (waveVector : T.WaveVector)
    (scale : T.Scale) : Prop :=
  framework.longWaveFormulaDomainAt waveVector scale ∧
    framework.frequencyValueAt frequency =
      framework.frequencyValueAt framework.plasmaFrequency *
        (1 + (3 / 2 : Real) * framework.scaleValueAt scale ^ 2 *
          framework.waveNumberValueAt waveVector ^ 2)

/--
Original p. 28, Eq. (17): Landau's approximate damping decrement is
the exponentially small long-wave estimate, with the same selected `ω₀`, `k`,
and Debye-Hückel scale `a` as equation (16).
-/
def equationSeventeenLongWaveDecrementValueAt
    (framework : PlasmaFramework T)
    (decrement : T.Decrement) (waveVector : T.WaveVector)
    (scale : T.Scale) : Prop :=
  framework.longWaveFormulaDomainAt waveVector scale ∧
    framework.decrementValueAt decrement =
      framework.frequencyValueAt framework.plasmaFrequency *
        Real.sqrt (Real.pi / 8) *
          (1 /
            (framework.waveNumberValueAt waveVector *
              framework.scaleValueAt scale) ^ 3) *
            Real.exp
              (-1 /
                (2 *
                  (framework.waveNumberValueAt waveVector *
                    framework.scaleValueAt scale) ^ 2))

def ReusedVlasovFrequencyInput
    (framework : PlasmaFramework T) : Prop :=
  framework.frequencyFormulaObtainedAt
      framework.longWaveFrequency framework.longWaveVector ∧
    framework.frequencyCalculationReusedFromVlasov
        framework.longWaveFrequency framework.longWaveVector ∧
      framework.detailedFrequencyCalculationOmittedInPaper
        framework.longWaveVector ∧
        framework.equationSixteenLongWaveFrequencyValueAt
          framework.longWaveFrequency framework.longWaveVector
            framework.plasmaScale

def LongWaveDampingCalculation
    (framework : PlasmaFramework T) : Prop :=
  framework.CollectiveFieldDampingResult →
    framework.LongWaveSetup →
      framework.ReusedVlasovFrequencyInput →
        framework.decrementFormulaCalculatedAt
          framework.longWaveDecrement framework.longWaveVector framework.longWaveFrequency ∧
        framework.equationSeventeenLongWaveDecrementValueAt
          framework.longWaveDecrement framework.longWaveVector framework.plasmaScale ∧
        Wavelength.LongWaveSuppressionCalculationAt framework.kineticFormulaReadout

def LongWaveDampingResult
    (framework : PlasmaFramework T) : Prop :=
  framework.CollectiveFieldDampingResult ∧
    framework.LongWaveSetup ∧
      framework.ReusedVlasovFrequencyInput ∧
        LateTime.ExponentialEnvelope
            (framework.wavelengthModeEstimate framework.longWaveFrequency framework.longWaveDecrement)
            (framework.decrementValueAt framework.longWaveDecrement) ∧
          Filter.Tendsto
            (framework.wavelengthModeEstimate framework.longWaveFrequency framework.longWaveDecrement)
            Filter.atTop (nhds 0) ∧
            framework.decrementFormulaCalculatedAt
                framework.longWaveDecrement framework.longWaveVector
                  framework.longWaveFrequency ∧
              framework.equationSeventeenLongWaveDecrementValueAt
                  framework.longWaveDecrement framework.longWaveVector
                    framework.plasmaScale ∧
                Wavelength.LongWaveLimitsAt framework.kineticFormulaReadout

theorem long_wavelength_limit_combines_imported_frequency_and_landau_decrement
    (framework : PlasmaFramework T)
    (damping : framework.CollectiveFieldDampingResult)
    (setup : framework.LongWaveSetup)
    (frequency : framework.ReusedVlasovFrequencyInput)
    (calculation : framework.LongWaveDampingCalculation) :
    framework.LongWaveDampingResult := by
  obtain ⟨decrement, formula, suppressionCalculation⟩ :=
    calculation damping setup frequency
  have positive : 0 < framework.decrementValueAt framework.longWaveDecrement := by
    have plasmaPositive := formula.1.1
    have wavePositive := formula.1.2.1
    have scalePositive := formula.1.2.2.1
    rw [formula.2]
    positivity
  have estimate := LateTime.damped_mode_has_envelope
    (framework.frequencyValueAt framework.longWaveFrequency) _ positive
  have physical := formula.1.2.2.2.2.1
  have limits := Wavelength.long_wave_suppression_gives_small_relative_damping
    framework.kineticFormulaReadout physical (suppressionCalculation physical)
  exact ⟨damping, setup, frequency, estimate,
    LateTime.exponential_envelope_tends_to_zero estimate,
    decrement, formula, limits⟩

def ShortWaveSetup (framework : PlasmaFramework T) : Prop :=
  framework.waveVectorInRegime
    framework.shortWaveVector framework.shortWaveRegime

/-- Journal pp. 28-29: ka > 1 is a branch selector for the large-k
approximation, not a quantified rate or field-error bound. -/
def shortWaveFormulaDomainAt
    (framework : PlasmaFramework T)
    (waveVector : T.WaveVector) (scale : T.Scale) : Prop :=
  0 < framework.frequencyValueAt framework.plasmaFrequency ∧
    0 < framework.waveNumberValueAt waveVector ∧
      0 < framework.scaleValueAt scale ∧
        1 < framework.waveNumberValueAt waveVector *
          framework.scaleValueAt scale ∧
          0 < framework.shortWaveAuxiliaryParameterValueAt waveVector /\
            framework.PlasmaScaleCalibrationAt scale

/-- Journal p. 29, equation (19) and the printed definition of xi. -/
def equationNineteenShortWaveAuxiliaryParameterValueAt
    (framework : PlasmaFramework T)
    (decrement : T.Decrement) (waveVector : T.WaveVector)
    (scale : T.Scale) : Prop :=
  framework.shortWaveFormulaDomainAt waveVector scale ∧
    framework.shortWaveAuxiliaryParameterValueAt waveVector =
        framework.decrementValueAt decrement /
          (framework.frequencyValueAt framework.plasmaFrequency *
            framework.waveNumberValueAt waveVector *
              framework.scaleValueAt scale) ∧
      framework.shortWaveAuxiliaryParameterValueAt waveVector *
          Real.exp
            (framework.shortWaveAuxiliaryParameterValueAt waveVector ^ 2 /
              2) =
        1 / Real.sqrt (2 * Real.pi) *
          (framework.scaleValueAt scale *
            framework.waveNumberValueAt waveVector) ^ 2

/-- The separate nearest-root calculation on p. 29 selects pi rather than
3 pi, 5 pi, and higher phases. Phase congruence alone does not supply this. -/
def PrincipalShortWavePhaseValueAt (framework : PlasmaFramework T)
    (frequency : T.Frequency) (decrement : T.Decrement)
    (waveVector : T.WaveVector) (scale : T.Scale) : Prop :=
  framework.decrementValueAt decrement * framework.frequencyValueAt frequency =
    Real.pi * (framework.frequencyValueAt framework.plasmaFrequency * framework.scaleValueAt scale) ^ 2 *
      framework.waveNumberValueAt waveVector ^ 2

/-- Journal p. 29, equation (20), with v_th = omega_0 times a. -/
def equationTwentyShortWaveFrequencyAndDecrementValueAt
    (framework : PlasmaFramework T)
    (frequency : T.Frequency) (decrement : T.Decrement)
    (waveVector : T.WaveVector) (scale : T.Scale) : Prop :=
  framework.shortWaveFormulaDomainAt waveVector scale ∧
    framework.frequencyValueAt frequency =
        Real.pi *
          (framework.frequencyValueAt framework.plasmaFrequency *
            framework.scaleValueAt scale) *
          framework.waveNumberValueAt waveVector /
            framework.shortWaveAuxiliaryParameterValueAt waveVector ∧
      framework.decrementValueAt decrement =
        (framework.frequencyValueAt framework.plasmaFrequency *
          framework.scaleValueAt scale) *
        framework.waveNumberValueAt waveVector *
          framework.shortWaveAuxiliaryParameterValueAt waveVector

theorem equation_nineteen_and_principal_phase_yield_equation_twenty
    (framework : PlasmaFramework T) (frequency : T.Frequency) (decrement : T.Decrement)
    (waveVector : T.WaveVector) (scale : T.Scale)
    (auxiliary : framework.equationNineteenShortWaveAuxiliaryParameterValueAt decrement waveVector scale)
    (principal : framework.PrincipalShortWavePhaseValueAt frequency decrement waveVector scale) :
    framework.equationTwentyShortWaveFrequencyAndDecrementValueAt frequency decrement waveVector scale := by
  have domain := auxiliary.1
  have productPositive : 0 < framework.frequencyValueAt framework.plasmaFrequency *
      framework.scaleValueAt scale * framework.waveNumberValueAt waveVector :=
    mul_pos (mul_pos domain.1 domain.2.2.1) domain.2.1
  have denominatorNonzero : framework.frequencyValueAt framework.plasmaFrequency *
      framework.waveNumberValueAt waveVector * framework.scaleValueAt scale ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos domain.1 domain.2.1) domain.2.2.1)
  have decrementFormula : framework.decrementValueAt decrement =
      (framework.frequencyValueAt framework.plasmaFrequency * framework.scaleValueAt scale) *
      framework.waveNumberValueAt waveVector * framework.shortWaveAuxiliaryParameterValueAt waveVector := by
    have definition := (eq_div_iff denominatorNonzero).1 auxiliary.2.1
    calc
      _ = framework.shortWaveAuxiliaryParameterValueAt waveVector *
          (framework.frequencyValueAt framework.plasmaFrequency * framework.waveNumberValueAt waveVector *
            framework.scaleValueAt scale) := definition.symm
      _ = _ := by ring
  refine ⟨domain, ?_, decrementFormula⟩
  apply (eq_div_iff (ne_of_gt domain.2.2.2.2.1)).2
  apply mul_left_cancel₀ (ne_of_gt productPositive)
  calc
    _ = framework.decrementValueAt decrement * framework.frequencyValueAt frequency := by
      rw [decrementFormula]
      ring
    _ = Real.pi * (framework.frequencyValueAt framework.plasmaFrequency * framework.scaleValueAt scale) ^ 2 *
        framework.waveNumberValueAt waveVector ^ 2 := principal
    _ = _ := by ring

def ShortWaveAsymptoticCalculation
    (framework : PlasmaFramework T) : Prop :=
    framework.CollectiveFieldDampingResult →
    framework.ShortWaveSetup →
      framework.frequencyFormulaObtainedAt framework.shortWaveFrequency framework.shortWaveVector ∧
      framework.decrementFormulaCalculatedAt
        framework.shortWaveDecrement framework.shortWaveVector framework.shortWaveFrequency ∧
      framework.equationNineteenShortWaveAuxiliaryParameterValueAt
        framework.shortWaveDecrement framework.shortWaveVector framework.plasmaScale ∧
      framework.PrincipalShortWavePhaseValueAt framework.shortWaveFrequency framework.shortWaveDecrement
        framework.shortWaveVector framework.plasmaScale ∧
      Wavelength.ShortWaveXiEquationFamilyAt framework.kineticFormulaReadout framework.shortWaveAuxiliaryParameter ∧
      Wavelength.ShortWaveXiLimitCalculationAt framework.kineticFormulaReadout framework.shortWaveAuxiliaryParameter

def ShortWaveAsymptoticResult
    (framework : PlasmaFramework T) : Prop :=
    framework.CollectiveFieldDampingResult ∧
    framework.ShortWaveSetup ∧
      LateTime.ExponentialEnvelope
          (framework.wavelengthModeEstimate framework.shortWaveFrequency framework.shortWaveDecrement)
          (framework.decrementValueAt framework.shortWaveDecrement) ∧
        Filter.Tendsto
          (framework.wavelengthModeEstimate framework.shortWaveFrequency framework.shortWaveDecrement)
          Filter.atTop (nhds 0) ∧
          framework.frequencyFormulaObtainedAt
              framework.shortWaveFrequency framework.shortWaveVector ∧
            framework.decrementFormulaCalculatedAt
                framework.shortWaveDecrement framework.shortWaveVector
                  framework.shortWaveFrequency ∧
              framework.equationNineteenShortWaveAuxiliaryParameterValueAt
                  framework.shortWaveDecrement framework.shortWaveVector
                    framework.plasmaScale ∧
                framework.equationTwentyShortWaveFrequencyAndDecrementValueAt
                    framework.shortWaveFrequency framework.shortWaveDecrement
                      framework.shortWaveVector framework.plasmaScale ∧
                  framework.PrincipalShortWavePhaseValueAt framework.shortWaveFrequency framework.shortWaveDecrement
                    framework.shortWaveVector framework.plasmaScale ∧
                  Wavelength.ShortWaveXiEquationFamilyAt
                    framework.kineticFormulaReadout framework.shortWaveAuxiliaryParameter ∧
                  Wavelength.ShortWaveXiLimitsAt
                    framework.kineticFormulaReadout framework.shortWaveAuxiliaryParameter ∧
                  Wavelength.ShortWaveLimitsAt framework.kineticFormulaReadout framework.shortWaveAuxiliaryParameter

theorem separate_short_wavelength_analysis_yields_growing_damping_ratio
    (framework : PlasmaFramework T)
    (damping : framework.CollectiveFieldDampingResult)
    (setup : framework.ShortWaveSetup)
    (calculation : framework.ShortWaveAsymptoticCalculation) :
    framework.ShortWaveAsymptoticResult := by
  obtain ⟨frequency, decrement, auxiliary, principal, family, limitCalculation⟩ := calculation damping setup
  have formula := framework.equation_nineteen_and_principal_phase_yield_equation_twenty
    _ _ _ _ auxiliary principal
  have positive : 0 < framework.decrementValueAt framework.shortWaveDecrement := by
    have plasmaPositive := formula.1.1
    have wavePositive := formula.1.2.1
    have scalePositive := formula.1.2.2.1
    have auxiliaryPositive := formula.1.2.2.2.2.1
    rw [formula.2.2]
    positivity
  have estimate := LateTime.damped_mode_has_envelope
    (framework.frequencyValueAt framework.shortWaveFrequency) _ positive
  have physical := formula.1.2.2.2.2.2.1
  have auxiliaryLimits := limitCalculation physical family
  have limits := Wavelength.short_wave_auxiliary_limits_give_observable_hierarchy
    framework.kineticFormulaReadout framework.shortWaveAuxiliaryParameter physical auxiliaryLimits
  exact ⟨damping, setup, estimate, LateTime.exponential_envelope_tends_to_zero estimate,
    frequency, decrement, auxiliary, formula, principal, family, auxiliaryLimits, limits⟩

theorem short_wave_result_retains_parameter_limits (framework : PlasmaFramework T)
    (result : framework.ShortWaveAsymptoticResult) :
    Wavelength.ShortWaveLimitsAt framework.kineticFormulaReadout framework.shortWaveAuxiliaryParameter := by
  rcases result with ⟨_damping, _setup, _envelope, _decay, _frequency, _decrement,
    _auxiliary, _formula, _principal, _family, _auxiliaryLimits, limits⟩
  exact limits

theorem short_wave_result_retains_ordered_asymptotic_regime
    (framework : PlasmaFramework T)
    (result : framework.ShortWaveAsymptoticResult) :
    (∀ᶠ waveNumber in Filter.atTop,
      framework.shortWaveFrequencyFamily waveNumber < framework.shortWaveDecrementFamily waveNumber) /\
      Filter.Tendsto (fun waveNumber => framework.shortWaveFrequencyFamily waveNumber / waveNumber)
        Filter.atTop (nhds 0) /\
      Filter.Tendsto (fun waveNumber => framework.shortWaveDecrementFamily waveNumber / waveNumber)
        Filter.atTop Filter.atTop := by
  have limits := framework.short_wave_result_retains_parameter_limits result
  exact ⟨limits.2.2.2.2.2.1, limits.2.2.1, limits.2.2.2.1⟩

/-- The short-wave branch retains Landau's actual equations (19) and (20). -/
theorem short_wave_result_retains_equations_nineteen_and_twenty
    (framework : PlasmaFramework T)
    (result : framework.ShortWaveAsymptoticResult) :
    framework.equationNineteenShortWaveAuxiliaryParameterValueAt
        framework.shortWaveDecrement framework.shortWaveVector
          framework.plasmaScale ∧
      framework.equationTwentyShortWaveFrequencyAndDecrementValueAt
        framework.shortWaveFrequency framework.shortWaveDecrement
          framework.shortWaveVector framework.plasmaScale := by
  rcases result with
    ⟨_damping, _setup, _fieldDamps, _datumDamps, _frequency,
      _decrement, equationNineteen, equationTwenty, _rest⟩
  exact ⟨equationNineteen, equationTwenty⟩

/-- Dominance is eventual along the actual large-k family. The coarse ka > 1
selector does not supply this inequality at every selected finite wave number. -/
theorem short_wave_result_retains_physical_decrement_dominance
    (framework : PlasmaFramework T)
    (result : framework.ShortWaveAsymptoticResult) :
    ∀ᶠ waveNumber in Filter.atTop,
      framework.shortWaveFrequencyFamily waveNumber < framework.shortWaveDecrementFamily waveNumber :=
  (framework.short_wave_result_retains_ordered_asymptotic_regime result).1

set_option backward.isDefEq.respectTransparency false in
/-- A selected finite-k dominance statement needs this additional criterion;
ka > 1 alone does not select a point in the eventual asymptotic tail. -/
theorem pointwise_short_wave_dominance_iff_auxiliary_large (framework : PlasmaFramework T)
    (frequency : T.Frequency) (decrement : T.Decrement) (waveVector : T.WaveVector) (scale : T.Scale)
    (formula : framework.equationTwentyShortWaveFrequencyAndDecrementValueAt
      frequency decrement waveVector scale) :
    framework.shortWaveFrequencyBelowDecrement frequency decrement waveVector ↔
      Real.pi < framework.shortWaveAuxiliaryParameterValueAt waveVector ^ 2 := by
  have productPositive : 0 < (framework.frequencyValueAt framework.plasmaFrequency *
      framework.scaleValueAt scale) * framework.waveNumberValueAt waveVector :=
    mul_pos (mul_pos formula.1.1 formula.1.2.2.1) formula.1.2.1
  have xiPositive := formula.1.2.2.2.2.1
  unfold shortWaveFrequencyBelowDecrement
  rw [formula.2.1, formula.2.2]
  have regroup : Real.pi * (framework.frequencyValueAt framework.plasmaFrequency * framework.scaleValueAt scale) *
      framework.waveNumberValueAt waveVector / framework.shortWaveAuxiliaryParameterValueAt waveVector =
      ((framework.frequencyValueAt framework.plasmaFrequency * framework.scaleValueAt scale) *
        framework.waveNumberValueAt waveVector) * (Real.pi / framework.shortWaveAuxiliaryParameterValueAt waveVector) := by ring
  rw [regroup, mul_lt_mul_iff_right₀ productPositive, div_lt_iff₀ xiPositive]
  simp only [pow_two]

def RegularitySensitivityCalculation
    (framework : PlasmaFramework T) : Prop :=
  framework.CollectiveFieldDampingResult →
    framework.initialDatumContinuous
        framework.derivativeDiscontinuousPerturbation ∧
      framework.initialDatumHasDiscontinuousDerivative
          framework.derivativeDiscontinuousPerturbation ∧
        framework.initialDataSingularityCanControlLateTime
            framework.derivativeDiscontinuousPerturbation
              framework.velocityDistributionPole ∧
          framework.initialDataSingularityIsPureImaginary
              framework.derivativeDiscontinuousPerturbation
                framework.velocityDistributionPole ∧
            ¬framework.fieldDampsForInitialDatum
                framework.derivativeDiscontinuousPerturbation
                  framework.nonsmoothElectricField ∧
              framework.piecewiseLinearReplacementOf
                  framework.derivativeDiscontinuousPerturbation
                    framework.initialPerturbation ∧
                framework.replacementChangesDampingQualitatively
                  framework.derivativeDiscontinuousPerturbation
                      framework.initialPerturbation

def RegularitySensitivityResult
    (framework : PlasmaFramework T) : Prop :=
  framework.CollectiveFieldDampingResult ∧
    framework.initialDatumContinuous
        framework.derivativeDiscontinuousPerturbation ∧
      framework.initialDatumHasDiscontinuousDerivative
          framework.derivativeDiscontinuousPerturbation ∧
        framework.initialDataSingularityCanControlLateTime
            framework.derivativeDiscontinuousPerturbation
              framework.velocityDistributionPole ∧
          framework.initialDataSingularityIsPureImaginary
              framework.derivativeDiscontinuousPerturbation
                framework.velocityDistributionPole ∧
            ¬framework.fieldDampsForInitialDatum
                framework.derivativeDiscontinuousPerturbation
                  framework.nonsmoothElectricField ∧
              framework.piecewiseLinearReplacementOf
                  framework.derivativeDiscontinuousPerturbation
                    framework.initialPerturbation ∧
                framework.replacementChangesDampingQualitatively
                  framework.derivativeDiscontinuousPerturbation
                      framework.initialPerturbation

theorem initial_regularity_controls_collective_field_damping_scope
    (framework : PlasmaFramework T)
    (damping : framework.CollectiveFieldDampingResult)
    (calculation : framework.RegularitySensitivityCalculation) :
    framework.RegularitySensitivityResult :=
  ⟨damping, calculation damping⟩

/-- Page 29: the actual marginal's Laplace formula, a locally analytic numerator,
an uncancelled residue, and the contour-inversion remainder. The last two
conditions are explicit; a denominator zero by itself proves no nondecay. -/
def VelocityPoleAsymptoticsAt (framework : PlasmaFramework T) : Prop :=
  let kinetic := framework.kineticFormulaReadout
  let potentialTransform := framework.operationalTransformFormulaReadout.transformedPotentialValueAt
  let velocity := framework.cartesianVelocityValueAt framework.selectedVelocity 0
  framework.LongitudinalReadoutRepresentsSelectedPhysicsAt /\
    kinetic.MarginalLaplaceEquationAt potentialTransform /\
    AnalyticAt Complex (kinetic.longitudinalNumerator potentialTransform velocity)
      (kinetic.longitudinalPole velocity) /\
    framework.poleValueAt framework.velocityDistributionPole = kinetic.longitudinalPole velocity /\
    framework.frequencyValueAt framework.velocityResolvedFrequency = kinetic.waveNumber * velocity /\
    kinetic.longitudinalResidue potentialTransform velocity ≠ 0 /\
    LateTime.AsymptoticPhase (fun time => kinetic.longitudinalDistribution time velocity)
      (kinetic.waveNumber * velocity) (kinetic.longitudinalResidue potentialTransform velocity)

def VelocityResolvedDistributionCalculation
    (framework : PlasmaFramework T) : Prop :=
  framework.InitialValueSolutionResult → framework.VelocityPoleAsymptoticsAt

def VelocityResolvedDistributionResult
    (framework : PlasmaFramework T) : Prop :=
  framework.InitialValueSolutionResult ∧
    framework.VelocityPoleAsymptoticsAt /\
    framework.velocityDistributionPoleIsPureImaginary
        framework.velocityDistributionPole framework.selectedWaveVector
          framework.selectedVelocity ∧
      framework.velocityResolvedFrequencyIsWaveNumberTimesVelocity
          framework.velocityResolvedFrequency framework.selectedWaveVector
            framework.selectedVelocity ∧
        framework.velocityResolvedDistributionHasPersistentPhase
            framework.evolvedPerturbation framework.selectedVelocity
              framework.velocityResolvedFrequency ∧
          ¬framework.velocityResolvedDistributionDamps
            framework.evolvedPerturbation framework.selectedVelocity

theorem moving_velocity_pole_yields_undamped_velocity_resolved_distribution
    (framework : PlasmaFramework T)
    (initialValue : framework.InitialValueSolutionResult)
    (calculation : framework.VelocityResolvedDistributionCalculation) :
    framework.VelocityResolvedDistributionResult := by
  have source := calculation initialValue
  refine ⟨initialValue, source, ?_⟩
  rcases source with ⟨calibration, _laplace, _regular, pole, frequency, nonzero, asymptotic⟩
  have selectedPole : framework.velocityDistributionPoleIsPureImaginary
      framework.velocityDistributionPole framework.selectedWaveVector framework.selectedVelocity := by
    unfold velocityDistributionPoleIsPureImaginary
    rw [pole]
    simp only [KineticFormulaReadout.longitudinalPole, calibration.1]
  have selectedFrequency : framework.velocityResolvedFrequencyIsWaveNumberTimesVelocity
      framework.velocityResolvedFrequency framework.selectedWaveVector framework.selectedVelocity := by
    simpa only [velocityResolvedFrequencyIsWaveNumberTimesVelocity, calibration.1] using frequency
  have persistent : framework.velocityResolvedDistributionHasPersistentPhase
      framework.evolvedPerturbation framework.selectedVelocity framework.velocityResolvedFrequency := by
    refine ⟨_, nonzero, ?_⟩
    rw [calibration.2.1, frequency]
    exact asymptotic
  refine ⟨selectedPole, selectedFrequency, persistent, ?_⟩
  obtain ⟨coefficient, coefficientNonzero, phase⟩ := persistent
  exact LateTime.nonzero_asymptotic_coefficient_prevents_decay phase coefficientNonzero

theorem velocity_pole_result_retains_actual_marginal_nondecay
    (framework : PlasmaFramework T) (result : framework.VelocityResolvedDistributionResult) :
    ¬Filter.Tendsto (fun time => framework.kineticFormulaReadout.longitudinalDistribution time
      (framework.cartesianVelocityValueAt framework.selectedVelocity 0)) Filter.atTop (nhds 0) := by
  obtain ⟨_calibration, _laplace, _regular, _pole, _frequency, nonzero, asymptotic⟩ := result.2.1
  exact LateTime.nonzero_asymptotic_coefficient_prevents_decay asymptotic nonzero

theorem velocity_pole_result_retains_actual_nonzero_residue
    (framework : PlasmaFramework T) (result : framework.VelocityResolvedDistributionResult) :
    let kinetic := framework.kineticFormulaReadout
    let potentialTransform := framework.operationalTransformFormulaReadout.transformedPotentialValueAt
    let velocity := framework.cartesianVelocityValueAt framework.selectedVelocity 0
    kinetic.longitudinalResidue potentialTransform velocity ≠ 0 /\
      Filter.Tendsto (fun parameter => (parameter - kinetic.longitudinalPole velocity) *
        kinetic.longitudinalResolvent potentialTransform velocity parameter)
        (nhdsWithin (kinetic.longitudinalPole velocity) {kinetic.longitudinalPole velocity}ᶜ)
        (nhds (kinetic.longitudinalResidue potentialTransform velocity)) := by
  obtain ⟨_calibration, _laplace, regular, _pole, _frequency, nonzero, _asymptotic⟩ := result.2.1
  exact ⟨nonzero, framework.kineticFormulaReadout.longitudinal_resolvent_has_residue _ _ regular.continuousAt⟩

theorem nonzero_velocity_frequency_yields_asymptotic_oscillation
    (framework : PlasmaFramework T) (result : framework.VelocityResolvedDistributionResult)
    (frequencyNonzero : framework.frequencyValueAt framework.velocityResolvedFrequency ≠ 0) :
    framework.velocityResolvedDistributionOscillates framework.evolvedPerturbation
      framework.selectedVelocity framework.velocityResolvedFrequency :=
  ⟨frequencyNonzero, result.2.2.2.2.1⟩

/--
Landau discusses regularity sensitivity and velocity-resolved oscillation
adjacently, but the second calculation depends on the initial-value solution,
not on the nonsmooth-data branch.
-/
def RegularityAndDistributionCalculation
    (framework : PlasmaFramework T) : Prop :=
  framework.RegularitySensitivityCalculation ∧
    framework.VelocityResolvedDistributionCalculation

def RegularityAndDistributionResult
    (framework : PlasmaFramework T) : Prop :=
  framework.RegularitySensitivityResult ∧
    framework.VelocityResolvedDistributionResult

theorem regularity_sensitivity_and_velocity_pole_results_remain_independent
    (framework : PlasmaFramework T)
    (damping : framework.CollectiveFieldDampingResult)
    (initialValue : framework.InitialValueSolutionResult)
    (calculation : framework.RegularityAndDistributionCalculation) :
    framework.RegularityAndDistributionResult :=
  ⟨framework.initial_regularity_controls_collective_field_damping_scope
      damping calculation.1,
    framework.moving_velocity_pole_yields_undamped_velocity_resolved_distribution
      initialValue calculation.2⟩

def CollectiveFieldDistributionSeparation
    (framework : PlasmaFramework T) : Prop :=
  framework.fieldDampsForInitialDatum
      framework.initialPerturbation framework.selectedElectricField ∧
    framework.velocityResolvedDistributionHasPersistentPhase
        framework.evolvedPerturbation framework.selectedVelocity
          framework.velocityResolvedFrequency ∧
      ¬framework.velocityResolvedDistributionDamps
        framework.evolvedPerturbation framework.selectedVelocity

theorem collective_field_damping_coexists_with_undamped_velocity_distribution
    (framework : PlasmaFramework T)
    (damping : framework.CollectiveFieldDampingResult)
    (distribution : framework.VelocityResolvedDistributionResult) :
    framework.CollectiveFieldDistributionSeparation := by
  rcases distribution with
    ⟨_initialValue, _sourceAsymptotics, _velocityPole, _velocityFrequency, persistent,
      doesNotDamp⟩
  exact ⟨damping.2.2.2.2.2.2.1, persistent, doesNotDamp⟩

/--
The shared collisionless kinetic/Poisson state does not turn the damping of
Landau's collective electric field into damping of each velocity component.
-/
theorem
    landau_collisionless_kinetic_poisson_preserves_collective_distribution_separation
    (framework : PlasmaFramework T)
    (setup : framework.CollisionlessInitialValueSetup)
    (damping : framework.CollectiveFieldDampingResult)
    (distribution : framework.VelocityResolvedDistributionResult) :
    (framework.toCollisionlessKineticPoissonContext
        |>.NonvacuousCollisionlessKineticPoissonAt) /\
      framework.CollectiveFieldDistributionSeparation :=
  ⟨framework
      |>.collisionless_landau_initial_value_setup_realizes_nonvacuous_kinetic_poisson
        setup,
    framework
      |>.collective_field_damping_coexists_with_undamped_velocity_distribution
        damping distribution⟩

/-- The longitudinal half-space calculation has a positive plasma frequency,
positive Debye length, and a nonzero applied electric-field amplitude. -/
def HalfSpacePhysicalDomainAt
    (framework : PlasmaFramework T) : Prop :=
  0 < framework.frequencyValueAt framework.plasmaFrequency ∧
    0 < framework.scaleValueAt framework.plasmaScale ∧
      framework.externalFieldAmplitudeValueAt framework.appliedExternalField ≠ 0 /\
        framework.PlasmaScaleCalibrationAt framework.plasmaScale

/-- Equation (24): `epsilon = 1 - omega_0^2 / omega^2`. -/
def EquationTwentyFourDielectricResponseAt
    (framework : PlasmaFramework T)
    (frequency : T.Frequency)
    (dielectric : T.DielectricValue) : Prop :=
  0 < framework.frequencyValueAt framework.plasmaFrequency ∧
    0 < framework.frequencyValueAt frequency ∧
      framework.dielectricValueAt dielectric =
        1 - framework.frequencyValueAt framework.plasmaFrequency ^ 2 /
          framework.frequencyValueAt frequency ^ 2

/-- Equation (25): the remote longitudinal electric field is `E_0 / epsilon`.
The selected bulk amplitude is separate from the finite-distance profile. -/
def EquationTwentyFiveBulkFieldBoundaryAt
    (framework : PlasmaFramework T)
    (profile : T.PenetrationProfile)
    (dielectric : T.DielectricValue) : Prop :=
  framework.dielectricValueAt dielectric ≠ 0 ∧
    framework.bulkFieldAmplitudeValueAt profile =
      framework.externalFieldAmplitudeValueAt framework.appliedExternalField /
        framework.dielectricValueAt dielectric

/-- Equation (26): ideal reflection reverses the normal velocity at the wall. -/
def EquationTwentySixReflectingWallDistributionAt
    (framework : PlasmaFramework T) : Prop :=
  ∀ normalVelocity : Real,
    framework.halfSpaceDistributionValueAt normalVelocity 0 =
      framework.halfSpaceDistributionValueAt (-normalVelocity) 0

/-- The source distinguishes the exact wall field from the near-resonance
approximations, which incorrectly give zero at the wall. -/
def ExactHalfSpaceWallElectricFieldAt
    (framework : PlasmaFramework T)
    (profile : T.PenetrationProfile) : Prop :=
  framework.penetrationFieldValueAt profile 0 =
    (framework.externalFieldAmplitudeValueAt
      framework.appliedExternalField : Complex)

/-- Equation (35) extends the field correction oddly away from the wall;
the endpoint is excluded because Landau explicitly notes a discontinuity. -/
def EquationThirtyFiveOddFieldCorrectionAt
    (framework : PlasmaFramework T)
    (profile : T.PenetrationProfile) : Prop :=
  ∀ distance : Real,
    0 < distance →
      framework.penetrationFieldCorrectionValueAt profile (-distance) =
        -framework.penetrationFieldCorrectionValueAt profile distance

/-- Equation (37): Fourier inversion of the physical half-space field
correction. Evaluation of the integral remains imported mathematics. -/
def EquationThirtySevenFourierHalfSpaceProfileAt
    (framework : PlasmaFramework T)
    (profile : T.PenetrationProfile)
    (dielectric : T.DielectricValue) : Prop :=
  framework.dielectricValueAt dielectric ≠ 0 ∧
    ∀ distance : Real,
      0 < distance →
        framework.penetrationFieldCorrectionValueAt profile distance =
          Complex.I *
              ((framework.externalFieldAmplitudeValueAt
                    framework.appliedExternalField /
                  (Real.pi * framework.dielectricValueAt dielectric) : Real) :
                Complex) *
            framework.halfSpaceFourierIntegralValueAt
              (fun waveNumber =>
                (((framework.zeroWaveNumberKernelValueAt profile : Real) :
                    Complex) - framework.halfSpaceKernelValueAt waveNumber) /
                    ((waveNumber : Complex) *
                      (1 - framework.halfSpaceKernelValueAt waveNumber)) *
                  Complex.exp
                    (Complex.I * ((waveNumber * distance : Real) : Complex)))

/-- Equation (39): positive spatial wave number passes below the velocity
pole, while negative wave number passes above it. -/
def EquationThirtyNineSignDependentContourBypassAt
    (framework : PlasmaFramework T) : Prop :=
  (∀ waveNumber : Real,
    0 < waveNumber →
      framework.resonantContourBypassOrientationValueAt waveNumber = -1) ∧
    ∀ waveNumber : Real,
      waveNumber < 0 →
        framework.resonantContourBypassOrientationValueAt waveNumber = 1

/-- Equation (41): the zero-wave-number kernel is fixed by the dielectric. -/
def EquationFortyOneZeroModeDielectricAt
    (framework : PlasmaFramework T)
    (profile : T.PenetrationProfile)
    (dielectric : T.DielectricValue) : Prop :=
  framework.zeroWaveNumberKernelValueAt profile =
    1 - framework.dielectricValueAt dielectric

/-- The `x^(2/3)` source exponent is expressed as a physical positive
dimensionless ratio, not as a named stretched-exponential predicate. -/
noncomputable def farDistanceAttenuationPowerValueAt
    (framework : PlasmaFramework T)
    (frequency : T.Frequency)
    (distance : Real) : Real :=
  Real.rpow
    (framework.frequencyValueAt frequency * distance /
      (framework.frequencyValueAt framework.plasmaFrequency *
        framework.scaleValueAt framework.plasmaScale))
    (2 / 3 : Real)

/-- Equation (44): the calculated large-distance field correction retains
its `x^(2/3)` prefactor, stretched attenuation, and complex periodic phase. -/
def EquationFortyFourFarDistanceFieldAt
    (framework : PlasmaFramework T)
    (profile : T.PenetrationProfile)
    (frequency : T.Frequency)
    (dielectric : T.DielectricValue) : Prop :=
  0 < framework.frequencyValueAt framework.plasmaFrequency ∧
    0 < framework.frequencyValueAt frequency ∧
      0 < framework.scaleValueAt framework.plasmaScale ∧
        framework.dielectricValueAt dielectric ≠ 0 ∧
          framework.scaleValueAt framework.plasmaScale <
              framework.farDistanceThresholdValueAt profile ∧
            ∀ distance : Real,
              framework.farDistanceThresholdValueAt profile ≤ distance →
                framework.penetrationFieldCorrectionValueAt profile distance =
                  (((2 * framework.externalFieldAmplitudeValueAt
                          framework.appliedExternalField /
                        (Real.sqrt 3 *
                          framework.dielectricValueAt dielectric ^ 2)) *
                      Real.rpow
                        (framework.frequencyValueAt frequency /
                          framework.frequencyValueAt framework.plasmaFrequency)
                        (4 / 3 : Real) *
                      Real.rpow
                        (distance /
                          framework.scaleValueAt framework.plasmaScale)
                        (2 / 3 : Real) *
                      Real.exp
                        (-(3 / 4 : Real) *
                          framework.farDistanceAttenuationPowerValueAt
                            frequency distance) : Real) : Complex) *
                    Complex.exp
                      (Complex.I *
                        (((3 * Real.sqrt 3 / 4 : Real) *
                            framework.farDistanceAttenuationPowerValueAt
                              frequency distance +
                            2 * Real.pi / 3 : Real) : Complex))

/-- Equation (45): the small negative-dielectric branch is a purely real
monotone exponential approach to the selected bulk field. -/
def EquationFortyFiveNegativeDielectricProfileAt
    (framework : PlasmaFramework T) : Prop :=
  0 < framework.scaleValueAt framework.plasmaScale ∧
    -1 < framework.dielectricValueAt framework.negativeDielectricValue ∧
      framework.dielectricValueAt framework.negativeDielectricValue < 0 ∧
        framework.EquationTwentyFourDielectricResponseAt
            framework.negativeResonanceFrequency
              framework.negativeDielectricValue ∧
          framework.EquationTwentyFiveBulkFieldBoundaryAt
              framework.negativeResonanceProfile
                framework.negativeDielectricValue ∧
            ∀ distance : Real,
              0 ≤ distance →
                framework.penetrationFieldValueAt
                    framework.negativeResonanceProfile distance =
                  ((framework.externalFieldAmplitudeValueAt
                        framework.appliedExternalField /
                      framework.dielectricValueAt
                        framework.negativeDielectricValue *
                    (1 - Real.exp
                      (-distance /
                        framework.scaleValueAt framework.plasmaScale *
                          Real.sqrt
                            (|framework.dielectricValueAt
                                framework.negativeDielectricValue| /
                              3))) : Real) : Complex)

/-- Equation (46)'s positive-dielectric spatial damping decrement. -/
noncomputable def positiveDielectricSpatialDecrementValueAt
    (framework : PlasmaFramework T) : Real :=
  3 / (2 * framework.scaleValueAt framework.plasmaScale) *
    Real.sqrt
      (Real.pi /
        (2 * framework.dielectricValueAt
          framework.positiveDielectricValue)) *
      Real.exp
        (-3 /
          (2 * framework.dielectricValueAt
            framework.positiveDielectricValue))

/-- Equation (46): the small positive-dielectric branch has both a genuine
oscillation wave number and Landau's exponentially small spatial decrement. -/
def EquationFortySixPositiveDielectricProfileAt
    (framework : PlasmaFramework T) : Prop :=
  0 < framework.scaleValueAt framework.plasmaScale ∧
    0 < framework.dielectricValueAt framework.positiveDielectricValue ∧
      framework.dielectricValueAt framework.positiveDielectricValue < 1 ∧
        framework.EquationTwentyFourDielectricResponseAt
            framework.positiveResonanceFrequency
              framework.positiveDielectricValue ∧
          framework.EquationTwentyFiveBulkFieldBoundaryAt
              framework.positiveResonanceProfile
                framework.positiveDielectricValue ∧
            framework.decrementValueAt framework.positiveBranchDecrement =
                framework.positiveDielectricSpatialDecrementValueAt ∧
              ∀ distance : Real,
                0 ≤ distance →
                  framework.penetrationFieldValueAt
                      framework.positiveResonanceProfile distance =
                    ((framework.externalFieldAmplitudeValueAt
                          framework.appliedExternalField /
                        framework.dielectricValueAt
                          framework.positiveDielectricValue : Real) : Complex) *
                      (1 - Complex.exp
                        (Complex.I *
                            ((distance /
                                framework.scaleValueAt framework.plasmaScale *
                              Real.sqrt
                                (framework.dielectricValueAt
                                    framework.positiveDielectricValue /
                                  3) : Real) : Complex) -
                          ((framework.positiveDielectricSpatialDecrementValueAt *
                            distance : Real) : Complex)))

def HalfSpaceBoundarySourceFormulaAt
    (framework : PlasmaFramework T) : Prop :=
  framework.HalfSpacePhysicalDomainAt ∧
    framework.EquationTwentyFourDielectricResponseAt
        framework.externalFrequency framework.selectedDielectricValue ∧
      framework.EquationTwentyFiveBulkFieldBoundaryAt
          framework.generalPenetrationProfile
            framework.selectedDielectricValue ∧
        framework.ExactHalfSpaceWallElectricFieldAt
            framework.generalPenetrationProfile ∧
          framework.EquationTwentySixReflectingWallDistributionAt

def CausalHalfSpaceSourceFormulaAt
    (framework : PlasmaFramework T) : Prop :=
  framework.EquationThirtyFiveOddFieldCorrectionAt
      framework.generalPenetrationProfile ∧
    framework.EquationThirtySevenFourierHalfSpaceProfileAt
        framework.generalPenetrationProfile
          framework.selectedDielectricValue ∧
      framework.EquationThirtyNineSignDependentContourBypassAt ∧
        framework.EquationFortyOneZeroModeDielectricAt
          framework.generalPenetrationProfile
            framework.selectedDielectricValue

def PenetrationAsymptoticSourceFormulaAt
    (framework : PlasmaFramework T) : Prop :=
  framework.EquationFortyFourFarDistanceFieldAt
      framework.farDistanceProfile framework.externalFrequency
        framework.selectedDielectricValue ∧
    framework.EquationFortyFiveNegativeDielectricProfileAt ∧
      framework.EquationFortySixPositiveDielectricProfileAt

theorem negative_dielectric_response_places_frequency_below_plasma_frequency
    (framework : PlasmaFramework T)
    {frequency : T.Frequency} {dielectric : T.DielectricValue}
    (response : framework.EquationTwentyFourDielectricResponseAt
      frequency dielectric)
    (negative : framework.dielectricValueAt dielectric < 0) :
    framework.frequencyValueAt frequency <
      framework.frequencyValueAt framework.plasmaFrequency := by
  obtain ⟨plasmaPositive, frequencyPositive, formula⟩ := response
  have frequencySquaredPositive :
      0 < framework.frequencyValueAt frequency ^ 2 := by
    positivity
  have quotientLarge :
      1 < framework.frequencyValueAt framework.plasmaFrequency ^ 2 /
        framework.frequencyValueAt frequency ^ 2 := by
    linarith
  have squaredOrdering :=
    (lt_div_iff₀ frequencySquaredPositive).mp quotientLarge
  nlinarith

theorem positive_dielectric_response_places_frequency_above_plasma_frequency
    (framework : PlasmaFramework T)
    {frequency : T.Frequency} {dielectric : T.DielectricValue}
    (response : framework.EquationTwentyFourDielectricResponseAt
      frequency dielectric)
    (positive : 0 < framework.dielectricValueAt dielectric) :
    framework.frequencyValueAt framework.plasmaFrequency <
      framework.frequencyValueAt frequency := by
  obtain ⟨plasmaPositive, frequencyPositive, formula⟩ := response
  have frequencySquaredPositive :
      0 < framework.frequencyValueAt frequency ^ 2 := by
    positivity
  have quotientSmall :
      framework.frequencyValueAt framework.plasmaFrequency ^ 2 /
        framework.frequencyValueAt frequency ^ 2 < 1 := by
    linarith
  have squaredOrdering :=
    (div_lt_iff₀ frequencySquaredPositive).mp quotientSmall
  nlinarith

theorem positive_dielectric_spatial_decrement_is_strictly_positive
    (framework : PlasmaFramework T)
    (profile : framework.EquationFortySixPositiveDielectricProfileAt) :
    0 < framework.positiveDielectricSpatialDecrementValueAt := by
  have scalePositive := profile.1
  have dielectricPositive := profile.2.1
  unfold positiveDielectricSpatialDecrementValueAt
  positivity

theorem negative_dielectric_approximation_has_zero_wall_field
    (framework : PlasmaFramework T)
    (profile : framework.EquationFortyFiveNegativeDielectricProfileAt) :
    framework.penetrationFieldValueAt
      framework.negativeResonanceProfile 0 = 0 := by
  have wall := profile.2.2.2.2.2 0 (by norm_num)
  simpa using wall

theorem positive_dielectric_approximation_has_zero_wall_field
    (framework : PlasmaFramework T)
    (profile : framework.EquationFortySixPositiveDielectricProfileAt) :
    framework.penetrationFieldValueAt
      framework.positiveResonanceProfile 0 = 0 := by
  have wall := profile.2.2.2.2.2.2 0 (by norm_num)
  simpa using wall

def HalfSpaceBoundarySetup (framework : PlasmaFramework T) : Prop :=
  framework.externalFieldMonochromaticLongitudinal
      framework.appliedExternalField framework.externalFrequency ∧
    framework.plasmaOccupiesHalfSpaceIn framework.halfSpaceRegime ∧
      framework.boundaryIsIdealReflectingWall framework.reflectingWall ∧
        framework.transverseFieldProblemExcluded framework.halfSpaceRegime ∧
          framework.dielectricBoundaryConditionAtInfinity
            framework.appliedExternalField framework.selectedDielectricValue
              framework.halfSpaceRegime ∧
            framework.HalfSpaceBoundarySourceFormulaAt

theorem half_space_setup_retains_equations_twenty_four_through_twenty_six
    (framework : PlasmaFramework T)
    (setup : framework.HalfSpaceBoundarySetup) :
    framework.HalfSpaceBoundarySourceFormulaAt :=
  setup.2.2.2.2.2

def CausalHalfSpaceCalculation
    (framework : PlasmaFramework T) : Prop :=
  framework.HalfSpaceBoundarySetup →
    framework.positiveImaginaryFrequencyPartIntroducedThenRemoved
        framework.externalFrequency ∧
      framework.finiteHalfSpaceSolutionSelectedByPrescription
          framework.generalPenetrationProfile framework.externalFrequency ∧
        framework.halfSpaceKineticEquationSolvedFor
            framework.generalPenetrationProfile
              framework.appliedExternalField ∧
          framework.oddSpatialExtensionAppliedTo
              framework.generalPenetrationProfile ∧
            framework.fourierHalfSpaceSolutionDerived
                framework.generalPenetrationProfile ∧
              framework.resonantVelocityIntegralPresent
                  framework.generalPenetrationProfile ∧
                framework.resonantContourFixedByFrequencyPrescription
                  framework.generalPenetrationProfile
                    framework.externalFrequency ∧
                  framework.CausalHalfSpaceSourceFormulaAt

def CausalHalfSpaceResult (framework : PlasmaFramework T) : Prop :=
  framework.HalfSpaceBoundarySetup ∧
    framework.positiveImaginaryFrequencyPartIntroducedThenRemoved
        framework.externalFrequency ∧
      framework.finiteHalfSpaceSolutionSelectedByPrescription
          framework.generalPenetrationProfile framework.externalFrequency ∧
        framework.halfSpaceKineticEquationSolvedFor
            framework.generalPenetrationProfile
              framework.appliedExternalField ∧
          framework.oddSpatialExtensionAppliedTo
              framework.generalPenetrationProfile ∧
            framework.fourierHalfSpaceSolutionDerived
                framework.generalPenetrationProfile ∧
              framework.resonantVelocityIntegralPresent
                  framework.generalPenetrationProfile ∧
                framework.resonantContourFixedByFrequencyPrescription
                  framework.generalPenetrationProfile
                    framework.externalFrequency ∧
                  framework.CausalHalfSpaceSourceFormulaAt

theorem positive_imaginary_frequency_prescription_selects_half_space_solution
    (framework : PlasmaFramework T)
    (setup : framework.HalfSpaceBoundarySetup)
    (calculation : framework.CausalHalfSpaceCalculation) :
    framework.CausalHalfSpaceResult :=
  ⟨setup, calculation setup⟩

theorem causal_half_space_result_retains_source_fourier_and_contour_formulas
    (framework : PlasmaFramework T)
    (result : framework.CausalHalfSpaceResult) :
    framework.HalfSpaceBoundarySourceFormulaAt ∧
      framework.CausalHalfSpaceSourceFormulaAt := by
  rcases result with
    ⟨setup, _frequencyPrescription, _finiteSolution, _kineticEquation,
      _oddExtension, _fourierSolution, _resonantIntegral,
      _contourPrescription, sourceFormulas⟩
  exact
    ⟨framework.half_space_setup_retains_equations_twenty_four_through_twenty_six
        setup,
      sourceFormulas⟩

def PenetrationAsymptoticCalculation
    (framework : PlasmaFramework T) : Prop :=
  framework.CausalHalfSpaceResult →
    framework.firstFarTermClassifiedByDielectricSign
        framework.farDistanceProfile framework.selectedDielectricValue ∧
      framework.profileHasStretchedExponentialAttenuation
          framework.farDistanceProfile ∧
        framework.profileHasPeriodicSpatialFactor
            framework.farDistanceProfile ∧
          framework.dielectricValueSmallNegative
              framework.negativeDielectricValue ∧
            framework.profileApproachesBulkFieldMonotonicallyExponentially
                framework.negativeResonanceProfile
                  framework.negativeDielectricValue ∧
              framework.dielectricValueSmallPositive
                  framework.positiveDielectricValue ∧
                framework.profileDampedSpatiallyOscillatesAroundBulkField
                    framework.positiveResonanceProfile
                      framework.positiveDielectricValue ∧
                  framework.profileHasSmallSpatialDampingDecrement
                    framework.positiveResonanceProfile
                      framework.positiveBranchDecrement ∧
                    framework.PenetrationAsymptoticSourceFormulaAt

def GeneralPenetrationNumericalScope
    (framework : PlasmaFramework T) : Prop :=
  framework.generalProfileRequiresNumericalEvaluation
      framework.generalPenetrationProfile ∧
    framework.generalProfileNotEvaluatedInClosedFormInPaper
      framework.generalPenetrationProfile

def ExternalPenetrationResult
    (framework : PlasmaFramework T) : Prop :=
  framework.CausalHalfSpaceResult ∧
    framework.firstFarTermClassifiedByDielectricSign
        framework.farDistanceProfile framework.selectedDielectricValue ∧
      framework.profileHasStretchedExponentialAttenuation
          framework.farDistanceProfile ∧
        framework.profileHasPeriodicSpatialFactor
            framework.farDistanceProfile ∧
          framework.dielectricValueSmallNegative
              framework.negativeDielectricValue ∧
            framework.profileApproachesBulkFieldMonotonicallyExponentially
                framework.negativeResonanceProfile
                  framework.negativeDielectricValue ∧
              framework.dielectricValueSmallPositive
                  framework.positiveDielectricValue ∧
                framework.profileDampedSpatiallyOscillatesAroundBulkField
                    framework.positiveResonanceProfile
                      framework.positiveDielectricValue ∧
                  framework.profileHasSmallSpatialDampingDecrement
                      framework.positiveResonanceProfile
                        framework.positiveBranchDecrement ∧
                    framework.PenetrationAsymptoticSourceFormulaAt ∧
                      framework.GeneralPenetrationNumericalScope

theorem spatial_asymptotics_retain_distinct_resonance_branches_and_numerical_scope
    (framework : PlasmaFramework T)
    (causal : framework.CausalHalfSpaceResult)
    (calculation : framework.PenetrationAsymptoticCalculation)
    (numericalScope : framework.GeneralPenetrationNumericalScope) :
    framework.ExternalPenetrationResult :=
  by
    rcases calculation causal with
      ⟨farClassification, stretchedAttenuation, periodicFactor,
        negativeDielectric, negativeProfile, positiveDielectric,
        positiveProfile, smallDecrement, sourceFormulas⟩
    exact
      ⟨causal, farClassification, stretchedAttenuation, periodicFactor,
        negativeDielectric, negativeProfile, positiveDielectric,
        positiveProfile, smallDecrement, sourceFormulas, numericalScope⟩

theorem penetration_result_retains_source_boundary_and_asymptotic_formulas
    (framework : PlasmaFramework T)
    (result : framework.ExternalPenetrationResult) :
    framework.HalfSpaceBoundarySourceFormulaAt ∧
      framework.CausalHalfSpaceSourceFormulaAt ∧
        framework.PenetrationAsymptoticSourceFormulaAt ∧
          framework.GeneralPenetrationNumericalScope := by
  rcases result with
    ⟨causal, _farClassification, _stretchedAttenuation, _periodicFactor,
      _negativeDielectric, _negativeProfile, _positiveDielectric,
      _positiveProfile, _smallDecrement, sourceFormulas, numericalScope⟩
  have causalFormulas :=
    framework.causal_half_space_result_retains_source_fourier_and_contour_formulas
      causal
  exact ⟨causalFormulas.1, causalFormulas.2, sourceFormulas, numericalScope⟩

theorem penetration_result_separates_sub_and_super_plasma_frequency_branches
    (framework : PlasmaFramework T)
    (result : framework.ExternalPenetrationResult) :
    framework.frequencyValueAt framework.negativeResonanceFrequency <
        framework.frequencyValueAt framework.plasmaFrequency ∧
      framework.frequencyValueAt framework.plasmaFrequency <
          framework.frequencyValueAt framework.positiveResonanceFrequency ∧
        0 < framework.decrementValueAt framework.positiveBranchDecrement := by
  have formulas :=
    (framework
      |>.penetration_result_retains_source_boundary_and_asymptotic_formulas
        result).2.2.1
  have negative := formulas.2.1
  have positive := formulas.2.2
  refine
    ⟨framework.negative_dielectric_response_places_frequency_below_plasma_frequency
        negative.2.2.2.1 negative.2.2.1,
      framework.positive_dielectric_response_places_frequency_above_plasma_frequency
        positive.2.2.2.1 positive.2.1,
      ?_⟩
  rw [positive.2.2.2.2.2.1]
  exact framework.positive_dielectric_spatial_decrement_is_strictly_positive
    positive

theorem near_resonance_approximations_do_not_satisfy_exact_wall_boundary
    (framework : PlasmaFramework T)
    (result : framework.ExternalPenetrationResult) :
    framework.penetrationFieldValueAt framework.negativeResonanceProfile 0 ≠
        (framework.externalFieldAmplitudeValueAt
          framework.appliedExternalField : Complex) ∧
      framework.penetrationFieldValueAt framework.positiveResonanceProfile 0 ≠
        (framework.externalFieldAmplitudeValueAt
          framework.appliedExternalField : Complex) := by
  have formulas :=
    framework.penetration_result_retains_source_boundary_and_asymptotic_formulas
      result
  have nonzero := formulas.1.1.2.2.1
  have negativeWall :=
    framework.negative_dielectric_approximation_has_zero_wall_field
      formulas.2.2.1.2.1
  have positiveWall :=
    framework.positive_dielectric_approximation_has_zero_wall_field
      formulas.2.2.1.2.2
  constructor
  · intro equality
    rw [negativeWall] at equality
    have realEquality := congrArg Complex.re equality
    exact nonzero (by simpa using realEquality.symm)
  · intro equality
    rw [positiveWall] at equality
    have realEquality := congrArg Complex.re equality
    exact nonzero (by simpa using realEquality.symm)

def CompleteLandau1946Result
    (framework : PlasmaFramework T) : Prop :=
  framework.NormalModeInsufficiencyResult ∧
    framework.InitialValueSolutionResult ∧
      framework.AnalyticContinuationResult ∧
        framework.CollectiveFieldDampingResult ∧
          framework.LongWaveDampingResult ∧
            framework.ShortWaveAsymptoticResult ∧
              framework.RegularityAndDistributionResult ∧
                framework.CausalHalfSpaceResult ∧
                  framework.ExternalPenetrationResult

theorem paper_routes_establish_scoped_collisionless_damping_and_penetration
    (framework : PlasmaFramework T)
    (normalMode : framework.NormalModeInsufficiencyResult)
    (initialValue : framework.InitialValueSolutionResult)
    (continuation : framework.AnalyticContinuationResult)
    (damping : framework.CollectiveFieldDampingResult)
    (longWave : framework.LongWaveDampingResult)
    (shortWave : framework.ShortWaveAsymptoticResult)
    (regularity : framework.RegularityAndDistributionResult)
    (causal : framework.CausalHalfSpaceResult)
    (penetration : framework.ExternalPenetrationResult) :
    framework.CompleteLandau1946Result :=
  ⟨normalMode, initialValue, continuation, damping, longWave, shortWave,
    regularity, causal, penetration⟩

/-- The completed paper retains the printed short-wave values and dominance. -/
theorem complete_result_retains_short_wave_equations_and_dominance
    (framework : PlasmaFramework T)
    (result : framework.CompleteLandau1946Result) :
    framework.equationNineteenShortWaveAuxiliaryParameterValueAt
        framework.shortWaveDecrement framework.shortWaveVector
          framework.plasmaScale ∧
      framework.equationTwentyShortWaveFrequencyAndDecrementValueAt
          framework.shortWaveFrequency framework.shortWaveDecrement
            framework.shortWaveVector framework.plasmaScale ∧
        (∀ᶠ waveNumber in Filter.atTop,
          framework.shortWaveFrequencyFamily waveNumber < framework.shortWaveDecrementFamily waveNumber) := by
  have shortWave : framework.ShortWaveAsymptoticResult :=
    result.2.2.2.2.2.1
  have formulas :=
    framework.short_wave_result_retains_equations_nineteen_and_twenty shortWave
  exact
    ⟨formulas.1, formulas.2,
      framework.short_wave_result_retains_physical_decrement_dominance
        shortWave⟩

theorem complete_result_retains_half_space_boundary_and_penetration_formulas
    (framework : PlasmaFramework T)
    (result : framework.CompleteLandau1946Result) :
    framework.HalfSpaceBoundarySourceFormulaAt ∧
      framework.CausalHalfSpaceSourceFormulaAt ∧
        framework.PenetrationAsymptoticSourceFormulaAt ∧
          framework.GeneralPenetrationNumericalScope :=
  framework
    |>.penetration_result_retains_source_boundary_and_asymptotic_formulas
      result.2.2.2.2.2.2.2.2

theorem long_wave_result_retains_imported_frequency_and_local_decrement
    (framework : PlasmaFramework T)
    (result : framework.LongWaveDampingResult) :
    framework.frequencyCalculationReusedFromVlasov
        framework.longWaveFrequency framework.longWaveVector ∧
      framework.detailedFrequencyCalculationOmittedInPaper
          framework.longWaveVector ∧
        framework.decrementFormulaCalculatedAt
          framework.longWaveDecrement framework.longWaveVector
            framework.longWaveFrequency := by
  rcases result with
    ⟨_damping, _setup, frequency, _fieldDamps, _datumDamps,
      decrement, _equationSeventeen, _limits⟩
  exact ⟨frequency.2.1, frequency.2.2.1, decrement⟩

/--
The completed long-wave route retains both displayed p. 28 values while
keeping equation (16)'s imported calculation separate from equation (17)'s
local Landau calculation.
-/
theorem long_wave_result_retains_equations_sixteen_and_seventeen
    (framework : PlasmaFramework T)
    (result : framework.LongWaveDampingResult) :
    framework.equationSixteenLongWaveFrequencyValueAt
        framework.longWaveFrequency framework.longWaveVector
          framework.plasmaScale ∧
      framework.equationSeventeenLongWaveDecrementValueAt
        framework.longWaveDecrement framework.longWaveVector
          framework.plasmaScale := by
  rcases result with
    ⟨_damping, _setup, frequency, _fieldDamps, _datumDamps,
      _decrement, equationSeventeen, _limits⟩
  exact ⟨frequency.2.2.2, equationSeventeen⟩

theorem long_wave_result_retains_actual_parameter_family (framework : PlasmaFramework T)
    (result : framework.LongWaveDampingResult) :
    framework.frequencyValueAt framework.longWaveFrequency =
        Wavelength.longFrequencyEstimate framework.kineticFormulaReadout
          (framework.waveNumberValueAt framework.longWaveVector) /\
      framework.decrementValueAt framework.longWaveDecrement =
        Wavelength.longDecrementEstimate framework.kineticFormulaReadout
          (framework.waveNumberValueAt framework.longWaveVector) /\
      Wavelength.LongWaveLimitsAt framework.kineticFormulaReadout := by
  have formulas := framework.long_wave_result_retains_equations_sixteen_and_seventeen result
  have calibration := formulas.1.1.2.2.2.2
  rcases result with ⟨_damping, _setup, _frequency, _envelope, _decay, _decrement, _formula, limits⟩
  refine ⟨?_, ?_, limits⟩
  · unfold Wavelength.longFrequencyEstimate
    rw [← calibration.2.1, ← calibration.2.2]
    exact formulas.1.2
  · unfold Wavelength.longDecrementEstimate
    rw [← calibration.2.1, ← calibration.2.2]
    exact formulas.2.2

theorem short_wave_result_retains_actual_parameter_family (framework : PlasmaFramework T)
    (result : framework.ShortWaveAsymptoticResult) :
    framework.frequencyValueAt framework.shortWaveFrequency =
        framework.shortWaveFrequencyFamily (framework.waveNumberValueAt framework.shortWaveVector) /\
      framework.decrementValueAt framework.shortWaveDecrement =
        framework.shortWaveDecrementFamily (framework.waveNumberValueAt framework.shortWaveVector) /\
      Wavelength.PrincipalPhaseAt framework.kineticFormulaReadout
        (framework.frequencyValueAt framework.shortWaveFrequency)
        (framework.decrementValueAt framework.shortWaveDecrement)
        (framework.waveNumberValueAt framework.shortWaveVector) /\
      Wavelength.ShortWaveXiEquationFamilyAt framework.kineticFormulaReadout framework.shortWaveAuxiliaryParameter /\
      Wavelength.ShortWaveLimitsAt framework.kineticFormulaReadout framework.shortWaveAuxiliaryParameter := by
  rcases result with ⟨_damping, _setup, _envelope, _decay, _frequency, _decrement,
    _auxiliary, formula, principal, family, _auxiliaryLimits, limits⟩
  have speed := (framework.calibrated_plasma_scales_retain_source_values framework.plasmaScale
    formula.1.2.2.2.2.2).2.2
  refine ⟨?_, ?_, ?_, family, limits⟩
  · rw [formula.2.1, speed]
    rfl
  · rw [formula.2.2, speed]
    rfl
  · unfold Wavelength.PrincipalPhaseAt
    rw [← speed]
    exact principal

theorem long_wave_result_retains_maxwellian_scale_calibration (framework : PlasmaFramework T)
    (result : framework.LongWaveDampingResult) :
    framework.PlasmaScaleCalibrationAt framework.plasmaScale :=
  (framework.long_wave_result_retains_equations_sixteen_and_seventeen result).1.1.2.2.2.2

theorem short_wave_result_retains_maxwellian_scale_calibration (framework : PlasmaFramework T)
    (result : framework.ShortWaveAsymptoticResult) :
    framework.PlasmaScaleCalibrationAt framework.plasmaScale :=
  (framework.short_wave_result_retains_equations_nineteen_and_twenty result).1.1.2.2.2.2.2

theorem half_space_source_retains_maxwellian_scale_calibration (framework : PlasmaFramework T)
    (source : framework.HalfSpaceBoundarySourceFormulaAt) :
    framework.PlasmaScaleCalibrationAt framework.plasmaScale := source.1.2.2.2

theorem external_penetration_result_retains_deferred_general_evaluation
    (framework : PlasmaFramework T)
    (result : framework.ExternalPenetrationResult) :
    framework.GeneralPenetrationNumericalScope := by
  exact
    (framework
      |>.penetration_result_retains_source_boundary_and_asymptotic_formulas
        result).2.2.2

namespace Countermodels

/-- Finite source-shaped data distinguishing Landau's half-space dielectric,
bulk field, contour, attenuation, resonance, and wall-boundary claims. -/
structure ReducedHalfSpacePenetrationReadout where
  plasmaFrequencyValue : Real
  negativeResonanceFrequencyValue : Real
  positiveResonanceFrequencyValue : Real
  plasmaScaleValue : Real
  negativeDielectricValue : Real
  positiveDielectricValue : Real
  externalFieldAmplitudeValue : Real
  negativeBulkFieldAmplitudeValue : Real
  positiveBulkFieldAmplitudeValue : Real
  zeroWaveNumberKernelValue : Real
  positiveWaveContourOrientationValue : Int
  negativeWaveContourOrientationValue : Int
  farAttenuationExponentNumerator : Nat
  farAttenuationExponentDenominator : Nat
  positiveSpatialOscillationWaveNumberValue : Real
  positiveSpatialDecrementValue : Real
  negativeApproximateWallFieldValue : Real
  positiveApproximateWallFieldValue : Real
  exactWallFieldValue : Real

def ReducedHalfSpacePenetrationReadout.HasNamedNegativeDielectricAt
    (readout : ReducedHalfSpacePenetrationReadout) : Prop :=
  readout.negativeDielectricValue < 0

def ReducedHalfSpacePenetrationReadout.HasNamedPositiveDielectricAt
    (readout : ReducedHalfSpacePenetrationReadout) : Prop :=
  0 < readout.positiveDielectricValue

def ReducedHalfSpacePenetrationReadout.HasNegativeDielectricResponseFormulaAt
    (readout : ReducedHalfSpacePenetrationReadout) : Prop :=
  0 < readout.plasmaFrequencyValue ∧
    0 < readout.negativeResonanceFrequencyValue ∧
      -1 < readout.negativeDielectricValue ∧
        readout.negativeDielectricValue < 0 ∧
          readout.negativeDielectricValue =
            1 - readout.plasmaFrequencyValue ^ 2 /
              readout.negativeResonanceFrequencyValue ^ 2

def ReducedHalfSpacePenetrationReadout.HasPositiveDielectricResponseFormulaAt
    (readout : ReducedHalfSpacePenetrationReadout) : Prop :=
  0 < readout.plasmaFrequencyValue ∧
    0 < readout.positiveResonanceFrequencyValue ∧
      0 < readout.positiveDielectricValue ∧
        readout.positiveDielectricValue < 1 ∧
          readout.positiveDielectricValue =
            1 - readout.plasmaFrequencyValue ^ 2 /
              readout.positiveResonanceFrequencyValue ^ 2

def ReducedHalfSpacePenetrationReadout.HasSeparatedResonanceFrequenciesAt
    (readout : ReducedHalfSpacePenetrationReadout) : Prop :=
  readout.negativeResonanceFrequencyValue < readout.plasmaFrequencyValue ∧
    readout.plasmaFrequencyValue < readout.positiveResonanceFrequencyValue

def ReducedHalfSpacePenetrationReadout.HasBothDielectricBulkBoundariesAt
    (readout : ReducedHalfSpacePenetrationReadout) : Prop :=
  readout.negativeBulkFieldAmplitudeValue =
      readout.externalFieldAmplitudeValue / readout.negativeDielectricValue ∧
    readout.positiveBulkFieldAmplitudeValue =
      readout.externalFieldAmplitudeValue / readout.positiveDielectricValue

def ReducedHalfSpacePenetrationReadout.HasZeroModeDielectricIdentityAt
    (readout : ReducedHalfSpacePenetrationReadout) : Prop :=
  readout.zeroWaveNumberKernelValue = 1 - readout.positiveDielectricValue

def ReducedHalfSpacePenetrationReadout.HasPositiveWaveBelowPoleAt
    (readout : ReducedHalfSpacePenetrationReadout) : Prop :=
  readout.positiveWaveContourOrientationValue = -1

def ReducedHalfSpacePenetrationReadout.HasSignDependentContourBypassAt
    (readout : ReducedHalfSpacePenetrationReadout) : Prop :=
  readout.positiveWaveContourOrientationValue = -1 ∧
    readout.negativeWaveContourOrientationValue = 1

def ReducedHalfSpacePenetrationReadout.HasNamedStretchedAttenuationAt
    (readout : ReducedHalfSpacePenetrationReadout) : Prop :=
  0 < readout.farAttenuationExponentNumerator ∧
    0 < readout.farAttenuationExponentDenominator

def ReducedHalfSpacePenetrationReadout.HasSourceTwoThirdsAttenuationAt
    (readout : ReducedHalfSpacePenetrationReadout) : Prop :=
  readout.farAttenuationExponentNumerator = 2 ∧
    readout.farAttenuationExponentDenominator = 3

def ReducedHalfSpacePenetrationReadout.HasPrintedPositiveSpatialDecrementAt
    (readout : ReducedHalfSpacePenetrationReadout) : Prop :=
  0 < readout.plasmaScaleValue ∧
    0 < readout.positiveDielectricValue ∧
      readout.positiveSpatialDecrementValue =
        3 / (2 * readout.plasmaScaleValue) *
          Real.sqrt (Real.pi / (2 * readout.positiveDielectricValue)) *
            Real.exp (-3 / (2 * readout.positiveDielectricValue))

def ReducedHalfSpacePenetrationReadout.HasDampedPositiveSpatialOscillationAt
    (readout : ReducedHalfSpacePenetrationReadout) : Prop :=
  0 < readout.positiveSpatialOscillationWaveNumberValue ∧
    0 < readout.positiveSpatialDecrementValue

def ReducedHalfSpacePenetrationReadout.HasApproximateNearResonanceWallValuesAt
    (readout : ReducedHalfSpacePenetrationReadout) : Prop :=
  readout.negativeApproximateWallFieldValue = 0 ∧
    readout.positiveApproximateWallFieldValue = 0

def ReducedHalfSpacePenetrationReadout.HasNonzeroExactWallBoundaryAt
    (readout : ReducedHalfSpacePenetrationReadout) : Prop :=
  readout.exactWallFieldValue = readout.externalFieldAmplitudeValue ∧
    readout.externalFieldAmplitudeValue ≠ 0

noncomputable def sourceHalfSpaceDielectricAndPenetrationReadout :
    ReducedHalfSpacePenetrationReadout where
  plasmaFrequencyValue := 1
  negativeResonanceFrequencyValue := 4 / 5
  positiveResonanceFrequencyValue := 2
  plasmaScaleValue := 1
  negativeDielectricValue := -9 / 16
  positiveDielectricValue := 3 / 4
  externalFieldAmplitudeValue := 1
  negativeBulkFieldAmplitudeValue := -16 / 9
  positiveBulkFieldAmplitudeValue := 4 / 3
  zeroWaveNumberKernelValue := 1 / 4
  positiveWaveContourOrientationValue := -1
  negativeWaveContourOrientationValue := 1
  farAttenuationExponentNumerator := 2
  farAttenuationExponentDenominator := 3
  positiveSpatialOscillationWaveNumberValue := 1 / 2
  positiveSpatialDecrementValue :=
    3 / 2 * Real.sqrt (Real.pi / (2 * (3 / 4 : Real))) *
      Real.exp (-3 / (2 * (3 / 4 : Real)))
  negativeApproximateWallFieldValue := 0
  positiveApproximateWallFieldValue := 0
  exactWallFieldValue := 1

theorem source_half_space_dielectric_branches_are_nonvacuously_realized :
    sourceHalfSpaceDielectricAndPenetrationReadout.HasNegativeDielectricResponseFormulaAt ∧
      sourceHalfSpaceDielectricAndPenetrationReadout.HasPositiveDielectricResponseFormulaAt ∧
        sourceHalfSpaceDielectricAndPenetrationReadout.HasSeparatedResonanceFrequenciesAt ∧
          sourceHalfSpaceDielectricAndPenetrationReadout.HasBothDielectricBulkBoundariesAt ∧
            sourceHalfSpaceDielectricAndPenetrationReadout.HasZeroModeDielectricIdentityAt ∧
              sourceHalfSpaceDielectricAndPenetrationReadout.HasSignDependentContourBypassAt ∧
                sourceHalfSpaceDielectricAndPenetrationReadout.HasSourceTwoThirdsAttenuationAt ∧
                  sourceHalfSpaceDielectricAndPenetrationReadout.HasPrintedPositiveSpatialDecrementAt ∧
                    sourceHalfSpaceDielectricAndPenetrationReadout.HasDampedPositiveSpatialOscillationAt ∧
                      sourceHalfSpaceDielectricAndPenetrationReadout.HasApproximateNearResonanceWallValuesAt ∧
                        sourceHalfSpaceDielectricAndPenetrationReadout.HasNonzeroExactWallBoundaryAt := by
  simp only [ReducedHalfSpacePenetrationReadout.HasNegativeDielectricResponseFormulaAt,
    ReducedHalfSpacePenetrationReadout.HasPositiveDielectricResponseFormulaAt,
    ReducedHalfSpacePenetrationReadout.HasSeparatedResonanceFrequenciesAt,
    ReducedHalfSpacePenetrationReadout.HasBothDielectricBulkBoundariesAt,
    ReducedHalfSpacePenetrationReadout.HasZeroModeDielectricIdentityAt,
    ReducedHalfSpacePenetrationReadout.HasSignDependentContourBypassAt,
    ReducedHalfSpacePenetrationReadout.HasSourceTwoThirdsAttenuationAt,
    ReducedHalfSpacePenetrationReadout.HasPrintedPositiveSpatialDecrementAt,
    ReducedHalfSpacePenetrationReadout.HasDampedPositiveSpatialOscillationAt,
    ReducedHalfSpacePenetrationReadout.HasApproximateNearResonanceWallValuesAt,
    ReducedHalfSpacePenetrationReadout.HasNonzeroExactWallBoundaryAt,
    sourceHalfSpaceDielectricAndPenetrationReadout]
  norm_num
  positivity

noncomputable def dielectricSignsWithoutCorrectResonanceFrequencies :
    ReducedHalfSpacePenetrationReadout :=
  { sourceHalfSpaceDielectricAndPenetrationReadout with
    negativeResonanceFrequencyValue := 6 / 5
    positiveResonanceFrequencyValue := 4 / 5 }

theorem dielectric_signs_do_not_supply_frequency_response_formulas :
    dielectricSignsWithoutCorrectResonanceFrequencies.HasNamedNegativeDielectricAt ∧
      dielectricSignsWithoutCorrectResonanceFrequencies.HasNamedPositiveDielectricAt ∧
        ¬dielectricSignsWithoutCorrectResonanceFrequencies.HasNegativeDielectricResponseFormulaAt ∧
          ¬dielectricSignsWithoutCorrectResonanceFrequencies.HasPositiveDielectricResponseFormulaAt ∧
            ¬dielectricSignsWithoutCorrectResonanceFrequencies.HasSeparatedResonanceFrequenciesAt := by
  norm_num [ReducedHalfSpacePenetrationReadout.HasNamedNegativeDielectricAt,
    ReducedHalfSpacePenetrationReadout.HasNamedPositiveDielectricAt,
    ReducedHalfSpacePenetrationReadout.HasNegativeDielectricResponseFormulaAt,
    ReducedHalfSpacePenetrationReadout.HasPositiveDielectricResponseFormulaAt,
    ReducedHalfSpacePenetrationReadout.HasSeparatedResonanceFrequenciesAt,
    dielectricSignsWithoutCorrectResonanceFrequencies,
    sourceHalfSpaceDielectricAndPenetrationReadout]

noncomputable def dielectricResponseWithoutBulkBoundary :
    ReducedHalfSpacePenetrationReadout :=
  { sourceHalfSpaceDielectricAndPenetrationReadout with
    negativeBulkFieldAmplitudeValue := 0
    positiveBulkFieldAmplitudeValue := 0 }

theorem dielectric_response_does_not_supply_bulk_field_boundary :
    dielectricResponseWithoutBulkBoundary.HasNegativeDielectricResponseFormulaAt ∧
      dielectricResponseWithoutBulkBoundary.HasPositiveDielectricResponseFormulaAt ∧
        ¬dielectricResponseWithoutBulkBoundary.HasBothDielectricBulkBoundariesAt := by
  norm_num [ReducedHalfSpacePenetrationReadout.HasNegativeDielectricResponseFormulaAt,
    ReducedHalfSpacePenetrationReadout.HasPositiveDielectricResponseFormulaAt,
    ReducedHalfSpacePenetrationReadout.HasBothDielectricBulkBoundariesAt,
    dielectricResponseWithoutBulkBoundary,
    sourceHalfSpaceDielectricAndPenetrationReadout]

noncomputable def dielectricResponseWithoutZeroModeIdentity :
    ReducedHalfSpacePenetrationReadout :=
  { sourceHalfSpaceDielectricAndPenetrationReadout with
    zeroWaveNumberKernelValue := 0 }

theorem dielectric_response_does_not_supply_zero_mode_kernel_identity :
    dielectricResponseWithoutZeroModeIdentity.HasPositiveDielectricResponseFormulaAt ∧
      dielectricResponseWithoutZeroModeIdentity.HasBothDielectricBulkBoundariesAt ∧
        ¬dielectricResponseWithoutZeroModeIdentity.HasZeroModeDielectricIdentityAt := by
  norm_num [ReducedHalfSpacePenetrationReadout.HasPositiveDielectricResponseFormulaAt,
    ReducedHalfSpacePenetrationReadout.HasBothDielectricBulkBoundariesAt,
    ReducedHalfSpacePenetrationReadout.HasZeroModeDielectricIdentityAt,
    dielectricResponseWithoutZeroModeIdentity,
    sourceHalfSpaceDielectricAndPenetrationReadout]

noncomputable def oneSidedContourWithoutSignDependentBypass :
    ReducedHalfSpacePenetrationReadout :=
  { sourceHalfSpaceDielectricAndPenetrationReadout with
    negativeWaveContourOrientationValue := -1 }

theorem a_single_contour_choice_does_not_supply_sign_dependent_bypass :
    oneSidedContourWithoutSignDependentBypass.HasPositiveWaveBelowPoleAt ∧
      oneSidedContourWithoutSignDependentBypass.HasSeparatedResonanceFrequenciesAt ∧
        ¬oneSidedContourWithoutSignDependentBypass.HasSignDependentContourBypassAt := by
  norm_num [ReducedHalfSpacePenetrationReadout.HasPositiveWaveBelowPoleAt,
    ReducedHalfSpacePenetrationReadout.HasSeparatedResonanceFrequenciesAt,
    ReducedHalfSpacePenetrationReadout.HasSignDependentContourBypassAt,
    oneSidedContourWithoutSignDependentBypass,
    sourceHalfSpaceDielectricAndPenetrationReadout]

noncomputable def namedFarAttenuationWithoutSourceExponent :
    ReducedHalfSpacePenetrationReadout :=
  { sourceHalfSpaceDielectricAndPenetrationReadout with
    farAttenuationExponentNumerator := 1 }

theorem named_far_attenuation_does_not_supply_two_thirds_exponent :
    namedFarAttenuationWithoutSourceExponent.HasNamedStretchedAttenuationAt ∧
      namedFarAttenuationWithoutSourceExponent.HasSeparatedResonanceFrequenciesAt ∧
        ¬namedFarAttenuationWithoutSourceExponent.HasSourceTwoThirdsAttenuationAt := by
  norm_num [ReducedHalfSpacePenetrationReadout.HasNamedStretchedAttenuationAt,
    ReducedHalfSpacePenetrationReadout.HasSeparatedResonanceFrequenciesAt,
    ReducedHalfSpacePenetrationReadout.HasSourceTwoThirdsAttenuationAt,
    namedFarAttenuationWithoutSourceExponent,
    sourceHalfSpaceDielectricAndPenetrationReadout]

noncomputable def positiveDampingWithoutSpatialOscillation :
    ReducedHalfSpacePenetrationReadout :=
  { sourceHalfSpaceDielectricAndPenetrationReadout with
    positiveSpatialOscillationWaveNumberValue := 0 }

theorem positive_spatial_damping_does_not_supply_resonance_oscillation :
    positiveDampingWithoutSpatialOscillation.HasPositiveDielectricResponseFormulaAt ∧
      positiveDampingWithoutSpatialOscillation.HasPrintedPositiveSpatialDecrementAt ∧
        ¬positiveDampingWithoutSpatialOscillation.HasDampedPositiveSpatialOscillationAt := by
  norm_num [ReducedHalfSpacePenetrationReadout.HasPositiveDielectricResponseFormulaAt,
    ReducedHalfSpacePenetrationReadout.HasPrintedPositiveSpatialDecrementAt,
    ReducedHalfSpacePenetrationReadout.HasDampedPositiveSpatialOscillationAt,
    positiveDampingWithoutSpatialOscillation,
    sourceHalfSpaceDielectricAndPenetrationReadout]

theorem near_resonance_profile_values_are_not_the_exact_wall_boundary :
    sourceHalfSpaceDielectricAndPenetrationReadout.HasApproximateNearResonanceWallValuesAt ∧
      sourceHalfSpaceDielectricAndPenetrationReadout.HasNonzeroExactWallBoundaryAt ∧
        sourceHalfSpaceDielectricAndPenetrationReadout.negativeApproximateWallFieldValue ≠
            sourceHalfSpaceDielectricAndPenetrationReadout.exactWallFieldValue ∧
          sourceHalfSpaceDielectricAndPenetrationReadout.positiveApproximateWallFieldValue ≠
            sourceHalfSpaceDielectricAndPenetrationReadout.exactWallFieldValue := by
  norm_num [ReducedHalfSpacePenetrationReadout.HasApproximateNearResonanceWallValuesAt,
    ReducedHalfSpacePenetrationReadout.HasNonzeroExactWallBoundaryAt,
    sourceHalfSpaceDielectricAndPenetrationReadout]

/--
Named imported-frequency and local-decrement calculations do not by
themselves retain Landau's displayed equations (16)-(17).
-/
structure ReducedLongWaveFormulaModel where
  plasmaFrequencyValue : Real
  waveNumberValue : Real
  scaleValue : Real
  frequencyValue : Real
  decrementValue : Real
  namedFrequencyResidualValue : Real
  namedDecrementResidualValue : Real

def hasNamedReusedVlasovFrequency
    (model : ReducedLongWaveFormulaModel) : Prop :=
  0 < model.plasmaFrequencyValue ∧
    0 < model.waveNumberValue ∧
      0 < model.scaleValue ∧
        model.waveNumberValue * model.scaleValue < 1 ∧
          model.namedFrequencyResidualValue = 0

def hasNamedLandauDecrementCalculation
    (model : ReducedLongWaveFormulaModel) : Prop :=
  model.namedDecrementResidualValue = 0

def retainsEquationsSixteenAndSeventeen
    (model : ReducedLongWaveFormulaModel) : Prop :=
  0 < model.plasmaFrequencyValue ∧
    0 < model.waveNumberValue ∧
      0 < model.scaleValue ∧
        model.waveNumberValue * model.scaleValue < 1 ∧
          model.frequencyValue =
              model.plasmaFrequencyValue *
                (1 + (3 / 2 : Real) * model.scaleValue ^ 2 *
                  model.waveNumberValue ^ 2) ∧
            model.decrementValue =
              model.plasmaFrequencyValue *
                Real.sqrt (Real.pi / 8) *
                  (1 / (model.waveNumberValue * model.scaleValue) ^ 3) *
                    Real.exp
                      (-1 /
                        (2 *
                          (model.waveNumberValue *
                            model.scaleValue) ^ 2))

noncomputable def wrongLongWaveFormulaModel :
    ReducedLongWaveFormulaModel where
  plasmaFrequencyValue := 1
  waveNumberValue := 1 / 2
  scaleValue := 1
  frequencyValue := 0
  decrementValue := 0
  namedFrequencyResidualValue := 0
  namedDecrementResidualValue := 0

theorem
    named_long_wave_calculations_do_not_supply_equations_sixteen_and_seventeen :
    hasNamedReusedVlasovFrequency wrongLongWaveFormulaModel ∧
      hasNamedLandauDecrementCalculation wrongLongWaveFormulaModel ∧
        ¬retainsEquationsSixteenAndSeventeen wrongLongWaveFormulaModel := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [hasNamedReusedVlasovFrequency, wrongLongWaveFormulaModel]
  · norm_num [hasNamedLandauDecrementCalculation, wrongLongWaveFormulaModel]
  intro equations
  have equationSixteen := equations.2.2.2.2.1
  norm_num [wrongLongWaveFormulaModel] at equationSixteen

/-- Positive large-k damping dominance does not fix Landau's source formulas. -/
structure ReducedShortWaveFormulaModel where
  plasmaFrequencyValue : Real
  waveNumberValue : Real
  scaleValue : Real
  auxiliaryParameterValue : Real
  frequencyValue : Real
  decrementValue : Real

def hasDominantShortWaveDampingAt
    (model : ReducedShortWaveFormulaModel) : Prop :=
  0 < model.plasmaFrequencyValue ∧
    0 < model.waveNumberValue ∧
      0 < model.scaleValue ∧
        1 < model.waveNumberValue * model.scaleValue ∧
          0 < model.auxiliaryParameterValue ∧
            0 < model.frequencyValue ∧
              model.frequencyValue < model.decrementValue

def retainsEquationsNineteenAndTwenty
    (model : ReducedShortWaveFormulaModel) : Prop :=
  model.auxiliaryParameterValue =
      model.decrementValue /
        (model.plasmaFrequencyValue * model.waveNumberValue *
          model.scaleValue) ∧
    model.auxiliaryParameterValue *
        Real.exp (model.auxiliaryParameterValue ^ 2 / 2) =
      1 / Real.sqrt (2 * Real.pi) *
        (model.scaleValue * model.waveNumberValue) ^ 2 ∧
      model.frequencyValue =
        Real.pi * (model.plasmaFrequencyValue * model.scaleValue) *
          model.waveNumberValue / model.auxiliaryParameterValue ∧
        model.decrementValue =
          (model.plasmaFrequencyValue * model.scaleValue) *
            model.waveNumberValue * model.auxiliaryParameterValue

def dominantShortWaveDampingWithoutSourceFormulas :
    ReducedShortWaveFormulaModel where
  plasmaFrequencyValue := 1
  waveNumberValue := 2
  scaleValue := 1
  auxiliaryParameterValue := 2
  frequencyValue := 1
  decrementValue := 3

theorem
    dominant_short_wave_damping_does_not_supply_equations_nineteen_and_twenty :
    hasDominantShortWaveDampingAt
        dominantShortWaveDampingWithoutSourceFormulas ∧
      ¬retainsEquationsNineteenAndTwenty
        dominantShortWaveDampingWithoutSourceFormulas := by
  constructor
  · norm_num [hasDominantShortWaveDampingAt,
      dominantShortWaveDampingWithoutSourceFormulas]
  · intro formulas
    have decrement := formulas.2.2.2
    norm_num [dominantShortWaveDampingWithoutSourceFormulas] at decrement

structure ReducedCollectiveDistributionModel where
  initialFieldAmplitudeValue : Real
  lateFieldAmplitudeValue : Real
  fieldDecrementValue : Real
  initialDistributionAmplitudeValue : Real
  lateDistributionAmplitudeValue : Real
  velocityPoleRealPartValue : Real
  velocityPoleImaginaryPartValue : Real
  waveNumberValue : Real
  selectedVelocityValue : Real

def HasCollectiveFieldDampingAt
    (model : ReducedCollectiveDistributionModel) : Prop :=
  0 < model.fieldDecrementValue ∧
    |model.lateFieldAmplitudeValue| <
      |model.initialFieldAmplitudeValue|

def HasMovingVelocityPoleAt
    (model : ReducedCollectiveDistributionModel) : Prop :=
  model.velocityPoleRealPartValue = 0 ∧
    model.velocityPoleImaginaryPartValue =
      -(model.waveNumberValue * model.selectedVelocityValue)

def HasVelocityDistributionDampingAt
    (model : ReducedCollectiveDistributionModel) : Prop :=
  |model.lateDistributionAmplitudeValue| <
    |model.initialDistributionAmplitudeValue|

def dampedFieldWithUndampedDistribution :
    ReducedCollectiveDistributionModel where
  initialFieldAmplitudeValue := 1
  lateFieldAmplitudeValue := 0
  fieldDecrementValue := 1
  initialDistributionAmplitudeValue := 1
  lateDistributionAmplitudeValue := 1
  velocityPoleRealPartValue := 0
  velocityPoleImaginaryPartValue := -1
  waveNumberValue := 1
  selectedVelocityValue := 1

theorem collective_field_damping_does_not_entail_distribution_damping :
    HasCollectiveFieldDampingAt dampedFieldWithUndampedDistribution ∧
      HasMovingVelocityPoleAt dampedFieldWithUndampedDistribution ∧
        ¬HasVelocityDistributionDampingAt
          dampedFieldWithUndampedDistribution := by
  norm_num [HasCollectiveFieldDampingAt, HasMovingVelocityPoleAt,
    HasVelocityDistributionDampingAt, dampedFieldWithUndampedDistribution]

structure ReducedShortWaveGrowthComparison where
  firstWaveNumberValue : Real
  secondWaveNumberValue : Real
  firstFrequencyValue : Real
  secondFrequencyValue : Real
  firstDecrementValue : Real
  secondDecrementValue : Real

def HasGrowingShortWaveFrequencyAt
    (model : ReducedShortWaveGrowthComparison) : Prop :=
  0 < model.firstWaveNumberValue ∧
    model.firstWaveNumberValue < model.secondWaveNumberValue ∧
      0 < model.firstFrequencyValue ∧
        model.firstFrequencyValue < model.secondFrequencyValue

def HasGrowingShortWaveDecrementAt
    (model : ReducedShortWaveGrowthComparison) : Prop :=
  0 < model.firstDecrementValue ∧
    model.firstDecrementValue < model.secondDecrementValue

def HasGrowingShortWaveRatioAt
    (model : ReducedShortWaveGrowthComparison) : Prop :=
  model.firstDecrementValue * model.secondFrequencyValue <
    model.secondDecrementValue * model.firstFrequencyValue

def HasShortWaveDecrementDominanceAt
    (model : ReducedShortWaveGrowthComparison) : Prop :=
  model.secondFrequencyValue < model.secondDecrementValue

noncomputable def growingShortWaveWithoutDecrementDominance :
    ReducedShortWaveGrowthComparison where
  firstWaveNumberValue := 1
  secondWaveNumberValue := 2
  firstFrequencyValue := 1
  secondFrequencyValue := 4
  firstDecrementValue := 1 / 4
  secondDecrementValue := 3

theorem short_wave_growth_does_not_supply_decrement_dominance :
    HasGrowingShortWaveFrequencyAt
        growingShortWaveWithoutDecrementDominance ∧
      HasGrowingShortWaveDecrementAt
          growingShortWaveWithoutDecrementDominance ∧
        HasGrowingShortWaveRatioAt
            growingShortWaveWithoutDecrementDominance ∧
          ¬HasShortWaveDecrementDominanceAt
            growingShortWaveWithoutDecrementDominance := by
  norm_num [HasGrowingShortWaveFrequencyAt,
    HasGrowingShortWaveDecrementAt, HasGrowingShortWaveRatioAt,
    HasShortWaveDecrementDominanceAt,
    growingShortWaveWithoutDecrementDominance]

structure ReducedInitialDatumComparison where
  smoothDerivativeJumpValue : Real
  nonsmoothDerivativeJumpValue : Real
  smoothInitialFieldAmplitudeValue : Real
  smoothLateFieldAmplitudeValue : Real
  nonsmoothInitialFieldAmplitudeValue : Real
  nonsmoothLateFieldAmplitudeValue : Real

def HasSmoothInitialDatumAt
    (model : ReducedInitialDatumComparison) : Prop :=
  model.smoothDerivativeJumpValue = 0

def HasDerivativeDiscontinuousDatumAt
    (model : ReducedInitialDatumComparison) : Prop :=
  0 < |model.nonsmoothDerivativeJumpValue|

def SmoothDatumFieldDampsAt
    (model : ReducedInitialDatumComparison) : Prop :=
  |model.smoothLateFieldAmplitudeValue| <
    |model.smoothInitialFieldAmplitudeValue|

def NonsmoothDatumFieldDampsAt
    (model : ReducedInitialDatumComparison) : Prop :=
  |model.nonsmoothLateFieldAmplitudeValue| <
    |model.nonsmoothInitialFieldAmplitudeValue|

def smoothDampingWithUndampedNonsmoothDatum :
    ReducedInitialDatumComparison where
  smoothDerivativeJumpValue := 0
  nonsmoothDerivativeJumpValue := 1
  smoothInitialFieldAmplitudeValue := 1
  smoothLateFieldAmplitudeValue := 0
  nonsmoothInitialFieldAmplitudeValue := 1
  nonsmoothLateFieldAmplitudeValue := 1

theorem smooth_data_damping_does_not_generalize_to_nonsmooth_data :
    HasSmoothInitialDatumAt smoothDampingWithUndampedNonsmoothDatum ∧
      SmoothDatumFieldDampsAt
          smoothDampingWithUndampedNonsmoothDatum ∧
        HasDerivativeDiscontinuousDatumAt
            smoothDampingWithUndampedNonsmoothDatum ∧
          ¬NonsmoothDatumFieldDampsAt
            smoothDampingWithUndampedNonsmoothDatum := by
  norm_num [HasSmoothInitialDatumAt, SmoothDatumFieldDampsAt,
    HasDerivativeDiscontinuousDatumAt, NonsmoothDatumFieldDampsAt,
    smoothDampingWithUndampedNonsmoothDatum]

structure ReducedLateTimePoleModel where
  derivativeJumpValue : Real
  initialDataPoleRealPartValue : Real
  initialDataPoleImaginaryPartValue : Real
  waveNumberValue : Real
  selectedVelocityValue : Real
  movingPoleRealPartValue : Real
  movingPoleImaginaryPartValue : Real

def HasNonsmoothInitialDataSingularityAt
    (model : ReducedLateTimePoleModel) : Prop :=
  0 < |model.derivativeJumpValue| ∧
    model.initialDataPoleRealPartValue = 0 ∧
      model.initialDataPoleImaginaryPartValue ≠ 0

def HasCalculatedMovingVelocityPoleAt
    (model : ReducedLateTimePoleModel) : Prop :=
  model.movingPoleRealPartValue = 0 ∧
    model.movingPoleImaginaryPartValue =
      -(model.waveNumberValue * model.selectedVelocityValue)

def nonsmoothSingularityWithoutMovingPole :
    ReducedLateTimePoleModel where
  derivativeJumpValue := 1
  initialDataPoleRealPartValue := 0
  initialDataPoleImaginaryPartValue := 1
  waveNumberValue := 1
  selectedVelocityValue := 1
  movingPoleRealPartValue := 0
  movingPoleImaginaryPartValue := 0

theorem nonsmooth_data_analysis_does_not_supply_moving_velocity_pole :
    HasNonsmoothInitialDataSingularityAt
        nonsmoothSingularityWithoutMovingPole ∧
      ¬HasCalculatedMovingVelocityPoleAt
        nonsmoothSingularityWithoutMovingPole := by
  norm_num [HasNonsmoothInitialDataSingularityAt,
    HasCalculatedMovingVelocityPoleAt,
    nonsmoothSingularityWithoutMovingPole]

inductive TemporalTestPoint where
  | earlier
  | later
deriving DecidableEq

def testNotLaterThan
    (sourceTime responseTime : TemporalTestPoint) : Prop :=
  sourceTime = .earlier ∨ responseTime = .later

def uniqueTestEvolution : Dynamics Real TemporalTestPoint where
  evolves := fun time initial final =>
    final = initial +
      match time with
      | .earlier => 0
      | .later => 1

def futureInitialValueResponse :
    ResponseCausalityContext
      Nat InitialValueProtocol Real Real TemporalTestPoint Nat where
  notLaterThan := testNotLaterThan
  stimulusPresentAt :=
    fun protocol stimulus system sourceTime regime =>
      protocol = .oneSidedOperationalMethod ∧
        stimulus = 1 ∧ system = 0 ∧ sourceTime = .later ∧ regime = 0
  responsePresentAt :=
    fun response system responseTime regime =>
      response = 1 ∧ system = 0 ∧ responseTime = .earlier ∧ regime = 0
  responseDependsOnAt :=
    fun response protocol stimulus system sourceTime responseTime regime =>
      response = 1 ∧ protocol = .oneSidedOperationalMethod ∧
        stimulus = 1 ∧ system = 0 ∧ sourceTime = .later ∧
          responseTime = .earlier ∧ regime = 0
  responseKernelSupportsAt :=
    fun system sourceTime responseTime regime =>
      system = 0 ∧ sourceTime = .later ∧ responseTime = .earlier ∧
        regime = 0

theorem unique_forward_evolution_does_not_establish_retarded_response :
    uniqueTestEvolution.UniqueForwardEvolutionAt .later 1 ∧
      ¬futureInitialValueResponse.RetardedResponseAt
        .oneSidedOperationalMethod 1 1 0 0 := by
  constructor
  · exact
      ⟨2, by norm_num [uniqueTestEvolution],
        fun candidate candidateEvolution => by
          norm_num [uniqueTestEvolution] at candidateEvolution ⊢
          exact candidateEvolution⟩
  · have future :
        futureInitialValueResponse.FutureDependenceAt
          .oneSidedOperationalMethod 1 1 0 0 := by
      refine ⟨.later, .earlier, ?_, ?_, ?_, ?_⟩
      · norm_num [futureInitialValueResponse]
      · norm_num [futureInitialValueResponse]
      · norm_num [futureInitialValueResponse]
      · simp [futureInitialValueResponse, testNotLaterThan]
    exact
      futureInitialValueResponse.future_dependence_excludes_retarded_response
        .oneSidedOperationalMethod 1 1 0 0 future

def branchingEvolution : Dynamics Real TemporalTestPoint where
  evolves := fun _time initial final =>
    final = initial ∨ final = initial + 1

theorem forward_existence_does_not_establish_determinism :
    branchingEvolution.HasForwardEvolutionAt .later 1 ∧
      ¬branchingEvolution.ForwardDeterministic := by
  constructor
  · exact ⟨1, Or.inl rfl⟩
  · intro deterministic
    have impossible :=
      deterministic .later 1 1 2 (Or.inl rfl) (Or.inr (by norm_num))
    norm_num at impossible

structure ContourCandidate where
  bypassOrientationValue : Int
  contourResidualValue : Real

def belowPoleContour : ContourCandidate where
  bypassOrientationValue := -1
  contourResidualValue := 0

def abovePoleContour : ContourCandidate where
  bypassOrientationValue := 1
  contourResidualValue := 0

def admissibleUnprescribedContour (contour : ContourCandidate) : Prop :=
  (contour.bypassOrientationValue = -1 ∨
      contour.bypassOrientationValue = 1) ∧
    contour.contourResidualValue = 0

def UniqueContourSelected : Prop :=
  ∃ selected,
    admissibleUnprescribedContour selected ∧
      ∀ candidate,
        admissibleUnprescribedContour candidate → candidate = selected

theorem resonant_integral_without_prescription_does_not_select_unique_contour :
    (∃ contour, admissibleUnprescribedContour contour) ∧
      ¬UniqueContourSelected := by
  constructor
  · exact ⟨belowPoleContour, by norm_num [admissibleUnprescribedContour,
      belowPoleContour]⟩
  · rintro ⟨selected, _selectedAdmissible, everyCandidate⟩
    have below := everyCandidate belowPoleContour (by
      norm_num [admissibleUnprescribedContour, belowPoleContour])
    have above := everyCandidate abovePoleContour (by
      norm_num [admissibleUnprescribedContour, abovePoleContour])
    have impossible :=
      congrArg ContourCandidate.bypassOrientationValue
        (below.trans above.symm)
    norm_num [belowPoleContour, abovePoleContour] at impossible

end Countermodels

end PlasmaFramework

namespace ActualKineticControls

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ElectrostaticKinetic
open ElectrostaticKinetic.Countermodels

/-- A smooth positive, integrable control of the linearization step. It is
not asserted to be Landau's Maxwellian or a self-consistent damping solution. -/
def cauchySlope (velocity : Real) : Real :=
  -2 * velocity / (1 + velocity ^ 2) ^ 2

theorem cauchy_density_has_actual_derivative (velocity : Real) :
    HasDerivAt cauchyDensity (cauchySlope velocity) velocity := by
  have nonzero : 1 + velocity ^ 2 ≠ 0 := by nlinarith [sq_nonneg velocity]
  convert ((hasDerivAt_pow 2 velocity).const_add 1).inv nonzero using 1
  norm_num [cauchyDensity, cauchySlope]

theorem cauchy_slope_has_derivative_at_zero :
    HasDerivAt cauchySlope (-2) 0 := by
  have numerator := (hasDerivAt_id (0 : Real)).const_mul (-2)
  have denominator := ((hasDerivAt_pow 2 (0 : Real)).const_add 1).pow 2
  convert numerator.div denominator (by norm_num) using 1
  norm_num [cauchySlope]

theorem cauchy_slope_is_integrable : Integrable cauchySlope := by
  have continuousSlope : Continuous cauchySlope := by
    unfold cauchySlope
    fun_prop (disch := intro velocity; nlinarith [sq_nonneg velocity])
  apply cauchy_density_integrable.mono' continuousSlope.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro velocity
  have denominator : 0 < 1 + velocity ^ 2 := by nlinarith [sq_nonneg velocity]
  rw [Real.norm_eq_abs]
  unfold cauchySlope cauchyDensity
  rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos denominator)]
  norm_num
  apply (div_le_iff₀ (sq_pos_of_pos denominator)).2
  field_simp
  nlinarith [sq_nonneg (abs velocity - 1), sq_abs velocity]

def electron : Species := ⟨-1, 1⟩

def perturbation : Distribution :=
  fun time _position velocity => -time * cauchySlope velocity

def uniformFieldPotential : Potential := fun _time position => position

theorem actual_first_order_equation_holds (time position velocity : Real) :
    linearizedResidual electron cauchyDensity perturbation uniformFieldPotential
      time position velocity = 0 := by
  have ht : HasDerivAt (fun t => perturbation t position velocity)
      (-cauchySlope velocity) time := by
    simpa [perturbation] using ((hasDerivAt_id time).neg.mul_const (cauchySlope velocity))
  have hp : HasDerivAt (uniformFieldPotential time) 1 position := hasDerivAt_id position
  unfold linearizedResidual
  rw [ht.deriv, hp.deriv, (cauchy_density_has_actual_derivative velocity).deriv]
  simp [electron, perturbation]

theorem selected_perturbation_is_regular :
    RegularAt perturbation uniformFieldPotential 1 0 0 := by
  refine ⟨?_, differentiableAt_const _, ?_, differentiableAt_id⟩
  · exact ((differentiableAt_id.neg).mul_const (cauchySlope 0))
  · exact cauchy_slope_has_derivative_at_zero.differentiableAt.const_mul (-1)

theorem finite_amplitude_density_stays_positive_and_integrable :
    (∀ velocity, 0 < perturbedDensity (1 / 2) cauchyDensity perturbation 1 0 velocity) /\
      Integrable (perturbedDensity (1 / 2) cauchyDensity perturbation 1 0) := by
  refine ⟨?_, cauchy_density_integrable.add
    ((cauchy_slope_is_integrable.const_mul (-1)).const_mul (1 / 2))⟩
  intro velocity
  have denominator : 0 < 1 + velocity ^ 2 := by nlinarith [sq_nonneg velocity]
  have formula : perturbedDensity (1 / 2) cauchyDensity perturbation 1 0 velocity =
      (1 + velocity ^ 2 + velocity) / (1 + velocity ^ 2) ^ 2 := by
    unfold perturbedDensity cauchyDensity perturbation cauchySlope
    field_simp
  rw [formula]
  exact div_pos (by nlinarith [sq_nonneg (velocity + 1 / 2)])
    (sq_pos_of_pos denominator)

theorem finite_amplitude_nonlinear_residual_is_nonzero :
    residual electron (perturbedDensity (1 / 2) cauchyDensity perturbation)
      (perturbedPotential (1 / 2) uniformFieldPotential) 1 0 0 = 1 / 2 := by
  rw [exact_perturbation_residual electron cauchyDensity perturbation
    uniformFieldPotential 1 0 0 (1 / 2)
      (cauchy_density_differentiable 0) selected_perturbation_is_regular,
    actual_first_order_equation_holds]
  have hv : HasDerivAt (perturbation 1 0) 2 0 := by
    change HasDerivAt (fun velocity => -(1 : Real) * cauchySlope velocity) 2 0
    convert cauchy_slope_has_derivative_at_zero.const_mul (-1) using 1
    norm_num
  have hp : HasDerivAt (uniformFieldPotential 1) 1 0 := hasDerivAt_id 0
  unfold quadraticForceTerm
  rw [hv.deriv, hp.deriv]
  norm_num [electron]

def PhysicalFirstOrderControlAt : Prop :=
  (∀ time position velocity, linearizedResidual electron cauchyDensity perturbation
    uniformFieldPotential time position velocity = 0) /\
  (∀ velocity, 0 < perturbedDensity (1 / 2) cauchyDensity perturbation 1 0 velocity) /\
    Integrable (perturbedDensity (1 / 2) cauchyDensity perturbation 1 0)

def ExactNonlinearControlAt : Prop :=
  residual electron (perturbedDensity (1 / 2) cauchyDensity perturbation)
    (perturbedPotential (1 / 2) uniformFieldPotential) 1 0 0 = 0

theorem positive_integrable_first_order_solution_is_not_an_exact_nonlinear_solution :
    PhysicalFirstOrderControlAt /\ ¬ExactNonlinearControlAt := by
  refine ⟨⟨actual_first_order_equation_holds,
    finite_amplitude_density_stays_positive_and_integrable⟩, ?_⟩
  intro exactEquation
  have nonzero := finite_amplitude_nonlinear_residual_is_nonzero
  rw [exactEquation] at nonzero
  norm_num at nonzero

end
end ActualKineticControls

end PhysicsLogic.Papers.LandauDamping1946
