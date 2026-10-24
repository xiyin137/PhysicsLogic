import PhysicsLogic.Framework.CanonicalGibbsNormalization
import PhysicsLogic.Framework.EquilibriumNoiseDissipation
import PhysicsLogic.Framework.LinearResponseTransport
import PhysicsLogic.Paradigm.ClassicalQuantum
import PhysicsLogic.Paradigm.ResponseCausality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Formal Logic of Kubo 1957

This module parses Ryogo Kubo's *Statistical-Mechanical Theory of
Irreversible Processes. I*. It separates the exact first-order ensemble response
calculation from its operational interpretation, the isolated static response
from the isothermal response, and the general correlation formalism from its
magnetic, conduction, reciprocity, sum-rule, and Einstein-relation
applications.

The section-2 response kernels and mean formulas are computed from actual
phase-space densities and admissible operator traces. The lower retarded
density calculations, boundary and integral domains, later spectral
representations, correlation integrals, sum rules, and diffusion calculations
remain explicit paper inputs. The conductivity fluctuation-dissipation
route independently realizes the already-earned
`EquilibriumNoiseDissipationContext`; Kubo's broader response-function
organization remains paper-local. The Theorem 3 correlation route also
realizes controlled formula-level classical recovery only after the
zero-Planck kernel calculation and its bridge are supplied separately.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kubo1957

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ClassicalQuantum
open PhysicsLogic.Paradigm.ResponseCausality
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uRegime uSystem uTemperature uTime uFrequency uForce uObservable uPerturbation
  uHamiltonian uField uComponent uResponseValue uRelaxationValue
  uCorrelationValue uAdmittanceValue uConductivityValue uSusceptibilityValue
  uSumRuleValue uDiffusionValue uOperator uPhasePoint

/-- Kubo's response/correlation derivation of the conductivity theorem. -/
inductive KuboNoiseDissipationDerivation where
  | responseCorrelationConductivityTheorem
deriving DecidableEq, Repr

inductive KuboNoiseTheory where
  | exactLinearResponseTheory

inductive KuboNoiseWorld where
  | selectedEquilibriumConductor

inductive KuboQuantumCorrelationDescription where
  | symmetrizedQuantumCorrelation
deriving DecidableEq, Repr

inductive KuboClassicalCorrelationDescription where
  | canonicalClassicalCorrelation
deriving DecidableEq, Repr

inductive KuboResponseTheory where
  | exactLinearResponseTheory

inductive KuboResponseWorld where
  | operationallyInterpretedEquilibriumSystem

/-- Kubo's canonical response, relaxation, and correlation-admittance route. -/
inductive KuboLinearResponseTransportDerivation where
  | canonicalResponseRelaxationAndCorrelationAdmittance

/-- Section 6 conductivity connects the Section 4 response to Section 7 noise. -/
inductive KuboResponseNoiseHandoffDerivation where
  | correlationConductivityAndSymmetrizedCurrentSpectrum

/-!
Section 2 source calculation: actual retarded integrals, canonical phase
volume, and admissible operator traces. The density Duhamel calculations
remain explicit inputs. The resulting first-order response, its quadratic
generator residual, and its finite Abel readout are checked separately;
none asserts exact finite-amplitude evolution or macroscopic observation.
-/
noncomputable section

namespace FirstOrderResponse

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace Retarded

variable {K : Type*} [RCLike K]

def convolution (kernel force : Real → K) (time : Real) : K :=
  ∫ source in Iic time, kernel (time - source) * force source

def FiniteAt (kernel force : Real → K) (time : Real) : Prop :=
  IntegrableOn (fun source => kernel (time - source) * force source) (Iic time)

theorem equal_past_forces_preserve_finite_response
    (kernel force other : Real → K) (time : Real)
    (finite : FiniteAt kernel force time)
    (samePast : force =ᵐ[volume.restrict (Iic time)] other) :
    FiniteAt kernel other time ∧ convolution kernel force time = convolution kernel other time := by
  have same : (fun source => kernel (time - source) * force source) =ᵐ[volume.restrict (Iic time)]
      (fun source => kernel (time - source) * other source) := by
    filter_upwards [samePast] with source same
    rw [same]
  exact ⟨finite.congr same, integral_congr_ae same⟩

theorem the_actual_time_integral_superposes_admissible_forces
    (kernel left right : Real → K) (time : Real)
    (leftFinite : FiniteAt kernel left time) (rightFinite : FiniteAt kernel right time) :
    FiniteAt kernel (fun source => left source + right source) time ∧
      convolution kernel (fun source => left source + right source) time =
        convolution kernel left time + convolution kernel right time := by
  constructor
  · simpa only [FiniteAt, mul_add] using leftFinite.add rightFinite
  · simp only [convolution, mul_add, integral_add leftFinite rightFinite]

theorem the_actual_time_integral_scales_an_admissible_force
    (kernel force : Real → K) (time : Real) (scale : K)
    (finite : FiniteAt kernel force time) :
    FiniteAt kernel (fun source => scale * force source) time ∧
      convolution kernel (fun source => scale * force source) time =
        scale * convolution kernel force time := by
  have pointwise : (fun source => kernel (time - source) * (scale * force source)) =
      (fun source => scale * (kernel (time - source) * force source)) := by
    funext source
    ring
  constructor
  · dsimp only [FiniteAt]
    rw [pointwise]
    exact finite.const_mul scale
  · simp only [convolution, pointwise, integral_const_mul]

theorem changing_to_elapsed_time_preserves_the_actual_integral
    (kernel force : Real → K) (time : Real) :
    convolution kernel force time = ∫ lag in Ici 0, kernel lag * force (time - lag) := by
  have past : (fun source : Real => time - source) ⁻¹' Ici 0 = Iic time := by
    ext source
    simp
  have change := (volume.measurePreserving_sub_left time).setIntegral_preimage_emb
    (measurableEmbedding_subLeft time) (fun lag => kernel lag * force (time - lag)) (Ici 0)
  simpa only [past, sub_sub_cancel, convolution] using change

theorem changing_to_elapsed_time_preserves_finiteness
    (kernel force : Real → K) (time : Real) :
    FiniteAt kernel force time ↔
      IntegrableOn (fun lag => kernel lag * force (time - lag)) (Ici 0) := by
  have past : (fun source : Real => time - source) ⁻¹' Ici 0 = Iic time := by
    ext source
    simp
  have change := (volume.measurePreserving_sub_left time).integrableOn_comp_preimage
    (measurableEmbedding_subLeft time) (s := Ici 0)
    (f := fun lag => kernel lag * force (time - lag))
  simpa only [past, Function.comp_def, sub_sub_cancel, FiniteAt] using change

theorem a_nonzero_response_has_an_actual_past_contribution
    (kernel force : Real → K) (time : Real)
    (nonzero : convolution kernel force time ≠ 0) :
    ∃ source, source ≤ time ∧ force source ≠ 0 ∧ kernel (time - source) ≠ 0 := by
  classical
  by_contra absent
  apply nonzero
  calc
    convolution kernel force time = ∫ source in Iic time, (0 : K) := by
      apply setIntegral_congr_fun measurableSet_Iic
      intro source inPast
      by_cases forceZero : force source = 0
      · simp [forceZero]
      by_cases kernelZero : kernel (time - source) = 0
      · simp [kernelZero]
      exact False.elim (absent ⟨source, inPast, forceZero, kernelZero⟩)
    _ = 0 := by simp

def complexification (response : (Real → Real) → Real → Complex)
    (force : Real → Complex) (time : Real) : Complex :=
  response (fun source => (force source).re) time +
    Complex.I * response (fun source => (force source).im) time

theorem the_actual_complex_force_response_comes_from_two_real_force_responses
    (kernel force : Real → Complex) (time : Real)
    (realFinite : FiniteAt kernel (fun source => ((force source).re : Complex)) time)
    (imaginaryFinite : FiniteAt kernel (fun source => ((force source).im : Complex)) time) :
    FiniteAt kernel force time ∧
      convolution kernel force time = complexification
        (fun realForce time => convolution kernel (fun source => (realForce source : Complex)) time)
        force time := by
  have scaled := the_actual_time_integral_scales_an_admissible_force kernel
    (fun source => ((force source).im : Complex)) time Complex.I imaginaryFinite
  have combined := the_actual_time_integral_superposes_admissible_forces kernel
    (fun source => ((force source).re : Complex))
    (fun source => Complex.I * (force source).im) time realFinite scaled.1
  have reconstruct : (fun source => ((force source).re : Complex) +
      Complex.I * (force source).im) = force := by
    funext source
    simpa only [mul_comm] using Complex.re_add_im (force source)
  simpa only [reconstruct, scaled.2, complexification] using combined

theorem the_real_convolution_embeds_in_the_complex_response
    (kernel force : Real → Real) (time : Real) :
    ((convolution kernel force time : Real) : Complex) =
      convolution (fun lag => (kernel lag : Complex)) (fun source => (force source : Complex)) time := by
  have scalarEmbedding := integral_complex_ofReal (μ := volume.restrict (Iic time))
    (f := fun source => kernel (time - source) * force source)
  simpa only [convolution, Complex.ofReal_mul] using scalarEmbedding.symm

end Retarded

namespace Periodic

def regulatedAdmittance (kernel : Real → Complex) (decay frequency : Real) : Complex :=
  ∫ lag in Ioi 0, kernel lag * Complex.exp (-(decay : Complex) * lag - Complex.I * frequency * lag)

def RegulatedFiniteAt (kernel : Real → Complex) (decay frequency : Real) : Prop :=
  IntegrableOn
    (fun lag => kernel lag * Complex.exp (-(decay : Complex) * lag - Complex.I * frequency * lag))
    (Ioi 0)

def AbelLimitAt (kernel : Real → Complex) (frequency : Real) (admittance : Complex) : Prop :=
  (∀ decay, 0 < decay → RegulatedFiniteAt kernel decay frequency) ∧
    Tendsto (fun decay => regulatedAdmittance kernel decay frequency) (𝓝[>] 0) (𝓝 admittance)

def switchedHarmonicForce (amplitude : Complex) (decay frequency time : Real) : Complex :=
  amplitude * Complex.exp (((decay : Complex) + Complex.I * frequency) * time)

theorem the_harmonic_force_factors_at_the_actual_elapsed_time
    (amplitude : Complex) (decay frequency time lag : Real) :
    switchedHarmonicForce amplitude decay frequency (time - lag) =
      amplitude * Complex.exp (((decay : Complex) + Complex.I * frequency) * time) *
        Complex.exp (-(decay : Complex) * lag - Complex.I * frequency * lag) := by
  simp only [switchedHarmonicForce, Complex.ofReal_sub]
  have split : ((decay : Complex) + Complex.I * frequency) * (time - lag) =
      ((decay : Complex) + Complex.I * frequency) * time +
        (-(decay : Complex) * lag - Complex.I * frequency * lag) := by ring
  rw [split, Complex.exp_add]
  ring

theorem actual_switched_response_has_the_negative_frequency_transform
    (kernel : Real → Complex) (amplitude : Complex) (decay frequency time : Real)
    (finite : RegulatedFiniteAt kernel decay frequency) :
    Retarded.FiniteAt kernel (switchedHarmonicForce amplitude decay frequency) time ∧
      Retarded.convolution kernel (switchedHarmonicForce amplitude decay frequency) time =
        amplitude * Complex.exp (((decay : Complex) + Complex.I * frequency) * time) *
          regulatedAdmittance kernel decay frequency := by
  have pointwise : (fun lag => kernel lag * switchedHarmonicForce amplitude decay frequency (time - lag)) =
      (fun lag => (amplitude * Complex.exp (((decay : Complex) + Complex.I * frequency) * time)) *
        (kernel lag * Complex.exp (-(decay : Complex) * lag - Complex.I * frequency * lag))) := by
    funext lag
    rw [the_harmonic_force_factors_at_the_actual_elapsed_time]
    ring
  constructor
  · rw [Retarded.changing_to_elapsed_time_preserves_finiteness, pointwise,
      integrableOn_Ici_iff_integrableOn_Ioi]
    exact finite.const_mul _
  · rw [Retarded.changing_to_elapsed_time_preserves_the_actual_integral, pointwise,
      integral_Ici_eq_integral_Ioi]
    exact integral_const_mul _ _

theorem a_nonzero_probe_recovers_the_regulated_integral_domain
    (kernel : Real → Complex) (amplitude : Complex) (nonzero : amplitude ≠ 0)
    (decay frequency : Real)
    (finiteResponse : Retarded.FiniteAt kernel (switchedHarmonicForce amplitude decay frequency) 0) :
    RegulatedFiniteAt kernel decay frequency := by
  have lagFinite := (Retarded.changing_to_elapsed_time_preserves_finiteness _ _ _).mp finiteResponse
  have scaled := (lagFinite.mono_set Ioi_subset_Ici_self).const_mul amplitude⁻¹
  refine scaled.congr ?_
  apply Eventually.of_forall
  intro lag
  dsimp only
  rw [the_harmonic_force_factors_at_the_actual_elapsed_time]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  field_simp

/-- The finite gain is calibrated from the switched response itself, rather
than supplied as the desired Fourier-transform equality. -/
theorem the_nonzero_steady_response_readout_derives_the_abel_admittance
    (kernel : Real → Complex) (amplitude admittance : Complex) (frequency : Real)
    (nonzero : amplitude ≠ 0)
    (finiteResponse : ∀ decay, 0 < decay →
      Retarded.FiniteAt kernel (switchedHarmonicForce amplitude decay frequency) 0)
    (steadyReadout : Tendsto (fun decay =>
      Retarded.convolution kernel (switchedHarmonicForce amplitude decay frequency) 0)
      (𝓝[>] 0) (𝓝 (amplitude * admittance))) :
    AbelLimitAt kernel frequency admittance := by
  have finite : ∀ decay, 0 < decay → RegulatedFiniteAt kernel decay frequency :=
    fun decay positive => a_nonzero_probe_recovers_the_regulated_integral_domain
      kernel amplitude nonzero decay frequency (finiteResponse decay positive)
  refine ⟨finite, ?_⟩
  have responseEquality : (fun decay =>
      Retarded.convolution kernel (switchedHarmonicForce amplitude decay frequency) 0) =ᶠ[𝓝[>] 0]
      (fun decay => amplitude * regulatedAdmittance kernel decay frequency) := by
    filter_upwards [self_mem_nhdsWithin] with decay positive
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using
      (actual_switched_response_has_the_negative_frequency_transform kernel amplitude decay frequency 0
        (finite decay positive)).2
  have normalized := (steadyReadout.congr' responseEquality).div_const amplitude
  have cancellation (value : Complex) : amplitude * value / amplitude = value := by
    field_simp
  simpa only [cancellation] using normalized

theorem the_abel_admittance_predicts_every_fixed_time_in_the_switched_limit
    (kernel : Real → Complex) (amplitude admittance : Complex) (frequency time : Real)
    (limit : AbelLimitAt kernel frequency admittance) :
    Tendsto (fun decay =>
      Retarded.convolution kernel (switchedHarmonicForce amplitude decay frequency) time)
      (𝓝[>] 0) (𝓝 (amplitude * Complex.exp (Complex.I * frequency * time) * admittance)) := by
  have continuousPhase : Continuous (fun decay : Real =>
      Complex.exp (((decay : Complex) + Complex.I * frequency) * time)) := by fun_prop
  have phaseLimit : Tendsto (fun decay : Real =>
      Complex.exp (((decay : Complex) + Complex.I * frequency) * time)) (𝓝[>] 0)
      (𝓝 (Complex.exp (Complex.I * frequency * time))) := by
    simpa only [Complex.ofReal_zero, zero_add] using
      (continuousPhase.continuousAt (x := (0 : Real))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : Real) ≤ 𝓝 (0 : Real))
  have result : Tendsto (fun decay : Real =>
      amplitude * Complex.exp (((decay : Complex) + Complex.I * frequency) * time) *
        regulatedAdmittance kernel decay frequency) (𝓝[>] 0)
      (𝓝 (amplitude * Complex.exp (Complex.I * frequency * time) * admittance)) :=
    (tendsto_const_nhds.mul phaseLimit).mul limit.2
  apply result.congr'
  filter_upwards [self_mem_nhdsWithin] with decay positive
  exact (actual_switched_response_has_the_negative_frequency_transform kernel amplitude decay frequency time
    (limit.1 decay positive)).2.symm

end Periodic

abbrev CanonicalPhase (degrees : Nat) := (Fin degrees → Real) × (Fin degrees → Real)

namespace CanonicalPhase

def coordinateDirection (degrees : Nat) (index : Fin degrees) : CanonicalPhase degrees :=
  (Pi.single index 1, 0)

def momentumDirection (degrees : Nat) (index : Fin degrees) : CanonicalPhase degrees :=
  (0, Pi.single index 1)

def poisson {degrees : Nat} (left right : CanonicalPhase degrees → Real)
    (point : CanonicalPhase degrees) : Real :=
  ∑ index, ((fderiv Real left point) (coordinateDirection degrees index) *
      (fderiv Real right point) (momentumDirection degrees index) -
    (fderiv Real left point) (momentumDirection degrees index) *
      (fderiv Real right point) (coordinateDirection degrees index))

def hamiltonianVelocity {degrees : Nat} (hamiltonian : CanonicalPhase degrees → Real)
    (point : CanonicalPhase degrees) : CanonicalPhase degrees :=
  (fun index => (fderiv Real hamiltonian point) (momentumDirection degrees index),
   fun index => -(fderiv Real hamiltonian point) (coordinateDirection degrees index))

theorem the_canonical_bracket_is_antisymmetric {degrees : Nat}
    (left right : CanonicalPhase degrees → Real) (point : CanonicalPhase degrees) :
    poisson left right point = -poisson right left point := by
  rw [poisson, poisson, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro index _
  ring

theorem a_linear_combination_in_the_first_bracket_slot {degrees : Nat}
    (first second right : CanonicalPhase degrees → Real) (point : CanonicalPhase degrees)
    (a b : Real) (firstSmooth : DifferentiableAt Real first point)
    (secondSmooth : DifferentiableAt Real second point) :
    poisson (fun point => a * first point + b * second point) right point =
      a * poisson first right point + b * poisson second right point := by
  simp only [poisson, fderiv_fun_add (firstSmooth.const_mul a) (secondSmooth.const_mul b),
    fderiv_const_mul firstSmooth a, fderiv_const_mul secondSmooth b,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro index _
  ring

theorem a_linear_combination_in_the_second_bracket_slot {degrees : Nat}
    (left first second : CanonicalPhase degrees → Real) (point : CanonicalPhase degrees)
    (a b : Real) (firstSmooth : DifferentiableAt Real first point)
    (secondSmooth : DifferentiableAt Real second point) :
    poisson left (fun point => a * first point + b * second point) point =
      a * poisson left first point + b * poisson left second point := by
  rw [the_canonical_bracket_is_antisymmetric left,
    a_linear_combination_in_the_first_bracket_slot first second left point a b firstSmooth secondSmooth,
    the_canonical_bracket_is_antisymmetric first left,
    the_canonical_bracket_is_antisymmetric second left]
  ring

end CanonicalPhase

structure ClassicalDensity (degrees : Nat) where
  phaseRegion : Set (CanonicalPhase degrees)
  hamiltonian : CanonicalPhase degrees → Real
  coupling : CanonicalPhase degrees → Real
  equilibrium : CanonicalPhase degrees → Real
  observable : CanonicalPhase degrees → Real
  flow : Real → CanonicalPhase degrees ≃ᵐ CanonicalPhase degrees
  firstOrderDensity : (Real → Real) → Real → CanonicalPhase degrees → Real

namespace ClassicalDensity

variable {degrees : Nat}

abbrev phaseMeasure (data : ClassicalDensity degrees) : Measure (CanonicalPhase degrees) :=
  volume.restrict data.phaseRegion

def NaturalMotionAt (data : ClassicalDensity degrees) : Prop :=
  0 < degrees ∧
    (∀ point, data.flow 0 point = point) ∧
    (∀ time point, data.flow (-time) (data.flow time point) = point) ∧
    (∀ time, MeasurePreserving (data.flow time) data.phaseMeasure data.phaseMeasure) ∧
    (∀ point time, HasDerivAt (fun elapsed => data.flow elapsed point)
      (CanonicalPhase.hamiltonianVelocity data.hamiltonian (data.flow time point)) time) ∧
    (∀ point, CanonicalPhase.poisson data.hamiltonian data.equilibrium point = 0) ∧
    (∀ point, 0 ≤ data.equilibrium point) ∧
    Integrable data.equilibrium data.phaseMeasure ∧
    (∫ point, data.equilibrium point ∂data.phaseMeasure) = 1 ∧
    MeasurableSet data.phaseRegion ∧
    (∀ point ∈ data.phaseRegion,
      DifferentiableAt Real data.hamiltonian point ∧
      DifferentiableAt Real data.coupling point ∧
      DifferentiableAt Real data.equilibrium point ∧
      DifferentiableAt Real data.observable point) ∧
    (∀ left right point, data.flow (left + right) point = data.flow left (data.flow right point))

def ObservableDomainAt (data : ClassicalDensity degrees) : Prop :=
  Integrable (fun point => data.equilibrium point * data.observable point) data.phaseMeasure ∧
    ∀ lag, Integrable (fun point => CanonicalPhase.poisson data.coupling data.equilibrium point *
      data.observable (data.flow lag point)) data.phaseMeasure

def RetardedBoundaryAt (data : ClassicalDensity degrees) (force : Real -> Real) : Prop :=
  Tendsto force atBot (𝓝 0) ∧ ∀ point ∈ data.phaseRegion,
    Tendsto (fun time => data.firstOrderDensity force time point) atBot (𝓝 0)

def kernel (data : ClassicalDensity degrees) (lag : Real) : Real :=
  -∫ point, CanonicalPhase.poisson data.coupling data.equilibrium point *
    data.observable (data.flow lag point) ∂data.phaseMeasure

/-- Antisymmetry reverses the two density-bracket slots; moving the bracket
onto the evolved observable is a different, boundary-sensitive operation. -/
theorem the_classical_source_sign_is_the_reversed_density_bracket
    (data : ClassicalDensity degrees) (lag : Real) :
    data.kernel lag = ∫ point, CanonicalPhase.poisson data.equilibrium data.coupling point *
      data.observable (data.flow lag point) ∂data.phaseMeasure := by
  unfold kernel
  rw [← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun point => by
    dsimp only
    rw [CanonicalPhase.the_canonical_bracket_is_antisymmetric data.coupling data.equilibrium point]
    ring

def meanVariation (data : ClassicalDensity degrees) (force : Real → Real) (time : Real) : Real :=
  ∫ point, data.firstOrderDensity force time point * data.observable point ∂data.phaseMeasure

def duhamelDensity (data : ClassicalDensity degrees) (force : Real → Real)
    (time : Real) (point : CanonicalPhase degrees) : Real :=
  -∫ source in Iic time, CanonicalPhase.poisson data.coupling data.equilibrium
    (data.flow (-(time - source)) point) * force source

/-- The integrated Poisson source has no net probability flux through the
chosen phase-region boundary, including the boundary at infinity. This does
not grant the stronger boundary identity with an arbitrary observable. -/
def ProbabilitySourceDomainAt (data : ClassicalDensity degrees) (force : Real → Real) (time : Real) : Prop :=
  Integrable (fun point => CanonicalPhase.poisson data.coupling data.equilibrium point) data.phaseMeasure ∧
    (∫ point, CanonicalPhase.poisson data.coupling data.equilibrium point ∂data.phaseMeasure) = 0 ∧
    Integrable (fun pair : CanonicalPhase degrees × Real =>
      CanonicalPhase.poisson data.coupling data.equilibrium (data.flow (-(time - pair.2)) pair.1) *
        force pair.2) (data.phaseMeasure.prod (volume.restrict (Iic time)))

def DensityCalculationAt (data : ClassicalDensity degrees) (force : Real → Real) (time : Real) : Prop :=
  (∀ point, data.firstOrderDensity force time point = data.duhamelDensity force time point) ∧
    Integrable (fun pair : CanonicalPhase degrees × Real =>
      CanonicalPhase.poisson data.coupling data.equilibrium (data.flow (-(time - pair.2)) pair.1) *
        force pair.2 * data.observable pair.1)
      (data.phaseMeasure.prod (volume.restrict (Iic time))) ∧ data.ProbabilitySourceDomainAt force time

def perturbedHamiltonian (data : ClassicalDensity degrees) (force : Real → Real)
    (amplitude time : Real) (point : CanonicalPhase degrees) : Real :=
  data.hamiltonian point - amplitude * force time * data.coupling point

def truncatedDensity (data : ClassicalDensity degrees) (force : Real → Real)
    (amplitude time : Real) (point : CanonicalPhase degrees) : Real :=
  data.equilibrium point + amplitude * data.firstOrderDensity force time point

def linearizedGenerator (data : ClassicalDensity degrees) (force : Real → Real)
    (time : Real) (point : CanonicalPhase degrees) : Real :=
  CanonicalPhase.poisson data.hamiltonian (data.firstOrderDensity force time) point -
    force time * CanonicalPhase.poisson data.coupling data.equilibrium point

def LinearizedEquationAt (data : ClassicalDensity degrees) (force : Real → Real) (time : Real) : Prop :=
  ∀ point ∈ data.phaseRegion, DifferentiableAt Real (data.firstOrderDensity force time) point ∧
    HasDerivAt (fun elapsed => data.firstOrderDensity force elapsed point)
      (data.linearizedGenerator force time point) time

theorem the_actual_hamiltonian_force_term_has_a_quadratic_discarded_generator
    (data : ClassicalDensity degrees) (natural : data.NaturalMotionAt)
    (force : Real → Real) (amplitude time : Real) (point : CanonicalPhase degrees)
    (inPhase : point ∈ data.phaseRegion)
    (variationSmooth : DifferentiableAt Real (data.firstOrderDensity force time) point) :
    CanonicalPhase.poisson (data.perturbedHamiltonian force amplitude time)
        (data.truncatedDensity force amplitude time) point =
      amplitude * data.linearizedGenerator force time point - amplitude ^ 2 * force time *
        CanonicalPhase.poisson data.coupling (data.firstOrderDensity force time) point := by
  obtain ⟨_degrees, _origin, _inverse, _volume, _flow, stationary, _positive,
    _integrable, _normalized, _region, smooth, _composition⟩ := natural
  obtain ⟨hamiltonianSmooth, couplingSmooth, equilibriumSmooth, _observableSmooth⟩ := smooth point inPhase
  have hamiltonian : data.perturbedHamiltonian force amplitude time =
      fun point => 1 * data.hamiltonian point + (-amplitude * force time) * data.coupling point := by
    funext point
    simp only [perturbedHamiltonian]
    ring
  have density : data.truncatedDensity force amplitude time =
      fun point => 1 * data.equilibrium point + amplitude * data.firstOrderDensity force time point := by
    funext point
    simp only [truncatedDensity, one_mul]
  rw [hamiltonian, density,
    CanonicalPhase.a_linear_combination_in_the_first_bracket_slot
      data.hamiltonian data.coupling _ point 1 (-amplitude * force time) hamiltonianSmooth couplingSmooth,
    CanonicalPhase.a_linear_combination_in_the_second_bracket_slot
      data.hamiltonian data.equilibrium _ point 1 amplitude equilibriumSmooth variationSmooth,
    CanonicalPhase.a_linear_combination_in_the_second_bracket_slot
      data.coupling data.equilibrium _ point 1 amplitude equilibriumSmooth variationSmooth,
    stationary point]
  simp only [linearizedGenerator]
  ring

theorem the_linearized_solution_retains_its_actual_quadratic_liouville_residual
    (data : ClassicalDensity degrees) (natural : data.NaturalMotionAt)
    (force : Real → Real) (amplitude time : Real) (point : CanonicalPhase degrees)
    (inPhase : point ∈ data.phaseRegion) (equation : data.LinearizedEquationAt force time) :
    HasDerivAt (fun elapsed => data.truncatedDensity force amplitude elapsed point)
      (CanonicalPhase.poisson (data.perturbedHamiltonian force amplitude time)
          (data.truncatedDensity force amplitude time) point + amplitude ^ 2 * force time *
        CanonicalPhase.poisson data.coupling (data.firstOrderDensity force time) point) time := by
  rw [data.the_actual_hamiltonian_force_term_has_a_quadratic_discarded_generator
    natural force amplitude time point inPhase (equation point inPhase).1, sub_add_cancel]
  exact ((equation point inPhase).2.const_mul amplitude).const_add (data.equilibrium point)

theorem conserved_phase_volume_moves_the_natural_motion_to_the_observable
    (data : ClassicalDensity degrees) (natural : data.NaturalMotionAt) (lag : Real) :
    (∫ point, CanonicalPhase.poisson data.coupling data.equilibrium
        (data.flow (-lag) point) * data.observable point ∂data.phaseMeasure) =
      ∫ point, CanonicalPhase.poisson data.coupling data.equilibrium point *
        data.observable (data.flow lag point) ∂data.phaseMeasure := by
  have change := (natural.2.2.2.1 lag).integral_comp (data.flow lag).measurableEmbedding
    (fun point => CanonicalPhase.poisson data.coupling data.equilibrium
      (data.flow (-lag) point) * data.observable point)
  simpa only [natural.2.2.1] using change.symm

theorem the_driven_source_pairing_retains_the_force_factor
    (data : ClassicalDensity degrees) (natural : data.NaturalMotionAt) (lag amplitude : Real) :
    (∫ point, CanonicalPhase.poisson data.coupling data.equilibrium
        (data.flow (-lag) point) * amplitude * data.observable point ∂data.phaseMeasure) =
      -data.kernel lag * amplitude := by
  calc
    _ = (∫ point, CanonicalPhase.poisson data.coupling data.equilibrium
        (data.flow (-lag) point) * data.observable point ∂data.phaseMeasure) * amplitude := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with point
      ring
    _ = _ := by
      rw [data.conserved_phase_volume_moves_the_natural_motion_to_the_observable natural]
      simp only [kernel, neg_neg]

theorem the_joint_source_domain_makes_both_measured_integrals_finite
    (data : ClassicalDensity degrees) (natural : data.NaturalMotionAt)
    (force : Real → Real) (time : Real) (calculation : data.DensityCalculationAt force time) :
    Integrable (fun point => data.firstOrderDensity force time point * data.observable point)
        data.phaseMeasure ∧ Retarded.FiniteAt data.kernel force time := by
  constructor
  · refine calculation.2.1.integral_prod_left.neg.congr ?_
    apply Eventually.of_forall
    intro point
    simp only [Pi.neg_apply, calculation.1, duhamelDensity, neg_mul]
    exact congrArg (fun value : Real => -value)
      (integral_mul_const (data.observable point) (fun source =>
        CanonicalPhase.poisson data.coupling data.equilibrium
          (data.flow (-(time - source)) point) * force source))
  · refine calculation.2.1.integral_prod_right.neg.congr ?_
    apply Eventually.of_forall
    intro source
    simp only [Pi.neg_apply]
    rw [data.the_driven_source_pairing_retains_the_force_factor natural]
    ring

theorem the_density_solution_and_phase_volume_derive_the_after_effect_response
    (data : ClassicalDensity degrees) (natural : data.NaturalMotionAt)
    (force : Real → Real) (time : Real) (calculation : data.DensityCalculationAt force time) :
    data.meanVariation force time = Retarded.convolution data.kernel force time := by
  calc
    data.meanVariation force time = -∫ point, (∫ source in Iic time,
        CanonicalPhase.poisson data.coupling data.equilibrium
          (data.flow (-(time - source)) point) * force source * data.observable point)
        ∂data.phaseMeasure := by
      simp only [meanVariation, calculation.1, duhamelDensity, neg_mul,
        ← integral_mul_const, integral_neg]
    _ = -∫ source in Iic time, ∫ point,
        CanonicalPhase.poisson data.coupling data.equilibrium
          (data.flow (-(time - source)) point) * force source * data.observable point
          ∂data.phaseMeasure := by
      rw [integral_integral_swap calculation.2.1]
    _ = -∫ source in Iic time, (∫ point,
        CanonicalPhase.poisson data.coupling data.equilibrium point *
          data.observable (data.flow (time - source) point) ∂data.phaseMeasure) * force source := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with source
      calc
        (∫ point, CanonicalPhase.poisson data.coupling data.equilibrium
            (data.flow (-(time - source)) point) * force source * data.observable point
            ∂data.phaseMeasure) =
            (∫ point, CanonicalPhase.poisson data.coupling data.equilibrium
              (data.flow (-(time - source)) point) * data.observable point ∂data.phaseMeasure) * force source := by
          rw [← integral_mul_const]
          apply integral_congr_ae
          filter_upwards [] with point
          ring
        _ = _ := by rw [data.conserved_phase_volume_moves_the_natural_motion_to_the_observable natural]
    _ = Retarded.convolution data.kernel force time := by
      simp only [Retarded.convolution, kernel, neg_mul, integral_neg]

theorem a_retarded_density_solution_with_no_net_source_preserves_total_probability
    (data : ClassicalDensity degrees) (natural : data.NaturalMotionAt)
    (force : Real → Real) (time : Real) (calculation : data.DensityCalculationAt force time) :
    Integrable (data.firstOrderDensity force time) data.phaseMeasure ∧
      (∫ point, data.firstOrderDensity force time point ∂data.phaseMeasure) = 0 := by
  have sourceDomain := calculation.2.2
  let identityProbe : ClassicalDensity degrees := { data with observable := fun _ => 1 }
  have identityNatural : identityProbe.NaturalMotionAt := by
    rcases natural with ⟨positive, origin, inverse, volumePreserving, equation, stationary,
      nonnegative, finite, normalized, region, smooth, composition⟩
    refine ⟨positive, origin, inverse, volumePreserving, equation, stationary,
      nonnegative, finite, normalized, region, ?_, composition⟩
    intro point inPhase
    exact ⟨(smooth point inPhase).1, (smooth point inPhase).2.1,
      (smooth point inPhase).2.2.1, differentiableAt_const _⟩
  have identityCalculation : identityProbe.DensityCalculationAt force time := by
    refine ⟨calculation.1, ?_, sourceDomain⟩
    simpa only [identityProbe, mul_one] using sourceDomain.2.2
  have finite := identityProbe.the_joint_source_domain_makes_both_measured_integrals_finite
    identityNatural force time identityCalculation
  have response := identityProbe.the_density_solution_and_phase_volume_derive_the_after_effect_response
    identityNatural force time identityCalculation
  have zeroKernel (lag : Real) : identityProbe.kernel lag = 0 := by
    simp only [kernel, identityProbe, mul_one, sourceDomain.2.1, neg_zero]
  refine ⟨?_, ?_⟩
  · simpa only [identityProbe, mul_one] using finite.1
  · simpa only [meanVariation, identityProbe, mul_one, Retarded.convolution, zeroKernel,
      zero_mul, integral_zero] using response

end ClassicalDensity

structure QuantumDensity (Operator : Type*) [Ring Operator] [Algebra Complex Operator] where
  hbar : Real
  hamiltonian : Operator
  coupling : Operator
  equilibrium : Operator
  observable : Operator
  evolution : Real → Operator
  firstOrderDensity : (Real → Real) → Real → Operator
  trace : Operator →ₗ[Complex] Complex
  traceDefinedAt : Operator → Prop
  cyclicAdmissible : Operator → Operator → Prop
  /-- Density and observable tests may include the identity without making
  the unweighted propagator trace class. -/
  testAdmissible : Operator → Prop
  evolutionProbeAdmissible : Operator → Prop

namespace QuantumDensity

variable {Operator : Type*} [Ring Operator] [Algebra Complex Operator]

def commutator (left right : Operator) : Operator := left * right - right * left

def prefactor (data : QuantumDensity Operator) : Complex :=
  -(1 / (Complex.I * (data.hbar : Complex)))

def transportedSource (data : QuantumDensity Operator) (lag : Real) : Operator :=
  data.evolution lag * commutator data.coupling data.equilibrium * data.evolution (-lag)

def evolvedObservable (data : QuantumDensity Operator) (observable : Operator) (lag : Real) : Operator :=
  data.evolution (-lag) * observable * data.evolution lag

def kernel (data : QuantumDensity Operator) (lag : Real) : Complex :=
  data.prefactor * data.trace (commutator data.coupling data.equilibrium *
    data.evolvedObservable data.observable lag)

def meanVariation (data : QuantumDensity Operator) (force : Real → Real) (time : Real) : Complex :=
  data.trace (data.firstOrderDensity force time * data.observable)

def RetardedBoundaryAt (data : QuantumDensity Operator) (force : Real -> Real) : Prop :=
  Tendsto force atBot (𝓝 0) ∧ ∀ test, data.testAdmissible test ->
    Tendsto (fun time => data.trace (data.firstOrderDensity force time * test)) atBot (𝓝 0)

def perturbedHamiltonian (data : QuantumDensity Operator) (force : Real → Real)
    (amplitude time : Real) : Operator :=
  data.hamiltonian - ((amplitude * force time : Real) : Complex) • data.coupling

def truncatedDensity (data : QuantumDensity Operator) (force : Real → Real)
    (amplitude time : Real) : Operator :=
  data.equilibrium + (amplitude : Complex) • data.firstOrderDensity force time

def linearizedGenerator (data : QuantumDensity Operator) (force : Real → Real) (time : Real) : Operator :=
  commutator data.hamiltonian (data.firstOrderDensity force time) -
    (force time : Complex) • commutator data.coupling data.equilibrium

def LinearizedEquationAt (data : QuantumDensity Operator) (force : Real → Real) (time : Real) : Prop :=
  ∀ test, data.testAdmissible test →
    HasDerivAt (fun elapsed => data.trace (data.firstOrderDensity force elapsed * test))
      ((1 / (Complex.I * (data.hbar : Complex))) * data.trace (data.linearizedGenerator force time * test)) time

/-- Evolution probes require traces of the propagator and its Hamiltonian
generator, unlike bounded tests paired with a trace-class density. -/
def EvolutionGeneratorAt (data : QuantumDensity Operator) : Prop :=
  ∀ test, data.evolutionProbeAdmissible test → ∀ time,
    data.traceDefinedAt (data.evolution time * test) ∧
    data.traceDefinedAt (data.hamiltonian * data.evolution time * test) ∧
    HasDerivAt (fun elapsed => data.trace (data.evolution elapsed * test))
      (-(Complex.I / (data.hbar : Complex)) *
        data.trace (data.hamiltonian * data.evolution time * test)) time

/-- A weak generator cannot determine operator dynamics through probes that
miss nonzero operators. The identity alone is not a separating family. -/
def EvolutionProbesSeparateAt (data : QuantumDensity Operator) : Prop :=
  ∀ left right, (∀ test, data.evolutionProbeAdmissible test →
    data.trace (left * test) = data.trace (right * test)) → left = right

theorem the_actual_operator_generator_retains_the_omitted_quadratic_commutator
    (data : QuantumDensity Operator) (stationary : commutator data.hamiltonian data.equilibrium = 0)
    (force : Real → Real) (amplitude time : Real) :
    commutator (data.perturbedHamiltonian force amplitude time) (data.truncatedDensity force amplitude time) =
      (amplitude : Complex) • data.linearizedGenerator force time -
        ((amplitude ^ 2 * force time : Real) : Complex) •
          commutator data.coupling (data.firstOrderDensity force time) := by
  have equilibrium := sub_eq_zero.mp stationary
  simp only [perturbedHamiltonian, truncatedDensity, linearizedGenerator, commutator,
    sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_add, smul_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [equilibrium]
  module

theorem the_linearized_quantum_solution_retains_its_actual_quadratic_residual
    (data : QuantumDensity Operator) (stationary : commutator data.hamiltonian data.equilibrium = 0)
    (force : Real → Real) (amplitude time : Real) (equation : data.LinearizedEquationAt force time)
    (test : Operator) (admitted : data.testAdmissible test) :
    HasDerivAt (fun elapsed => data.trace (data.truncatedDensity force amplitude elapsed * test))
      ((1 / (Complex.I * (data.hbar : Complex))) *
          data.trace (commutator (data.perturbedHamiltonian force amplitude time)
            (data.truncatedDensity force amplitude time) * test) +
        ((amplitude ^ 2 * force time : Real) : Complex) * (1 / (Complex.I * (data.hbar : Complex))) *
          data.trace (commutator data.coupling (data.firstOrderDensity force time) * test)) time := by
  have derivative := ((equation test admitted).const_mul (amplitude : Complex)).const_add
    (data.trace (data.equilibrium * test))
  rw [data.the_actual_operator_generator_retains_the_omitted_quadratic_commutator stationary]
  simp only [sub_mul, smul_mul_assoc, map_sub, map_smul, smul_eq_mul]
  convert derivative using 1
  · funext elapsed
    simp only [truncatedDensity, add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul]
  · ring

def CyclicTraceRuleAt (data : QuantumDensity Operator) : Prop :=
  ∀ left right, data.cyclicAdmissible left right →
    data.trace (left * right) = data.trace (right * left)

def SourceCyclicityAt (data : QuantumDensity Operator) : Prop :=
  ∀ lag, 0 ≤ lag → ∀ test, data.testAdmissible test →
    data.cyclicAdmissible (data.evolution lag)
      (commutator data.coupling data.equilibrium * data.evolution (-lag) * test)

/-- The density calculation is imposed against every admitted test operator,
not only the selected mean. The scalar weak integrals are actual integrals. -/
def DensityCalculationAt (data : QuantumDensity Operator) (force : Real → Real) (time : Real) : Prop :=
  ∀ test, data.testAdmissible test →
    data.traceDefinedAt (data.firstOrderDensity force time * test) ∧
    IntegrableOn (fun source => data.trace (data.transportedSource (time - source) * test) *
      (force source : Complex)) (Iic time) ∧
    data.trace (data.firstOrderDensity force time * test) =
      data.prefactor * ∫ source in Iic time,
        data.trace (data.transportedSource (time - source) * test) * (force source : Complex)

theorem admitted_cyclicity_moves_the_density_evolution_to_the_observable
    (data : QuantumDensity Operator) (traceRule : data.CyclicTraceRuleAt)
    (cyclicity : data.SourceCyclicityAt) (test : Operator) (testAdmitted : data.testAdmissible test)
    (lag : Real) (nonnegative : 0 ≤ lag) :
    data.trace (data.transportedSource lag * test) =
      data.trace (commutator data.coupling data.equilibrium * data.evolvedObservable test lag) := by
  have moved := traceRule (data.evolution lag)
    (commutator data.coupling data.equilibrium * data.evolution (-lag) * test)
    (cyclicity lag nonnegative test testAdmitted)
  simpa only [transportedSource, evolvedObservable, mul_assoc] using moved

theorem the_weak_density_solution_derives_the_quantum_after_effect_response
    (data : QuantumDensity Operator) (traceRule : data.CyclicTraceRuleAt)
    (cyclicity : data.SourceCyclicityAt) (observableAdmitted : data.testAdmissible data.observable)
    (force : Real → Real) (time : Real) (calculation : data.DensityCalculationAt force time) :
    Retarded.FiniteAt data.kernel (fun source => (force source : Complex)) time ∧
      data.meanVariation force time = Retarded.convolution data.kernel
        (fun source => (force source : Complex)) time := by
  obtain ⟨_domain, finite, densitySolution⟩ := calculation data.observable observableAdmitted
  have equality : (fun source => data.kernel (time - source) * (force source : Complex)) =ᵐ[
      volume.restrict (Iic time)] (fun source => data.prefactor *
        (data.trace (data.transportedSource (time - source) * data.observable) * (force source : Complex))) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with source inPast
    rw [data.admitted_cyclicity_moves_the_density_evolution_to_the_observable
      traceRule cyclicity data.observable observableAdmitted (time - source) (sub_nonneg.mpr inPast)]
    simp only [kernel, mul_assoc]
  constructor
  · exact (finite.const_mul data.prefactor).congr equality.symm
  · dsimp only [meanVariation, Retarded.convolution]
    rw [densitySolution]
    exact (integral_const_mul data.prefactor
      (fun source => data.trace (data.transportedSource (time - source) * data.observable) *
        (force source : Complex))).symm.trans (integral_congr_ae equality.symm)

theorem reversing_the_commutator_retains_the_printed_quantum_sign
    (data : QuantumDensity Operator) (lag : Real) :
    data.kernel lag = (1 / (Complex.I * (data.hbar : Complex))) *
      data.trace (commutator data.equilibrium data.coupling *
        data.evolvedObservable data.observable lag) := by
  have opposite : commutator data.equilibrium data.coupling =
      -commutator data.coupling data.equilibrium := by
    simp only [commutator, neg_sub]
  rw [opposite, neg_mul, map_neg]
  simp only [kernel, prefactor, neg_mul, mul_neg]

theorem moving_the_commutator_to_the_observable_needs_its_own_admissibility
    (data : QuantumDensity Operator) (traceRule : data.CyclicTraceRuleAt) (lag : Real)
    (boundary : data.cyclicAdmissible data.coupling
      (data.equilibrium * data.evolvedObservable data.observable lag)) :
    data.kernel lag = (1 / (Complex.I * (data.hbar : Complex))) *
      data.trace (data.equilibrium * commutator data.coupling
        (data.evolvedObservable data.observable lag)) := by
  have moved := traceRule data.coupling
    (data.equilibrium * data.evolvedObservable data.observable lag) boundary
  have rearranged : data.trace (commutator data.coupling data.equilibrium *
      data.evolvedObservable data.observable lag) =
      -data.trace (data.equilibrium * commutator data.coupling
        (data.evolvedObservable data.observable lag)) := by
    simp only [commutator, sub_mul, mul_sub, map_sub, mul_assoc]
    rw [moved]
    simp only [mul_assoc]
    ring
  rw [kernel, rearranged]
  simp only [prefactor, neg_mul, mul_neg, neg_neg]

section PhysicalDomains

variable [StarRing Operator]

def PhysicalAt (data : QuantumDensity Operator) : Prop :=
  0 < data.hbar ∧ star data.hamiltonian = data.hamiltonian ∧
    star data.coupling = data.coupling ∧ star data.equilibrium = data.equilibrium ∧
    star data.observable = data.observable ∧ data.trace data.equilibrium = 1 ∧
    commutator data.hamiltonian data.equilibrium = 0 ∧
    data.traceDefinedAt data.equilibrium ∧ data.testAdmissible data.observable ∧
    data.testAdmissible 1 ∧
    data.traceDefinedAt (data.equilibrium * star data.observable * data.observable) ∧
    (∀ test, data.traceDefinedAt (data.equilibrium * star test * test) →
      0 ≤ (data.trace (data.equilibrium * star test * test)).re ∧
        (data.trace (data.equilibrium * star test * test)).im = 0) ∧
    data.traceDefinedAt (data.equilibrium * data.observable)

/-- The weak generator uses its own separating evolution probes and trace
domains. General unbounded-operator existence remains an analytic input. -/
def NaturalMotionAt (data : QuantumDensity Operator) : Prop :=
  data.evolution 0 = 1 ∧
    (∀ left right, data.evolution (left + right) = data.evolution left * data.evolution right) ∧
    (∀ time, data.evolution (-time) * data.evolution time = 1 ∧
      data.evolution time * data.evolution (-time) = 1 ∧
      star (data.evolution time) = data.evolution (-time)) ∧
    (∀ time, data.evolution time * data.equilibrium = data.equilibrium * data.evolution time) ∧
    data.EvolutionGeneratorAt ∧ data.EvolutionProbesSeparateAt

def TraceStarRuleAt (data : QuantumDensity Operator) : Prop :=
  ∀ operator, data.traceDefinedAt operator → data.trace (star operator) = star (data.trace operator)

def KernelRealityDomainAt (data : QuantumDensity Operator) : Prop :=
  ∀ lag, 0 ≤ lag →
    data.traceDefinedAt (commutator data.coupling data.equilibrium *
      data.evolvedObservable data.observable lag) ∧
    data.cyclicAdmissible (data.evolvedObservable data.observable lag)
      (commutator data.coupling data.equilibrium)

omit [StarRing Operator] in
theorem the_source_prefactor_is_the_positive_imaginary_inverse_planck_constant
    (data : QuantumDensity Operator) : data.prefactor = Complex.I / (data.hbar : Complex) := by
  simp [prefactor, div_eq_mul_inv, Complex.inv_I, mul_comm]

theorem admitted_hermitian_observables_have_a_real_quantum_response_kernel
    (data : QuantumDensity Operator) (physical : data.PhysicalAt) (natural : data.NaturalMotionAt)
    (traceRule : data.CyclicTraceRuleAt) (starRule : data.TraceStarRuleAt)
    (domain : data.KernelRealityDomainAt) (lag : Real) (nonnegative : 0 ≤ lag) :
    (data.kernel lag).im = 0 := by
  obtain ⟨_hbar, _hamiltonian, coupling, equilibrium, observable, _rest⟩ := physical
  have evolved : star (data.evolvedObservable data.observable lag) =
      data.evolvedObservable data.observable lag := by
    simp only [evolvedObservable, star_mul, (natural.2.2.1 lag).2.2,
      (natural.2.2.1 (-lag)).2.2, neg_neg, observable, mul_assoc]
  have odd : star (commutator data.coupling data.equilibrium) =
      -commutator data.coupling data.equilibrium := by
    simp only [commutator, star_sub, star_mul, coupling, equilibrium, neg_sub]
  have imaginary : star (data.trace (commutator data.coupling data.equilibrium *
      data.evolvedObservable data.observable lag)) =
      -data.trace (commutator data.coupling data.equilibrium *
        data.evolvedObservable data.observable lag) := by
    rw [← starRule _ (domain lag nonnegative).1, star_mul, evolved, odd, mul_neg, map_neg,
      traceRule _ _ (domain lag nonnegative).2]
  have realKernel : star (data.kernel lag) = data.kernel lag := by
    have conjugatePrefactor : star (Complex.I / (data.hbar : Complex)) =
        -Complex.I / (data.hbar : Complex) := by simp
    rw [kernel, data.the_source_prefactor_is_the_positive_imaginary_inverse_planck_constant,
      star_mul, imaginary, conjugatePrefactor]
    ring
  exact Complex.conj_eq_iff_im.mp realKernel

theorem the_weak_density_solution_preserves_first_order_trace_normalization
    (data : QuantumDensity Operator) (natural : data.NaturalMotionAt)
    (traceRule : data.CyclicTraceRuleAt) (cyclicity : data.SourceCyclicityAt)
    (identityAdmitted : data.testAdmissible 1)
    (couplingDensityAdmissible : data.cyclicAdmissible data.coupling data.equilibrium)
    (force : Real → Real) (time : Real) (calculation : data.DensityCalculationAt force time) :
    data.trace (data.firstOrderDensity force time) = 0 := by
  have commutatorZero : data.trace (commutator data.coupling data.equilibrium) = 0 := by
    simp only [commutator, map_sub, traceRule _ _ couplingDensityAdmissible, sub_self]
  have densitySolution := (calculation 1 identityAdmitted).2.2
  simp only [mul_one] at densitySolution
  rw [densitySolution]
  have zero : (∫ source in Iic time,
      data.trace (data.transportedSource (time - source)) * (force source : Complex)) = 0 := by
    calc
      _ = ∫ source in Iic time, (0 : Complex) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro source inPast
        have move := data.admitted_cyclicity_moves_the_density_evolution_to_the_observable
          traceRule cyclicity 1 identityAdmitted (time - source) (sub_nonneg.mpr inPast)
        simp only [mul_one, evolvedObservable, (natural.2.2.1 (time - source)).1] at move
        dsimp only
        rw [move, commutatorZero, zero_mul]
      _ = 0 := by simp
  rw [zero, mul_zero]

end PhysicalDomains

open ThermalTransitionSpectrum

theorem separating_evolution_probes_determine_the_hamiltonian
    {Operator : Type*} [Ring Operator] [Algebra Complex Operator]
    (data : QuantumDensity Operator) (otherHamiltonian : Operator)
    (positive : 0 < data.hbar) (origin : data.evolution 0 = 1)
    (generator : data.EvolutionGeneratorAt)
    (otherGenerator : ({ data with hamiltonian := otherHamiltonian } : QuantumDensity Operator).EvolutionGeneratorAt)
    (separates : data.EvolutionProbesSeparateAt) : otherHamiltonian = data.hamiltonian := by
  apply separates
  intro test admitted
  have equalDerivatives := ((otherGenerator test admitted 0).2.2).unique
    ((generator test admitted 0).2.2)
  have nonzero : -(Complex.I / (data.hbar : Complex)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr positive.ne'))
  apply mul_left_cancel₀ nonzero
  simpa only [origin, mul_one] using equalDerivatives

/-- Coefficients in one common energy representation. Trace-product domains
are separate from the existence of individual operator coefficients. -/
structure EnergyBasis (Operator : Type*) [Ring Operator] [Algebra Complex Operator]
    (ensemble : CanonicalEnsemble) where
  coefficients : Operator →ₗ[Complex] (ensemble.State → ensemble.State → Complex)
  traceProductAdmissible : Operator → Operator → Prop

namespace EnergyBasis

variable {Operator : Type*} [Ring Operator] [Algebra Complex Operator]
  {ensemble : CanonicalEnsemble}

def FaithfulAt (basis : EnergyBasis Operator ensemble) : Prop :=
  Function.Injective basis.coefficients

/-- Ordinary orthonormal energy-state coefficients, with counting measure.
Generalized continuum eigenvectors require a separate representation. -/
def OrthonormalAt [StarRing Operator] (basis : EnergyBasis Operator ensemble) : Prop := by
  classical
  exact basis.FaithfulAt ∧ ensemble.stateMeasure = Measure.count ∧
    (∀ initial final, basis.coefficients 1 initial final = if initial = final then 1 else 0) ∧
    (∀ operator initial final, basis.coefficients (star operator) initial final =
      star (basis.coefficients operator final initial))

def HamiltonianActionAt (basis : EnergyBasis Operator ensemble) (data : QuantumDensity Operator) : Prop :=
  ∀ operator initial final,
    basis.coefficients (data.hamiltonian * operator) initial final =
      (ensemble.energy initial : Complex) * basis.coefficients operator initial final ∧
    basis.coefficients (operator * data.hamiltonian) initial final =
      basis.coefficients operator initial final * (ensemble.energy final : Complex)

theorem the_same_hamiltonian_has_the_selected_energy_commutator
    (basis : EnergyBasis Operator ensemble) (data : QuantumDensity Operator)
    (hamiltonian : basis.HamiltonianActionAt data) (operator : Operator) :
    basis.coefficients (commutator data.hamiltonian operator) =
      ensemble.energyCommutator (basis.coefficients operator) := by
  funext initial final
  simp only [commutator, map_sub, Pi.sub_apply,
    (hamiltonian operator initial final).1, (hamiltonian operator initial final).2,
    CanonicalEnsemble.energyCommutator, Complex.ofReal_sub]
  ring

def CanonicalDensityActionAt (basis : EnergyBasis Operator ensemble) (data : QuantumDensity Operator) : Prop :=
  ∀ operator initial final,
    basis.coefficients (data.equilibrium * operator) initial final =
      (ensemble.density initial : Complex) * basis.coefficients operator initial final ∧
    basis.coefficients (operator * data.equilibrium) initial final =
      basis.coefficients operator initial final * (ensemble.density final : Complex)

def EvolutionActionAt (basis : EnergyBasis Operator ensemble) (data : QuantumDensity Operator) : Prop :=
  ∀ time operator initial final,
    basis.coefficients (data.evolution time * operator) initial final =
      Complex.exp (-Complex.I * (((ensemble.energy initial * time / data.hbar : Real)) : Complex)) *
        basis.coefficients operator initial final ∧
    basis.coefficients (operator * data.evolution time) initial final =
      basis.coefficients operator initial final *
        Complex.exp (-Complex.I * (((ensemble.energy final * time / data.hbar : Real)) : Complex))

def TraceProductRuleAt (basis : EnergyBasis Operator ensemble) (data : QuantumDensity Operator) : Prop :=
  ∀ left right, basis.traceProductAdmissible left right →
    data.traceDefinedAt (left * right) ∧
    Integrable (fun states : ensemble.State × ensemble.State =>
      basis.coefficients left states.1 states.2 * basis.coefficients right states.2 states.1)
      (ensemble.stateMeasure.prod ensemble.stateMeasure) ∧
    data.trace (left * right) = ∫ states : ensemble.State × ensemble.State,
      basis.coefficients left states.1 states.2 * basis.coefficients right states.2 states.1
        ∂(ensemble.stateMeasure.prod ensemble.stateMeasure)

def ResponseTraceDomainsAt (basis : EnergyBasis Operator ensemble) (data : QuantumDensity Operator) : Prop :=
  ∀ time,
    basis.traceProductAdmissible (data.equilibrium * data.coupling)
      (data.evolvedObservable data.observable time) ∧
    basis.traceProductAdmissible (data.coupling * data.equilibrium)
      (data.evolvedObservable data.observable time)

theorem the_same_propagator_has_the_selected_heisenberg_matrix
    (basis : EnergyBasis Operator ensemble) (data : QuantumDensity Operator)
    (evolution : basis.EvolutionActionAt data) (operator : Operator) (time : Real) :
    basis.coefficients (data.evolvedObservable operator time) =
      ensemble.heisenbergMatrix data.hbar time (basis.coefficients operator) := by
  funext initial final
  rw [evolvedObservable, (evolution time (data.evolution (-time) * operator) initial final).2,
    (evolution (-time) operator initial final).1]
  rw [mul_right_comm, ← Complex.exp_add]
  simp only [CanonicalEnsemble.heisenbergMatrix]
  congr 2
  push_cast
  ring

theorem the_canonical_density_fixes_both_commutator_population_weights
    (basis : EnergyBasis Operator ensemble) (data : QuantumDensity Operator)
    (canonical : basis.CanonicalDensityActionAt data) (operator : Operator) (initial final : ensemble.State) :
    basis.coefficients (commutator operator data.equilibrium) initial final =
      ((ensemble.density final : Complex) - ensemble.density initial) *
        basis.coefficients operator initial final := by
  simp only [commutator, map_sub, Pi.sub_apply,
    (canonical operator initial final).1, (canonical operator initial final).2]
  ring

def phase {Frequency : Type*} (family : SpectralFamily Frequency) (hbar time : Real)
    (states : family.ensemble.State × family.ensemble.State) : Complex :=
  Complex.exp (Complex.I * (((family.pairEnergyGap states * time / hbar : Real)) : Complex))

def forwardTimeIntegrand {Frequency : Type*} (family : SpectralFamily Frequency) (hbar time : Real)
    (states : family.ensemble.State × family.ensemble.State) : Complex :=
  phase family hbar time states * family.canonicalForwardIntegrand states

def backwardTimeIntegrand {Frequency : Type*} (family : SpectralFamily Frequency) (hbar time : Real)
    (states : family.ensemble.State × family.ensemble.State) : Complex :=
  phase family hbar time states * family.canonicalBackwardIntegrand states

def responseKernel {Frequency : Type*} (family : SpectralFamily Frequency) (hbar time : Real) : Complex :=
  (1 / (Complex.I * (hbar : Complex))) *
    ∫ states, phase family hbar time states *
      (family.canonicalForwardIntegrand states - family.canonicalBackwardIntegrand states)
        ∂family.canonicalPairMeasure

variable [StarRing Operator]

def RepresentsOperatorsAt {Frequency : Type*} (family : SpectralFamily Frequency)
    (basis : EnergyBasis Operator family.ensemble) (data : QuantumDensity Operator) : Prop :=
  basis.OrthonormalAt ∧ family.ensemble.Normalizable ∧
    basis.HamiltonianActionAt data ∧ basis.CanonicalDensityActionAt data ∧
    basis.EvolutionActionAt data ∧ basis.TraceProductRuleAt data ∧ basis.ResponseTraceDomainsAt data ∧
    basis.coefficients data.coupling = family.firstOperator ∧
    basis.coefficients data.observable = family.secondOperator

theorem the_same_density_and_observables_derive_both_ordered_time_integrands
    {Frequency : Type*} (family : SpectralFamily Frequency)
    (basis : EnergyBasis Operator family.ensemble) (data : QuantumDensity Operator)
    (represented : RepresentsOperatorsAt family basis data) (time : Real)
    (states : family.ensemble.State × family.ensemble.State) :
    basis.coefficients (data.equilibrium * data.coupling) states.1 states.2 *
        basis.coefficients (data.evolvedObservable data.observable time) states.2 states.1 =
      forwardTimeIntegrand family data.hbar time states ∧
    basis.coefficients (data.coupling * data.equilibrium) states.1 states.2 *
        basis.coefficients (data.evolvedObservable data.observable time) states.2 states.1 =
      backwardTimeIntegrand family data.hbar time states := by
  rcases represented with ⟨_faithful, _normalizable, _hamiltonian, canonical, evolution,
    _traceRule, _domains, first, second⟩
  rw [basis.the_same_propagator_has_the_selected_heisenberg_matrix data evolution]
  simp only [CanonicalEnsemble.heisenbergMatrix, (canonical data.coupling states.1 states.2).1,
    (canonical data.coupling states.1 states.2).2, first, second,
    forwardTimeIntegrand, backwardTimeIntegrand, phase, SpectralFamily.pairEnergyGap,
    SpectralFamily.canonicalForwardIntegrand, SpectralFamily.canonicalBackwardIntegrand]
  constructor <;> ring

theorem the_same_operator_traces_derive_both_ordered_time_correlations
    {Frequency : Type*} (family : SpectralFamily Frequency)
    (basis : EnergyBasis Operator family.ensemble) (data : QuantumDensity Operator)
    (represented : RepresentsOperatorsAt family basis data) (time : Real) :
    (Integrable (forwardTimeIntegrand family data.hbar time) family.canonicalPairMeasure ∧
      data.trace (data.equilibrium * data.coupling * data.evolvedObservable data.observable time) =
        ∫ states, forwardTimeIntegrand family data.hbar time states ∂family.canonicalPairMeasure) ∧
    (Integrable (backwardTimeIntegrand family data.hbar time) family.canonicalPairMeasure ∧
      data.trace (data.coupling * data.equilibrium * data.evolvedObservable data.observable time) =
        ∫ states, backwardTimeIntegrand family data.hbar time states ∂family.canonicalPairMeasure) := by
  have domains := represented.2.2.2.2.2.2.1 time
  have traceRule := represented.2.2.2.2.2.1
  have forward := traceRule _ _ domains.1
  have backward := traceRule _ _ domains.2
  have forwardEqual : (fun states : family.ensemble.State × family.ensemble.State =>
      basis.coefficients (data.equilibrium * data.coupling) states.1 states.2 *
        basis.coefficients (data.evolvedObservable data.observable time) states.2 states.1) =
      forwardTimeIntegrand family data.hbar time := by
    funext states
    exact (the_same_density_and_observables_derive_both_ordered_time_integrands family basis data represented time states).1
  have backwardEqual : (fun states : family.ensemble.State × family.ensemble.State =>
      basis.coefficients (data.coupling * data.equilibrium) states.1 states.2 *
        basis.coefficients (data.evolvedObservable data.observable time) states.2 states.1) =
      backwardTimeIntegrand family data.hbar time := by
    funext states
    exact (the_same_density_and_observables_derive_both_ordered_time_integrands family basis data represented time states).2
  rw [forwardEqual] at forward
  rw [backwardEqual] at backward
  exact ⟨forward.2, backward.2⟩

theorem the_canonical_energy_representation_derives_the_operator_response_kernel
    {Frequency : Type*} (family : SpectralFamily Frequency)
    (basis : EnergyBasis Operator family.ensemble) (data : QuantumDensity Operator)
    (represented : RepresentsOperatorsAt family basis data) (time : Real) :
    data.kernel time = responseKernel family data.hbar time := by
  have correlations := the_same_operator_traces_derive_both_ordered_time_correlations family basis data represented time
  simp only [kernel, commutator, sub_mul, map_sub, prefactor]
  rw [correlations.2.2, correlations.1.2]
  have difference : (∫ states, forwardTimeIntegrand family data.hbar time states ∂family.canonicalPairMeasure) -
      (∫ states, backwardTimeIntegrand family data.hbar time states ∂family.canonicalPairMeasure) =
      ∫ states, phase family data.hbar time states *
        (family.canonicalForwardIntegrand states - family.canonicalBackwardIntegrand states) ∂family.canonicalPairMeasure := by
    rw [← integral_sub correlations.1.1 correlations.2.1]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun states => by
      simp only [forwardTimeIntegrand, backwardTimeIntegrand, mul_sub])
  dsimp only [responseKernel]
  rw [← difference]
  ring

def dynamicFamily {Frequency : Type*} (family : SpectralFamily Frequency) : SpectralFamily Frequency :=
  { family with
    firstOperator := TransitionSlice.dynamicPart family.ensemble family.firstOperator
    secondOperator := TransitionSlice.dynamicPart family.ensemble family.secondOperator }

theorem invariant_energy_blocks_cancel_in_the_canonical_commutator_weight
    {Frequency : Type*} (family : SpectralFamily Frequency)
    (states : family.ensemble.State × family.ensemble.State) :
    (dynamicFamily family).canonicalForwardIntegrand states -
        (dynamicFamily family).canonicalBackwardIntegrand states =
      family.canonicalForwardIntegrand states - family.canonicalBackwardIntegrand states := by
  classical
  by_cases equalEnergy : family.ensemble.energy states.1 = family.ensemble.energy states.2
  · have equalPopulation : family.ensemble.density states.1 = family.ensemble.density states.2 := by
      simp only [CanonicalEnsemble.density, CanonicalEnsemble.boltzmannWeight, equalEnergy]
    simp [dynamicFamily, SpectralFamily.canonicalForwardIntegrand, SpectralFamily.canonicalBackwardIntegrand,
      TransitionSlice.dynamicPart, TransitionSlice.invariantPart, equalEnergy, equalPopulation]
  · have opposite : family.ensemble.energy states.2 ≠ family.ensemble.energy states.1 := Ne.symm equalEnergy
    simp [dynamicFamily, SpectralFamily.canonicalForwardIntegrand, SpectralFamily.canonicalBackwardIntegrand,
      TransitionSlice.dynamicPart, TransitionSlice.invariantPart, equalEnergy, opposite]

theorem invariant_subtraction_preserves_the_actual_canonical_response_kernel
    {Frequency : Type*} (family : SpectralFamily Frequency) (hbar time : Real) :
    responseKernel (dynamicFamily family) hbar time = responseKernel family hbar time := by
  unfold responseKernel
  congr 1
  apply integral_congr_ae
  filter_upwards [] with states
  rw [invariant_energy_blocks_cancel_in_the_canonical_commutator_weight]
  rfl

theorem the_canonical_thermal_weight_times_the_gap_is_the_population_factor
    (inverseTemperature gap : Real) :
    gap * canonicalThermalKernel inverseTemperature gap =
      1 - Real.exp (-inverseTemperature * gap) := by
  by_cases zero : gap = 0
  · simp [zero]
  · rw [canonical_thermal_kernel_at_nonzero_gap _ _ zero]
    field_simp

def canonicalTimeIntegrand {Frequency : Type*} (family : SpectralFamily Frequency) (hbar time : Real)
    (states : family.ensemble.State × family.ensemble.State) : Complex :=
  phase family hbar time states * family.canonicalResponsePairIntegrand states

def canonicalTimeCorrelation {Frequency : Type*} (family : SpectralFamily Frequency) (hbar time : Real) : Complex :=
  ∫ states, canonicalTimeIntegrand family hbar time states ∂family.canonicalPairMeasure

theorem the_derivative_weight_is_the_same_canonical_commutator_weight
    {Frequency : Type*} (family : SpectralFamily Frequency) (states : family.ensemble.State × family.ensemble.State) :
    (family.pairEnergyGap states : Complex) * family.canonicalResponsePairIntegrand states =
      family.canonicalForwardIntegrand states - family.canonicalBackwardIntegrand states := by
  have balance := family.ensemble.density_at_energy_difference states.1 states.2
  have factor := the_canonical_thermal_weight_times_the_gap_is_the_population_factor
    family.ensemble.inverseTemperature (family.pairEnergyGap states)
  simp only [SpectralFamily.canonicalResponsePairIntegrand, SpectralFamily.canonicalForwardIntegrand,
    SpectralFamily.canonicalBackwardIntegrand]
  rw [balance]
  rw [← mul_assoc (family.pairEnergyGap states : Complex), ← Complex.ofReal_mul, factor]
  simp only [SpectralFamily.pairEnergyGap, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
  ring

/-- This is the lower interchange of a scalar derivative and a state-pair
integral. It is not supplied as equality to the physical response kernel. -/
def CanonicalDifferentiationAt {Frequency : Type*} (family : SpectralFamily Frequency) (hbar time : Real) : Prop :=
  HasDerivAt (canonicalTimeCorrelation family hbar)
    (∫ states, (Complex.I * (family.pairEnergyGap states : Complex) / (hbar : Complex)) *
      canonicalTimeIntegrand family hbar time states ∂family.canonicalPairMeasure) time

set_option backward.isDefEq.respectTransparency false in
theorem the_canonical_time_derivative_is_the_negative_operator_response
    {Frequency : Type*} (family : SpectralFamily Frequency)
    (basis : EnergyBasis Operator family.ensemble) (data : QuantumDensity Operator)
    (represented : RepresentsOperatorsAt family basis data) (time : Real)
    (differentiate : CanonicalDifferentiationAt family data.hbar time) :
    HasDerivAt (canonicalTimeCorrelation family data.hbar) (-data.kernel time) time := by
  have kernel := the_canonical_energy_representation_derives_the_operator_response_kernel family basis data represented time
  rw [kernel, responseKernel]
  have integralValue :
      (∫ states, (Complex.I * (family.pairEnergyGap states : Complex) / (data.hbar : Complex)) *
        canonicalTimeIntegrand family data.hbar time states ∂family.canonicalPairMeasure) =
      (Complex.I / (data.hbar : Complex)) *
        ∫ states, phase family data.hbar time states *
          (family.canonicalForwardIntegrand states - family.canonicalBackwardIntegrand states) ∂family.canonicalPairMeasure := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with states
    dsimp only [canonicalTimeIntegrand]
    calc
      _ = (Complex.I / (data.hbar : Complex)) * phase family data.hbar time states *
          ((family.pairEnergyGap states : Complex) * family.canonicalResponsePairIntegrand states) := by ring
      _ = _ := by rw [the_derivative_weight_is_the_same_canonical_commutator_weight]; ring
  change HasDerivAt _ _ _ at differentiate
  rw [integralValue] at differentiate
  convert differentiate using 1
  simp only [one_div, mul_inv_rev, Complex.inv_I]
  ring

end EnergyBasis

end QuantumDensity

namespace Retarded

theorem complexification_preserves_the_two_actual_real_response_calculations
    (kernel : Real -> Complex) (response : (Real -> Real) -> Real -> Complex)
    (force : Real -> Complex) (time : Real)
    (realPart : FiniteAt kernel (fun source => ((force source).re : Complex)) time ∧
      response (fun source => (force source).re) time =
        convolution kernel (fun source => ((force source).re : Complex)) time)
    (imaginaryPart : FiniteAt kernel (fun source => ((force source).im : Complex)) time ∧
      response (fun source => (force source).im) time =
        convolution kernel (fun source => ((force source).im : Complex)) time) :
    FiniteAt kernel force time ∧ complexification response force time = convolution kernel force time := by
  have reconstructed := the_actual_complex_force_response_comes_from_two_real_force_responses
    kernel force time realPart.1 imaginaryPart.1
  refine ⟨reconstructed.1, ?_⟩
  rw [complexification, realPart.2, imaginaryPart.2]
  exact reconstructed.2.symm

theorem real_past_kernel_and_real_force_have_a_real_response
    (kernel : Real -> Complex) (force : Real -> Real) (time : Real)
    (finite : FiniteAt kernel (fun source => (force source : Complex)) time)
    (reality : ∀ lag, 0 ≤ lag -> (kernel lag).im = 0) :
    (convolution kernel (fun source => (force source : Complex)) time).im = 0 := by
  change Complex.im (∫ source in Iic time, kernel (time - source) * (force source : Complex)) = 0
  have componentIntegral : (∫ source in Iic time,
      (kernel (time - source) * (force source : Complex)).im) =
      (∫ source in Iic time, kernel (time - source) * (force source : Complex)).im := by
    simpa only [RCLike.im_to_complex] using
      (integral_im (f := fun source => kernel (time - source) * (force source : Complex)) finite)
  rw [← componentIntegral]
  calc
    _ = ∫ source in Iic time, (0 : Real) := by
      apply setIntegral_congr_fun measurableSet_Iic
      intro source inPast
      simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        reality (time - source) (sub_nonneg.mpr inPast), mul_zero, zero_mul, add_zero]
    _ = 0 := by simp

end Retarded

namespace ClassicalDensity

theorem the_actual_real_density_response_has_a_finite_complex_embedding
    {degrees : Nat} (data : ClassicalDensity degrees) (natural : data.NaturalMotionAt)
    (force : Real -> Real) (time : Real) (calculation : data.DensityCalculationAt force time) :
    Retarded.FiniteAt (fun lag => (data.kernel lag : Complex)) (fun source => (force source : Complex)) time ∧
      (data.meanVariation force time : Complex) =
        Retarded.convolution (fun lag => (data.kernel lag : Complex)) (fun source => (force source : Complex)) time := by
  have finite := (data.the_joint_source_domain_makes_both_measured_integrals_finite natural force time calculation).2
  refine ⟨?_, ?_⟩
  · have embedded : Integrable (fun source => ((data.kernel (time - source) * force source : Real) : Complex))
        (volume.restrict (Iic time)) := finite.ofReal
    simpa only [Retarded.FiniteAt, Complex.ofReal_mul] using embedded
  · rw [data.the_density_solution_and_phase_volume_derive_the_after_effect_response natural force time calculation]
    exact Retarded.the_real_convolution_embeds_in_the_complex_response data.kernel force time

theorem two_real_force_density_calculations_derive_the_complexified_classical_response
    {degrees : Nat} (data : ClassicalDensity degrees) (natural : data.NaturalMotionAt)
    (force : Real -> Complex) (time : Real)
    (realCalculation : data.DensityCalculationAt (fun source => (force source).re) time)
    (imaginaryCalculation : data.DensityCalculationAt (fun source => (force source).im) time) :
    Retarded.FiniteAt (fun lag => (data.kernel lag : Complex)) force time ∧
      Retarded.complexification (fun realForce time => (data.meanVariation realForce time : Complex)) force time =
        Retarded.convolution (fun lag => (data.kernel lag : Complex)) force time :=
  Retarded.complexification_preserves_the_two_actual_real_response_calculations _ _ force time
    (data.the_actual_real_density_response_has_a_finite_complex_embedding natural _ time realCalculation)
    (data.the_actual_real_density_response_has_a_finite_complex_embedding natural _ time imaginaryCalculation)

theorem changing_only_the_future_force_preserves_the_classical_density_response
    {degrees : Nat} (data : ClassicalDensity degrees) (natural : data.NaturalMotionAt)
    (force other : Real -> Real) (time : Real)
    (calculation : data.DensityCalculationAt force time) (otherCalculation : data.DensityCalculationAt other time)
    (samePast : force =ᵐ[volume.restrict (Iic time)] other) :
    data.meanVariation force time = data.meanVariation other time := by
  rw [data.the_density_solution_and_phase_volume_derive_the_after_effect_response natural force time calculation,
    data.the_density_solution_and_phase_volume_derive_the_after_effect_response natural other time otherCalculation]
  exact (Retarded.equal_past_forces_preserve_finite_response data.kernel force other time
    (data.the_joint_source_domain_makes_both_measured_integrals_finite natural force time calculation).2 samePast).2

end ClassicalDensity

namespace QuantumDensity

theorem two_real_force_density_calculations_derive_the_complexified_quantum_response
    {Operator : Type*} [Ring Operator] [Algebra Complex Operator]
    (data : QuantumDensity Operator) (traceRule : data.CyclicTraceRuleAt)
    (cyclicity : data.SourceCyclicityAt) (observableAdmitted : data.testAdmissible data.observable)
    (force : Real -> Complex) (time : Real)
    (realCalculation : data.DensityCalculationAt (fun source => (force source).re) time)
    (imaginaryCalculation : data.DensityCalculationAt (fun source => (force source).im) time) :
    Retarded.FiniteAt data.kernel force time ∧
      Retarded.complexification data.meanVariation force time = Retarded.convolution data.kernel force time :=
  Retarded.complexification_preserves_the_two_actual_real_response_calculations _ _ force time
    (data.the_weak_density_solution_derives_the_quantum_after_effect_response
      traceRule cyclicity observableAdmitted _ time realCalculation)
    (data.the_weak_density_solution_derives_the_quantum_after_effect_response
      traceRule cyclicity observableAdmitted _ time imaginaryCalculation)

theorem changing_only_the_future_force_preserves_the_quantum_density_response
    {Operator : Type*} [Ring Operator] [Algebra Complex Operator]
    (data : QuantumDensity Operator) (traceRule : data.CyclicTraceRuleAt)
    (cyclicity : data.SourceCyclicityAt) (observableAdmitted : data.testAdmissible data.observable)
    (force other : Real -> Real) (time : Real)
    (calculation : data.DensityCalculationAt force time) (otherCalculation : data.DensityCalculationAt other time)
    (samePast : force =ᵐ[volume.restrict (Iic time)] other) :
    data.meanVariation force time = data.meanVariation other time := by
  have response := data.the_weak_density_solution_derives_the_quantum_after_effect_response
    traceRule cyclicity observableAdmitted force time calculation
  have otherResponse := data.the_weak_density_solution_derives_the_quantum_after_effect_response
    traceRule cyclicity observableAdmitted other time otherCalculation
  rw [response.2, otherResponse.2]
  apply (Retarded.equal_past_forces_preserve_finite_response data.kernel
    (fun source => (force source : Complex)) (fun source => (other source : Complex)) time response.1 ?_).2
  filter_upwards [samePast] with source equal
  rw [equal]

end QuantumDensity

namespace TwoLevelControls

set_option backward.isDefEq.respectTransparency false
open scoped Matrix

/-!
These finite matrix diagnostics test the logical boundaries of section 2,
pp. 572-574. H = 0 and a stationary pure state are allowed by that section;
no Gibbs preparation is assumed. The full driven unitary solves the same
Hamiltonian equation with the same remote-past initial condition.
The measurement comparison is not a macroscopic realization.
-/

abbrev Op := Matrix (Fin 2) (Fin 2) Complex

def rho : Op := !![1, 0; 0, 0]
def xSpin : Op := !![0, 1; 1, 0]
def ySpin : Op := !![0, -Complex.I; Complex.I, 0]
def zSpin : Op := !![1, 0; 0, -1]
def sourceMatrix : Op := ySpin * rho - rho * ySpin

def experiment (observable : Op) : QuantumDensity Op where
  hbar := 1
  hamiltonian := 0
  coupling := ySpin
  equilibrium := rho
  observable := observable
  evolution := fun _ => 1
  firstOrderDensity := fun force time =>
    (Complex.I * ((∫ source in Iic time, force source : Real) : Complex)) • sourceMatrix
  trace := Matrix.traceLinearMap (Fin 2) Complex Complex
  traceDefinedAt := fun operator => Summable (fun index => operator index index)
  cyclicAdmissible := fun left right =>
    Summable (fun index => (left * right) index index) ∧ Summable (fun index => (right * left) index index)
  testAdmissible := fun test => Summable (fun index : Fin 2 × Fin 2 => test index.1 index.2)
  evolutionProbeAdmissible := fun test => Summable (fun index : Fin 2 × Fin 2 => test index.1 index.2)

theorem every_matrix_trace_and_test_is_in_the_actual_finite_domain (observable test : Op) :
    (experiment observable).traceDefinedAt test ∧ (experiment observable).testAdmissible test :=
  ⟨(hasSum_fintype _).summable, (hasSum_fintype _).summable⟩

theorem the_actual_finite_trace_has_its_cyclic_rule (observable : Op) :
    (experiment observable).CyclicTraceRuleAt := by
  intro left right _domain
  exact Matrix.trace_mul_comm left right

theorem all_transported_sources_have_admissible_trace_products (observable : Op) :
    (experiment observable).SourceCyclicityAt := by
  intro lag _nonnegative test _test
  exact ⟨(hasSum_fintype _).summable, (hasSum_fintype _).summable⟩

theorem the_actual_matrix_trace_respects_the_adjoint (observable : Op) :
    (experiment observable).TraceStarRuleAt := by
  intro operator _domain
  exact Matrix.trace_conjTranspose operator

theorem the_stationary_unperturbed_motion_has_the_actual_zero_hamiltonian (observable : Op) :
    (experiment observable).NaturalMotionAt := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro left right
    simp [experiment]
  · intro time
    simp [experiment]
  · intro time
    simp [experiment]
  · intro test _admitted time
    refine ⟨(hasSum_fintype _).summable, (hasSum_fintype _).summable, ?_⟩
    simpa [experiment] using hasDerivAt_const time (Matrix.trace test)
  · intro left right paired
    ext row column
    have selected := paired (Matrix.single column row 1) (hasSum_fintype _).summable
    simpa [experiment, Matrix.trace_mul_single] using selected

theorem the_initial_state_has_actual_positive_expectations (test : Op) :
    0 ≤ (Matrix.trace (rho * star test * test)).re ∧
      (Matrix.trace (rho * star test * test)).im = 0 := by
  norm_num [rho, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.star_apply,
    Complex.mul_re, Complex.mul_im, Complex.star_def]
  constructor
  · nlinarith [sq_nonneg (test 0 0).re, sq_nonneg (test 0 0).im,
      sq_nonneg (test 1 0).re, sq_nonneg (test 1 0).im]
  · ring

theorem the_matrix_response_has_a_normalized_stationary_physical_state
    (observable : Op) (hermitian : star observable = observable) :
    (experiment observable).PhysicalAt := by
  refine ⟨by norm_num [experiment], by simp [experiment], ?_, ?_, hermitian, ?_, ?_,
    (every_matrix_trace_and_test_is_in_the_actual_finite_domain observable rho).1,
    (every_matrix_trace_and_test_is_in_the_actual_finite_domain observable observable).2,
    (every_matrix_trace_and_test_is_in_the_actual_finite_domain observable 1).2,
    (hasSum_fintype _).summable, ?_, (hasSum_fintype _).summable⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [experiment, ySpin, Matrix.star_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [experiment, rho, Matrix.star_apply]
  · norm_num [experiment, rho, Matrix.traceLinearMap_apply, Matrix.trace, Fin.sum_univ_two]
  · simp [QuantumDensity.commutator, experiment]
  · intro test _defined
    exact the_initial_state_has_actual_positive_expectations test

theorem the_source_commutator_is_computed : sourceMatrix = Complex.I • xSpin := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sourceMatrix, ySpin, rho, xSpin, Matrix.mul_apply, Fin.sum_univ_two]

theorem the_transported_density_source_is_the_same_commutator (observable : Op) (lag : Real) :
    (experiment observable).transportedSource lag = sourceMatrix := by
  simp [experiment, QuantumDensity.transportedSource, QuantumDensity.commutator, sourceMatrix]

theorem the_admitted_weak_density_solution_uses_the_actual_past_integral
    (observable : Op) (force : Real -> Real) (time : Real)
    (finite : IntegrableOn force (Iic time)) :
    (experiment observable).DensityCalculationAt force time := by
  intro test _testAdmitted
  refine ⟨(hasSum_fintype _).summable, ?_, ?_⟩
  · have embedded : Integrable (fun source => (force source : Complex)) (volume.restrict (Iic time)) := finite.ofReal
    simpa only [the_transported_density_source_is_the_same_commutator] using
      embedded.const_mul (Matrix.trace (sourceMatrix * test))
  · simp only [the_transported_density_source_is_the_same_commutator]
    simp only [experiment, QuantumDensity.prefactor, Matrix.traceLinearMap_apply,
      smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    rw [integral_const_mul, integral_complex_ofReal]
    simp [Complex.inv_I]
    ring

theorem the_actual_x_response_kernel_is_nonzero (lag : Real) :
    (experiment xSpin).kernel lag = -2 := by
  norm_num [QuantumDensity.kernel, QuantumDensity.prefactor, QuantumDensity.evolvedObservable,
    QuantumDensity.commutator, experiment, xSpin, ySpin, rho,
    Matrix.mul_apply, Matrix.traceLinearMap_apply, Matrix.trace, Fin.sum_univ_two, Complex.inv_I]
  norm_num [mul_add]

theorem the_actual_z_response_kernel_vanishes (lag : Real) :
    (experiment zSpin).kernel lag = 0 := by
  norm_num [QuantumDensity.kernel, QuantumDensity.prefactor, QuantumDensity.evolvedObservable,
    QuantumDensity.commutator, experiment, zSpin, ySpin, rho,
    Matrix.mul_apply, Matrix.traceLinearMap_apply, Matrix.trace, Fin.sum_univ_two, Complex.inv_I]

theorem the_switched_real_force_has_a_computed_nonzero_first_order_mean (time : Real) :
    (experiment xSpin).meanVariation Real.exp time = -2 * (Real.exp time : Complex) := by
  rw [QuantumDensity.meanVariation]
  simp [experiment, integral_exp_Iic, Matrix.traceLinearMap_apply, the_source_commutator_is_computed,
    smul_eq_mul, xSpin, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring_nf
  simp [Complex.I_sq]

theorem the_stationary_model_has_an_actual_retarded_density_boundary (observable : Op) :
    (experiment observable).RetardedBoundaryAt Real.exp := by
  refine ⟨Real.tendsto_exp_atBot, ?_⟩
  intro test _test
  have boundary := (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot
  have scaled := (boundary.const_mul Complex.I).mul_const (Matrix.trace (sourceMatrix * test))
  simpa [experiment, integral_exp_Iic, Matrix.traceLinearMap_apply,
    smul_mul_assoc, Matrix.trace_smul, smul_eq_mul] using scaled

theorem the_switched_density_obeys_the_actual_first_order_operator_equation (observable : Op) (time : Real) :
    (experiment observable).LinearizedEquationAt Real.exp time := by
  intro test _test
  have derivative := ((Real.hasDerivAt_exp time).ofReal_comp.const_mul Complex.I).mul_const
    (Matrix.trace (sourceMatrix * test))
  convert derivative using 1
  · funext elapsed
    simp [experiment, integral_exp_Iic, Matrix.traceLinearMap_apply, smul_eq_mul]
  · simp [QuantumDensity.linearizedGenerator, QuantumDensity.commutator, experiment, sourceMatrix, Matrix.traceLinearMap_apply,
      Matrix.trace_smul, smul_eq_mul, Complex.inv_I]
    ring

theorem every_positive_switching_rate_has_an_actual_finite_admittance_integral
    (decay frequency : Real) (positive : 0 < decay) :
    Periodic.RegulatedFiniteAt (experiment xSpin).kernel decay frequency := by
  have damping : (-(decay : Complex) - Complex.I * frequency).re < 0 := by
    simpa using neg_neg_of_pos positive
  have finite := integrableOn_exp_mul_complex_Ioi damping 0
  refine (finite.const_mul (-2 : Complex)).congr (Eventually.of_forall (fun lag => ?_))
  dsimp only
  rw [the_actual_x_response_kernel_is_nonzero]
  congr 2
  ring

theorem the_abel_regularized_admittance_is_computed_from_the_actual_matrix_kernel
    (decay frequency : Real) (positive : 0 < decay) :
    Periodic.regulatedAdmittance (experiment xSpin).kernel decay frequency =
      (-2 : Complex) / ((decay : Complex) + Complex.I * frequency) := by
  have damping : (-(decay : Complex) - Complex.I * frequency).re < 0 := by
    simpa using neg_neg_of_pos positive
  have exponential : (fun lag : Real =>
      Complex.exp (-(decay : Complex) * lag - Complex.I * frequency * lag)) =
      (fun lag : Real => Complex.exp ((-(decay : Complex) - Complex.I * frequency) * lag)) := by
    funext lag
    congr 1
    ring
  simp only [Periodic.regulatedAdmittance, the_actual_x_response_kernel_is_nonzero]
  rw [integral_const_mul, exponential, integral_exp_mul_complex_Ioi damping 0]
  rw [show -(decay : Complex) - Complex.I * frequency =
    -((decay : Complex) + Complex.I * frequency) by ring]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_neg]
  ring

theorem the_nonresonant_abel_admittance_exists_with_the_negative_fourier_sign :
    Periodic.AbelLimitAt (experiment xSpin).kernel 1 (2 * Complex.I) := by
  refine ⟨fun decay positive => every_positive_switching_rate_has_an_actual_finite_admittance_integral decay 1 positive, ?_⟩
  have continuity : ContinuousAt (fun decay : Real => (-2 : Complex) / ((decay : Complex) + Complex.I)) 0 := by
    exact continuousAt_const.div (Complex.continuous_ofReal.continuousAt.add continuousAt_const) (by simp)
  have limit : Tendsto (fun decay : Real => (-2 : Complex) / ((decay : Complex) + Complex.I))
      (𝓝[>] 0) (𝓝 (2 * Complex.I)) := by
    simpa [Complex.inv_I, div_eq_mul_inv, mul_comm] using
      continuity.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : Real) ≤ 𝓝 (0 : Real))
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with decay positive
  simpa using (the_abel_regularized_admittance_is_computed_from_the_actual_matrix_kernel decay 1 positive).symm

theorem the_resonant_admittance_has_no_finite_abel_limit (admittance : Complex) :
    ¬Periodic.AbelLimitAt (experiment xSpin).kernel 0 admittance := by
  intro finiteLimit
  have decayLimit : Tendsto (fun decay : Real => (decay : Complex)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have scaled := decayLimit.mul finiteLimit.2
  have equality : (fun decay : Real => (decay : Complex) * Periodic.regulatedAdmittance (experiment xSpin).kernel decay 0)
      =ᶠ[𝓝[>] (0 : Real)] (fun _ => (-2 : Complex)) := by
    filter_upwards [self_mem_nhdsWithin] with decay positive
    rw [the_abel_regularized_admittance_is_computed_from_the_actual_matrix_kernel decay 0 positive]
    have nonzero : (decay : Complex) ≠ 0 := Complex.ofReal_ne_zero.mpr positive.ne'
    simp only [Complex.ofReal_zero, mul_zero, add_zero]
    field_simp
  have contradiction := tendsto_nhds_unique (scaled.congr' equality) tendsto_const_nhds
  norm_num at contradiction

theorem the_unregulated_fourier_integrand_is_not_absolutely_integrable :
    ¬Periodic.RegulatedFiniteAt (experiment xSpin).kernel 0 1 := by
  intro finite
  have normFinite := finite.norm
  have constantNorm : (fun lag : Real =>
      ‖(experiment xSpin).kernel lag * Complex.exp (-(0 : Complex) * lag - Complex.I * 1 * lag)‖) =
      (fun _ => (2 : Real)) := by
    funext lag
    rw [the_actual_x_response_kernel_is_nonzero, norm_mul, Complex.norm_exp]
    norm_num
  change Integrable (fun lag : Real =>
    ‖(experiment xSpin).kernel lag * Complex.exp (-(0 : Complex) * lag - Complex.I * 1 * lag)‖)
      (volume.restrict (Ioi 0)) at normFinite
  rw [constantNorm] at normFinite
  have impossible := (integrableOn_const_iff (by finiteness)).mp normFinite
  simp at impossible

theorem a_zero_probe_cannot_determine_the_resonant_admittance :
    (∀ admittance : Complex, Tendsto (fun decay =>
      Retarded.convolution (experiment xSpin).kernel (Periodic.switchedHarmonicForce 0 decay 0) 0)
      (𝓝[>] 0) (𝓝 ((0 : Complex) * admittance))) ∧
      ¬Periodic.AbelLimitAt (experiment xSpin).kernel 0 0 := by
  refine ⟨?_, the_resonant_admittance_has_no_finite_abel_limit 0⟩
  intro admittance
  simp [Retarded.convolution, Periodic.switchedHarmonicForce]

def rotation (angle : Real) : Op :=
  !![(Real.cos angle : Complex), (Real.sin angle : Complex);
    -(Real.sin angle : Complex), (Real.cos angle : Complex)]

theorem the_actual_rotation_is_unitary (angle : Real) :
    star (rotation angle) * rotation angle = 1 ∧ rotation angle * star (rotation angle) = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [-Complex.ofReal_cos, -Complex.ofReal_sin, rotation,
      Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_cast <;> nlinarith [Real.cos_sq_add_sin_sq angle]

theorem the_switched_rotation_solves_the_same_hamiltonian_equation (amplitude time : Real) :
    HasDerivAt (fun elapsed => rotation (amplitude * Real.exp elapsed))
      ((-Complex.I) • ((experiment xSpin).perturbedHamiltonian Real.exp amplitude time *
        rotation (amplitude * Real.exp time))) time := by
  have angle := (Real.hasDerivAt_exp time).const_mul amplitude
  have cosine := angle.cos.ofReal_comp
  have sine := angle.sin.ofReal_comp
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · convert cosine using 1
    norm_num [rotation, QuantumDensity.perturbedHamiltonian, experiment, ySpin,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_mul]
    ring_nf
    simp [Complex.I_sq]
  · convert sine using 1
    norm_num [rotation, QuantumDensity.perturbedHamiltonian, experiment, ySpin,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_mul]
    ring_nf
    simp [Complex.I_sq]
  · convert sine.neg using 1
    norm_num [rotation, QuantumDensity.perturbedHamiltonian, experiment, ySpin,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_mul]
    ring_nf
    simp [Complex.I_sq]
  · convert cosine using 1
    norm_num [rotation, QuantumDensity.perturbedHamiltonian, experiment, ySpin,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_mul]
    ring_nf
    simp [Complex.I_sq]

theorem the_actual_unitary_has_the_same_remote_past_initial_condition (amplitude : Real) :
    Tendsto (fun time => rotation (amplitude * Real.exp time)) atBot (𝓝 1) := by
  have angle : Tendsto (fun time => amplitude * Real.exp time) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul amplitude
  have cosine : Tendsto (fun time => (Real.cos (amplitude * Real.exp time) : Complex)) atBot (𝓝 1) := by
    simpa only [Function.comp_def, Real.cos_zero, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (Real.cos 0)).comp
      ((Real.continuous_cos.tendsto 0).comp angle)
  have sine : Tendsto (fun time => (Real.sin (amplitude * Real.exp time) : Complex)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, Real.sin_zero, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (Real.sin 0)).comp
      ((Real.continuous_sin.tendsto 0).comp angle)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [rotation] using cosine
  · simpa [rotation] using sine
  · simpa [rotation] using sine.neg
  · simpa [rotation] using cosine

def fullDensity (angle : Real) : Op := rotation angle * rho * star (rotation angle)

def fullMeanChange (angle : Real) (observable : Op) : Complex :=
  Matrix.trace (fullDensity angle * observable) - Matrix.trace (rho * observable)

theorem the_finite_amplitude_state_is_normalized (angle : Real) : Matrix.trace (fullDensity angle) = 1 := by
  rw [fullDensity, Matrix.trace_mul_cycle, (the_actual_rotation_is_unitary angle).1, one_mul]
  norm_num [rho, Matrix.trace, Fin.sum_univ_two]

theorem the_finite_amplitude_state_has_actual_positive_expectations (angle : Real) (test : Op) :
    0 ≤ (Matrix.trace (fullDensity angle * star test * test)).re ∧
      (Matrix.trace (fullDensity angle * star test * test)).im = 0 := by
  have cyclic : Matrix.trace (fullDensity angle * star test * test) =
      Matrix.trace (rho * star (test * rotation angle) * (test * rotation angle)) := by
    simp only [fullDensity, star_mul, Matrix.mul_assoc]
    simpa only [Matrix.mul_assoc] using
      Matrix.trace_mul_comm (rotation angle) (rho * (star (rotation angle) * (star test * test)))
  rw [cyclic]
  exact the_initial_state_has_actual_positive_expectations _

theorem the_full_x_mean_is_the_actual_nonlinear_sine (angle : Real) :
    fullMeanChange angle xSpin = -(Real.sin (2 * angle) : Complex) := by
  norm_num [-Complex.ofReal_cos, -Complex.ofReal_sin, fullMeanChange, fullDensity, rotation, rho, xSpin, Matrix.star_apply,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.trace, Fin.sum_univ_two, Real.sin_two_mul]
  ring

theorem the_full_z_mean_has_a_nonzero_second_order_change (angle : Real) :
    fullMeanChange angle zSpin = (Real.cos (2 * angle) : Complex) - 1 := by
  have identity : (Real.cos angle : Complex) ^ 2 + (Real.sin angle : Complex) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq angle
  norm_num [-Complex.ofReal_cos, -Complex.ofReal_sin, fullMeanChange, fullDensity, rotation, rho, zSpin, Matrix.star_apply,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.trace, Fin.sum_univ_two, Real.cos_two_mul]
  linear_combination -identity

theorem a_positive_finite_amplitude_does_not_equal_its_first_order_prediction
    (amplitude : Real) (positive : 0 < amplitude) :
    fullMeanChange amplitude xSpin ≠ (amplitude : Complex) * (experiment xSpin).meanVariation Real.exp 0 := by
  intro equality
  rw [the_full_x_mean_is_the_actual_nonlinear_sine,
    the_switched_real_force_has_a_computed_nonzero_first_order_mean] at equality
  have realEquality := congrArg Complex.re equality
  norm_num [-Complex.ofReal_sin] at realEquality
  linarith [Real.sin_lt (show 0 < 2 * amplitude by positivity)]

theorem arbitrarily_small_finite_drives_still_retain_a_nonlinear_correction
    (epsilon : Real) (positive : 0 < epsilon) :
    ∃ amplitude, 0 < amplitude ∧ amplitude < epsilon ∧
      fullMeanChange amplitude xSpin ≠ (amplitude : Complex) * (experiment xSpin).meanVariation Real.exp 0 :=
  ⟨epsilon / 2, by positivity, by linarith,
    a_positive_finite_amplitude_does_not_equal_its_first_order_prediction (epsilon / 2) (by positivity)⟩

def positivityProbe (amplitude : Real) : Op := !![(amplitude : Complex), 1; 0, 0]

theorem the_normalized_first_order_truncation_has_a_negative_quadratic_expectation
    (amplitude : Real) (nonzero : amplitude ≠ 0) :
    Matrix.trace ((experiment xSpin).truncatedDensity Real.exp amplitude 0) = 1 ∧
      (Matrix.trace ((experiment xSpin).truncatedDensity Real.exp amplitude 0 *
        star (positivityProbe amplitude) * positivityProbe amplitude)).re < 0 := by
  have source := the_source_commutator_is_computed
  constructor
  · norm_num [QuantumDensity.truncatedDensity, experiment, integral_exp_Iic, source,
      rho, xSpin, Matrix.trace, Fin.sum_univ_two]
  · norm_num [QuantumDensity.truncatedDensity, experiment, integral_exp_Iic, source,
      rho, xSpin, positivityProbe, Matrix.star_apply, Matrix.mul_apply, Matrix.trace,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
    nlinarith [sq_pos_of_ne_zero nonzero]

theorem successive_rotations_have_the_actual_composed_angle (left right : Real) :
    rotation left * rotation right = rotation (left + right) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [-Complex.ofReal_cos, -Complex.ofReal_sin, rotation, Matrix.mul_apply,
      Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

def unreadZMeasurement (state : Op) : Op :=
  rho * state * rho + (1 - rho) * state * (1 - rho)

def secondEvolution (angle : Real) (state : Op) : Op := rotation angle * state * star (rotation angle)

theorem the_unobserved_two_step_state_has_twice_the_angle (angle : Real) :
    secondEvolution angle (fullDensity angle) = fullDensity (2 * angle) := by
  calc
    _ = (rotation angle * rotation angle) * rho * star (rotation angle * rotation angle) := by
      simp only [secondEvolution, fullDensity, star_mul, Matrix.mul_assoc]
    _ = _ := by rw [successive_rotations_have_the_actual_composed_angle, ← two_mul]; rfl

theorem the_intermediate_projective_measurement_has_a_computed_mixed_state :
    unreadZMeasurement (fullDensity (Real.pi / 4)) = (1 / 2 : Complex) • (1 : Op) := by
  have cosineSquare : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four]
    norm_num [div_pow, Real.sq_sqrt]
  have sineEqualsCosine : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [-Complex.ofReal_cos, -Complex.ofReal_sin, -Real.cos_pi_div_four, -Real.sin_pi_div_four,
      unreadZMeasurement, fullDensity,
      rotation, rho, Matrix.star_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, sineEqualsCosine] <;>
    norm_cast
  all_goals
    rw [show Real.cos (Real.pi / 4) * Real.cos (Real.pi / 4) = (1 / 2 : Real) by nlinarith [cosineSquare]]
    norm_num

theorem the_midpoint_measurement_preserves_normalization :
    Matrix.trace (unreadZMeasurement (fullDensity (Real.pi / 4))) = 1 := by
  rw [the_intermediate_projective_measurement_has_a_computed_mixed_state]
  norm_num [Matrix.trace, Fin.sum_univ_two]

/-- A finite quantum diagnostic of the p. 574 observation distinction.
It does not assert that a macroscopic weak readout has this disturbance. -/
theorem fresh_preparation_and_intermediate_measurement_have_different_later_means :
    Matrix.trace (secondEvolution (Real.pi / 4) (fullDensity (Real.pi / 4)) * zSpin) = -1 ∧
      Matrix.trace (secondEvolution (Real.pi / 4)
        (unreadZMeasurement (fullDensity (Real.pi / 4))) * zSpin) = 0 := by
  constructor
  · rw [the_unobserved_two_step_state_has_twice_the_angle]
    have mean := the_full_z_mean_has_a_nonzero_second_order_change (2 * (Real.pi / 4))
    have angle : 2 * (2 * (Real.pi / 4)) = Real.pi := by ring
    rw [angle, Real.cos_pi] at mean
    norm_num [fullMeanChange, rho, zSpin, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] at mean ⊢
    linear_combination mean
  · rw [the_intermediate_projective_measurement_has_a_computed_mixed_state]
    have unchanged : secondEvolution (Real.pi / 4) ((1 / 2 : Complex) • (1 : Op)) =
        (1 / 2 : Complex) • (1 : Op) := by
      simp only [secondEvolution, mul_smul_comm, mul_one, smul_mul_assoc,
        (the_actual_rotation_is_unitary (Real.pi / 4)).2]
    rw [unchanged]
    norm_num [zSpin, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- An ordinary point-supported function is not the source's unit pulse
measure: its Lebesgue pulse area is zero. -/
def pointForce : Real -> Real := ({0} : Set Real).indicator (fun _ => 1)

theorem a_nonzero_point_force_is_not_a_unit_impulse_response :
    pointForce 0 = 1 ∧ (experiment xSpin).kernel 0 = -2 ∧
      ∀ time, (experiment xSpin).meanVariation pointForce time = 0 := by
  refine ⟨by simp [pointForce], the_actual_x_response_kernel_is_nonzero 0, ?_⟩
  intro time
  have area : (∫ source in Iic time, pointForce source) = 0 := by
    change (∫ source in Iic time, ({0} : Set Real).indicator (fun _ => (1 : Real)) source) = 0
    rw [integral_indicator (measurableSet_singleton (0 : Real))]
    simp
  simp [QuantumDensity.meanVariation, experiment, area, Matrix.traceLinearMap_apply]

theorem the_x_observable_is_hermitian : star xSpin = xSpin := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xSpin, Matrix.star_apply]

theorem the_kernel_reality_trace_domain_is_actually_finite : (experiment xSpin).KernelRealityDomainAt := by
  intro lag _nonnegative
  exact ⟨(hasSum_fintype _).summable, (hasSum_fintype _).summable, (hasSum_fintype _).summable⟩

theorem the_stationary_model_realizes_the_retarded_first_order_quantum_problem :
    (experiment xSpin).PhysicalAt ∧ (experiment xSpin).NaturalMotionAt ∧
      (experiment xSpin).RetardedBoundaryAt Real.exp ∧
      (∀ time, (experiment xSpin).LinearizedEquationAt Real.exp time ∧
        (experiment xSpin).DensityCalculationAt Real.exp time) ∧
      (experiment xSpin).meanVariation Real.exp 0 = -2 := by
  refine ⟨the_matrix_response_has_a_normalized_stationary_physical_state xSpin the_x_observable_is_hermitian,
    the_stationary_unperturbed_motion_has_the_actual_zero_hamiltonian xSpin,
    the_stationary_model_has_an_actual_retarded_density_boundary xSpin, ?_, ?_⟩
  · intro time
    exact ⟨the_switched_density_obeys_the_actual_first_order_operator_equation xSpin time,
      the_admitted_weak_density_solution_uses_the_actual_past_integral xSpin Real.exp time (integrableOn_exp_Iic time)⟩
  · rw [the_switched_real_force_has_a_computed_nonzero_first_order_mean]
    norm_num

/-- A different stationary preparation solves the zero-coupling equation.
Its trace-zero variation transfers population between the two levels. -/
def unretardedProbabilityShift : QuantumDensity Op :=
  { experiment zSpin with coupling := 0, firstOrderDensity := fun _ _ => -zSpin }

theorem the_population_shift_has_a_physical_stationary_background :
    unretardedProbabilityShift.PhysicalAt ∧ unretardedProbabilityShift.NaturalMotionAt := by
  have hermitian : star zSpin = zSpin := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [zSpin, Matrix.star_apply]
  rcases the_matrix_response_has_a_normalized_stationary_physical_state zSpin hermitian with
    ⟨hbar, hamiltonian, _coupling, equilibrium, observable, normalized, stationary,
      densityDomain, observableDomain, identityDomain, squareDomain, positive, meanDomain⟩
  refine ⟨⟨hbar, hamiltonian, ?_, equilibrium, observable, normalized, stationary,
    densityDomain, observableDomain, identityDomain, squareDomain, positive, meanDomain⟩,
    the_stationary_unperturbed_motion_has_the_actual_zero_hamiltonian zSpin⟩
  simp [unretardedProbabilityShift]

theorem the_population_shift_has_zero_trace_and_nonzero_mean (force : Real → Real) (time : Real) :
    unretardedProbabilityShift.trace (unretardedProbabilityShift.firstOrderDensity force time) = 0 ∧
      unretardedProbabilityShift.meanVariation force time = -2 := by
  norm_num [unretardedProbabilityShift, experiment, QuantumDensity.meanVariation, zSpin,
    Matrix.traceLinearMap_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

theorem the_homogeneous_population_shift_solves_the_linearized_density_equation
    (force : Real → Real) (time : Real) : unretardedProbabilityShift.LinearizedEquationAt force time := by
  intro test _admitted
  simpa [QuantumDensity.linearizedGenerator, QuantumDensity.commutator, unretardedProbabilityShift,
    experiment] using hasDerivAt_const time (Matrix.trace (-zSpin * test))

theorem the_shifted_population_is_the_actual_probability_mixture
    (force : Real → Real) (amplitude time : Real) :
    unretardedProbabilityShift.truncatedDensity force amplitude time =
      !![((1 - amplitude : Real) : Complex), 0; 0, (amplitude : Complex)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QuantumDensity.truncatedDensity, unretardedProbabilityShift, experiment, rho, zSpin,
      smul_eq_mul, sub_eq_add_neg]

theorem the_stationary_population_mixture_is_normalized_and_positive
    (force : Real → Real) (amplitude time : Real) (lower : 0 ≤ amplitude) (upper : amplitude ≤ 1) :
    Matrix.trace (unretardedProbabilityShift.truncatedDensity force amplitude time) = 1 ∧
      ∀ test : Op, 0 ≤ (Matrix.trace (unretardedProbabilityShift.truncatedDensity force amplitude time * star test * test)).re ∧
        (Matrix.trace (unretardedProbabilityShift.truncatedDensity force amplitude time * star test * test)).im = 0 := by
  rw [the_shifted_population_is_the_actual_probability_mixture]
  constructor
  · norm_num [Matrix.trace, Fin.sum_univ_two]
  · intro test
    norm_num [Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.star_apply, Complex.mul_re, Complex.mul_im, Complex.star_def]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr upper) (sq_nonneg (test 0 0).re),
        mul_nonneg (sub_nonneg.mpr upper) (sq_nonneg (test 0 0).im),
        mul_nonneg (sub_nonneg.mpr upper) (sq_nonneg (test 1 0).re),
        mul_nonneg (sub_nonneg.mpr upper) (sq_nonneg (test 1 0).im),
        mul_nonneg lower (sq_nonneg (test 0 1).re), mul_nonneg lower (sq_nonneg (test 0 1).im),
        mul_nonneg lower (sq_nonneg (test 1 1).re), mul_nonneg lower (sq_nonneg (test 1 1).im)]
    · ring

theorem the_stationary_mixture_solves_the_exact_weak_density_equation
    (force : Real → Real) (amplitude time : Real) (test : Op) :
    HasDerivAt (fun elapsed => unretardedProbabilityShift.trace
      (unretardedProbabilityShift.truncatedDensity force amplitude elapsed * test))
      ((1 / (Complex.I * (unretardedProbabilityShift.hbar : Complex))) *
        unretardedProbabilityShift.trace (QuantumDensity.commutator
          (unretardedProbabilityShift.perturbedHamiltonian force amplitude time)
          (unretardedProbabilityShift.truncatedDensity force amplitude time) * test)) time := by
  simpa [QuantumDensity.perturbedHamiltonian, QuantumDensity.truncatedDensity,
    QuantumDensity.commutator, unretardedProbabilityShift, experiment] using
    hasDerivAt_const time (Matrix.trace ((rho + (amplitude : Complex) • -zSpin) * test))

theorem the_normalized_homogeneous_solution_does_not_have_the_retarded_preparation :
    ¬unretardedProbabilityShift.RetardedBoundaryAt Real.exp := by
  intro boundary
  have limit := boundary.2 zSpin (every_matrix_trace_and_test_is_in_the_actual_finite_domain zSpin zSpin).2
  change Tendsto (fun time => unretardedProbabilityShift.meanVariation Real.exp time) atBot (𝓝 0) at limit
  simp_rw [(the_population_shift_has_zero_trace_and_nonzero_mean Real.exp _).2] at limit
  have impossible : (-2 : Complex) = 0 := tendsto_nhds_unique tendsto_const_nhds limit
  norm_num at impossible

end TwoLevelControls



namespace FiniteEnergyBasis

open ThermalTransitionSpectrum QuantumDensity

set_option backward.isDefEq.respectTransparency false

variable {State : Type} [Fintype State] [DecidableEq State]

local instance : MeasurableSpace State := ⊤

abbrev ensemble (energy : State → Real) (inverseTemperature : Real) : CanonicalEnsemble where
  State := State
  stateMeasurable := ⊤
  stateMeasure := Measure.count
  energy := energy
  inverseTemperature := inverseTemperature

def thermalDensity (energy : State → Real) (inverseTemperature : Real) : Matrix State State Complex :=
  Matrix.diagonal (fun state => ((ensemble energy inverseTemperature).density state : Complex))

def evolution (energy : State → Real) (hbar time : Real) : Matrix State State Complex :=
  Matrix.diagonal (fun state => Complex.exp (-Complex.I * ((energy state * time / hbar : Real) : Complex)))

def data (energy : State → Real) (inverseTemperature hbar : Real)
    (coupling observable : Matrix State State Complex) : QuantumDensity (Matrix State State Complex) where
  hbar := hbar
  hamiltonian := Matrix.diagonal (fun state => (energy state : Complex))
  coupling := coupling
  equilibrium := thermalDensity energy inverseTemperature
  observable := observable
  evolution := evolution energy hbar
  firstOrderDensity := fun force time row column =>
    -(1 / (Complex.I * (hbar : Complex))) * ∫ source in Iic time,
      (evolution energy hbar (time - source) *
        (coupling * thermalDensity energy inverseTemperature - thermalDensity energy inverseTemperature * coupling) *
        evolution energy hbar (-(time - source))) row column * (force source : Complex)
  trace := Matrix.traceLinearMap State Complex Complex
  traceDefinedAt := fun operator => Summable (fun state => operator state state)
  cyclicAdmissible := fun left right =>
    Summable (fun state => (left * right) state state) ∧ Summable (fun state => (right * left) state state)
  testAdmissible := fun test => Summable (fun states : State × State => test states.1 states.2)
  evolutionProbeAdmissible := fun test => Summable (fun states : State × State => test states.1 states.2)

def family (energy : State → Real) (inverseTemperature : Real)
    (coupling observable : Matrix State State Complex) : SpectralFamily (State × State) where
  ensemble := ensemble energy inverseTemperature
  firstOperator := coupling
  secondOperator := observable
  Transition := fun _ => Unit
  transitionMeasurable := fun _ => ⊤
  transitionMeasure := fun _ => Measure.dirac ()
  initial := fun states _ => states.1
  final := fun states _ => states.2

def basis (energy : State → Real) (inverseTemperature : Real) :
    EnergyBasis (Matrix State State Complex) (ensemble energy inverseTemperature) where
  coefficients := LinearMap.id
  traceProductAdmissible := fun left right =>
    Summable (fun states : State × State => left states.1 states.2 * right states.2 states.1)

theorem the_energy_coefficients_are_the_actual_matrix_entries
    (energy : State → Real) (inverseTemperature : Real) (operator : Matrix State State Complex)
    (initial final : State) :
    (basis energy inverseTemperature).coefficients operator initial final = operator initial final := rfl

theorem the_matrix_coefficients_are_an_actual_orthonormal_representation
    (energy : State → Real) (inverseTemperature : Real) : (basis energy inverseTemperature).OrthonormalAt := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro left right equality
    exact equality
  · intro initial final
    have coefficients := the_energy_coefficients_are_the_actual_matrix_entries energy inverseTemperature
      (1 : Matrix State State Complex) initial final
    rw [coefficients]
    by_cases same : initial = final <;> simp [Matrix.one_apply, same]
  · intro operator initial final
    rfl

omit [DecidableEq State] in
theorem the_finite_thermal_ensemble_has_a_positive_partition
    [Nonempty State] (energy : State → Real) (inverseTemperature : Real) :
    (ensemble energy inverseTemperature).Normalizable := by
  refine ⟨?_, ?_⟩
  · exact integrable_count_iff.mpr (hasSum_fintype _).summable
  · change 0 < ∫ state : State, Real.exp (-inverseTemperature * energy state) ∂Measure.count
    rw [integral_count]
    exact Finset.sum_pos (fun state _ => Real.exp_pos _) Finset.univ_nonempty

theorem actual_matrix_multiplication_has_the_selected_energy_and_population_actions
    (energy : State → Real) (inverseTemperature hbar : Real)
    (coupling observable : Matrix State State Complex) :
    (basis energy inverseTemperature).HamiltonianActionAt (data energy inverseTemperature hbar coupling observable) ∧
      (basis energy inverseTemperature).CanonicalDensityActionAt (data energy inverseTemperature hbar coupling observable) := by
  constructor
  · intro operator initial final
    exact ⟨Matrix.diagonal_mul _ _ _ _, Matrix.mul_diagonal _ _ _ _⟩
  · intro operator initial final
    exact ⟨Matrix.diagonal_mul _ _ _ _, Matrix.mul_diagonal _ _ _ _⟩

theorem the_actual_diagonal_propagator_has_the_energy_basis_action
    (energy : State → Real) (inverseTemperature hbar : Real)
    (coupling observable : Matrix State State Complex) :
    (basis energy inverseTemperature).EvolutionActionAt (data energy inverseTemperature hbar coupling observable) := by
  intro time operator initial final
  exact ⟨Matrix.diagonal_mul _ _ _ _, Matrix.mul_diagonal _ _ _ _⟩

theorem actual_finite_matrix_traces_have_the_required_double_sum
    (energy : State → Real) (inverseTemperature hbar : Real)
    (coupling observable : Matrix State State Complex) :
    (basis energy inverseTemperature).TraceProductRuleAt (data energy inverseTemperature hbar coupling observable) := by
  intro left right _admissible
  refine ⟨(hasSum_fintype _).summable, Integrable.of_finite, ?_⟩
  change Matrix.trace (left * right) = ∫ states : State × State,
    left states.1 states.2 * right states.2 states.1 ∂(Measure.count.prod Measure.count)
  rw [integral_prod _ Integrable.of_finite, integral_count]
  simp_rw [integral_count]
  rfl

theorem the_finite_operator_system_has_one_faithful_canonical_spectral_family
    [Nonempty State] (energy : State → Real) (inverseTemperature hbar : Real)
    (coupling observable : Matrix State State Complex) :
    EnergyBasis.RepresentsOperatorsAt (family energy inverseTemperature coupling observable)
      (basis energy inverseTemperature) (data energy inverseTemperature hbar coupling observable) := by
  refine ⟨the_matrix_coefficients_are_an_actual_orthonormal_representation energy inverseTemperature,
    the_finite_thermal_ensemble_has_a_positive_partition energy inverseTemperature,
    (actual_matrix_multiplication_has_the_selected_energy_and_population_actions energy inverseTemperature hbar coupling observable).1,
    (actual_matrix_multiplication_has_the_selected_energy_and_population_actions energy inverseTemperature hbar coupling observable).2,
    the_actual_diagonal_propagator_has_the_energy_basis_action energy inverseTemperature hbar coupling observable,
    actual_finite_matrix_traces_have_the_required_double_sum energy inverseTemperature hbar coupling observable,
    ?_, rfl, rfl⟩
  intro time
  exact ⟨(hasSum_fintype _).summable, (hasSum_fintype _).summable⟩

theorem the_common_representation_derives_the_actual_finite_matrix_response
    [Nonempty State] (energy : State → Real) (inverseTemperature hbar time : Real)
    (coupling observable : Matrix State State Complex) :
    (data energy inverseTemperature hbar coupling observable).kernel time =
      EnergyBasis.responseKernel (family energy inverseTemperature coupling observable) hbar time :=
  EnergyBasis.the_canonical_energy_representation_derives_the_operator_response_kernel
    _ (basis energy inverseTemperature) _
      (the_finite_operator_system_has_one_faithful_canonical_spectral_family energy inverseTemperature hbar coupling observable) time

omit [Fintype State] in
theorem the_diagonal_evolution_starts_at_the_identity (energy : State → Real) (hbar : Real) :
    evolution energy hbar 0 = 1 := by
  simp [evolution]

theorem the_diagonal_evolution_has_the_group_composition
    (energy : State → Real) (hbar left right : Real) :
    evolution energy hbar (left + right) = evolution energy hbar left * evolution energy hbar right := by
  simp only [evolution, Matrix.diagonal_mul_diagonal]
  congr 1
  funext state
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem the_diagonal_evolution_has_the_actual_unitary_inverse
    (energy : State → Real) (hbar time : Real) :
    evolution energy hbar (-time) * evolution energy hbar time = 1 ∧
      evolution energy hbar time * evolution energy hbar (-time) = 1 ∧
      star (evolution energy hbar time) = evolution energy hbar (-time) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← the_diagonal_evolution_has_the_group_composition, neg_add_cancel,
      the_diagonal_evolution_starts_at_the_identity]
  · rw [← the_diagonal_evolution_has_the_group_composition, add_neg_cancel,
      the_diagonal_evolution_starts_at_the_identity]
  · ext row column
    by_cases same : row = column
    · subst column
      simp [evolution, Matrix.star_apply, ← Complex.exp_conj]
      congr 1
      ring
    · simp [evolution, Matrix.star_apply, same, Ne.symm same]

theorem the_actual_finite_evolution_obeys_its_weak_hamiltonian_equation
    (energy : State → Real) (inverseTemperature hbar : Real)
    (coupling observable : Matrix State State Complex) :
    (data energy inverseTemperature hbar coupling observable).EvolutionGeneratorAt := by
  intro test _admitted time
  refine ⟨(hasSum_fintype _).summable, (hasSum_fintype _).summable, ?_⟩
  have term (state : State) :
      HasDerivAt (fun elapsed : Real =>
        Complex.exp (-Complex.I * ((energy state * elapsed / hbar : Real) : Complex)) * test state state)
        (-(Complex.I / (hbar : Complex)) *
          ((energy state : Complex) * Complex.exp (-Complex.I * ((energy state * time / hbar : Real) : Complex)) *
            test state state)) time := by
    have exponent := (((hasDerivAt_id time).const_mul (energy state)).div_const hbar).ofReal_comp.const_mul (-Complex.I)
    have differentiated := exponent.cexp.mul_const (test state state)
    simp only [id_eq, mul_one] at differentiated
    convert differentiated using 1
    push_cast
    ring
  have sum := HasDerivAt.fun_sum (fun state (_ : state ∈ Finset.univ) => term state)
  simpa only [data, Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag, evolution,
    Matrix.diagonal_mul, Finset.mul_sum, mul_assoc] using sum

theorem the_finite_energy_evolution_has_separating_probes
    (energy : State → Real) (inverseTemperature hbar : Real)
    (coupling observable : Matrix State State Complex) :
    (data energy inverseTemperature hbar coupling observable).EvolutionProbesSeparateAt := by
  intro left right paired
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro test
  exact paired test (hasSum_fintype _).summable

theorem the_finite_energy_evolution_has_the_actual_declared_generator
    (energy : State → Real) (inverseTemperature hbar : Real)
    (coupling observable : Matrix State State Complex) :
    (data energy inverseTemperature hbar coupling observable).NaturalMotionAt := by
  refine ⟨the_diagonal_evolution_starts_at_the_identity energy hbar,
    the_diagonal_evolution_has_the_group_composition energy hbar,
    the_diagonal_evolution_has_the_actual_unitary_inverse energy hbar, ?_,
    the_actual_finite_evolution_obeys_its_weak_hamiltonian_equation energy inverseTemperature hbar coupling observable,
    the_finite_energy_evolution_has_separating_probes energy inverseTemperature hbar coupling observable⟩
  intro time
  simp only [data, evolution, thermalDensity, Matrix.diagonal_mul_diagonal, mul_comm]

theorem the_thermal_quadratic_expectation_is_a_sum_of_positive_matrix_weights
    (energy : State → Real) (inverseTemperature : Real) (test : Matrix State State Complex) :
    Matrix.trace (thermalDensity energy inverseTemperature * star test * test) =
      ((∑ initial, ∑ final, (ensemble energy inverseTemperature).density initial *
        Complex.normSq (test final initial) : Real) : Complex) := by
  change (∑ initial, ∑ final, (thermalDensity energy inverseTemperature * star test) initial final *
    test final initial) = _
  simp only [thermalDensity, Matrix.diagonal_mul, Matrix.star_apply, mul_assoc]
  have product (value : Complex) : star value * value = (Complex.normSq value : Complex) := by
    rw [mul_comm]
    exact Complex.mul_conj value
  simp_rw [product]
  push_cast
  rfl

theorem the_thermal_state_is_trace_normalized
    [Nonempty State] (energy : State → Real) (inverseTemperature : Real) :
    Matrix.trace (thermalDensity energy inverseTemperature) = 1 := by
  have normalized := (ensemble energy inverseTemperature).normalized_density_integrates_to_one
    (the_finite_thermal_ensemble_has_a_positive_partition energy inverseTemperature)
  change (∫ state : State, (ensemble energy inverseTemperature).density state ∂Measure.count) = 1 at normalized
  rw [integral_count] at normalized
  simp only [thermalDensity, Matrix.trace_diagonal, ← Complex.ofReal_sum, normalized, Complex.ofReal_one]

theorem the_thermal_state_has_positive_real_expectations
    [Nonempty State] (energy : State → Real) (inverseTemperature : Real) (test : Matrix State State Complex) :
    0 ≤ (Matrix.trace (thermalDensity energy inverseTemperature * star test * test)).re ∧
      (Matrix.trace (thermalDensity energy inverseTemperature * star test * test)).im = 0 := by
  rw [the_thermal_quadratic_expectation_is_a_sum_of_positive_matrix_weights]
  constructor
  · apply Finset.sum_nonneg
    intro initial _
    apply Finset.sum_nonneg
    intro final _
    exact mul_nonneg ((ensemble energy inverseTemperature).canonical_density_positive
      (the_finite_thermal_ensemble_has_a_positive_partition energy inverseTemperature) initial).le
      (Complex.normSq_nonneg _)
  · rfl

theorem the_same_thermal_operator_model_has_the_required_physical_state
    [Nonempty State] (energy : State → Real) (inverseTemperature hbar : Real)
    (coupling observable : Matrix State State Complex) (positiveHbar : 0 < hbar)
    (couplingHermitian : star coupling = coupling) (observableHermitian : star observable = observable) :
    (data energy inverseTemperature hbar coupling observable).PhysicalAt := by
  refine ⟨positiveHbar, ?_, couplingHermitian, ?_, observableHermitian,
    the_thermal_state_is_trace_normalized energy inverseTemperature, ?_,
    (hasSum_fintype _).summable, (hasSum_fintype _).summable, (hasSum_fintype _).summable,
    (hasSum_fintype _).summable, ?_, (hasSum_fintype _).summable⟩
  · ext row column
    by_cases same : row = column <;>
      simp [data, Matrix.star_apply, same, Ne.symm]
  · ext row column
    by_cases same : row = column <;>
      simp [data, thermalDensity, Matrix.star_apply, same, Ne.symm]
  · simp [QuantumDensity.commutator, data, thermalDensity, Matrix.diagonal_mul_diagonal, mul_comm]
  · intro test _domain
    exact the_thermal_state_has_positive_real_expectations energy inverseTemperature test

end FiniteEnergyBasis

namespace TwoLevelControls

set_option backward.isDefEq.respectTransparency false

def traceOnlyEvolution : QuantumDensity Op :=
  { experiment xSpin with hamiltonian := zSpin, evolutionProbeAdmissible := fun test => test = 1 }

theorem the_trace_only_candidate_retains_a_normalized_stationary_physical_state :
    traceOnlyEvolution.PhysicalAt := by
  rcases the_matrix_response_has_a_normalized_stationary_physical_state xSpin the_x_observable_is_hermitian with
    ⟨positive, _hamiltonian, coupling, equilibrium, observable, normalized, _stationary,
      densityDomain, observableDomain, identityDomain, squareDomain, quadratic, meanDomain⟩
  refine ⟨positive, ?_, coupling, equilibrium, observable, normalized, ?_, densityDomain,
    observableDomain, identityDomain, squareDomain, quadratic, meanDomain⟩
  · ext row column
    fin_cases row <;> fin_cases column <;> norm_num [traceOnlyEvolution, zSpin, Matrix.star_apply]
  · ext row column
    fin_cases row <;> fin_cases column <;>
      norm_num [traceOnlyEvolution, experiment, QuantumDensity.commutator, zSpin, rho,
        Matrix.mul_apply, Fin.sum_univ_two]

theorem the_identity_probe_misses_a_nonzero_hamiltonian : traceOnlyEvolution.EvolutionGeneratorAt := by
  intro test admitted time
  change test = 1 at admitted
  subst test
  refine ⟨(hasSum_fintype _).summable, (hasSum_fintype _).summable, ?_⟩
  simpa [traceOnlyEvolution, experiment, zSpin, Matrix.traceLinearMap_apply, Matrix.trace,
    Fin.sum_univ_two] using hasDerivAt_const time (2 : Complex)

theorem the_identity_is_not_a_separating_evolution_probe : ¬traceOnlyEvolution.EvolutionProbesSeparateAt := by
  intro separation
  have equality := separation zSpin 0 (by
    intro test admitted
    change test = 1 at admitted
    subst test
    norm_num [traceOnlyEvolution, experiment, zSpin, Matrix.traceLinearMap_apply, Matrix.trace, Fin.sum_univ_two])
  have entry := congrFun (congrFun equality 0) 0
  norm_num [zSpin] at entry

theorem trace_only_evolution_cannot_certify_the_declared_hamiltonian : ¬traceOnlyEvolution.NaturalMotionAt := by
  intro natural
  exact the_identity_is_not_a_separating_evolution_probe natural.2.2.2.2.2

end TwoLevelControls

namespace InfiniteDiagonalDomains

def canonicalPopulation (level : Nat) : Complex := (1 / 2 : Complex) ^ (level + 1)

def evolution (time : Real) (level : Nat) : Complex :=
  Complex.exp (-Complex.I * ((level : Real) + 1) * time)

def probe (selected : Nat) (level : Nat) : Complex := if level = selected then 1 else 0

theorem the_infinite_population_is_normalized : HasSum canonicalPopulation (1 : Complex) := by
  have geometric := hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : Complex)‖ < 1)
  convert geometric.mul_right (1 / 2 : Complex) using 1
  norm_num

theorem every_population_is_strictly_positive (level : Nat) :
    0 < (canonicalPopulation level).re ∧ (canonicalPopulation level).im = 0 := by
  have cast : canonicalPopulation level = (((1 / 2 : Real) ^ (level + 1)) : Complex) := by
    simp [canonicalPopulation]
  rw [cast, ← Complex.ofReal_pow]
  exact ⟨pow_pos (by norm_num) _, rfl⟩

theorem the_population_is_the_gibbs_weight_for_the_same_energy (level : Nat) :
    canonicalPopulation level = (Real.exp (-Real.log 2 * ((level : Real) + 1)) : Complex) := by
  have exponent : -Real.log 2 * ((level : Real) + 1) = ((level + 1 : Nat) : Real) * (-Real.log 2) := by
    push_cast
    ring
  rw [exponent, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 2)]
  simp [canonicalPopulation]

theorem each_evolution_entry_has_unit_norm (time : Real) (level : Nat) : ‖evolution time level‖ = 1 := by
  simp [evolution, Complex.norm_exp]

theorem the_unweighted_evolution_is_not_trace_summable (time : Real) : ¬Summable (evolution time) := by
  intro finite
  have zero := finite.tendsto_atTop_zero.norm
  simp_rw [each_evolution_entry_has_unit_norm, norm_zero] at zero
  have impossible : (1 : Real) = 0 := tendsto_nhds_unique tendsto_const_nhds zero
  norm_num at impossible

theorem a_rank_one_probe_has_an_actual_finite_evolution_trace (time : Real) (selected : Nat) :
    HasSum (fun level => evolution time level * probe selected level) (evolution time selected) := by
  convert hasSum_ite_eq selected (evolution time selected) using 1
  funext level
  by_cases same : level = selected <;> simp [probe, same]

theorem rank_one_diagonal_probes_recover_each_actual_coefficient (operator : Nat → Complex) (selected : Nat) :
    (∑' level, operator level * probe selected level) = operator selected := by
  have finite : HasSum (fun level => operator level * probe selected level) (operator selected) := by
    convert hasSum_ite_eq selected (operator selected) using 1
    funext level
    by_cases same : level = selected <;> simp [probe, same]
  exact finite.tsum_eq

theorem the_finite_probes_separate_diagonal_operators
    (left right : Nat → Complex)
    (paired : ∀ selected, (∑' level, left level * probe selected level) =
      ∑' level, right level * probe selected level) : left = right := by
  funext selected
  simpa only [rank_one_diagonal_probes_recover_each_actual_coefficient] using paired selected

theorem density_normalization_does_not_make_the_propagator_trace_class :
    HasSum (fun level => canonicalPopulation level * 1) (1 : Complex) ∧
      ¬Summable (fun level => evolution 0 level * 1) := by
  simpa only [mul_one] using
    And.intro the_infinite_population_is_normalized (the_unweighted_evolution_is_not_trace_summable 0)

end InfiniteDiagonalDomains

namespace FiniteEnergyBasis

set_option backward.isDefEq.respectTransparency false

open ThermalTransitionSpectrum QuantumDensity

variable {State : Type} [Fintype State] [DecidableEq State]

local instance : MeasurableSpace State := ⊤

omit [DecidableEq State] in
theorem the_actual_state_pair_integral_is_the_finite_double_sum (integrand : State × State → Complex) :
    (∫ states, integrand states ∂(Measure.count.prod Measure.count)) =
      ∑ initial, ∑ final, integrand (initial, final) := by
  rw [integral_prod _ Integrable.of_finite, integral_count]
  simp_rw [integral_count]

omit [DecidableEq State] in
theorem the_actual_finite_canonical_correlation_has_its_differentiated_state_sum
    (energy : State → Real) (inverseTemperature hbar time : Real)
    (coupling observable : Matrix State State Complex) :
    EnergyBasis.CanonicalDifferentiationAt (family energy inverseTemperature coupling observable) hbar time := by
  let spectral := family energy inverseTemperature coupling observable
  have term (initial final : State) :
      HasDerivAt (fun elapsed => EnergyBasis.canonicalTimeIntegrand spectral hbar elapsed (initial, final))
        ((Complex.I * (spectral.pairEnergyGap (initial, final) : Complex) / (hbar : Complex)) *
          EnergyBasis.canonicalTimeIntegrand spectral hbar time (initial, final)) time := by
    have exponent := (((hasDerivAt_id time).const_mul (spectral.pairEnergyGap (initial, final))).div_const hbar).ofReal_comp.const_mul Complex.I
    have differentiated := exponent.cexp.mul_const (spectral.canonicalResponsePairIntegrand (initial, final))
    simp only [id_eq, mul_one] at differentiated
    convert differentiated using 1
    dsimp only [EnergyBasis.canonicalTimeIntegrand, EnergyBasis.phase]
    push_cast
    ring
  have sum := HasDerivAt.fun_sum (fun initial (_ : initial ∈ Finset.univ) =>
    HasDerivAt.fun_sum (fun final (_ : final ∈ Finset.univ) => term initial final))
  change HasDerivAt (fun elapsed => ∫ states : State × State,
      EnergyBasis.canonicalTimeIntegrand spectral hbar elapsed states ∂(Measure.count.prod Measure.count))
    (∫ states : State × State, (Complex.I * (spectral.pairEnergyGap states : Complex) / (hbar : Complex)) *
      EnergyBasis.canonicalTimeIntegrand spectral hbar time states ∂(Measure.count.prod Measure.count)) time
  simpa only [the_actual_state_pair_integral_is_the_finite_double_sum] using sum

theorem the_same_finite_operator_response_is_the_negative_canonical_time_derivative
    [Nonempty State] (energy : State → Real) (inverseTemperature hbar time : Real)
    (coupling observable : Matrix State State Complex) :
    HasDerivAt (EnergyBasis.canonicalTimeCorrelation (family energy inverseTemperature coupling observable) hbar)
      (-(data energy inverseTemperature hbar coupling observable).kernel time) time :=
  EnergyBasis.the_canonical_time_derivative_is_the_negative_operator_response
    (family energy inverseTemperature coupling observable) (basis energy inverseTemperature)
    (data energy inverseTemperature hbar coupling observable)
    (the_finite_operator_system_has_one_faithful_canonical_spectral_family energy inverseTemperature hbar coupling observable)
    time (the_actual_finite_canonical_correlation_has_its_differentiated_state_sum energy inverseTemperature hbar time coupling observable)

end FiniteEnergyBasis

namespace FiniteEnergyBasis

open ThermalTransitionSpectrum QuantumDensity
open CanonicalOperatorCorrelation.Operators
set_option backward.isDefEq.respectTransparency false

variable {State : Type} [Fintype State] [DecidableEq State]
local instance : MeasurableSpace State := ⊤

theorem the_shared_canonical_trace_uses_the_same_hamiltonian_and_density
    (energy : State → Real) (inverseTemperature hbar : Real)
    (coupling observable test : Matrix State State Complex) :
    (CanonicalOperatorCorrelation.Finite.operators energy inverseTemperature hbar).hamiltonian =
      (data energy inverseTemperature hbar coupling observable).hamiltonian ∧
    (CanonicalOperatorCorrelation.Finite.operators energy inverseTemperature hbar).normalizedMean test =
      (data energy inverseTemperature hbar coupling observable).trace
        ((data energy inverseTemperature hbar coupling observable).equilibrium * test) := by
  exact ⟨rfl, CanonicalOperatorCorrelation.Finite.the_normalized_operator_trace_uses_the_actual_gibbs_density
    energy inverseTemperature hbar test⟩

theorem the_shared_heisenberg_operator_uses_the_same_physical_evolution
    (energy : State → Real) (inverseTemperature hbar time : Real)
    (coupling observable test : Matrix State State Complex) :
    (CanonicalOperatorCorrelation.Finite.operators energy inverseTemperature hbar).heisenberg time test =
      (data energy inverseTemperature hbar coupling observable).evolvedObservable test time := by
  have original : (data energy inverseTemperature hbar coupling observable).evolvedObservable test time =
      (ensemble energy inverseTemperature).heisenbergMatrix hbar time test :=
    (basis energy inverseTemperature).the_same_propagator_has_the_selected_heisenberg_matrix
      (data energy inverseTemperature hbar coupling observable)
      (the_actual_diagonal_propagator_has_the_energy_basis_action energy inverseTemperature hbar coupling observable) test time
  rw [original]
  ext initial final
  exact ((CanonicalOperatorCorrelation.Finite.operators energy inverseTemperature hbar).the_common_exponential_fixes_both_time_evolutions
    (CanonicalOperatorCorrelation.Finite.the_matrix_exponential_has_its_actual_energy_action energy inverseTemperature hbar)
    test time 0 initial final).2

theorem the_shared_imaginary_time_integrand_is_the_actual_canonical_operator_mean
    (energy : State → Real) (inverseTemperature hbar time lambda : Real)
    (coupling observable : Matrix State State Complex) :
    (CanonicalOperatorCorrelation.Finite.operators energy inverseTemperature hbar).thermalIntegrand
      coupling observable time lambda =
      (data energy inverseTemperature hbar coupling observable).trace
        ((data energy inverseTemperature hbar coupling observable).equilibrium *
          (CanonicalOperatorCorrelation.Finite.operators energy inverseTemperature hbar).imaginaryConjugate lambda coupling *
          (data energy inverseTemperature hbar coupling observable).evolvedObservable observable time) := by
  rw [thermalIntegrand,
    (the_shared_canonical_trace_uses_the_same_hamiltonian_and_density energy inverseTemperature hbar coupling observable _).2,
    the_shared_heisenberg_operator_uses_the_same_physical_evolution energy inverseTemperature hbar time coupling observable observable]
  simp only [mul_assoc]

theorem the_shared_thermal_trace_derives_kubos_full_canonical_time_correlation
    (energy : State → Real) (inverseTemperature hbar time : Real)
    (coupling observable : Matrix State State Complex) :
    (CanonicalOperatorCorrelation.Finite.operators energy inverseTemperature hbar).thermalIntegral coupling observable time =
      EnergyBasis.canonicalTimeCorrelation (family energy inverseTemperature coupling observable) hbar time :=
  (CanonicalOperatorCorrelation.Finite.the_finite_thermal_trace_has_the_actual_full_spectral_kernel
    energy inverseTemperature hbar time coupling observable).2

theorem the_actual_imaginary_time_trace_has_the_negative_response_derivative
    [Nonempty State] (energy : State → Real) (inverseTemperature hbar time : Real)
    (coupling observable : Matrix State State Complex) :
    HasDerivAt
      ((CanonicalOperatorCorrelation.Finite.operators energy inverseTemperature hbar).thermalIntegral coupling observable)
      (-(data energy inverseTemperature hbar coupling observable).kernel time) time := by
  have identification :
      (CanonicalOperatorCorrelation.Finite.operators energy inverseTemperature hbar).thermalIntegral coupling observable =
        EnergyBasis.canonicalTimeCorrelation (family energy inverseTemperature coupling observable) hbar := by
    funext elapsed
    exact the_shared_thermal_trace_derives_kubos_full_canonical_time_correlation energy inverseTemperature hbar elapsed coupling observable
  rw [identification]
  exact the_same_finite_operator_response_is_the_negative_canonical_time_derivative
    energy inverseTemperature hbar time coupling observable

theorem the_canonical_kubo_operators_exhibit_nonvacuous_shared_thermal_correlation
    [Nonempty State] (energy : State → Real) (inverseTemperature hbar time : Real)
    (coupling observable : Matrix State State Complex)
    (positiveTemperature : 0 < inverseTemperature) (positiveHbar : 0 < hbar)
    (couplingHermitian : star coupling = coupling) (observableHermitian : star observable = observable)
    (active : EnergyBasis.canonicalTimeCorrelation (family energy inverseTemperature coupling observable) hbar time ≠ 0) :
    NonvacuousCanonicalCorrelationAt (family energy inverseTemperature coupling observable)
      (CanonicalOperatorCorrelation.Finite.operators energy inverseTemperature hbar) coupling observable time := by
  apply represented_operators_and_trace_domains_derive_a_nonvacuous_correlation
    (family energy inverseTemperature coupling observable)
    (CanonicalOperatorCorrelation.Finite.operators energy inverseTemperature hbar) coupling observable
    (CanonicalOperatorCorrelation.Finite.actual_finite_matrices_realize_the_common_hamiltonian_representation
      energy inverseTemperature hbar positiveTemperature positiveHbar)
    couplingHermitian observableHermitian rfl rfl time
  · intro lambda
    exact CanonicalOperatorCorrelation.Finite.actual_finite_matrix_products_have_the_required_trace_sum
      energy inverseTemperature hbar _ _
  · exact CanonicalOperatorCorrelation.Finite.finite_matrices_supply_the_actual_imaginary_time_interchange
      energy inverseTemperature hbar time coupling observable
  · exact active

end FiniteEnergyBasis

namespace CanonicalOperatorControls

set_option backward.isDefEq.respectTransparency false

open ThermalTransitionSpectrum QuantumDensity
open TwoLevelControls

local instance : MeasurableSpace (Fin 2) := ⊤

def energy (state : Fin 2) : Real := if state = 0 then 0 else Real.log 2

def model : QuantumDensity Op := FiniteEnergyBasis.data energy 1 2 xSpin ySpin

def spectral : SpectralFamily (Fin 2 × Fin 2) := FiniteEnergyBasis.family energy 1 xSpin ySpin

def basis : EnergyBasis Op (FiniteEnergyBasis.ensemble energy 1) := FiniteEnergyBasis.basis energy 1

theorem the_two_gibbs_populations_are_fixed_by_the_declared_hamiltonian :
    (FiniteEnergyBasis.ensemble energy 1).density 0 = 2 / 3 ∧
      (FiniteEnergyBasis.ensemble energy 1).density 1 = 1 / 3 := by
  have suppressed : Real.exp (-Real.log (2 : Real)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have partition : (FiniteEnergyBasis.ensemble energy 1).partition = 3 / 2 := by
    change (∫ state : Fin 2, Real.exp (-1 * energy state) ∂Measure.count) = _
    rw [integral_count, Fin.sum_univ_two]
    norm_num [energy, suppressed]
  norm_num [CanonicalEnsemble.density, CanonicalEnsemble.boltzmannWeight, partition, energy, suppressed]

theorem the_actual_y_observable_is_hermitian : star ySpin = ySpin := by
  ext row column
  fin_cases row <;> fin_cases column <;> norm_num [ySpin, Matrix.star_apply]

theorem the_nonzero_hamiltonian_model_is_physical_and_canonically_represented :
    model.PhysicalAt ∧ model.NaturalMotionAt ∧ EnergyBasis.RepresentsOperatorsAt spectral basis model :=
  ⟨FiniteEnergyBasis.the_same_thermal_operator_model_has_the_required_physical_state energy 1 2 xSpin ySpin
      (by norm_num) the_x_observable_is_hermitian the_actual_y_observable_is_hermitian,
    FiniteEnergyBasis.the_finite_energy_evolution_has_the_actual_declared_generator energy 1 2 xSpin ySpin,
    FiniteEnergyBasis.the_finite_operator_system_has_one_faithful_canonical_spectral_family energy 1 2 xSpin ySpin⟩

theorem the_nonunit_planck_constant_and_both_energy_phases_are_retained (time : Real) :
    model.kernel time =
      (Complex.exp (Complex.I * ((Real.log 2 * time / 2 : Real) : Complex)) +
        Complex.exp (-Complex.I * ((Real.log 2 * time / 2 : Real) : Complex))) / 6 := by
  rw [EnergyBasis.the_canonical_energy_representation_derives_the_operator_response_kernel
    spectral basis model the_nonzero_hamiltonian_model_is_physical_and_canonically_represented.2.2 time]
  unfold EnergyBasis.responseKernel
  change (1 / (Complex.I * (2 : Complex))) * (∫ states : Fin 2 × Fin 2,
    EnergyBasis.phase spectral 2 time states *
      (spectral.canonicalForwardIntegrand states - spectral.canonicalBackwardIntegrand states)
        ∂(Measure.count.prod Measure.count)) = _
  rw [FiniteEnergyBasis.the_actual_state_pair_integral_is_the_finite_double_sum]
  simp only [Fin.sum_univ_two]
  dsimp only [EnergyBasis.phase, SpectralFamily.pairEnergyGap, SpectralFamily.canonicalForwardIntegrand,
    SpectralFamily.canonicalBackwardIntegrand, spectral, FiniteEnergyBasis.family]
  norm_num [energy, xSpin, ySpin,
    the_two_gibbs_populations_are_fixed_by_the_declared_hamiltonian.1,
    the_two_gibbs_populations_are_fixed_by_the_declared_hamiltonian.2, Complex.inv_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem the_same_canonical_operator_model_has_a_computed_nonzero_response : model.kernel 0 = 1 / 3 := by
  rw [the_nonunit_planck_constant_and_both_energy_phases_are_retained]
  norm_num

def wrongHamiltonian : QuantumDensity Op :=
  { model with hamiltonian := (2 : Complex) • model.hamiltonian }

theorem a_changed_declared_hamiltonian_preserves_the_ungrounded_kernel (time : Real) :
    wrongHamiltonian.kernel time = model.kernel time := rfl

theorem the_common_energy_representation_rejects_the_changed_hamiltonian :
    ¬basis.HamiltonianActionAt wrongHamiltonian := by
  intro represented
  have diagonal := (represented (1 : Op) 1 1).1
  change (((2 : Complex) • model.hamiltonian) * (1 : Op)) 1 1 =
    (Real.log 2 : Complex) * (1 : Op) 1 1 at diagonal
  simp only [mul_one, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at diagonal
  change (2 : Complex) * (Real.log 2 : Complex) = (Real.log 2 : Complex) at diagonal
  have realDiagonal : 2 * Real.log 2 = Real.log 2 := by exact_mod_cast diagonal
  linarith [Real.log_pos (by norm_num : (1 : Real) < 2)]

def scaledBasis : EnergyBasis Op (FiniteEnergyBasis.ensemble energy 1) :=
  { basis with
    coefficients :=
      { toFun := fun operator initial final => (2 : Complex) * operator initial final
        map_add' := by
          intro left right
          funext initial final
          dsimp
          ring
        map_smul' := by
          intro scalar operator
          funext initial final
          dsimp
          ring } }

theorem the_rescaled_matrix_coefficients_are_still_injective : scaledBasis.FaithfulAt := by
  intro left right equality
  ext row column
  have entries := congrFun (congrFun equality row) column
  change (2 : Complex) * left row column = 2 * right row column at entries
  exact mul_left_cancel₀ (by norm_num : (2 : Complex) ≠ 0) entries

theorem injective_coefficients_do_not_supply_an_orthonormal_energy_basis : ¬scaledBasis.OrthonormalAt := by
  intro orthonormal
  have unit := orthonormal.2.2.1 0 0
  have notNormalized : scaledBasis.coefficients (1 : Op) 0 0 ≠ (1 : Complex) := by
    change (2 : Complex) * (1 : Op) 0 0 ≠ 1
    norm_num [Matrix.one_apply]
  exact notNormalized (by simpa using unit)

end CanonicalOperatorControls

/-! Section 3: actual force removal, regulated relaxation tails, and the
source's two integration-by-parts admittance identities. Ordinary settling
and isothermal preparation are not inferred from an Abel limit. -/
namespace Relaxation

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

def removedForce (decay amplitude source : Real) : Real :=
  if source ≤ 0 then amplitude * Real.exp (decay * source) else 0

def regulatedTail (kernel : Real → Complex) (decay time : Real) : Complex :=
  ∫ lag in Ioi time, kernel lag * Complex.exp (-(decay : Complex) * lag)

def TailFiniteAt (kernel : Real → Complex) (decay time : Real) : Prop :=
  IntegrableOn (fun lag => kernel lag * Complex.exp (-(decay : Complex) * lag)) (Ioi time)

def AbelTailAt (kernel relaxation : Real → Complex) : Prop :=
  ∀ time, 0 ≤ time →
    (∀ decay, 0 < decay → TailFiniteAt kernel decay time) ∧
      Tendsto (fun decay => regulatedTail kernel decay time) (𝓝[>] 0) (𝓝 (relaxation time))

theorem the_removed_force_vanishes_after_the_cutoff
    (decay amplitude source : Real) (after : 0 < source) :
    removedForce decay amplitude source = 0 := by
  simp [removedForce, not_le.mpr after]

theorem the_removed_force_retains_its_actual_past_profile
    (decay amplitude source : Real) (past : source ≤ 0) :
    removedForce decay amplitude source = amplitude * Real.exp (decay * source) := by
  simp [removedForce, past]

theorem positive_switching_prepares_the_removed_force_in_the_remote_past
    (decay amplitude : Real) (positive : 0 < decay) :
    Tendsto (removedForce decay amplitude) atBot (𝓝 0) := by
  have exponent : Tendsto (fun source : Real => decay * source) atBot atBot :=
    tendsto_const_nhds.pos_mul_atBot positive tendsto_id
  have result := (Real.tendsto_exp_atBot.comp exponent).const_mul amplitude
  simp only [mul_zero] at result
  apply result.congr'
  filter_upwards [Iic_mem_atBot (0 : Real)] with source past
  exact (the_removed_force_retains_its_actual_past_profile decay amplitude source past).symm

theorem the_removed_force_integrand_has_the_actual_elapsed_time_cutoff
    (kernel : Real → Complex) (decay amplitude time lag : Real) :
    kernel lag * (removedForce decay amplitude (time - lag) : Complex) =
      (Ici time).indicator (fun lag =>
        ((amplitude : Complex) * Complex.exp ((decay : Complex) * time)) *
          (kernel lag * Complex.exp (-(decay : Complex) * lag))) lag := by
  by_cases inTail : time ≤ lag
  · have past : time - lag ≤ 0 := sub_nonpos.mpr inTail
    simp only [removedForce, if_pos past, Complex.ofReal_mul,
      indicator_of_mem (show lag ∈ Ici time from inTail)]
    have split : (Real.exp (decay * (time - lag)) : Complex) =
        Complex.exp ((decay : Complex) * time) * Complex.exp (-(decay : Complex) * lag) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [split]
    ring
  · have future : ¬time - lag ≤ 0 := by simpa using inTail
    simp [removedForce, future, indicator_of_notMem (show lag ∉ Ici time from inTail)]

theorem the_removed_force_response_is_the_regulated_tail
    (kernel : Real → Complex) (decay amplitude time : Real) (after : 0 ≤ time) :
    Retarded.convolution kernel (fun source => (removedForce decay amplitude source : Complex)) time =
      ((amplitude : Complex) * Complex.exp ((decay : Complex) * time)) *
        regulatedTail kernel decay time := by
  rw [Retarded.changing_to_elapsed_time_preserves_the_actual_integral]
  simp_rw [the_removed_force_integrand_has_the_actual_elapsed_time_cutoff]
  rw [setIntegral_indicator measurableSet_Ici,
    inter_eq_right.mpr (Ici_subset_Ici.mpr after), integral_const_mul,
    integral_Ici_eq_integral_Ioi]
  rfl

theorem an_admitted_tail_makes_the_removed_force_response_finite
    (kernel : Real → Complex) (decay amplitude time : Real)
    (finite : TailFiniteAt kernel decay time) :
    Retarded.FiniteAt kernel (fun source => (removedForce decay amplitude source : Complex)) time := by
  rw [Retarded.changing_to_elapsed_time_preserves_finiteness]
  simp_rw [the_removed_force_integrand_has_the_actual_elapsed_time_cutoff]
  apply Integrable.integrableOn
  apply IntegrableOn.integrable_indicator _ measurableSet_Ici
  exact ((integrableOn_Ici_iff_integrableOn_Ioi).mpr finite).const_mul _

theorem an_abel_tail_predicts_the_actual_fixed_time_removed_response
    (kernel relaxation : Real → Complex) (abel : AbelTailAt kernel relaxation)
    (amplitude time : Real) (after : 0 ≤ time) :
    Tendsto (fun decay => Retarded.convolution kernel
      (fun source => (removedForce decay amplitude source : Complex)) time)
      (𝓝[>] 0) (𝓝 ((amplitude : Complex) * relaxation time)) := by
  have exponential : Tendsto (fun decay : Real => Complex.exp ((decay : Complex) * time))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const
      (time : Complex)).cexp
  simpa only [the_removed_force_response_is_the_regulated_tail kernel _ amplitude time after, mul_one]
    using (tendsto_const_nhds.mul exponential).mul (abel time after).2

theorem the_actual_density_after_removal_has_the_same_regulated_tail
    {Operator : Type*} [Ring Operator] [Algebra Complex Operator]
    (data : QuantumDensity Operator) (traceRule : data.CyclicTraceRuleAt)
    (cyclicity : data.SourceCyclicityAt) (observableAdmitted : data.testAdmissible data.observable)
    (decay amplitude time : Real) (after : 0 ≤ time)
    (calculation : data.DensityCalculationAt (removedForce decay amplitude) time) :
    data.meanVariation (removedForce decay amplitude) time =
      ((amplitude : Complex) * Complex.exp ((decay : Complex) * time)) * regulatedTail data.kernel decay time :=
  (data.the_weak_density_solution_derives_the_quantum_after_effect_response
    traceRule cyclicity observableAdmitted (removedForce decay amplitude) time calculation).2.trans
      (the_removed_force_response_is_the_regulated_tail data.kernel decay amplitude time after)

theorem a_nonzero_density_readout_identifies_the_actual_abel_relaxation
    {Operator : Type*} [Ring Operator] [Algebra Complex Operator]
    (data : QuantumDensity Operator) (traceRule : data.CyclicTraceRuleAt)
    (cyclicity : data.SourceCyclicityAt) (observableAdmitted : data.testAdmissible data.observable)
    (relaxation : Real → Complex) (abel : AbelTailAt data.kernel relaxation)
    (amplitude time : Real) (nonzero : amplitude ≠ 0) (after : 0 ≤ time)
    (calculation : ∀ decay, 0 < decay → data.DensityCalculationAt (removedForce decay amplitude) time)
    (reported : Complex) (readout : Tendsto (fun decay => data.meanVariation (removedForce decay amplitude) time)
      (𝓝[>] 0) (𝓝 ((amplitude : Complex) * reported))) : reported = relaxation time := by
  have derived := an_abel_tail_predicts_the_actual_fixed_time_removed_response
    data.kernel relaxation abel amplitude time after
  have densityLimit : Tendsto (fun decay => data.meanVariation (removedForce decay amplitude) time)
      (𝓝[>] 0) (𝓝 ((amplitude : Complex) * relaxation time)) := by
    apply derived.congr'
    filter_upwards [self_mem_nhdsWithin] with decay positive
    exact (data.the_weak_density_solution_derives_the_quantum_after_effect_response
      traceRule cyclicity observableAdmitted (removedForce decay amplitude) time (calculation decay positive)).2.symm
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr nonzero) (tendsto_nhds_unique readout densityLimit)

def WeightedTailDomainAt (correlation kernel : Real → Complex) (decay time : Real) : Prop :=
  TailFiniteAt correlation decay time ∧ TailFiniteAt kernel decay time ∧
    Tendsto (fun lag => correlation lag * Complex.exp (-(decay : Complex) * lag)) atTop (𝓝 0)

theorem a_canonical_derivative_and_boundary_derive_the_regulated_tail
    (correlation kernel : Real → Complex) (decay time : Real)
    (derivative : ∀ lag ∈ Ici time, HasDerivAt correlation (-kernel lag) lag)
    (domain : WeightedTailDomainAt correlation kernel decay time) :
    regulatedTail kernel decay time =
      correlation time * Complex.exp (-(decay : Complex) * time) -
        (decay : Complex) * regulatedTail correlation decay time := by
  have derivativeProduct (lag : Real) (inTail : lag ∈ Ici time) :
      HasDerivAt (fun lag => correlation lag * Complex.exp (-(decay : Complex) * lag))
        (-(kernel lag * Complex.exp (-(decay : Complex) * lag)) -
          (decay : Complex) * (correlation lag * Complex.exp (-(decay : Complex) * lag))) lag := by
    have exponential := ((hasDerivAt_id lag).ofReal_comp.const_mul (-(decay : Complex))).cexp
    simp only [id_eq, Complex.ofReal_one, mul_one] at exponential
    convert (derivative lag inTail).mul exponential using 1
    ring
  have finite := domain.2.1.neg.sub (domain.1.const_mul (decay : Complex))
  have integralValue := integral_Ioi_of_hasDerivAt_of_tendsto' derivativeProduct finite domain.2.2
  have separate := integral_sub (μ := volume.restrict (Ioi time))
    (f := fun lag => -(kernel lag * Complex.exp (-(decay : Complex) * lag)))
    (g := fun lag => (decay : Complex) * (correlation lag * Complex.exp (-(decay : Complex) * lag)))
    domain.2.1.neg (domain.1.const_mul (decay : Complex))
  rw [separate, integral_neg,
    integral_const_mul] at integralValue
  change -regulatedTail kernel decay time - (decay : Complex) * regulatedTail correlation decay time =
    0 - correlation time * Complex.exp (-(decay : Complex) * time) at integralValue
  linear_combination -integralValue

theorem the_canonical_zero_frequency_average_derives_the_abel_relaxation
    (correlation kernel : Real → Complex) (invariant : Complex)
    (derivative : ∀ lag, 0 ≤ lag → HasDerivAt correlation (-kernel lag) lag)
    (domain : ∀ decay, 0 < decay → ∀ time, 0 ≤ time →
      WeightedTailDomainAt correlation kernel decay time)
    (average : ∀ time, 0 ≤ time → Tendsto
      (fun decay : Real => (decay : Complex) * regulatedTail correlation decay time)
        (𝓝[>] 0) (𝓝 invariant)) :
    AbelTailAt kernel (fun time => correlation time - invariant) := by
  intro time after
  refine ⟨fun decay positive => (domain decay positive time after).2.1, ?_⟩
  have exponential : Tendsto (fun decay : Real => Complex.exp (-(decay : Complex) * time))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using ((((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).neg).mul_const
      (time : Complex)).cexp
  have limit := (exponential.const_mul (correlation time)).sub (average time after)
  simp only [mul_one] at limit
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with decay positive
  exact (a_canonical_derivative_and_boundary_derive_the_regulated_tail correlation kernel decay time
    (fun lag inTail => derivative lag (after.trans inTail)) (domain decay positive time after)).symm

theorem the_weighted_derivative_integral_retains_its_boundary
    (value derivative : Real → Complex) (rate : Complex) (time : Real)
    (differentiates : ∀ lag ∈ Ici time, HasDerivAt value (derivative lag) lag)
    (valueFinite : IntegrableOn (fun lag => value lag * Complex.exp (-rate * lag)) (Ioi time))
    (derivativeFinite : IntegrableOn (fun lag => derivative lag * Complex.exp (-rate * lag)) (Ioi time))
    (boundary : Tendsto (fun lag => value lag * Complex.exp (-rate * lag)) atTop (𝓝 0)) :
    (∫ lag in Ioi time, derivative lag * Complex.exp (-rate * lag)) =
      rate * (∫ lag in Ioi time, value lag * Complex.exp (-rate * lag)) -
        value time * Complex.exp (-rate * time) := by
  have productDerivative (lag : Real) (inTail : lag ∈ Ici time) :
      HasDerivAt (fun lag => value lag * Complex.exp (-rate * lag))
        (derivative lag * Complex.exp (-rate * lag) - rate * (value lag * Complex.exp (-rate * lag))) lag := by
    have exponential := ((hasDerivAt_id lag).ofReal_comp.const_mul (-rate)).cexp
    simp only [id_eq, Complex.ofReal_one, mul_one] at exponential
    convert (differentiates lag inTail).mul exponential using 1
    ring
  have finite := derivativeFinite.sub (valueFinite.const_mul rate)
  have integrated := integral_Ioi_of_hasDerivAt_of_tendsto' productDerivative finite boundary
  rw [integral_sub derivativeFinite (valueFinite.const_mul rate), integral_const_mul] at integrated
  linear_combination integrated

def FourierDerivativeDomainAt (value derivative : Real → Complex) (decay frequency : Real) : Prop :=
  Periodic.RegulatedFiniteAt value decay frequency ∧
    Periodic.RegulatedFiniteAt derivative decay frequency ∧
    Tendsto (fun lag => value lag *
      Complex.exp (-(decay : Complex) * lag - Complex.I * frequency * lag)) atTop (𝓝 0)

theorem the_differentiated_kernel_derives_the_original_admittance_quotient
    (kernel derivative : Real → Complex) (decay frequency : Real) (positive : 0 < decay)
    (differentiates : ∀ lag, 0 ≤ lag → HasDerivAt kernel (derivative lag) lag)
    (domain : FourierDerivativeDomainAt kernel derivative decay frequency) :
    Periodic.regulatedAdmittance kernel decay frequency =
      (kernel 0 + Periodic.regulatedAdmittance derivative decay frequency) /
        ((decay : Complex) + Complex.I * frequency) := by
  let rate : Complex := (decay : Complex) + Complex.I * frequency
  have weight (lag : Real) : -rate * lag = -(decay : Complex) * lag - Complex.I * frequency * lag := by
    dsimp [rate]
    ring
  have integrated := the_weighted_derivative_integral_retains_its_boundary kernel derivative rate 0
    differentiates (by simpa only [weight] using domain.1)
    (by simpa only [weight] using domain.2.1) (by simpa only [weight] using domain.2.2)
  simp only [weight, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at integrated
  change Periodic.regulatedAdmittance derivative decay frequency =
    rate * Periodic.regulatedAdmittance kernel decay frequency - kernel 0 at integrated
  have nonzero : rate ≠ 0 := by
    intro zero
    have realPart := congrArg Complex.re zero
    simp [rate] at realPart
    linarith
  apply (eq_div_iff nonzero).mpr
  linear_combination -integrated

theorem the_relaxation_derivative_derives_the_regulated_admittance
    (kernel relaxation : Real → Complex) (decay frequency : Real)
    (differentiates : ∀ lag, 0 ≤ lag → HasDerivAt relaxation (-kernel lag) lag)
    (domain : FourierDerivativeDomainAt relaxation (fun lag => -kernel lag) decay frequency) :
    Periodic.regulatedAdmittance kernel decay frequency = relaxation 0 -
      ((decay : Complex) + Complex.I * frequency) * Periodic.regulatedAdmittance relaxation decay frequency := by
  let rate : Complex := (decay : Complex) + Complex.I * frequency
  have weight (lag : Real) : -rate * lag = -(decay : Complex) * lag - Complex.I * frequency * lag := by
    dsimp [rate]
    ring
  have integrated := the_weighted_derivative_integral_retains_its_boundary
    relaxation (fun lag => -kernel lag) rate 0 differentiates
    (by simpa only [weight] using domain.1) (by simpa only [weight] using domain.2.1)
    (by simpa only [weight] using domain.2.2)
  simp only [weight, neg_mul, integral_neg, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at integrated
  have relation : -Periodic.regulatedAdmittance kernel decay frequency =
      rate * Periodic.regulatedAdmittance relaxation decay frequency - relaxation 0 := by
    simpa only [Periodic.regulatedAdmittance, neg_mul] using integrated
  linear_combination -relation

theorem two_finite_abel_limits_derive_the_source_relaxation_admittance
    (kernel relaxation : Real → Complex) (frequency : Real) (admittance relaxationTransform : Complex)
    (differentiates : ∀ lag, 0 ≤ lag → HasDerivAt relaxation (-kernel lag) lag)
    (domain : ∀ decay, 0 < decay →
      FourierDerivativeDomainAt relaxation (fun lag => -kernel lag) decay frequency)
    (responseLimit : Periodic.AbelLimitAt kernel frequency admittance)
    (relaxationLimit : Periodic.AbelLimitAt relaxation frequency relaxationTransform) :
    admittance = relaxation 0 - (Complex.I * frequency) * relaxationTransform := by
  have rateLimit : Tendsto (fun decay : Real => (decay : Complex) + Complex.I * frequency)
      (𝓝[>] 0) (𝓝 (Complex.I * frequency)) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).add_const
      (Complex.I * frequency)
  have result := (rateLimit.mul relaxationLimit.2).const_sub (relaxation 0)
  apply tendsto_nhds_unique responseLimit.2
  apply result.congr'
  filter_upwards [self_mem_nhdsWithin] with decay positive
  exact (the_relaxation_derivative_derives_the_regulated_admittance kernel relaxation decay frequency
    differentiates (domain decay positive)).symm

theorem zero_frequency_admittance_is_the_relaxation_origin
    (kernel relaxation : Real → Complex) (admittance : Complex)
    (tail : AbelTailAt kernel relaxation) (gain : Periodic.AbelLimitAt kernel 0 admittance) :
    admittance = relaxation 0 := by
  apply tendsto_nhds_unique gain.2
  simpa only [Periodic.regulatedAdmittance, regulatedTail, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
    using (tail 0 le_rfl).2

namespace FiniteSignals

open scoped BigOperators

variable {Index : Type*} [Fintype Index]

def signal (coefficient : Index → Complex) (frequency : Index → Real) (time : Real) : Complex :=
  ∑ index, coefficient index * Complex.exp (Complex.I * frequency index * time)

theorem each_damped_line_has_an_actual_finite_tail
    (coefficient : Complex) (frequency decay time : Real) (positive : 0 < decay) :
    TailFiniteAt (fun lag => coefficient * Complex.exp (Complex.I * frequency * lag)) decay time := by
  have negative : (Complex.I * frequency - (decay : Complex)).re < 0 := by
    simpa using neg_lt_zero.mpr positive
  have finite := (integrableOn_exp_mul_complex_Ioi negative time).const_mul coefficient
  apply finite.congr
  apply Eventually.of_forall
  intro lag
  dsimp only
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem each_damped_line_has_a_computed_tail
    (coefficient : Complex) (frequency decay time : Real) (positive : 0 < decay) :
    regulatedTail (fun lag => coefficient * Complex.exp (Complex.I * frequency * lag)) decay time =
      coefficient * Complex.exp ((Complex.I * frequency - (decay : Complex)) * time) /
        ((decay : Complex) - Complex.I * frequency) := by
  have negative : (Complex.I * frequency - (decay : Complex)).re < 0 := by
    simpa using neg_lt_zero.mpr positive
  have integrand (lag : Real) :
      coefficient * Complex.exp (Complex.I * frequency * lag) * Complex.exp (-(decay : Complex) * lag) =
        coefficient * Complex.exp ((Complex.I * frequency - (decay : Complex)) * lag) := by
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [regulatedTail, integrand]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi negative]
  have opposite : Complex.I * frequency - (decay : Complex) = -((decay : Complex) - Complex.I * frequency) := by ring
  rw [opposite]
  simp only [div_neg, neg_div, neg_neg]
  ring

theorem every_finite_signal_has_an_admitted_damped_tail
    (coefficient : Index → Complex) (frequency : Index → Real) (decay time : Real)
    (positive : 0 < decay) : TailFiniteAt (signal coefficient frequency) decay time := by
  simp only [TailFiniteAt, signal, Finset.sum_mul]
  exact integrable_finset_sum _ (fun index _ => each_damped_line_has_an_actual_finite_tail
    (coefficient index) (frequency index) decay time positive)

theorem the_actual_finite_signal_tail_is_the_sum_of_line_tails
    (coefficient : Index → Complex) (frequency : Index → Real) (decay time : Real)
    (positive : 0 < decay) :
    regulatedTail (signal coefficient frequency) decay time =
      ∑ index, coefficient index * Complex.exp ((Complex.I * frequency index - (decay : Complex)) * time) /
        ((decay : Complex) - Complex.I * frequency index) := by
  simp only [regulatedTail, signal, Finset.sum_mul]
  rw [integral_finset_sum _ (fun index _ => each_damped_line_has_an_actual_finite_tail
    (coefficient index) (frequency index) decay time positive)]
  apply Finset.sum_congr rfl
  intro index _
  exact each_damped_line_has_a_computed_tail (coefficient index) (frequency index) decay time positive

theorem a_line_abel_average_selects_exactly_its_zero_frequency
    (coefficient : Complex) (frequency time : Real) :
    Tendsto (fun decay : Real => (decay : Complex) *
      regulatedTail (fun lag => coefficient * Complex.exp (Complex.I * frequency * lag)) decay time)
      (𝓝[>] 0) (𝓝 (if frequency = 0 then coefficient else 0)) := by
  have scalarLimit : Tendsto (fun decay : Real => (decay : Complex)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  by_cases zero : frequency = 0
  · subst frequency
    rw [if_pos rfl]
    have exponential : Tendsto (fun decay : Real => Complex.exp (-(decay : Complex) * time))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using (scalarLimit.neg.mul_const (time : Complex)).cexp
    have result : Tendsto (fun decay : Real => coefficient * Complex.exp (-(decay : Complex) * time))
        (𝓝[>] 0) (𝓝 coefficient) := by simpa using exponential.const_mul coefficient
    apply result.congr'
    filter_upwards [self_mem_nhdsWithin] with decay positive
    rw [each_damped_line_has_a_computed_tail coefficient 0 decay time positive]
    have nonzero : (decay : Complex) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt positive)
    simp only [Complex.ofReal_zero, mul_zero, zero_sub, sub_zero]
    field_simp
  · simp only [if_neg zero]
    have denominator : (0 : Complex) - Complex.I * frequency ≠ 0 := by
      simpa using neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr zero))
    have exponential := ((scalarLimit.const_sub (Complex.I * frequency)).mul_const (time : Complex)).cexp
    have quotient := (exponential.const_mul coefficient).div (scalarLimit.sub_const (Complex.I * frequency)) denominator
    have result := scalarLimit.mul quotient
    simp only [zero_mul] at result
    apply result.congr'
    filter_upwards [self_mem_nhdsWithin] with decay positive
    rw [each_damped_line_has_a_computed_tail coefficient frequency decay time positive]
    rfl

theorem the_finite_abel_average_selects_the_actual_zero_frequency_sum
    (coefficient : Index → Complex) (frequency : Index → Real) (time : Real) :
    Tendsto (fun decay : Real => (decay : Complex) * regulatedTail (signal coefficient frequency) decay time)
      (𝓝[>] 0) (𝓝 (∑ index, if frequency index = 0 then coefficient index else 0)) := by
  have result := tendsto_finset_sum Finset.univ (fun index _ =>
    a_line_abel_average_selects_exactly_its_zero_frequency (coefficient index) (frequency index) time)
  apply result.congr'
  filter_upwards [self_mem_nhdsWithin] with decay positive
  rw [the_actual_finite_signal_tail_is_the_sum_of_line_tails coefficient frequency decay time positive,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [each_damped_line_has_a_computed_tail (coefficient index) (frequency index) decay time positive]

theorem every_damped_line_has_a_vanishing_boundary
    (coefficient : Complex) (frequency decay : Real) (positive : 0 < decay) :
    Tendsto (fun lag : Real =>
      (coefficient * Complex.exp (Complex.I * frequency * lag)) * Complex.exp (-(decay : Complex) * lag))
      atTop (𝓝 0) := by
  have negative : (Complex.I * frequency - (decay : Complex)).re < 0 := by
    simpa using neg_lt_zero.mpr positive
  have exponential : Tendsto (fun lag : Real =>
      Complex.exp ((Complex.I * frequency - (decay : Complex)) * lag)) atTop (𝓝 0) := by
    simpa [Complex.tendsto_exp_nhds_zero_iff] using
      tendsto_const_nhds.neg_mul_atTop negative tendsto_id
  have result := exponential.const_mul coefficient
  simp only [mul_zero] at result
  apply result.congr'
  apply Eventually.of_forall
  intro lag
  dsimp only
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem every_finite_signal_has_a_vanishing_damped_boundary
    (coefficient : Index → Complex) (frequency : Index → Real) (decay : Real)
    (positive : 0 < decay) :
    Tendsto (fun lag : Real => signal coefficient frequency lag * Complex.exp (-(decay : Complex) * lag))
      atTop (𝓝 0) := by
  simpa only [signal, Finset.sum_mul, Finset.sum_const_zero] using
    tendsto_finset_sum Finset.univ (fun index _ =>
      every_damped_line_has_a_vanishing_boundary (coefficient index) (frequency index) decay positive)

theorem the_actual_finite_signal_has_its_frequency_weighted_derivative
    (coefficient : Index → Complex) (frequency : Index → Real) (time : Real) :
    HasDerivAt (signal coefficient frequency)
      (signal (fun index => Complex.I * frequency index * coefficient index) frequency time) time := by
  have term (index : Index) :
      HasDerivAt (fun lag : Real => coefficient index * Complex.exp (Complex.I * frequency index * lag))
        ((Complex.I * frequency index * coefficient index) * Complex.exp (Complex.I * frequency index * time)) time := by
    have exponential := ((hasDerivAt_id time).ofReal_comp.const_mul (Complex.I * frequency index)).cexp
    simp only [id_eq, Complex.ofReal_one, mul_one] at exponential
    convert exponential.const_mul (coefficient index) using 1
    ring
  exact HasDerivAt.fun_sum (fun index (_ : index ∈ Finset.univ) => term index)

end FiniteSignals

open PhysicsLogic.Framework.ThermalTransitionSpectrum QuantumDensity
open scoped BigOperators

def canonicalRelaxation {Frequency : Type*} (family : SpectralFamily Frequency) (hbar time : Real) : Complex :=
  EnergyBasis.canonicalTimeCorrelation family hbar time -
    (family.ensemble.inverseTemperature : Complex) * family.invariantCorrelationWeight

def CanonicalTailDomainAt {Frequency : Type*} (family : SpectralFamily Frequency)
    (hbar : Real) (kernel : Real → Complex) : Prop :=
  (∀ decay, 0 < decay → ∀ time, 0 ≤ time →
    WeightedTailDomainAt (EnergyBasis.canonicalTimeCorrelation family hbar) kernel decay time) ∧
    ∀ time, 0 ≤ time → Tendsto
      (fun decay : Real => (decay : Complex) * regulatedTail
        (EnergyBasis.canonicalTimeCorrelation family hbar) decay time)
      (𝓝[>] 0) (𝓝 ((family.ensemble.inverseTemperature : Complex) * family.invariantCorrelationWeight))

theorem the_canonical_operator_correlations_derive_force_removal_relaxation
    {Frequency Operator : Type*} [Ring Operator] [Algebra Complex Operator] [StarRing Operator]
    (family : SpectralFamily Frequency) (basis : EnergyBasis Operator family.ensemble)
    (data : QuantumDensity Operator) (represented : EnergyBasis.RepresentsOperatorsAt family basis data)
    (differentiate : ∀ time, 0 ≤ time → EnergyBasis.CanonicalDifferentiationAt family data.hbar time)
    (domain : CanonicalTailDomainAt family data.hbar data.kernel) :
    AbelTailAt data.kernel (canonicalRelaxation family data.hbar) :=
  the_canonical_zero_frequency_average_derives_the_abel_relaxation
    (EnergyBasis.canonicalTimeCorrelation family data.hbar) data.kernel
    ((family.ensemble.inverseTemperature : Complex) * family.invariantCorrelationWeight)
    (fun time after => EnergyBasis.the_canonical_time_derivative_is_the_negative_operator_response
      family basis data represented time (differentiate time after)) domain.1 domain.2

theorem the_canonical_relaxation_derivative_retains_the_same_operator_response
    {Frequency Operator : Type*} [Ring Operator] [Algebra Complex Operator] [StarRing Operator]
    (family : SpectralFamily Frequency) (basis : EnergyBasis Operator family.ensemble)
    (data : QuantumDensity Operator) (represented : EnergyBasis.RepresentsOperatorsAt family basis data)
    (time : Real) (differentiate : EnergyBasis.CanonicalDifferentiationAt family data.hbar time) :
    HasDerivAt (canonicalRelaxation family data.hbar) (-data.kernel time) time :=
  (EnergyBasis.the_canonical_time_derivative_is_the_negative_operator_response
    family basis data represented time differentiate).sub_const _

theorem the_energy_phase_retains_the_actual_transition_frequency
    {Frequency : Type*} (family : SpectralFamily Frequency) (hbar time : Real)
    (states : family.ensemble.State × family.ensemble.State) :
    EnergyBasis.phase family hbar time states =
      Complex.exp (Complex.I * ((family.pairEnergyGap states / hbar : Real) : Complex) * time) := by
  unfold EnergyBasis.phase
  congr 1
  push_cast
  ring

theorem the_zero_frequency_canonical_coefficient_is_the_invariant_block
    {Frequency : Type*} (family : SpectralFamily Frequency) (hbar : Real) (nonzero : hbar ≠ 0)
    (states : family.ensemble.State × family.ensemble.State) :
    (if family.pairEnergyGap states / hbar = 0 then family.canonicalResponsePairIntegrand states else 0) =
      (family.ensemble.inverseTemperature : Complex) * family.invariantPairIntegrand states := by
  by_cases equalEnergy : family.ensemble.energy states.1 = family.ensemble.energy states.2
  · simp [SpectralFamily.pairEnergyGap, equalEnergy, SpectralFamily.canonicalResponsePairIntegrand,
      canonical_thermal_kernel_at_zero, SpectralFamily.canonicalForwardIntegrand,
      SpectralFamily.invariantPairIntegrand, TransitionSlice.invariantPart]
  · have opposite : family.ensemble.energy states.2 ≠ family.ensemble.energy states.1 := Ne.symm equalEnergy
    have gap : family.pairEnergyGap states ≠ 0 := sub_ne_zero.mpr opposite
    simp [div_ne_zero gap nonzero, SpectralFamily.invariantPairIntegrand, TransitionSlice.invariantPart,
      equalEnergy, opposite]

namespace FiniteCanonical

variable {State : Type} [Fintype State] [DecidableEq State]

local instance : MeasurableSpace State := ⊤

omit [DecidableEq State] in
theorem the_actual_canonical_correlation_is_a_finite_signal
    (energy : State → Real) (inverseTemperature hbar time : Real)
    (coupling observable : Matrix State State Complex) :
    EnergyBasis.canonicalTimeCorrelation (FiniteEnergyBasis.family energy inverseTemperature coupling observable) hbar time =
      FiniteSignals.signal (Index := State × State) (FiniteEnergyBasis.family energy inverseTemperature coupling observable).canonicalResponsePairIntegrand
        (fun states => (FiniteEnergyBasis.family energy inverseTemperature coupling observable).pairEnergyGap states / hbar) time := by
  let family := FiniteEnergyBasis.family energy inverseTemperature coupling observable
  change (∫ states : State × State, EnergyBasis.phase family hbar time states * family.canonicalResponsePairIntegrand states
    ∂(Measure.count.prod Measure.count)) = FiniteSignals.signal (Index := State × State) _ _ time
  rw [FiniteEnergyBasis.the_actual_state_pair_integral_is_the_finite_double_sum]
  simp only [FiniteSignals.signal, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro initial _
  apply Finset.sum_congr rfl
  intro final _
  rw [the_energy_phase_retains_the_actual_transition_frequency]
  ring

theorem the_actual_operator_response_is_a_finite_signal
    [Nonempty State] (energy : State → Real) (inverseTemperature hbar time : Real)
    (coupling observable : Matrix State State Complex) :
    (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).kernel time =
      FiniteSignals.signal (Index := State × State) (fun states => (1 / (Complex.I * (hbar : Complex))) *
        ((FiniteEnergyBasis.family energy inverseTemperature coupling observable).canonicalForwardIntegrand states -
          (FiniteEnergyBasis.family energy inverseTemperature coupling observable).canonicalBackwardIntegrand states))
        (fun states => (FiniteEnergyBasis.family energy inverseTemperature coupling observable).pairEnergyGap states / hbar) time := by
  rw [FiniteEnergyBasis.the_common_representation_derives_the_actual_finite_matrix_response]
  let family := FiniteEnergyBasis.family energy inverseTemperature coupling observable
  change (1 / (Complex.I * (hbar : Complex))) * (∫ states : State × State,
    EnergyBasis.phase family hbar time states * (family.canonicalForwardIntegrand states - family.canonicalBackwardIntegrand states)
      ∂(Measure.count.prod Measure.count)) = FiniteSignals.signal (Index := State × State) _ _ time
  rw [FiniteEnergyBasis.the_actual_state_pair_integral_is_the_finite_double_sum]
  simp only [FiniteSignals.signal, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro initial _
  apply Finset.sum_congr rfl
  intro final _
  rw [the_energy_phase_retains_the_actual_transition_frequency]
  ring

omit [DecidableEq State] in
theorem the_canonical_zero_frequency_sum_is_the_actual_invariant_trace
    (energy : State → Real) (inverseTemperature hbar : Real) (nonzero : hbar ≠ 0)
    (coupling observable : Matrix State State Complex) :
    (∑ states : State × State, if (FiniteEnergyBasis.family energy inverseTemperature coupling observable).pairEnergyGap states / hbar = 0
      then (FiniteEnergyBasis.family energy inverseTemperature coupling observable).canonicalResponsePairIntegrand states else 0) =
      (inverseTemperature : Complex) * (FiniteEnergyBasis.family energy inverseTemperature coupling observable).invariantCorrelationWeight := by
  simp_rw [the_zero_frequency_canonical_coefficient_is_the_invariant_block _ _ nonzero]
  rw [← Finset.mul_sum]
  congr 1
  simp only [SpectralFamily.invariantCorrelationWeight, SpectralFamily.canonicalPairMeasure,
    FiniteEnergyBasis.family, FiniteEnergyBasis.ensemble, Fintype.sum_prod_type,
    FiniteEnergyBasis.the_actual_state_pair_integral_is_the_finite_double_sum]

theorem the_actual_finite_canonical_model_satisfies_the_tail_domains
    [Nonempty State] (energy : State → Real) (inverseTemperature hbar : Real) (nonzero : hbar ≠ 0)
    (coupling observable : Matrix State State Complex) :
    CanonicalTailDomainAt (FiniteEnergyBasis.family energy inverseTemperature coupling observable) hbar
      (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).kernel := by
  let family := FiniteEnergyBasis.family energy inverseTemperature coupling observable
  have correlation : EnergyBasis.canonicalTimeCorrelation family hbar =
      FiniteSignals.signal (Index := State × State) family.canonicalResponsePairIntegrand (fun states => family.pairEnergyGap states / hbar) :=
    funext (fun time => the_actual_canonical_correlation_is_a_finite_signal energy inverseTemperature hbar time coupling observable)
  have response : (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).kernel =
      FiniteSignals.signal (Index := State × State) (fun states => (1 / (Complex.I * (hbar : Complex))) *
        (family.canonicalForwardIntegrand states - family.canonicalBackwardIntegrand states))
        (fun states => family.pairEnergyGap states / hbar) :=
    funext (fun time => the_actual_operator_response_is_a_finite_signal energy inverseTemperature hbar time coupling observable)
  constructor
  · intro decay positive time _
    change WeightedTailDomainAt (EnergyBasis.canonicalTimeCorrelation family hbar) _ decay time
    rw [WeightedTailDomainAt, correlation, response]
    exact ⟨FiniteSignals.every_finite_signal_has_an_admitted_damped_tail _ _ _ _ positive,
      FiniteSignals.every_finite_signal_has_an_admitted_damped_tail _ _ _ _ positive,
      FiniteSignals.every_finite_signal_has_a_vanishing_damped_boundary _ _ _ positive⟩
  · intro time _
    change Tendsto (fun decay : Real => (decay : Complex) * regulatedTail
      (EnergyBasis.canonicalTimeCorrelation family hbar) decay time) _
        (𝓝 ((inverseTemperature : Complex) * family.invariantCorrelationWeight))
    rw [correlation, ← the_canonical_zero_frequency_sum_is_the_actual_invariant_trace energy inverseTemperature hbar nonzero coupling observable]
    exact FiniteSignals.the_finite_abel_average_selects_the_actual_zero_frequency_sum _ _ time

theorem the_actual_finite_canonical_operator_has_abel_relaxation
    [Nonempty State] (energy : State → Real) (inverseTemperature hbar : Real) (nonzero : hbar ≠ 0)
    (coupling observable : Matrix State State Complex) :
    AbelTailAt (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).kernel
      (canonicalRelaxation (FiniteEnergyBasis.family energy inverseTemperature coupling observable) hbar) :=
  the_canonical_operator_correlations_derive_force_removal_relaxation
    (FiniteEnergyBasis.family energy inverseTemperature coupling observable) (FiniteEnergyBasis.basis energy inverseTemperature)
    (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable)
    (FiniteEnergyBasis.the_finite_operator_system_has_one_faithful_canonical_spectral_family energy inverseTemperature hbar coupling observable)
    (fun time _ => FiniteEnergyBasis.the_actual_finite_canonical_correlation_has_its_differentiated_state_sum
      energy inverseTemperature hbar time coupling observable)
    (the_actual_finite_canonical_model_satisfies_the_tail_domains energy inverseTemperature hbar nonzero coupling observable)

end FiniteCanonical

end

end Relaxation

namespace Relaxation

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped Topology BigOperators

noncomputable section

theorem equal_positive_time_readouts_have_the_same_regulated_transform
    (left right : Real → Complex) (same : ∀ time, 0 ≤ time → left time = right time)
    (decay frequency : Real) :
    (Periodic.RegulatedFiniteAt left decay frequency ↔ Periodic.RegulatedFiniteAt right decay frequency) ∧
      Periodic.regulatedAdmittance left decay frequency = Periodic.regulatedAdmittance right decay frequency := by
  have equality : (fun lag => left lag * Complex.exp (-(decay : Complex) * lag - Complex.I * frequency * lag)) =ᵐ[
      volume.restrict (Ioi (0 : Real))]
      (fun lag => right lag * Complex.exp (-(decay : Complex) * lag - Complex.I * frequency * lag)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lag positive
    rw [same lag positive.le]
  exact ⟨integrable_congr equality, integral_congr_ae equality⟩

theorem equal_positive_time_readouts_preserve_the_abel_transform
    (left right : Real → Complex) (same : ∀ time, 0 ≤ time → left time = right time)
    (frequency : Real) (transform : Complex) (abel : Periodic.AbelLimitAt left frequency transform) :
    Periodic.AbelLimitAt right frequency transform := by
  refine ⟨fun decay positive => (equal_positive_time_readouts_have_the_same_regulated_transform
    left right same decay frequency).1.mp (abel.1 decay positive), ?_⟩
  apply abel.2.congr'
  exact Eventually.of_forall (fun decay => (equal_positive_time_readouts_have_the_same_regulated_transform
    left right same decay frequency).2)

theorem equal_after_removal_readouts_preserve_the_abel_tail
    (kernel left right : Real → Complex) (same : ∀ time, 0 ≤ time → left time = right time)
    (abel : AbelTailAt kernel left) : AbelTailAt kernel right := by
  intro time after
  rw [← same time after]
  exact abel time after

theorem a_nonzero_frequency_response_gain_recovers_the_relaxation_transform
    (kernel relaxation : Real → Complex) (frequency : Real) (nonzero : frequency ≠ 0)
    (admittance : Complex)
    (differentiates : ∀ lag, 0 ≤ lag → HasDerivAt relaxation (-kernel lag) lag)
    (domain : ∀ decay, 0 < decay →
      FourierDerivativeDomainAt relaxation (fun lag => -kernel lag) decay frequency)
    (responseLimit : Periodic.AbelLimitAt kernel frequency admittance) :
    Periodic.AbelLimitAt relaxation frequency
      ((relaxation 0 - admittance) / (Complex.I * frequency)) := by
  refine ⟨fun decay positive => (domain decay positive).1, ?_⟩
  have rateLimit : Tendsto (fun decay : Real => (decay : Complex) + Complex.I * frequency)
      (𝓝[>] 0) (𝓝 (Complex.I * frequency)) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).add_const
      (Complex.I * frequency)
  have limit := (responseLimit.2.const_sub (relaxation 0)).div rateLimit
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr nonzero))
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with decay positive
  have relation := the_relaxation_derivative_derives_the_regulated_admittance
    kernel relaxation decay frequency differentiates (domain decay positive)
  have nonzeroRate : (decay : Complex) + Complex.I * frequency ≠ 0 := by
    intro zero
    have realPart := congrArg Complex.re zero
    simp at realPart
    exact (ne_of_gt (show 0 < decay from positive)) realPart
  apply (div_eq_iff nonzeroRate).mpr
  linear_combination -relation

theorem the_abel_relaxation_origin_has_a_finite_static_gain
    (kernel relaxation : Real → Complex) (tail : AbelTailAt kernel relaxation) :
    Periodic.AbelLimitAt kernel 0 (relaxation 0) := by
  have origin := tail 0 le_rfl
  simpa only [Periodic.AbelLimitAt, Periodic.RegulatedFiniteAt, Periodic.regulatedAdmittance,
    TailFiniteAt, regulatedTail, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero] using origin

namespace FiniteSignals

variable {Index : Type*} [Fintype Index]

theorem the_damped_fourier_integrand_shifts_only_the_frequency
    (coefficient : Index → Complex) (frequency : Index → Real) (decay probe time : Real) :
    signal coefficient frequency time *
        Complex.exp (-(decay : Complex) * time - Complex.I * probe * time) =
      signal coefficient (fun index => frequency index - probe) time * Complex.exp (-(decay : Complex) * time) := by
  simp only [signal, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro index _
  simp only [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem every_finite_signal_has_an_admitted_regulated_fourier_transform
    (coefficient : Index → Complex) (frequency : Index → Real) (decay probe : Real)
    (positive : 0 < decay) : Periodic.RegulatedFiniteAt (signal coefficient frequency) decay probe := by
  have finite := every_finite_signal_has_an_admitted_damped_tail
    coefficient (fun index => frequency index - probe) decay 0 positive
  apply finite.congr
  exact Eventually.of_forall (fun time =>
    (the_damped_fourier_integrand_shifts_only_the_frequency coefficient frequency decay probe time).symm)

theorem every_finite_signal_has_a_vanishing_regulated_fourier_boundary
    (coefficient : Index → Complex) (frequency : Index → Real) (decay probe : Real)
    (positive : 0 < decay) :
    Tendsto (fun time => signal coefficient frequency time *
      Complex.exp (-(decay : Complex) * time - Complex.I * probe * time)) atTop (𝓝 0) := by
  have limit := every_finite_signal_has_a_vanishing_damped_boundary
    coefficient (fun index => frequency index - probe) decay positive
  apply limit.congr'
  exact Eventually.of_forall (fun time =>
    (the_damped_fourier_integrand_shifts_only_the_frequency coefficient frequency decay probe time).symm)

theorem the_actual_regulated_fourier_transform_is_the_shifted_line_sum
    (coefficient : Index → Complex) (frequency : Index → Real) (decay probe : Real)
    (positive : 0 < decay) :
    Periodic.regulatedAdmittance (signal coefficient frequency) decay probe =
      ∑ index, coefficient index / ((decay : Complex) - Complex.I * ((frequency index - probe : Real) : Complex)) := by
  have integralEquality : Periodic.regulatedAdmittance (signal coefficient frequency) decay probe =
      regulatedTail (signal coefficient (fun index => frequency index - probe)) decay 0 := by
    exact integral_congr_ae (Eventually.of_forall
      (the_damped_fourier_integrand_shifts_only_the_frequency coefficient frequency decay probe))
  rw [integralEquality, the_actual_finite_signal_tail_is_the_sum_of_line_tails _ _ decay 0 positive]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]

end FiniteSignals

end

end Relaxation

namespace Relaxation

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter QuantumDensity
open scoped Topology BigOperators

noncomputable section

theorem the_cutoff_oscillator_source_is_an_actual_damped_past_integrand
    (coefficient : Complex) (frequency decay amplitude time source : Real) :
    coefficient * Complex.exp (Complex.I * frequency * ((time - source : Real) : Complex)) *
        (removedForce decay amplitude source : Complex) =
      (Iic (0 : Real)).indicator (fun source =>
        (coefficient * amplitude * Complex.exp (Complex.I * frequency * time)) *
          Complex.exp (((decay : Complex) - Complex.I * frequency) * source)) source := by
  by_cases past : source ≤ 0
  · simp only [removedForce, if_pos past, indicator_of_mem (show source ∈ Iic (0 : Real) from past),
      Complex.ofReal_mul, Complex.ofReal_exp]
    rw [show coefficient * Complex.exp (Complex.I * frequency * ((time - source : Real) : Complex)) *
        ((amplitude : Complex) * Complex.exp ((decay : Complex) * source)) =
      (coefficient * amplitude) * (Complex.exp (Complex.I * frequency * ((time - source : Real) : Complex)) *
        Complex.exp ((decay : Complex) * source)) by ring, ← Complex.exp_add]
    simp only [mul_assoc, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  · simp only [removedForce, if_neg past, Complex.ofReal_zero, mul_zero,
      indicator_of_notMem (show source ∉ Iic (0 : Real) from past)]

theorem the_cutoff_oscillator_has_an_integrable_past_source
    (coefficient : Complex) (frequency decay amplitude time : Real) (positive : 0 < decay) :
    IntegrableOn (fun source : Real => coefficient * Complex.exp (Complex.I * frequency * ((time - source : Real) : Complex)) *
      (removedForce decay amplitude source : Complex)) (Iic time) := by
  have rate : 0 < ((decay : Complex) - Complex.I * frequency).re := by simpa using positive
  have finite := (integrableOn_exp_mul_complex_Iic rate 0).const_mul
    (coefficient * amplitude * Complex.exp (Complex.I * frequency * time))
  simp_rw [the_cutoff_oscillator_source_is_an_actual_damped_past_integrand]
  exact (IntegrableOn.integrable_indicator finite measurableSet_Iic).integrableOn

theorem the_cutoff_oscillator_has_a_computed_past_integral
    (coefficient : Complex) (frequency decay amplitude time : Real) (positive : 0 < decay) :
    (∫ source in Iic time, coefficient * Complex.exp (Complex.I * frequency * ((time - source : Real) : Complex)) *
      (removedForce decay amplitude source : Complex)) =
      coefficient * amplitude * Complex.exp (Complex.I * frequency * time) *
        Complex.exp (((decay : Complex) - Complex.I * frequency) * (min time 0 : Real)) /
          ((decay : Complex) - Complex.I * frequency) := by
  have rate : 0 < ((decay : Complex) - Complex.I * frequency).re := by simpa using positive
  simp_rw [the_cutoff_oscillator_source_is_an_actual_damped_past_integrand]
  rw [setIntegral_indicator measurableSet_Iic, Iic_inter_Iic, integral_const_mul,
    integral_exp_mul_complex_Iic rate]
  ring

namespace FiniteCanonical

variable {State : Type} [Fintype State] [DecidableEq State]

def sourceCoefficient (energy : State → Real) (inverseTemperature : Real)
    (coupling : Matrix State State Complex) (row column : State) : Complex :=
  coupling row column * (((FiniteEnergyBasis.ensemble energy inverseTemperature).density column : Complex) -
    (FiniteEnergyBasis.ensemble energy inverseTemperature).density row)

def sourceFrequency (energy : State → Real) (hbar : Real) (row column : State) : Real :=
  (energy column - energy row) / hbar

theorem the_actual_transported_matrix_source_has_its_energy_frequency
    (energy : State → Real) (inverseTemperature hbar lag : Real)
    (coupling observable : Matrix State State Complex) (row column : State) :
    (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).transportedSource lag row column =
      sourceCoefficient energy inverseTemperature coupling row column *
        Complex.exp (Complex.I * sourceFrequency energy hbar row column * lag) := by
  simp only [transportedSource, QuantumDensity.commutator, FiniteEnergyBasis.data, FiniteEnergyBasis.evolution,
    FiniteEnergyBasis.thermalDensity, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.sub_apply, sourceCoefficient, sourceFrequency]
  rw [show Complex.exp (-Complex.I * ((energy row * lag / hbar : Real) : Complex)) *
        (coupling row column * ((FiniteEnergyBasis.ensemble energy inverseTemperature).density column : Complex) -
          ((FiniteEnergyBasis.ensemble energy inverseTemperature).density row : Complex) * coupling row column) *
        Complex.exp (-Complex.I * ((energy column * -lag / hbar : Real) : Complex)) =
      (coupling row column * (((FiniteEnergyBasis.ensemble energy inverseTemperature).density column : Complex) -
        (FiniteEnergyBasis.ensemble energy inverseTemperature).density row)) *
          (Complex.exp (-Complex.I * ((energy row * lag / hbar : Real) : Complex)) *
            Complex.exp (-Complex.I * ((energy column * -lag / hbar : Real) : Complex))) by ring]
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem the_actual_removed_density_has_a_computed_matrix_entry
    (energy : State → Real) (inverseTemperature hbar decay amplitude time : Real) (positive : 0 < decay)
    (coupling observable : Matrix State State Complex) (row column : State) :
    (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).firstOrderDensity
        (removedForce decay amplitude) time row column =
      -(1 / (Complex.I * (hbar : Complex))) *
        (sourceCoefficient energy inverseTemperature coupling row column * amplitude *
          Complex.exp (Complex.I * sourceFrequency energy hbar row column * time) *
          Complex.exp (((decay : Complex) - Complex.I * sourceFrequency energy hbar row column) * (min time 0 : Real)) /
          ((decay : Complex) - Complex.I * sourceFrequency energy hbar row column)) := by
  change -(1 / (Complex.I * (hbar : Complex))) *
    (∫ source in Iic time, (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).transportedSource
      (time - source) row column * (removedForce decay amplitude source : Complex)) = _
  simp_rw [the_actual_transported_matrix_source_has_its_energy_frequency]
  rw [the_cutoff_oscillator_has_a_computed_past_integral _ _ _ _ _ positive]

theorem entrywise_integrals_derive_the_actual_weak_density_solution
    (energy : State → Real) (inverseTemperature hbar : Real)
    (coupling observable : Matrix State State Complex) (force : Real → Real) (time : Real)
    (finite : ∀ row column, IntegrableOn (fun source =>
      (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).transportedSource
        (time - source) row column * (force source : Complex)) (Iic time)) :
    (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).DensityCalculationAt force time := by
  intro test _admitted
  have finiteTest (row column : State) := (finite row column).mul_const (test column row)
  have sumFinite := integrable_finset_sum Finset.univ (fun row _ =>
    integrable_finset_sum Finset.univ (fun column _ => finiteTest row column))
  refine ⟨(hasSum_fintype _).summable, ?_, ?_⟩
  · simpa only [FiniteEnergyBasis.data, Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Finset.sum_mul, mul_right_comm] using sumFinite
  · change (∑ row, ∑ column,
      (-(1 / (Complex.I * (hbar : Complex))) * ∫ source in Iic time,
        (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).transportedSource
          (time - source) row column * (force source : Complex)) * test column row) =
      -(1 / (Complex.I * (hbar : Complex))) * ∫ source in Iic time,
        (∑ row, ∑ column, (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).transportedSource
          (time - source) row column * test column row) * (force source : Complex)
    simp_rw [Finset.sum_mul, mul_right_comm _ (test _ _)]
    rw [integral_finset_sum _ (fun row _ => integrable_finset_sum _ (fun column _ => finiteTest row column))]
    simp_rw [integral_finset_sum _ (fun column _ => finiteTest _ column),
      integral_mul_const, Finset.mul_sum]
    congr 1
    funext row
    congr 1
    funext column
    ring

theorem the_finite_removed_density_has_its_actual_weak_integral
    (energy : State → Real) (inverseTemperature hbar decay amplitude time : Real) (positive : 0 < decay)
    (coupling observable : Matrix State State Complex) :
    (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).DensityCalculationAt
      (removedForce decay amplitude) time := by
  apply entrywise_integrals_derive_the_actual_weak_density_solution
  intro row column
  simp_rw [the_actual_transported_matrix_source_has_its_energy_frequency]
  exact the_cutoff_oscillator_has_an_integrable_past_source _ _ decay amplitude time positive

theorem the_removed_density_before_cutoff_is_the_switching_exponential
    (energy : State → Real) (inverseTemperature hbar decay amplitude time : Real) (positive : 0 < decay)
    (coupling observable : Matrix State State Complex) (row column : State) (past : time ≤ 0) :
    (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).firstOrderDensity
        (removedForce decay amplitude) time row column =
      (-(1 / (Complex.I * (hbar : Complex))) * sourceCoefficient energy inverseTemperature coupling row column *
        amplitude / ((decay : Complex) - Complex.I * sourceFrequency energy hbar row column)) *
          Complex.exp ((decay : Complex) * time) := by
  rw [the_actual_removed_density_has_a_computed_matrix_entry _ _ _ _ _ _ positive, min_eq_left past]
  have exponential : Complex.exp (Complex.I * sourceFrequency energy hbar row column * time) *
      Complex.exp (((decay : Complex) - Complex.I * sourceFrequency energy hbar row column) * time) =
        Complex.exp ((decay : Complex) * time) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [show sourceCoefficient energy inverseTemperature coupling row column * amplitude *
        Complex.exp (Complex.I * sourceFrequency energy hbar row column * time) *
        Complex.exp (((decay : Complex) - Complex.I * sourceFrequency energy hbar row column) * time) =
      (sourceCoefficient energy inverseTemperature coupling row column * amplitude) *
        (Complex.exp (Complex.I * sourceFrequency energy hbar row column * time) *
          Complex.exp (((decay : Complex) - Complex.I * sourceFrequency energy hbar row column) * time)) by ring,
    exponential]
  ring

theorem the_removed_density_after_cutoff_has_the_free_energy_phase
    (energy : State → Real) (inverseTemperature hbar decay amplitude time : Real) (positive : 0 < decay)
    (coupling observable : Matrix State State Complex) (row column : State) (after : 0 ≤ time) :
    (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).firstOrderDensity
        (removedForce decay amplitude) time row column =
      (-(1 / (Complex.I * (hbar : Complex))) * sourceCoefficient energy inverseTemperature coupling row column *
        amplitude / ((decay : Complex) - Complex.I * sourceFrequency energy hbar row column)) *
          Complex.exp (Complex.I * sourceFrequency energy hbar row column * time) := by
  rw [the_actual_removed_density_has_a_computed_matrix_entry _ _ _ _ _ _ positive, min_eq_right after]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  ring

theorem the_removed_density_has_the_actual_remote_past_preparation
    (energy : State → Real) (inverseTemperature hbar decay amplitude : Real) (positive : 0 < decay)
    (coupling observable : Matrix State State Complex) :
    (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).RetardedBoundaryAt
      (removedForce decay amplitude) := by
  refine ⟨positive_switching_prepares_the_removed_force_in_the_remote_past decay amplitude positive, ?_⟩
  intro test _admitted
  have exponential : Tendsto (fun time : Real => Complex.exp ((decay : Complex) * time)) atBot (𝓝 0) := by
    simpa only [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp
        (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.pos_mul_atBot positive tendsto_id))
  have entry (row column : State) : Tendsto
      (fun time => (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).firstOrderDensity
        (removedForce decay amplitude) time row column) atBot (𝓝 0) := by
    have result := exponential.const_mul
      (-(1 / (Complex.I * (hbar : Complex))) * sourceCoefficient energy inverseTemperature coupling row column *
        amplitude / ((decay : Complex) - Complex.I * sourceFrequency energy hbar row column))
    simp only [mul_zero] at result
    apply result.congr'
    filter_upwards [Iic_mem_atBot (0 : Real)] with time past
    exact (the_removed_density_before_cutoff_is_the_switching_exponential
      energy inverseTemperature hbar decay amplitude time positive coupling observable row column past).symm
  have result := tendsto_finset_sum Finset.univ (fun row _ =>
    tendsto_finset_sum Finset.univ (fun column _ => (entry row column).mul_const (test column row)))
  simpa only [FiniteEnergyBasis.data, Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, zero_mul, Finset.sum_const_zero] using result

theorem the_post_cutoff_density_entries_solve_the_free_generator
    (energy : State → Real) (inverseTemperature hbar decay amplitude time : Real) (positive : 0 < decay)
    (coupling observable : Matrix State State Complex) (row column : State) (after : 0 < time) :
    HasDerivAt (fun elapsed => (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).firstOrderDensity
      (removedForce decay amplitude) elapsed row column)
      ((Complex.I * sourceFrequency energy hbar row column) *
        (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).firstOrderDensity
          (removedForce decay amplitude) time row column) time := by
  have exponential := ((hasDerivAt_id time).ofReal_comp.const_mul
    (Complex.I * sourceFrequency energy hbar row column)).cexp
  simp only [id_eq, Complex.ofReal_one, mul_one] at exponential
  have result := exponential.const_mul
    (-(1 / (Complex.I * (hbar : Complex))) * sourceCoefficient energy inverseTemperature coupling row column *
      amplitude / ((decay : Complex) - Complex.I * sourceFrequency energy hbar row column))
  have equality : (fun elapsed => (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).firstOrderDensity
      (removedForce decay amplitude) elapsed row column) =ᶠ[𝓝 time]
      (fun elapsed => (-(1 / (Complex.I * (hbar : Complex))) * sourceCoefficient energy inverseTemperature coupling row column *
        amplitude / ((decay : Complex) - Complex.I * sourceFrequency energy hbar row column)) *
          Complex.exp (Complex.I * sourceFrequency energy hbar row column * elapsed)) := by
    filter_upwards [Ioi_mem_nhds after] with elapsed later
    exact the_removed_density_after_cutoff_has_the_free_energy_phase
      energy inverseTemperature hbar decay amplitude elapsed positive coupling observable row column later.le
  convert result.congr_of_eventuallyEq equality using 1
  rw [the_removed_density_after_cutoff_has_the_free_energy_phase
    energy inverseTemperature hbar decay amplitude time positive coupling observable row column after.le]
  ring

theorem the_removed_density_solves_the_actual_post_cutoff_weak_equation
    (energy : State → Real) (inverseTemperature hbar decay amplitude time : Real) (positive : 0 < decay)
    (coupling observable : Matrix State State Complex) (after : 0 < time) :
    (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).LinearizedEquationAt
      (removedForce decay amplitude) time := by
  intro test _admitted
  have result := HasDerivAt.fun_sum (u := Finset.univ) (fun row _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun column _ =>
      (the_post_cutoff_density_entries_solve_the_free_generator energy inverseTemperature hbar decay amplitude time
        positive coupling observable row column after).mul_const (test column row)))
  convert result using 1
  let variation := (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).firstOrderDensity
    (removedForce decay amplitude) time
  have generator : (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).linearizedGenerator
      (removedForce decay amplitude) time =
      fun row column => ((energy row - energy column : Real) : Complex) * variation row column := by
    rw [linearizedGenerator, the_removed_force_vanishes_after_the_cutoff decay amplitude time after]
    simp only [Complex.ofReal_zero, zero_smul, sub_zero]
    change QuantumDensity.commutator (Matrix.diagonal (fun state => (energy state : Complex))) variation = _
    ext row column
    simp only [QuantumDensity.commutator, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Complex.ofReal_sub]
    ring
  change (1 / (Complex.I * (hbar : Complex))) * Matrix.trace
    ((FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).linearizedGenerator
      (removedForce decay amplitude) time * test) = _
  rw [generator]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro column _
  change (1 / (Complex.I * (hbar : Complex))) *
    (((energy row - energy column : Real) : Complex) * variation row column * test column row) =
      (Complex.I * ((sourceFrequency energy hbar row column : Real) : Complex) * variation row column) * test column row
  simp only [sourceFrequency]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
  ring

theorem the_finite_canonical_trace_domains_are_actual_sums
    (energy : State → Real) (inverseTemperature hbar : Real)
    (coupling observable : Matrix State State Complex) :
    (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).CyclicTraceRuleAt ∧
    (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).SourceCyclicityAt ∧
    (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).TraceStarRuleAt ∧
    (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).KernelRealityDomainAt ∧
    (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).cyclicAdmissible coupling
      (FiniteEnergyBasis.thermalDensity energy inverseTemperature) := by
  refine ⟨?_, ?_, ?_, ?_, (hasSum_fintype _).summable, (hasSum_fintype _).summable⟩
  · intro left right _admitted
    exact Matrix.trace_mul_comm left right
  · intro lag _after test _admitted
    exact ⟨(hasSum_fintype _).summable, (hasSum_fintype _).summable⟩
  · intro operator _admitted
    exact Matrix.trace_conjTranspose operator
  · intro lag _after
    exact ⟨(hasSum_fintype _).summable, (hasSum_fintype _).summable, (hasSum_fintype _).summable⟩

theorem the_finite_canonical_removed_density_converges_to_the_derived_relaxation
    [Nonempty State] (energy : State → Real) (inverseTemperature hbar amplitude time : Real) (nonzero : hbar ≠ 0)
    (coupling observable : Matrix State State Complex) (after : 0 ≤ time) :
    Tendsto (fun decay => (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).meanVariation
      (removedForce decay amplitude) time) (𝓝[>] 0)
      (𝓝 ((amplitude : Complex) * canonicalRelaxation (FiniteEnergyBasis.family energy inverseTemperature coupling observable) hbar time)) := by
  have tail := the_actual_finite_canonical_operator_has_abel_relaxation energy inverseTemperature hbar nonzero coupling observable
  have result := an_abel_tail_predicts_the_actual_fixed_time_removed_response _ _ tail amplitude time after
  have traceRules := the_finite_canonical_trace_domains_are_actual_sums energy inverseTemperature hbar coupling observable
  apply result.congr'
  filter_upwards [self_mem_nhdsWithin] with decay positive
  exact ((FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).the_weak_density_solution_derives_the_quantum_after_effect_response
      traceRules.1 traceRules.2.1 (hasSum_fintype _).summable _ time
      (the_finite_removed_density_has_its_actual_weak_integral energy inverseTemperature hbar decay amplitude time
        positive coupling observable)).2.symm

theorem the_finite_canonical_model_satisfies_the_regulated_fourier_domains
    [Nonempty State] (energy : State → Real) (inverseTemperature hbar : Real)
    (coupling observable : Matrix State State Complex) (decay frequency : Real) (positive : 0 < decay) :
    (∀ time, DifferentiableAt Real (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).kernel time) ∧
    FourierDerivativeDomainAt (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).kernel
      (deriv (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).kernel) decay frequency ∧
    FourierDerivativeDomainAt (canonicalRelaxation (FiniteEnergyBasis.family energy inverseTemperature coupling observable) hbar)
      (fun time => -(FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).kernel time) decay frequency := by
  let family := FiniteEnergyBasis.family energy inverseTemperature coupling observable
  let kernel := (FiniteEnergyBasis.data energy inverseTemperature hbar coupling observable).kernel
  let coefficients := fun states : State × State => (1 / (Complex.I * (hbar : Complex))) *
    (family.canonicalForwardIntegrand states - family.canonicalBackwardIntegrand states)
  let frequencies := fun states : State × State => family.pairEnergyGap states / hbar
  have response : kernel = FiniteSignals.signal coefficients frequencies :=
    funext (fun time => the_actual_operator_response_is_a_finite_signal energy inverseTemperature hbar time coupling observable)
  have correlation : EnergyBasis.canonicalTimeCorrelation family hbar =
      FiniteSignals.signal (Index := State × State) family.canonicalResponsePairIntegrand frequencies :=
    funext (fun time => the_actual_canonical_correlation_is_a_finite_signal energy inverseTemperature hbar time coupling observable)
  have differentiated (time : Real) := FiniteSignals.the_actual_finite_signal_has_its_frequency_weighted_derivative
    coefficients frequencies time
  have derivative : deriv kernel = FiniteSignals.signal
      (fun states => Complex.I * frequencies states * coefficients states) frequencies := by
    funext time
    rw [response]
    exact (differentiated time).deriv
  have responseFinite : Periodic.RegulatedFiniteAt kernel decay frequency := by
    rw [response]
    exact FiniteSignals.every_finite_signal_has_an_admitted_regulated_fourier_transform _ _ _ _ positive
  have correlationFinite : Periodic.RegulatedFiniteAt (EnergyBasis.canonicalTimeCorrelation family hbar) decay frequency := by
    rw [correlation]
    exact FiniteSignals.every_finite_signal_has_an_admitted_regulated_fourier_transform _ _ _ _ positive
  have correlationBoundary : Tendsto (fun time => EnergyBasis.canonicalTimeCorrelation family hbar time *
      Complex.exp (-(decay : Complex) * time - Complex.I * frequency * time)) atTop (𝓝 0) := by
    rw [correlation]
    exact FiniteSignals.every_finite_signal_has_a_vanishing_regulated_fourier_boundary _ _ _ _ positive
  let invariant := (family.ensemble.inverseTemperature : Complex) * family.invariantCorrelationWeight
  have constantSignal : FiniteSignals.signal (fun _ : Unit => invariant) (fun _ => 0) = fun _ => invariant := by
    funext time
    simp [FiniteSignals.signal]
  have constantFinite := FiniteSignals.every_finite_signal_has_an_admitted_regulated_fourier_transform
    (fun _ : Unit => invariant) (fun _ => 0) decay frequency positive
  have constantBoundary := FiniteSignals.every_finite_signal_has_a_vanishing_regulated_fourier_boundary
    (fun _ : Unit => invariant) (fun _ => 0) decay frequency positive
  rw [constantSignal] at constantFinite constantBoundary
  refine ⟨?_, ⟨responseFinite, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro time
    change DifferentiableAt Real kernel time
    rw [response]
    exact (differentiated time).differentiableAt
  · change Periodic.RegulatedFiniteAt (deriv kernel) decay frequency
    rw [derivative]
    exact FiniteSignals.every_finite_signal_has_an_admitted_regulated_fourier_transform _ _ _ _ positive
  · change Tendsto (fun time => kernel time * Complex.exp (-(decay : Complex) * time - Complex.I * frequency * time)) _ _
    rw [response]
    exact FiniteSignals.every_finite_signal_has_a_vanishing_regulated_fourier_boundary _ _ _ _ positive
  · apply (correlationFinite.sub constantFinite).congr
    apply Eventually.of_forall
    intro time
    change EnergyBasis.canonicalTimeCorrelation family hbar time *
      Complex.exp (-(decay : Complex) * time - Complex.I * frequency * time) -
        invariant * Complex.exp (-(decay : Complex) * time - Complex.I * frequency * time) =
      (EnergyBasis.canonicalTimeCorrelation family hbar time - invariant) *
        Complex.exp (-(decay : Complex) * time - Complex.I * frequency * time)
    ring
  · apply responseFinite.neg.congr
    apply Eventually.of_forall
    intro time
    change -(kernel time * Complex.exp (-(decay : Complex) * time - Complex.I * frequency * time)) =
      (-kernel time) * Complex.exp (-(decay : Complex) * time - Complex.I * frequency * time)
    ring
  · have result := correlationBoundary.sub constantBoundary
    simp only [sub_zero] at result
    apply result.congr'
    apply Eventually.of_forall
    intro time
    change EnergyBasis.canonicalTimeCorrelation family hbar time *
      Complex.exp (-(decay : Complex) * time - Complex.I * frequency * time) -
        invariant * Complex.exp (-(decay : Complex) * time - Complex.I * frequency * time) =
      (EnergyBasis.canonicalTimeCorrelation family hbar time - invariant) *
        Complex.exp (-(decay : Complex) * time - Complex.I * frequency * time)
    ring

end FiniteCanonical

end

end Relaxation

namespace RelaxationControls

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter QuantumDensity Relaxation TwoLevelControls
open PhysicsLogic.Framework.ThermalTransitionSpectrum
open scoped Topology BigOperators

noncomputable section

local instance : MeasurableSpace (Fin 2) := ⊤

theorem a_finite_nonzero_frequency_gain_does_not_supply_an_abel_relaxation_tail
    (relaxation : Real → Complex) : ¬AbelTailAt (experiment xSpin).kernel relaxation := by
  intro tail
  exact the_resonant_admittance_has_no_finite_abel_limit (relaxation 0)
    (the_abel_relaxation_origin_has_a_finite_static_gain _ _ tail)

def oscillatoryRelaxation : Real → Complex :=
  canonicalRelaxation CanonicalOperatorControls.spectral 2

theorem the_oscillating_canonical_system_has_an_actual_abel_relaxation :
    AbelTailAt CanonicalOperatorControls.model.kernel oscillatoryRelaxation :=
  FiniteCanonical.the_actual_finite_canonical_operator_has_abel_relaxation
    CanonicalOperatorControls.energy 1 2 (by norm_num) xSpin ySpin

theorem the_canonical_cross_relaxation_has_its_computed_sinusoidal_value (time : Real) :
    oscillatoryRelaxation time = ((-2 / (3 * Real.log 2) * Real.sin (Real.log 2 * time / 2) : Real) : Complex) := by
  have positive : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have suppressed : Real.exp (-Real.log (2 : Real)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have upward : canonicalThermalKernel 1 (Real.log 2) = 1 / (2 * Real.log 2) := by
    rw [canonical_thermal_kernel_at_nonzero_gap _ _ positive.ne']
    norm_num [suppressed]
    ring
  have downward : canonicalThermalKernel 1 (-Real.log 2) = 1 / Real.log 2 := by
    rw [canonical_thermal_kernel_at_nonzero_gap _ _ (neg_ne_zero.mpr positive.ne')]
    norm_num [Real.exp_log (by norm_num : (0 : Real) < 2)]
  have invariant : CanonicalOperatorControls.spectral.invariantCorrelationWeight = 0 := by
    have projected : TransitionSlice.invariantPart (FiniteEnergyBasis.ensemble CanonicalOperatorControls.energy 1) xSpin = 0 := by
      funext initial final
      fin_cases initial <;> fin_cases final <;>
        norm_num [TransitionSlice.invariantPart, CanonicalOperatorControls.energy, xSpin, positive.ne', positive.ne]
    change (∫ states : Fin 2 × Fin 2,
      ((FiniteEnergyBasis.ensemble CanonicalOperatorControls.energy 1).density states.1 : Complex) *
        (TransitionSlice.invariantPart (FiniteEnergyBasis.ensemble CanonicalOperatorControls.energy 1) xSpin states.1 states.2 *
          TransitionSlice.invariantPart (FiniteEnergyBasis.ensemble CanonicalOperatorControls.energy 1) ySpin states.2 states.1)
            ∂(Measure.count.prod Measure.count)) = 0
    rw [projected]
    simp
  simp only [oscillatoryRelaxation, canonicalRelaxation, invariant, mul_zero, sub_zero]
  change (∫ states : Fin 2 × Fin 2, EnergyBasis.phase CanonicalOperatorControls.spectral 2 time states *
    CanonicalOperatorControls.spectral.canonicalResponsePairIntegrand states ∂(Measure.count.prod Measure.count)) = _
  rw [FiniteEnergyBasis.the_actual_state_pair_integral_is_the_finite_double_sum]
  simp only [Fin.sum_univ_two]
  dsimp only [EnergyBasis.phase, SpectralFamily.canonicalResponsePairIntegrand, SpectralFamily.pairEnergyGap,
    SpectralFamily.canonicalForwardIntegrand, CanonicalOperatorControls.spectral, FiniteEnergyBasis.family]
  norm_num [CanonicalOperatorControls.energy, xSpin, ySpin, upward, downward, canonical_thermal_kernel_at_zero,
    CanonicalOperatorControls.the_two_gibbs_populations_are_fixed_by_the_declared_hamiltonian.1,
    CanonicalOperatorControls.the_two_gibbs_populations_are_fixed_by_the_declared_hamiltonian.2]
  rw [Complex.sin]
  ring_nf

theorem the_abel_relaxation_has_no_ordinary_late_time_limit (limit : Complex) :
    ¬Tendsto oscillatoryRelaxation atTop (𝓝 limit) := by
  intro ordinary
  have logPositive : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have periodPositive : 0 < 4 * Real.pi / Real.log 2 := div_pos (by positivity) logPositive
  have times : Tendsto (fun n : Nat => (n : Real) * (4 * Real.pi / Real.log 2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const periodPositive
  have zeroSequence : Tendsto (fun _ : Nat => (0 : Complex)) atTop (𝓝 limit) := by
    apply (ordinary.comp times).congr'
    apply Eventually.of_forall
    intro n
    dsimp only [Function.comp_def]
    rw [the_canonical_cross_relaxation_has_its_computed_sinusoidal_value]
    have angle : Real.log 2 * ((n : Real) * (4 * Real.pi / Real.log 2)) / 2 = (n : Real) * (2 * Real.pi) := by
      field_simp
      ring
    rw [angle, show Real.sin ((n : Real) * (2 * Real.pi)) = 0 by
      simpa using Real.sin_add_nat_mul_two_pi 0 n]
    norm_num
  have shifted := tendsto_atTop_add_const_left atTop (Real.pi / Real.log 2) times
  have nonzeroSequence : Tendsto (fun _ : Nat => ((-2 / (3 * Real.log 2) : Real) : Complex)) atTop (𝓝 limit) := by
    apply (ordinary.comp shifted).congr'
    apply Eventually.of_forall
    intro n
    dsimp only [Function.comp_def]
    rw [the_canonical_cross_relaxation_has_its_computed_sinusoidal_value]
    have angle : Real.log 2 * (Real.pi / Real.log 2 + (n : Real) * (4 * Real.pi / Real.log 2)) / 2 =
        Real.pi / 2 + (n : Real) * (2 * Real.pi) := by
      field_simp
      ring
    rw [angle, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one]
  have zero : (0 : Complex) = limit := tendsto_nhds_unique tendsto_const_nhds zeroSequence
  have nonzero : ((-2 / (3 * Real.log 2) : Real) : Complex) = limit :=
    tendsto_nhds_unique tendsto_const_nhds nonzeroSequence
  have contradiction : (-2 / (3 * Real.log 2) : Real) = 0 := by exact_mod_cast nonzero.trans zero.symm
  exact (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) logPositive.ne')) contradiction

def degenerateModel : QuantumDensity Op := FiniteEnergyBasis.data (fun _ : Fin 2 => 0) 1 1 zSpin zSpin

def degenerateFamily : SpectralFamily (Fin 2 × Fin 2) :=
  FiniteEnergyBasis.family (fun _ : Fin 2 => 0) 1 zSpin zSpin

theorem the_degenerate_gibbs_populations_are_computed (state : Fin 2) :
    (FiniteEnergyBasis.ensemble (fun _ : Fin 2 => 0) 1).density state = 1 / 2 := by
  have partition : (FiniteEnergyBasis.ensemble (fun _ : Fin 2 => 0) 1).partition = 2 := by
    change (∫ _state : Fin 2, Real.exp (-1 * 0) ∂Measure.count) = 2
    rw [integral_count, Fin.sum_univ_two]
    norm_num
  norm_num [CanonicalEnsemble.density, CanonicalEnsemble.boltzmannWeight, partition]

theorem the_degenerate_background_is_an_actual_normalized_canonical_system :
    degenerateModel.PhysicalAt ∧ degenerateModel.NaturalMotionAt ∧
      EnergyBasis.RepresentsOperatorsAt degenerateFamily (FiniteEnergyBasis.basis (fun _ : Fin 2 => 0) 1) degenerateModel := by
  have hermitian : star zSpin = zSpin := by
    ext row column
    fin_cases row <;> fin_cases column <;> norm_num [zSpin, Matrix.star_apply]
  exact ⟨FiniteEnergyBasis.the_same_thermal_operator_model_has_the_required_physical_state _ 1 1 zSpin zSpin
    (by norm_num) hermitian hermitian,
    FiniteEnergyBasis.the_finite_energy_evolution_has_the_actual_declared_generator _ 1 1 zSpin zSpin,
    FiniteEnergyBasis.the_finite_operator_system_has_one_faithful_canonical_spectral_family _ 1 1 zSpin zSpin⟩

theorem the_degenerate_density_is_the_maximally_mixed_state :
    degenerateModel.equilibrium = (1 / 2 : Complex) • (1 : Op) := by
  ext row column
  simp [degenerateModel, FiniteEnergyBasis.data, FiniteEnergyBasis.thermalDensity, the_degenerate_gibbs_populations_are_computed,
    Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]

theorem the_degenerate_isolated_density_has_zero_response (force : Real → Real) (time : Real) :
    degenerateModel.firstOrderDensity force time = 0 ∧ degenerateModel.meanVariation force time = 0 ∧
      degenerateModel.kernel time = 0 := by
  have commutes : QuantumDensity.commutator degenerateModel.coupling degenerateModel.equilibrium = 0 := by
    rw [the_degenerate_density_is_the_maximally_mixed_state]
    simp [QuantumDensity.commutator]
  have first : degenerateModel.firstOrderDensity force time = 0 := by
    ext row column
    change degenerateModel.prefactor * ∫ source in Iic time,
      degenerateModel.transportedSource (time - source) row column * (force source : Complex) = 0
    simp only [transportedSource, commutes, mul_zero, zero_mul, Matrix.zero_apply, integral_zero]
  exact ⟨first, by simp [meanVariation, first], by simp [kernel, commutes]⟩

theorem the_full_degenerate_correlation_is_not_its_isolated_relaxation (time : Real) :
    EnergyBasis.canonicalTimeCorrelation degenerateFamily 1 time = 1 ∧
      canonicalRelaxation degenerateFamily 1 time = 0 := by
  have correlation : EnergyBasis.canonicalTimeCorrelation degenerateFamily 1 time = 1 := by
    rw [EnergyBasis.canonicalTimeCorrelation]
    change (∫ states : Fin 2 × Fin 2, EnergyBasis.canonicalTimeIntegrand degenerateFamily 1 time states
      ∂(Measure.count.prod Measure.count)) = 1
    rw [FiniteEnergyBasis.the_actual_state_pair_integral_is_the_finite_double_sum]
    dsimp only [EnergyBasis.canonicalTimeIntegrand, EnergyBasis.phase,
      SpectralFamily.pairEnergyGap, SpectralFamily.canonicalResponsePairIntegrand,
      SpectralFamily.canonicalForwardIntegrand, degenerateFamily, FiniteEnergyBasis.family]
    norm_num [canonical_thermal_kernel_at_zero, Fin.sum_univ_two, zSpin, the_degenerate_gibbs_populations_are_computed]
  have invariant : degenerateFamily.invariantCorrelationWeight = 1 := by
    change (∫ states : Fin 2 × Fin 2, degenerateFamily.invariantPairIntegrand states
      ∂(Measure.count.prod Measure.count)) = 1
    rw [FiniteEnergyBasis.the_actual_state_pair_integral_is_the_finite_double_sum]
    dsimp only [SpectralFamily.invariantPairIntegrand, TransitionSlice.invariantPart, degenerateFamily, FiniteEnergyBasis.family]
    norm_num [Fin.sum_univ_two, zSpin, the_degenerate_gibbs_populations_are_computed]
  refine ⟨correlation, ?_⟩
  rw [canonicalRelaxation, correlation, invariant]
  norm_num [degenerateFamily, FiniteEnergyBasis.family]

theorem the_full_correlation_derivative_does_not_fix_the_relaxation_normalization :
    (∀ time, HasDerivAt (EnergyBasis.canonicalTimeCorrelation degenerateFamily 1) (-degenerateModel.kernel time) time) ∧
      ¬AbelTailAt degenerateModel.kernel (EnergyBasis.canonicalTimeCorrelation degenerateFamily 1) := by
  refine ⟨fun time => FiniteEnergyBasis.the_same_finite_operator_response_is_the_negative_canonical_time_derivative
    (fun _ : Fin 2 => 0) 1 1 time zSpin zSpin, ?_⟩
  intro wrongTail
  have tail := FiniteCanonical.the_actual_finite_canonical_operator_has_abel_relaxation
    (fun _ : Fin 2 => 0) 1 1 (by norm_num) zSpin zSpin
  have equality := zero_frequency_admittance_is_the_relaxation_origin _ _ _ tail
    (the_abel_relaxation_origin_has_a_finite_static_gain _ _ wrongTail)
  change EnergyBasis.canonicalTimeCorrelation degenerateFamily 1 0 = canonicalRelaxation degenerateFamily 1 0 at equality
  rw [(the_full_degenerate_correlation_is_not_its_isolated_relaxation 0).1,
    (the_full_degenerate_correlation_is_not_its_isolated_relaxation 0).2] at equality
  exact one_ne_zero equality

def perturbedEnergy (field : Real) (state : Fin 2) : Real := if state = 0 then -field else field

def perturbedGibbs (field : Real) : Op := FiniteEnergyBasis.thermalDensity (perturbedEnergy field) 1

def perturbedGibbsMean (field : Real) : Complex := Matrix.trace (perturbedGibbs field * zSpin)

theorem the_perturbed_gibbs_state_uses_the_same_hamiltonian_force_term (field : Real) :
    Matrix.diagonal (fun state => (perturbedEnergy field state : Complex)) =
      degenerateModel.perturbedHamiltonian (fun _ => 1) field 0 := by
  ext row column
  fin_cases row <;> fin_cases column <;>
    norm_num [perturbedEnergy, degenerateModel, FiniteEnergyBasis.data, perturbedHamiltonian,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, zSpin]

theorem every_perturbed_gibbs_state_is_normalized_and_positive (field : Real) :
    Matrix.trace (perturbedGibbs field) = 1 ∧
      ∀ test : Op, 0 ≤ (Matrix.trace (perturbedGibbs field * star test * test)).re ∧
        (Matrix.trace (perturbedGibbs field * star test * test)).im = 0 := by
  have hermitian : star zSpin = zSpin := by
    ext row column
    fin_cases row <;> fin_cases column <;> norm_num [zSpin, Matrix.star_apply]
  have physical := FiniteEnergyBasis.the_same_thermal_operator_model_has_the_required_physical_state
    (perturbedEnergy field) 1 1 zSpin zSpin (by norm_num) hermitian hermitian
  obtain ⟨_hbar, _hamiltonian, _coupling, _rho, _observable, normalized, _stationary, _trace,
    _observableDomain, _identityDomain, _squareDomain, positive, _rest⟩ := physical
  exact ⟨normalized, fun test => positive test (hasSum_fintype _).summable⟩

theorem the_normalized_perturbed_gibbs_mean_is_computed (field : Real) :
    perturbedGibbsMean field = (((Real.exp field - Real.exp (-field)) /
      (Real.exp field + Real.exp (-field)) : Real) : Complex) := by
  have partition : (FiniteEnergyBasis.ensemble (perturbedEnergy field) 1).partition =
      Real.exp field + Real.exp (-field) := by
    change (∫ state : Fin 2, Real.exp (-1 * perturbedEnergy field state) ∂Measure.count) = _
    rw [integral_count, Fin.sum_univ_two]
    norm_num [perturbedEnergy]
  simp only [perturbedGibbsMean, perturbedGibbs, FiniteEnergyBasis.thermalDensity,
    Matrix.diagonal_mul, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  norm_num [CanonicalEnsemble.density, CanonicalEnsemble.boltzmannWeight, partition, perturbedEnergy, zSpin]
  ring

theorem the_perturbed_gibbs_state_has_unit_isothermal_susceptibility :
    HasDerivAt perturbedGibbsMean 1 0 := by
  have upward := Real.hasDerivAt_exp 0
  have downward := ((hasDerivAt_id (0 : Real)).neg).exp
  have quotient := (upward.sub downward).div (upward.add downward) (by norm_num)
  have embedded := quotient.ofReal_comp
  convert embedded using 1
  · funext field
    exact the_normalized_perturbed_gibbs_mean_is_computed field
  · norm_num

theorem the_isolated_preparation_does_not_equal_the_isothermal_susceptibility :
    deriv perturbedGibbsMean 0 = 1 ∧
      degenerateModel.meanVariation (removedForce 1 1) 0 = 0 ∧
      deriv perturbedGibbsMean 0 ≠ degenerateModel.meanVariation (removedForce 1 1) 0 := by
  have isothermal := the_perturbed_gibbs_state_has_unit_isothermal_susceptibility.deriv
  have isolated := (the_degenerate_isolated_density_has_zero_response (removedForce 1 1) 0).2.1
  exact ⟨isothermal, isolated, by rw [isothermal, isolated]; exact one_ne_zero⟩

theorem a_zero_removal_probe_cannot_identify_the_relaxation_curve :
    (∀ reported : Real → Complex, ∀ time, Tendsto
      (fun decay => degenerateModel.meanVariation (removedForce decay 0) time) (𝓝[>] 0)
        (𝓝 ((0 : Complex) * reported time))) ∧
      ¬(∀ time, 0 ≤ time -> (1 : Complex) = canonicalRelaxation degenerateFamily 1 time) := by
  constructor
  · intro reported time
    simp only [(the_degenerate_isolated_density_has_zero_response _ time).2.1, zero_mul]
    exact tendsto_const_nhds
  · intro identified
    have origin := identified 0 le_rfl
    rw [(the_full_degenerate_correlation_is_not_its_isolated_relaxation 0).2] at origin
    exact one_ne_zero origin

end

end RelaxationControls

end FirstOrderResponse

end


structure KuboTypes where
  Regime : Type uRegime
  System : Type uSystem
  Temperature : Type uTemperature
  classicalDegreesOfFreedom : Nat
  Frequency : Type uFrequency
  Force : Type uForce
  Observable : Type uObservable
  Perturbation : Type uPerturbation
  Hamiltonian : Type uHamiltonian
  Field : Type uField
  Component : Type uComponent
  Operator : Type uOperator
  [operatorRing : Ring Operator]
  [operatorAlgebra : Algebra Complex Operator]
  [operatorStarRing : StarRing Operator]
  [operatorStarModule : StarModule Complex Operator]
  ResponseValue : Type uResponseValue
  RelaxationValue : Type uRelaxationValue
  CorrelationValue : Type uCorrelationValue
  AdmittanceValue : Type uAdmittanceValue
  ConductivityValue : Type uConductivityValue
  SusceptibilityValue : Type uSusceptibilityValue
  SumRuleValue : Type uSumRuleValue
  DiffusionValue : Type uDiffusionValue

attribute [instance] KuboTypes.operatorRing KuboTypes.operatorAlgebra
  KuboTypes.operatorStarRing KuboTypes.operatorStarModule

namespace KuboTypes

abbrev Time (_types : KuboTypes) := Real

abbrev PhasePoint (types : KuboTypes) :=
  FirstOrderResponse.CanonicalPhase types.classicalDegreesOfFreedom

end KuboTypes

namespace StaticCanonicalResponse

open MeasureTheory
open ThermalTransitionSpectrum

variable {Frequency : Type*}

def Admissible (family : SpectralFamily Frequency) : Prop :=
  family.ensemble.Normalizable ∧ 0 < family.ensemble.inverseTemperature ∧
    SigmaFinite family.ensemble.stateMeasure ∧ Measurable family.ensemble.energy ∧
    Integrable family.canonicalResponsePairIntegrand family.canonicalPairMeasure ∧
    Integrable family.invariantPairIntegrand family.canonicalPairMeasure ∧
    Integrable (fun state => (family.ensemble.density state : Complex) *
      family.firstOperator state state) family.ensemble.stateMeasure ∧
    Integrable (fun state => (family.ensemble.density state : Complex) *
      family.secondOperator state state) family.ensemble.stateMeasure

/-- Equation (3.15), after the zero-frequency invariant contribution has
been subtracted. Its actual Abel response is derived below from a tail. -/
noncomputable def isolatedStaticAdmittance (family : SpectralFamily Frequency) : Complex :=
  family.canonicalResponseBand Set.univ -
    (family.ensemble.inverseTemperature : Complex) * family.invariantCorrelationWeight

/-- Equation (3.16) uses mean subtraction, not invariant-block subtraction. -/
noncomputable def isothermalAdmittance (family : SpectralFamily Frequency) : Complex :=
  family.canonicalResponseBand Set.univ -
    (family.ensemble.inverseTemperature : Complex) *
      (family.ensemble.operatorMean family.firstOperator * family.ensemble.operatorMean family.secondOperator)

theorem the_relaxation_origin_is_the_isolated_static_state_pair_integral
    (family : SpectralFamily Frequency) (hbar : Real) :
    FirstOrderResponse.Relaxation.canonicalRelaxation family hbar 0 = isolatedStaticAdmittance family := by
  simp [FirstOrderResponse.Relaxation.canonicalRelaxation, isolatedStaticAdmittance,
    FirstOrderResponse.QuantumDensity.EnergyBasis.canonicalTimeCorrelation,
    FirstOrderResponse.QuantumDensity.EnergyBasis.canonicalTimeIntegrand,
    FirstOrderResponse.QuantumDensity.EnergyBasis.phase, SpectralFamily.canonicalResponseBand]

def InvariantFactorization (family : SpectralFamily Frequency) : Prop :=
  family.invariantCorrelationWeight =
    family.ensemble.operatorMean family.firstOperator * family.ensemble.operatorMean family.secondOperator

theorem static_difference_is_invariant_covariance (family : SpectralFamily Frequency) :
    isothermalAdmittance family - isolatedStaticAdmittance family =
      (family.ensemble.inverseTemperature : Complex) *
        (family.invariantCorrelationWeight -
          family.ensemble.operatorMean family.firstOperator *
            family.ensemble.operatorMean family.secondOperator) := by
  unfold isolatedStaticAdmittance isothermalAdmittance
  ring

theorem static_equality_iff_invariant_factorization (family : SpectralFamily Frequency)
    (temperature : 0 < family.ensemble.inverseTemperature) :
    isolatedStaticAdmittance family = isothermalAdmittance family ↔ InvariantFactorization family := by
  have beta : (family.ensemble.inverseTemperature : Complex) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt temperature)
  constructor
  · intro same
    have scaled : (family.ensemble.inverseTemperature : Complex) *
        (family.invariantCorrelationWeight -
          family.ensemble.operatorMean family.firstOperator * family.ensemble.operatorMean family.secondOperator) = 0 := by
      rw [← static_difference_is_invariant_covariance family, same, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp scaled).resolve_left beta)
  · intro factorization
    unfold isolatedStaticAdmittance isothermalAdmittance
    rw [factorization]

theorem isolated_static_response_integrates_nonzero_internal_gaps
    (family : SpectralFamily Frequency) (admissible : Admissible family) :
    isolatedStaticAdmittance family = family.canonicalResponseBand ({0}ᶜ) := by
  rw [isolatedStaticAdmittance,
    ← family.canonical_response_zero_band_is_beta_invariant_weight admissible.2.2.2.1,
    ← family.canonical_response_splits_zero_and_nonzero_gaps
      admissible.2.2.2.1 admissible.2.2.2.2.1]
  ring

end StaticCanonicalResponse

open StaticCanonicalResponse

/-!
Value-level content of Kubo's classical equations (2.8)-(2.10), p. 572.
The mean variation and response kernel use the same canonical phase-space
density, observable, Hamiltonian flow, and force. Actual phase-volume and
past-time integrals replace free integral-evaluation functions. The density
solution and its joint integrability remain explicit calculation inputs.
-/
noncomputable section

open MeasureTheory Set Filter FirstOrderResponse
open scoped Topology

structure AfterEffectFormulaReadout (degrees : Nat) where
  source : ClassicalDensity degrees
  forceAmplitudeValueAt : Real -> Real

namespace AfterEffectFormulaReadout

variable {degrees : Nat}

def timeCoordinateValueAt (_readout : AfterEffectFormulaReadout degrees) (time : Real) : Real := time
def elapsedTimeValueAt (_readout : AfterEffectFormulaReadout degrees) (time source : Real) : Real := time - source
def responseVariationValueAt (readout : AfterEffectFormulaReadout degrees) : Real -> Real :=
  readout.source.meanVariation readout.forceAmplitudeValueAt
def conjugateObservableValueAt (readout : AfterEffectFormulaReadout degrees) := readout.source.coupling
def equilibriumDensityValueAt (readout : AfterEffectFormulaReadout degrees) := readout.source.equilibrium
def poissonBracketValueAt (_readout : AfterEffectFormulaReadout degrees) := @CanonicalPhase.poisson degrees
def evolvedObservableValueAt (readout : AfterEffectFormulaReadout degrees) (lag : Real) (point : CanonicalPhase degrees) :=
  readout.source.observable (readout.source.flow lag point)
def phaseSpaceIntegralValue (readout : AfterEffectFormulaReadout degrees) (integrand : CanonicalPhase degrees -> Real) : Real :=
  ∫ point, integrand point ∂readout.source.phaseMeasure
def pastTimeIntegralValueAt (_readout : AfterEffectFormulaReadout degrees) (integrand : Real -> Real) (time : Real) : Real :=
  ∫ source in Iic time, integrand source
def afterEffectKernelValueAt (readout : AfterEffectFormulaReadout degrees) := readout.source.kernel

def ElapsedTimeIsDifferenceAt (readout : AfterEffectFormulaReadout degrees) : Prop :=
  ∀ time source, readout.elapsedTimeValueAt time source = readout.timeCoordinateValueAt time - readout.timeCoordinateValueAt source

def PastIntegralUsesOnlyNotLaterSourcesAt (readout : AfterEffectFormulaReadout degrees)
    (notLaterThan : Real -> Real -> Prop) : Prop :=
  ∀ left right time, (∀ source, notLaterThan source time -> left source = right source) ->
    readout.pastTimeIntegralValueAt left time = readout.pastTimeIntegralValueAt right time

def PastIntegralRespectsPointwiseEqualityAt (readout : AfterEffectFormulaReadout degrees) : Prop :=
  ∀ left right time, (∀ source, left source = right source) ->
    readout.pastTimeIntegralValueAt left time = readout.pastTimeIntegralValueAt right time

def PastIntegralNegatesAt (readout : AfterEffectFormulaReadout degrees) : Prop :=
  ∀ integrand time, readout.pastTimeIntegralValueAt (fun source => -integrand source) time =
    -readout.pastTimeIntegralValueAt integrand time

def classicalPhaseSpaceIntegrandValueAt (readout : AfterEffectFormulaReadout degrees)
    (lag : Real) (point : CanonicalPhase degrees) : Real :=
  readout.poissonBracketValueAt readout.conjugateObservableValueAt readout.equilibriumDensityValueAt point *
    readout.evolvedObservableValueAt lag point

/-- Original p. 572, equation (2.8), after conserving the phase volume. -/
def EquationTwoEightClassicalResponseAt (readout : AfterEffectFormulaReadout degrees) : Prop :=
  ∀ time, readout.responseVariationValueAt time = -readout.pastTimeIntegralValueAt
    (fun source => readout.phaseSpaceIntegralValue
      (readout.classicalPhaseSpaceIntegrandValueAt (readout.elapsedTimeValueAt time source)) *
        readout.forceAmplitudeValueAt source) time

def EquationTwoNineAfterEffectFunctionAt (readout : AfterEffectFormulaReadout degrees) : Prop :=
  ∀ lag, readout.afterEffectKernelValueAt lag =
    -readout.phaseSpaceIntegralValue (readout.classicalPhaseSpaceIntegrandValueAt lag)

def EquationTwoTenPulseSuperpositionAt (readout : AfterEffectFormulaReadout degrees) : Prop :=
  ∀ time, readout.responseVariationValueAt time = readout.pastTimeIntegralValueAt
    (fun source => readout.afterEffectKernelValueAt (readout.elapsedTimeValueAt time source) *
      readout.forceAmplitudeValueAt source) time

/-- The mean and time response must exist; totalized divergent integrals
cannot supply a finite physical readout. -/
def FiniteResponseAt (readout : AfterEffectFormulaReadout degrees) : Prop :=
  ∀ time, Integrable (fun point =>
    readout.source.firstOrderDensity readout.forceAmplitudeValueAt time point * readout.source.observable point)
      readout.source.phaseMeasure ∧ Retarded.FiniteAt readout.source.kernel readout.forceAmplitudeValueAt time

def EquationsTwoEightThroughTenAt (readout : AfterEffectFormulaReadout degrees)
    (notLaterThan : Real -> Real -> Prop) : Prop :=
  readout.ElapsedTimeIsDifferenceAt ∧ readout.PastIntegralUsesOnlyNotLaterSourcesAt notLaterThan ∧
    readout.PastIntegralRespectsPointwiseEqualityAt ∧ readout.PastIntegralNegatesAt ∧
      readout.EquationTwoEightClassicalResponseAt ∧ readout.EquationTwoNineAfterEffectFunctionAt ∧
        readout.EquationTwoTenPulseSuperpositionAt ∧ readout.FiniteResponseAt ∧ readout.source.ObservableDomainAt

theorem the_actual_past_integral_uses_only_not_later_sources (readout : AfterEffectFormulaReadout degrees) :
    readout.PastIntegralUsesOnlyNotLaterSourcesAt (fun source time => source ≤ time) := by
  intro left right time same
  exact setIntegral_congr_fun measurableSet_Iic (fun source inPast => same source inPast)

theorem the_actual_past_integral_respects_equality (readout : AfterEffectFormulaReadout degrees) :
    readout.PastIntegralRespectsPointwiseEqualityAt := by
  intro left right time same
  exact congrArg (fun integrand => readout.pastTimeIntegralValueAt integrand time) (funext same)

theorem the_actual_past_integral_negates (readout : AfterEffectFormulaReadout degrees) :
    readout.PastIntegralNegatesAt := by
  intro integrand time
  exact integral_neg integrand

theorem equations_two_eight_and_two_nine_yield_equation_two_ten
    (readout : AfterEffectFormulaReadout degrees)
    (pointwise : readout.PastIntegralRespectsPointwiseEqualityAt)
    (negates : readout.PastIntegralNegatesAt)
    (equationEight : readout.EquationTwoEightClassicalResponseAt)
    (equationNine : readout.EquationTwoNineAfterEffectFunctionAt) :
    readout.EquationTwoTenPulseSuperpositionAt := by
  intro time
  rw [equationEight time]
  have integrands := pointwise
    (fun source => readout.afterEffectKernelValueAt (readout.elapsedTimeValueAt time source) *
      readout.forceAmplitudeValueAt source)
    (fun source => -(readout.phaseSpaceIntegralValue
      (readout.classicalPhaseSpaceIntegrandValueAt (readout.elapsedTimeValueAt time source)) *
        readout.forceAmplitudeValueAt source)) time (fun source => by dsimp only; rw [equationNine]; ring)
  rw [integrands, negates]

theorem the_density_calculation_derives_the_printed_after_effect_formulas
    (readout : AfterEffectFormulaReadout degrees) (natural : readout.source.NaturalMotionAt)
    (observableDomain : readout.source.ObservableDomainAt)
    (calculation : ∀ time, readout.source.DensityCalculationAt readout.forceAmplitudeValueAt time) :
    readout.EquationsTwoEightThroughTenAt (fun source time => source ≤ time) := by
  have ten : readout.EquationTwoTenPulseSuperpositionAt := fun time =>
    readout.source.the_density_solution_and_phase_volume_derive_the_after_effect_response
      natural readout.forceAmplitudeValueAt time (calculation time)
  refine ⟨fun _ _ => rfl, readout.the_actual_past_integral_uses_only_not_later_sources,
    readout.the_actual_past_integral_respects_equality, readout.the_actual_past_integral_negates,
    ?_, fun _ => rfl, ten, ?_, observableDomain⟩
  · intro time
    rw [ten time]
    simp only [pastTimeIntegralValueAt, afterEffectKernelValueAt, ClassicalDensity.kernel,
      phaseSpaceIntegralValue, classicalPhaseSpaceIntegrandValueAt, poissonBracketValueAt,
      conjugateObservableValueAt, equilibriumDensityValueAt, evolvedObservableValueAt, neg_mul, integral_neg]
  · intro time
    exact readout.source.the_joint_source_domain_makes_both_measured_integrals_finite
      natural readout.forceAmplitudeValueAt time (calculation time)

namespace Countermodels

def NamedAfterEffectOutputAt (readout : AfterEffectFormulaReadout degrees) : Prop :=
  ∃ source time, readout.timeCoordinateValueAt source ≤ readout.timeCoordinateValueAt time ∧
    readout.forceAmplitudeValueAt source ≠ 0 ∧ readout.responseVariationValueAt time ≠ 0

def canonicalUnitBox : Set (CanonicalPhase 1) :=
  Icc (0 : Fin 1 -> Real) 1 ×ˢ Icc (0 : Fin 1 -> Real) 1

theorem the_canonical_box_has_actual_unit_phase_volume : volume canonicalUnitBox = 1 := by
  change (volume.prod volume) (Icc (0 : Fin 1 -> Real) 1 ×ˢ Icc (0 : Fin 1 -> Real) 1) = 1
  rw [Measure.prod_prod]
  norm_num [Real.volume_Icc_pi]

/-- A proposed nonzero density change for a zero coupling. It is not the
retarded initial-value solution; its apparent response is an actual mean,
not a free response flag or a fabricated integral operation. -/
def wrongNamedAfterEffectOutput : AfterEffectFormulaReadout 1 where
  source := {
    phaseRegion := canonicalUnitBox
    hamiltonian := fun _ => 0
    coupling := fun _ => 0
    equilibrium := fun _ => 1
    observable := fun _ => 1
    flow := fun _ => MeasurableEquiv.refl _
    firstOrderDensity := fun _ _ _ => 1 }
  forceAmplitudeValueAt := Real.exp

theorem the_unsupported_density_change_has_an_actual_unit_mean (time : Real) :
    wrongNamedAfterEffectOutput.responseVariationValueAt time = 1 := by
  simp [responseVariationValueAt, ClassicalDensity.meanVariation, wrongNamedAfterEffectOutput,
    measureReal_def, the_canonical_box_has_actual_unit_phase_volume]

theorem the_zero_coupling_has_an_actual_zero_after_effect_kernel (lag : Real) :
    wrongNamedAfterEffectOutput.afterEffectKernelValueAt lag = 0 := by
  simp [afterEffectKernelValueAt, ClassicalDensity.kernel, wrongNamedAfterEffectOutput,
    CanonicalPhase.poisson]

theorem named_after_effect_output_does_not_supply_equations_two_eight_through_ten :
    NamedAfterEffectOutputAt wrongNamedAfterEffectOutput ∧
      ¬wrongNamedAfterEffectOutput.EquationsTwoEightThroughTenAt
        (fun source time => wrongNamedAfterEffectOutput.timeCoordinateValueAt source ≤
          wrongNamedAfterEffectOutput.timeCoordinateValueAt time) := by
  refine ⟨⟨0, 0, le_refl _, by simp [wrongNamedAfterEffectOutput], ?_⟩, ?_⟩
  · rw [the_unsupported_density_change_has_an_actual_unit_mean]
    norm_num
  · intro formulas
    have ten := formulas.2.2.2.2.2.2.1 0
    simp only [the_unsupported_density_change_has_an_actual_unit_mean,
      the_zero_coupling_has_an_actual_zero_after_effect_kernel, zero_mul, pastTimeIntegralValueAt,
      integral_zero] at ten
    norm_num at ten

set_option backward.isDefEq.respectTransparency false

def qCoordinate : CanonicalPhase 1 →L[Real] Real :=
  (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst Real (Fin 1 -> Real) (Fin 1 -> Real))

def pCoordinate : CanonicalPhase 1 →L[Real] Real :=
  (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd Real (Fin 1 -> Real) (Fin 1 -> Real))

theorem the_coordinate_momentum_bracket_is_the_actual_canonical_one (point : CanonicalPhase 1) :
    CanonicalPhase.poisson qCoordinate pCoordinate point = 1 := by
  unfold CanonicalPhase.poisson
  rw [qCoordinate.fderiv, pCoordinate.fderiv]
  simp [qCoordinate, pCoordinate, CanonicalPhase.coordinateDirection, CanonicalPhase.momentumDirection]

/-- This is a finite-region integration-by-parts diagnostic, not an admitted
confined response: the coupling q moves momentum across the box boundary. -/
theorem normalized_phase_volume_does_not_remove_the_poisson_boundary_term :
    (∫ _point : CanonicalPhase 1, (1 : Real) ∂volume.restrict canonicalUnitBox) = 1 ∧
    (-∫ point : CanonicalPhase 1, CanonicalPhase.poisson qCoordinate (fun _ => 1) point * pCoordinate point
      ∂volume.restrict canonicalUnitBox) = 0 ∧
    (∫ point : CanonicalPhase 1, (1 : Real) * CanonicalPhase.poisson qCoordinate pCoordinate point
      ∂volume.restrict canonicalUnitBox) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [measureReal_def, the_canonical_box_has_actual_unit_phase_volume]
  · simp [CanonicalPhase.poisson]
  · simp [the_coordinate_momentum_bracket_is_the_actual_canonical_one,
      measureReal_def, the_canonical_box_has_actual_unit_phase_volume]

theorem the_named_output_has_a_normalized_stationary_background_and_actual_natural_motion :
    wrongNamedAfterEffectOutput.source.NaturalMotionAt := by
  letI : IsFiniteMeasure (volume.restrict canonicalUnitBox) :=
    ⟨by simp [the_canonical_box_has_actual_unit_phase_volume]⟩
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro point
    rfl
  · intro time point
    rfl
  · intro time
    exact MeasurePreserving.id _
  · intro point time
    simpa [wrongNamedAfterEffectOutput, CanonicalPhase.hamiltonianVelocity] using hasDerivAt_const time point
  · intro point
    simp [wrongNamedAfterEffectOutput, CanonicalPhase.poisson]
  · intro point
    norm_num [wrongNamedAfterEffectOutput]
  · change Integrable (fun _ : CanonicalPhase 1 => (1 : Real)) (volume.restrict canonicalUnitBox)
    exact integrable_const 1
  · simp [wrongNamedAfterEffectOutput, measureReal_def, the_canonical_box_has_actual_unit_phase_volume]
  · exact measurableSet_Icc.prod measurableSet_Icc
  · intro point _inPhase
    exact ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _, differentiableAt_const _⟩
  · intro left right point
    rfl

theorem the_wrong_homogeneous_density_change_satisfies_the_linearized_equation (time : Real) :
    wrongNamedAfterEffectOutput.source.LinearizedEquationAt wrongNamedAfterEffectOutput.forceAmplitudeValueAt time := by
  intro point _inPhase
  refine ⟨differentiableAt_const _, ?_⟩
  simpa [ClassicalDensity.linearizedGenerator, wrongNamedAfterEffectOutput, CanonicalPhase.poisson] using
    hasDerivAt_const time (1 : Real)

theorem the_linearized_equation_alone_does_not_select_the_retarded_density_solution :
    wrongNamedAfterEffectOutput.source.NaturalMotionAt ∧
      (∀ time, wrongNamedAfterEffectOutput.source.LinearizedEquationAt wrongNamedAfterEffectOutput.forceAmplitudeValueAt time) ∧
      Tendsto wrongNamedAfterEffectOutput.forceAmplitudeValueAt atBot (𝓝 0) ∧
      ¬wrongNamedAfterEffectOutput.source.RetardedBoundaryAt wrongNamedAfterEffectOutput.forceAmplitudeValueAt := by
  refine ⟨the_named_output_has_a_normalized_stationary_background_and_actual_natural_motion,
    the_wrong_homogeneous_density_change_satisfies_the_linearized_equation, Real.tendsto_exp_atBot, ?_⟩
  intro boundary
  have zeroInPhase : (0 : CanonicalPhase 1) ∈ canonicalUnitBox := by
    change (0 : Fin 1 -> Real) ∈ Icc 0 1 ∧ (0 : Fin 1 -> Real) ∈ Icc 0 1
    exact ⟨⟨le_rfl, fun _ => by norm_num⟩, ⟨le_rfl, fun _ => by norm_num⟩⟩
  have impossible := tendsto_nhds_unique (boundary.2 0 zeroInPhase) tendsto_const_nhds
  exact zero_ne_one impossible

def normalizedZeroResponse : AfterEffectFormulaReadout 1 :=
  { wrongNamedAfterEffectOutput with
    source := { wrongNamedAfterEffectOutput.source with firstOrderDensity := fun _ _ _ => 0 } }

/-- Zero response is admitted by the first-order time-domain problem. An
active response is an additional selection, not a density-evolution law. -/
theorem zero_coupling_realizes_the_normalized_retarded_classical_density_problem :
    normalizedZeroResponse.source.NaturalMotionAt ∧
      normalizedZeroResponse.source.RetardedBoundaryAt Real.exp ∧
      ∀ time, normalizedZeroResponse.source.LinearizedEquationAt Real.exp time ∧
        normalizedZeroResponse.source.DensityCalculationAt Real.exp time ∧
        Integrable (normalizedZeroResponse.source.firstOrderDensity Real.exp time)
          normalizedZeroResponse.source.phaseMeasure ∧
        (∫ point, normalizedZeroResponse.source.firstOrderDensity Real.exp time point
          ∂normalizedZeroResponse.source.phaseMeasure) = 0 ∧
        normalizedZeroResponse.responseVariationValueAt time = 0 := by
  have natural : normalizedZeroResponse.source.NaturalMotionAt :=
    the_named_output_has_a_normalized_stationary_background_and_actual_natural_motion
  refine ⟨natural, ⟨Real.tendsto_exp_atBot, ?_⟩, ?_⟩
  · intro point _inPhase
    exact tendsto_const_nhds
  · intro time
    have calculation : normalizedZeroResponse.source.DensityCalculationAt Real.exp time := by
      simp [ClassicalDensity.DensityCalculationAt, ClassicalDensity.ProbabilitySourceDomainAt,
        ClassicalDensity.duhamelDensity, normalizedZeroResponse, wrongNamedAfterEffectOutput,
        CanonicalPhase.poisson]
    refine ⟨?_, calculation,
      (normalizedZeroResponse.source.a_retarded_density_solution_with_no_net_source_preserves_total_probability
        natural Real.exp time calculation).1,
      (normalizedZeroResponse.source.a_retarded_density_solution_with_no_net_source_preserves_total_probability
        natural Real.exp time calculation).2, ?_⟩
    · intro point _inPhase
      refine ⟨differentiableAt_const _, ?_⟩
      simpa [ClassicalDensity.linearizedGenerator, normalizedZeroResponse, wrongNamedAfterEffectOutput,
        CanonicalPhase.poisson] using hasDerivAt_const time (0 : Real)
    · simp [responseVariationValueAt, ClassicalDensity.meanVariation, normalizedZeroResponse]

end Countermodels

end AfterEffectFormulaReadout

end

/--
The real and imaginary admittance data appearing in Kubo's Theorem 4.
Keeping the reversal maps and time-reversal signs as data makes equations
(6.5)-(6.7) propositions about values rather than status labels.
-/
structure ReciprocityFormulaData
    (System : Type uSystem) (Component : Type uComponent)
    (Frequency : Type uFrequency) (Field : Type uField) where
  reverseFrequency : Frequency → Frequency
  reverseField : Field → Field
  timeReversalSign : Component → Real
  realAdmittancePartAt :
    System → Component → Component → Frequency → Field → Real
  imaginaryAdmittancePartAt :
    System → Component → Component → Frequency → Field → Real

namespace ReciprocityFormulaData

variable
  {System : Type uSystem} {Component : Type uComponent}
  {Frequency : Type uFrequency} {Field : Type uField}

/-- Kubo's `ε_A, ε_B ∈ {+1,-1}` qualification. -/
def HasPhysicalTimeReversalSignsAt
    (data : ReciprocityFormulaData System Component Frequency Field)
    (left right : Component) : Prop :=
  (data.timeReversalSign left = 1 ∨
      data.timeReversalSign left = -1) ∧
    (data.timeReversalSign right = 1 ∨
      data.timeReversalSign right = -1)

/-- Frequency reversal is the abstract `ω ↦ -ω` involution. -/
def FrequencyReversalIsInvolutive
    (data : ReciprocityFormulaData System Component Frequency Field) : Prop :=
  ∀ frequency,
    data.reverseFrequency (data.reverseFrequency frequency) = frequency

/-- Field reversal is the abstract `H ↦ -H` involution. -/
def FieldReversalIsInvolutive
    (data : ReciprocityFormulaData System Component Frequency Field) : Prop :=
  ∀ field, data.reverseField (data.reverseField field) = field

/-- Equations (6.5)-(6.6): real part even, imaginary part odd in `ω`. -/
def HasFrequencyParityAt
    (data : ReciprocityFormulaData System Component Frequency Field)
    (system : System) : Prop :=
  ∀ left right frequency field,
    data.realAdmittancePartAt system left right frequency field =
        data.realAdmittancePartAt system left right
          (data.reverseFrequency frequency) field ∧
      data.imaginaryAdmittancePartAt system left right frequency field =
        -data.imaginaryAdmittancePartAt system left right
          (data.reverseFrequency frequency) field

/-- Equation (6.7), retained for both parts of the complex admittance. -/
def HasFieldReversedReciprocityAt
    (data : ReciprocityFormulaData System Component Frequency Field)
    (system : System) : Prop :=
  ∀ left right frequency field,
    data.realAdmittancePartAt system left right frequency
        (data.reverseField field) =
        data.timeReversalSign left * data.timeReversalSign right *
          data.realAdmittancePartAt system right left frequency field ∧
      data.imaginaryAdmittancePartAt system left right frequency
          (data.reverseField field) =
        data.timeReversalSign left * data.timeReversalSign right *
          data.imaginaryAdmittancePartAt system right left frequency field

noncomputable def symmetricRealPartAt
    (data : ReciprocityFormulaData System Component Frequency Field)
    (system : System) (left right : Component)
    (frequency : Frequency) (field : Field) : Real :=
  (data.realAdmittancePartAt system left right frequency field +
      data.realAdmittancePartAt system right left frequency field) / 2

noncomputable def symmetricImaginaryPartAt
    (data : ReciprocityFormulaData System Component Frequency Field)
    (system : System) (left right : Component)
    (frequency : Frequency) (field : Field) : Real :=
  (data.imaginaryAdmittancePartAt system left right frequency field +
      data.imaginaryAdmittancePartAt system right left frequency field) / 2

noncomputable def antisymmetricRealPartAt
    (data : ReciprocityFormulaData System Component Frequency Field)
    (system : System) (left right : Component)
    (frequency : Frequency) (field : Field) : Real :=
  (data.realAdmittancePartAt system left right frequency field -
      data.realAdmittancePartAt system right left frequency field) / 2

noncomputable def antisymmetricImaginaryPartAt
    (data : ReciprocityFormulaData System Component Frequency Field)
    (system : System) (left right : Component)
    (frequency : Frequency) (field : Field) : Real :=
  (data.imaginaryAdmittancePartAt system left right frequency field -
      data.imaginaryAdmittancePartAt system right left frequency field) / 2

/--
The conductivity corollary: for a selected component pair with even combined
time-reversal parity, the symmetric tensor part is field-even and the
antisymmetric tensor part is field-odd.
-/
def HasSelectedTensorFieldParityAt
    (data : ReciprocityFormulaData System Component Frequency Field)
    (system : System) (left right : Component) : Prop :=
  ∀ frequency field,
    data.symmetricRealPartAt system left right frequency
        (data.reverseField field) =
        data.symmetricRealPartAt system left right frequency field ∧
      data.symmetricImaginaryPartAt system left right frequency
          (data.reverseField field) =
        data.symmetricImaginaryPartAt system left right frequency field ∧
      data.antisymmetricRealPartAt system left right frequency
          (data.reverseField field) =
        -data.antisymmetricRealPartAt system left right frequency field ∧
      data.antisymmetricImaginaryPartAt system left right frequency
          (data.reverseField field) =
        -data.antisymmetricImaginaryPartAt system left right frequency field

theorem field_reversed_reciprocity_and_even_parity_yield_selected_tensor_field_parity
    (data : ReciprocityFormulaData System Component Frequency Field)
    (system : System) (left right : Component)
    (reciprocity : data.HasFieldReversedReciprocityAt system)
    (evenParity :
      data.timeReversalSign left * data.timeReversalSign right = 1) :
    data.HasSelectedTensorFieldParityAt system left right := by
  intro frequency field
  have leftRight := reciprocity left right frequency field
  have rightLeft := reciprocity right left frequency field
  have reversedParity :
      data.timeReversalSign right * data.timeReversalSign left = 1 := by
    calc
      data.timeReversalSign right * data.timeReversalSign left =
          data.timeReversalSign left * data.timeReversalSign right := by ring
      _ = 1 := evenParity
  constructor
  · simp only [symmetricRealPartAt]
    rw [leftRight.1, rightLeft.1, evenParity, reversedParity]
    ring
  constructor
  · simp only [symmetricImaginaryPartAt]
    rw [leftRight.2, rightLeft.2, evenParity, reversedParity]
    ring
  constructor
  · simp only [antisymmetricRealPartAt]
    rw [leftRight.1, rightLeft.1, evenParity, reversedParity]
    ring
  · simp only [antisymmetricImaginaryPartAt]
    rw [leftRight.2, rightLeft.2, evenParity, reversedParity]
    ring

end ReciprocityFormulaData

structure ResponseFramework (T : KuboTypes) where
  nearEquilibriumRegime : T.Regime
  selectedSystem : T.System
  magneticSystem : T.System
  conductionSystem : T.System
  selectedTemperature : T.Temperature
  selectedFrequency : T.Frequency
  selectedFrequencySector : T.Frequency → Prop
  selectedForce : T.Force
  electricForce : T.Force
  selectedObservable : T.Observable
  conjugateObservable : T.Observable
  magneticMoment : T.Observable
  electricCurrent : T.Observable
  selectedPerturbation : T.Perturbation
  selectedHamiltonian : T.Hamiltonian
  selectedField : T.Field
  reversedField : T.Field
  leftComponent : T.Component
  rightComponent : T.Component
  validity : ValidityContext T.System T.Regime

  afterEffectFormulaReadout :
    AfterEffectFormulaReadout T.classicalDegreesOfFreedom
  quantumResponseData : FirstOrderResponse.QuantumDensity T.Operator
  classicalPhaseRegionAt : T.System -> Set T.PhasePoint
  classicalHamiltonianValueAt : T.Hamiltonian -> T.PhasePoint -> Real
  classicalObservableValueAt : T.Observable -> T.PhasePoint -> Real
  classicalEquilibriumDensityAt : T.System -> T.Temperature -> T.PhasePoint -> Real
  classicalNaturalFlowAt : T.Hamiltonian -> Real -> T.PhasePoint ≃ᵐ T.PhasePoint
  forceProfileAt : T.Perturbation -> T.Force -> T.System -> Real -> Real
  quantumHamiltonianAt : T.Hamiltonian -> T.Operator
  quantumObservableAt : T.Observable -> T.Operator
  harmonicProbeAmplitude : Complex
  removalProbeAmplitude : Real
  removalForceValueAt : T.Perturbation -> T.System -> Real -> Real -> Real
  classicalAdmittanceAt : T.System -> T.Force -> T.Observable -> T.Frequency -> Complex

  responseValueAt :
    T.System → T.Force → T.Observable → T.Frequency → T.ResponseValue
  responseFunctionValue : T.ResponseValue -> Real -> Complex
  relaxationValueAt :
    T.System → T.Observable → T.Observable → T.Frequency → T.RelaxationValue
  relaxationFunctionValue : T.RelaxationValue -> Real -> Complex
  correlationValueAt :
    T.System → T.Observable → T.Observable → T.Frequency → T.CorrelationValue
  correlationSpectralFamily : ThermalTransitionSpectrum.SpectralFamily T.Frequency
  operatorEnergyBasis : FirstOrderResponse.QuantumDensity.EnergyBasis T.Operator correlationSpectralFamily.ensemble
  correlationBandResolution : ThermalTransitionSpectrum.BandResolution correlationSpectralFamily
  correlationEnergyWindow : Set Real
  hamiltonianEnergyValue : T.Hamiltonian → correlationSpectralFamily.ensemble.State → Real
  observableMatrixElement : T.Observable → correlationSpectralFamily.ensemble.State →
    correlationSpectralFamily.ensemble.State → Complex
  relaxationSpectrumComplexValue : T.RelaxationValue → Complex
  symmetrizedSpectrumComplexValue : T.CorrelationValue → Complex
  admittanceValueAt :
    T.System → T.Force → T.Observable → T.Frequency → T.AdmittanceValue
  isolatedStaticAdmittanceAt :
    T.System → T.Force → T.Observable → T.AdmittanceValue
  isothermalAdmittanceAt :
    T.System → T.Force → T.Observable → T.AdmittanceValue
  admittanceComplexValue : T.AdmittanceValue → Complex
  staticFrequency : T.Frequency
  magneticSusceptibilityAt :
    T.System → T.Component → T.Component → T.Frequency →
      T.SusceptibilityValue
  conductivityAt :
    T.System → T.Component → T.Component → T.Frequency →
      T.ConductivityValue
  currentCorrelationAt :
    T.System → T.Component → T.Component → T.Frequency →
      T.CorrelationValue
  fullFrequencySumRuleValueAt : T.System → T.SumRuleValue
  correlationPredictedFromConductivityAt :
    T.Temperature → T.Frequency → T.ConductivityValue →
      T.CorrelationValue
  inverseTemperatureValue : T.Temperature → ℝ
  angularFrequencyValue : T.Frequency → ℝ
  reducedPlanckConstant : ℝ
  realPartOfConductivityValue : T.ConductivityValue → ℝ
  imaginaryPartOfConductivityValue : T.ConductivityValue → ℝ
  currentCorrelationSpectrumCoefficientValue : T.CorrelationValue → ℝ
  currentCorrelationDividedByIValue : T.CorrelationValue → ℝ
  equilibriumDensityOperatorAt :
    T.System → T.Temperature → T.Operator
  currentOperatorAt :
    T.System → T.Component → T.Time → T.Operator
  currentCorrelationTimeValueAt :
    T.System → T.Component → T.Component → T.Time → ℂ
  halfLineCosineIntegralValue :
    (T.Time → ℂ) → T.Frequency → ℂ
  halfLineSineIntegralValue :
    (T.Time → ℂ) → T.Frequency → ℂ
  diffusionAt : T.System → T.Component → T.Component → T.DiffusionValue

  equilibriumAt : T.System → T.Temperature → T.Regime → Prop
  isolatedAt : T.System → T.Regime → Prop
  naturalMotionGeneratedBy :
    T.Hamiltonian → T.System → T.Regime → Prop
  weakPerturbationAt :
    T.Perturbation → T.System → T.Regime → Prop
  perturbationIsHamiltonianForceTermAt :
    T.Perturbation → T.Hamiltonian → T.Force → T.Observable →
      T.System → Prop
  perturbationIntroducedAdiabaticallyAt :
    T.Perturbation → T.System → Prop
  observableSelectedForResponseAt :
    T.Observable → T.System → Prop
  linearApproximationUsedAt : T.System → T.Perturbation → Prop

  macroscopicObservableAt : T.Observable → T.System → Prop
  quantumEnsembleDescriptionAt : T.System → T.Regime → Prop
  continuousObservationOfParticularMacroscopicSystemAt :
    T.System → T.Observable → Prop
  ensembleResponseIdentifiedWithObservedVariationAt :
    T.System → T.Observable → Prop
  observationBridgeIntroducedWithoutProofAt :
    T.System → T.Observable → Prop
  exactMacroscopicObservationConditionUnknownAt :
    T.System → T.Observable → Prop
  opticalAdmittanceHasDistinctOperationalReadoutAt :
    T.System → T.Observable → Prop
  operationalReadoutBridgeUnresolvedAt :
    T.System → T.Observable → Prop
  higherOrderResponseFormallyAvailableAt :
    T.System → T.Perturbation → Prop
  heatAndMassGradientTransportCompletedInPaper : Unit → Prop
  heatAndMassGradientTransportDeferredToContinuation : Unit → Prop

  isolatedStaticAdmittanceRepresentsAt :
    T.AdmittanceValue → T.System → T.Force → T.Observable → Prop
  isothermalAdmittanceRepresentsAt :
    T.AdmittanceValue → T.System → T.Force → T.Observable → Prop
  isolatedAndIsothermalMayDifferAt :
    T.System → T.Force → T.Observable → Prop
  observedQuantitiesErgodicAt :
    T.System → T.Observable → T.Observable → Prop
  bathLargeRelativeToObservedSectorAt :
    T.System → T.Observable → T.Observable → Prop
  idealMagneticIsolationShowsDifferenceAt : T.System → Prop
  markovianBathApproximationQualifiedAt : T.System → Prop
  combinedSystemTreatmentRequiredWhenApproximationFailsAt :
    T.System → Prop
  rigorousMarkovReductionProofDeferredAt : T.System → Prop

  centeredObservableAt : T.Observable → T.System → Prop
  symmetrizedEquilibriumCorrelationCalculatedAt :
    T.System → T.Observable → T.Observable → Prop
  relaxationCorrelationRelationCalculatedAt :
    T.System → T.Observable → T.Observable → Prop
  quantumOscillatorFactorIncludedAt :
    T.Temperature → T.Frequency → Prop
  zeroPlanckConstantLimitSelectedAt :
    T.System → T.Temperature → T.Frequency → T.Regime → Prop
  quantumCorrelationKernelClassicalLimitCalculatedAt :
    T.System → T.Observable → T.Observable →
      T.Temperature → T.Frequency → Prop
  classicalCorrelationLimitRecoveredAt :
    T.System → T.Observable → T.Observable → Prop
  correlationRepresentsStationaryFluctuationAt :
    T.CorrelationValue → T.System → T.Observable → T.Observable →
      T.Frequency → Prop
  correlationObservationBridgeQualifiedAt :
    T.System → T.Observable → T.Observable → Prop

  magneticFieldPerturbsMomentAt :
    T.Field → T.Observable → T.System → Prop
  electricFieldPerturbsChargePositionAt :
    T.Force → T.System → Prop
  exactMagneticSusceptibilityCalculatedAt : T.System → Prop
  exactConductivityCalculatedAt : T.System → Prop
  susceptibilityValueRepresentsAt :
    T.SusceptibilityValue → T.System → T.Component → T.Component →
      T.Frequency → Prop
  conductivityValueRepresentsAt :
    T.ConductivityValue → T.System → T.Component → T.Component →
      T.Frequency → Prop
  transportEquationIsApproximationAt : T.System → Prop
  transportEquationJustifiedAt : T.System → Prop
  exactFormulaAvailableWithoutTransportEquationAt : T.System → Prop
  strongFieldApplicationDeferredAt : T.System → Prop

  timeReversalAdmissibleAt : T.System → T.Field → Prop
  fieldReversalCalculatedAt : T.Field → T.Field → Prop
  reciprocityFormulaData :
    ReciprocityFormulaData T.System T.Component T.Frequency T.Field

  linearDissipativeAt : T.System → T.Regime → Prop
  generalizedElectricForceFor : T.Force → T.System → Prop
  spontaneousCurrentFluctuationAt :
    T.System → T.Force → T.Regime → Prop
  currentCorrelationCalculatedAt : T.System → Prop
  fluctuationDissipationCalculatedAt : T.System → Prop
  currentCorrelationValueRepresentsAt :
    T.CorrelationValue → T.System → T.Force → T.Frequency → Prop
  symmetrizedCurrentCorrelationSpectrumAt :
    T.CorrelationValue → T.System → T.Component → T.Component →
      T.Frequency → Prop
  symmetricStaticConductivityFromCorrelationAt : T.System → Prop
  antisymmetricQuantumKernelRequiredAt : T.System → Prop
  nyquistCurrentNoiseSpecializationAt : T.System → Prop

  fullFrequencySumRuleCalculatedAt : T.System → Prop
  fullFrequencySumRuleRepresentsAt :
    T.SumRuleValue → T.System → Prop
  sumRuleIndependentOfInteractionAt : T.System → Prop
  sumRuleIndependentOfTemperatureAt : T.System → Prop
  sumRuleIndependentOfStatisticsAt : T.System → Prop
  sumRuleValidWithMagneticFieldAt : T.System → Prop
  singleBandProjectionRequiresModifiedRuleAt : T.System → Prop
  antisymmetricSumRuleRequiresFieldOrRotationAt : T.System → Prop
  magneticAbsorptionSumRuleCalculatedAt : T.System → Prop
  integratedCircularAbsorptionDeterminesGyromagneticRatioAt :
    T.System → Prop

  independentParticleClassicalLimitAt : T.System → Prop
  velocityCorrelationDecaysAt : T.System → Prop
  conductivityDiffusionRelationCalculatedAt : T.System → Prop
  interactingDensityFluctuationRelationCalculatedAt : T.System → Prop
  diffusionValueRepresentsAt :
    T.DiffusionValue → T.System → T.Component → T.Component → Prop
  simpleEinsteinRelationAt : T.System → Prop
  interactingEinsteinRelationAt : T.System → Prop
  degenerateFermiTemperatureFactorCancelsAt : T.System → Prop
  gasAndCondensedPhaseDiffusionApplicationDeferredAt : T.System → Prop

namespace ResponseFramework

variable {T : KuboTypes}

open MeasureTheory Set Filter FirstOrderResponse
open scoped Topology

def timeNotLaterThan (_framework : ResponseFramework T) (source time : T.Time) : Prop := source ≤ time

def zeroTime (_framework : ResponseFramework T) : T.Time := 0

def orderedOperatorProduct (_framework : ResponseFramework T) (left right : T.Operator) : T.Operator := left * right

def operatorTraceValue (framework : ResponseFramework T) : T.Operator -> Complex := framework.quantumResponseData.trace

/-- These are two alternative source descriptions. No classical/quantum
equality, canonical Gibbs law, or zero-Planck limit is imposed by section 2. -/
def QuantumResponseDomainsAt (framework : ResponseFramework T) : Prop :=
  let data := framework.quantumResponseData
  data.PhysicalAt ∧ data.NaturalMotionAt ∧ data.CyclicTraceRuleAt ∧ data.SourceCyclicityAt ∧
    data.TraceStarRuleAt ∧ data.KernelRealityDomainAt ∧ data.cyclicAdmissible data.coupling data.equilibrium ∧
      ∀ left right, data.cyclicAdmissible left right ->
        data.traceDefinedAt (left * right) ∧ data.traceDefinedAt (right * left)

def classicalResponseFunctionCalculatedAt (framework : ResponseFramework T) (system : T.System) : Prop :=
  let readout := framework.afterEffectFormulaReadout
  system = framework.selectedSystem ∧ readout.source.NaturalMotionAt ∧
    readout.source.ObservableDomainAt ∧ readout.source.RetardedBoundaryAt readout.forceAmplitudeValueAt ∧
    ∀ time, readout.source.LinearizedEquationAt readout.forceAmplitudeValueAt time ∧
      Integrable (fun point => readout.source.firstOrderDensity readout.forceAmplitudeValueAt time point *
        readout.source.observable point) readout.source.phaseMeasure ∧
      Retarded.FiniteAt readout.source.kernel readout.forceAmplitudeValueAt time ∧
      readout.source.meanVariation readout.forceAmplitudeValueAt time =
        Retarded.convolution readout.source.kernel readout.forceAmplitudeValueAt time ∧
      Integrable (readout.source.firstOrderDensity readout.forceAmplitudeValueAt time) readout.source.phaseMeasure ∧
      (∫ point, readout.source.firstOrderDensity readout.forceAmplitudeValueAt time point
        ∂readout.source.phaseMeasure) = 0

def quantumResponseFunctionCalculatedAt (framework : ResponseFramework T) (system : T.System) : Prop :=
  let data := framework.quantumResponseData
  let force := framework.afterEffectFormulaReadout.forceAmplitudeValueAt
  system = framework.selectedSystem ∧ framework.QuantumResponseDomainsAt ∧ data.RetardedBoundaryAt force ∧
    (∀ lag, 0 ≤ lag -> (data.kernel lag).im = 0) ∧
      ∀ time, data.LinearizedEquationAt force time ∧
        Retarded.FiniteAt data.kernel (fun source => (force source : Complex)) time ∧
        data.meanVariation force time = Retarded.convolution data.kernel (fun source => (force source : Complex)) time ∧
        data.trace (data.firstOrderDensity force time) = 0 ∧ (data.meanVariation force time).im = 0

def responseIsAfterEffectSuperpositionAt (framework : ResponseFramework T) (system : T.System) : Prop :=
  system = framework.selectedSystem ∧ framework.afterEffectFormulaReadout.EquationTwoTenPulseSuperpositionAt ∧
    ∀ time, framework.quantumResponseData.meanVariation framework.afterEffectFormulaReadout.forceAmplitudeValueAt time =
      Retarded.convolution framework.quantumResponseData.kernel
        (fun source => (framework.afterEffectFormulaReadout.forceAmplitudeValueAt source : Complex)) time

def periodicAdmittanceCalculatedAt (framework : ResponseFramework T) (system : T.System) (frequency : T.Frequency) : Prop :=
  system = framework.selectedSystem ∧
    Periodic.AbelLimitAt (fun lag => (framework.afterEffectFormulaReadout.source.kernel lag : Complex))
      (framework.angularFrequencyValue frequency)
      (framework.classicalAdmittanceAt system framework.selectedForce framework.selectedObservable frequency) ∧
    Periodic.AbelLimitAt framework.quantumResponseData.kernel (framework.angularFrequencyValue frequency)
      (framework.admittanceComplexValue
        (framework.admittanceValueAt system framework.selectedForce framework.selectedObservable frequency))

def responseValueRepresentsAt (framework : ResponseFramework T) (value : T.ResponseValue)
    (system : T.System) (force : T.Force) (observable : T.Observable) (frequency : T.Frequency) : Prop :=
  system = framework.selectedSystem ∧ force = framework.selectedForce ∧ observable = framework.selectedObservable ∧
    frequency = framework.selectedFrequency ∧ ∀ time,
      Retarded.FiniteAt framework.quantumResponseData.kernel
        (fun source => (framework.afterEffectFormulaReadout.forceAmplitudeValueAt source : Complex)) time ∧
      framework.responseFunctionValue value time = Retarded.convolution framework.quantumResponseData.kernel
        (fun source => (framework.afterEffectFormulaReadout.forceAmplitudeValueAt source : Complex)) time

def admittanceValueRepresentsAt (framework : ResponseFramework T) (value : T.AdmittanceValue)
    (system : T.System) (force : T.Force) (observable : T.Observable) (frequency : T.Frequency) : Prop :=
  system = framework.selectedSystem ∧ force = framework.selectedForce ∧ observable = framework.selectedObservable ∧
    Periodic.AbelLimitAt framework.quantumResponseData.kernel (framework.angularFrequencyValue frequency)
      (framework.admittanceComplexValue value)

def forceProtocolPresentAt (framework : ResponseFramework T) (protocol : T.Perturbation) (force : T.Force)
    (system : T.System) (source : T.Time) (regime : T.Regime) : Prop :=
  protocol = framework.selectedPerturbation ∧ force = framework.selectedForce ∧ system = framework.selectedSystem ∧
    regime = framework.nearEquilibriumRegime ∧ framework.afterEffectFormulaReadout.forceAmplitudeValueAt source ≠ 0

def observableResponsePresentAt (framework : ResponseFramework T) (observable : T.Observable)
    (system : T.System) (time : T.Time) (regime : T.Regime) : Prop :=
  observable = framework.selectedObservable ∧ system = framework.selectedSystem ∧ regime = framework.nearEquilibriumRegime ∧
    framework.quantumResponseData.meanVariation framework.afterEffectFormulaReadout.forceAmplitudeValueAt time ≠ 0

def responseKernelSupportsAt (framework : ResponseFramework T) (system : T.System) (observable : T.Observable)
    (force : T.Force) (source time : T.Time) (regime : T.Regime) : Prop :=
  system = framework.selectedSystem ∧ observable = framework.selectedObservable ∧ force = framework.selectedForce ∧
    regime = framework.nearEquilibriumRegime ∧ source ≤ time ∧ framework.quantumResponseData.kernel (time - source) ≠ 0

/-- A declared kernel connection, not an intervention at one measure-zero
instant. Nonanticipation is separately proved for actual force histories. -/
def observableResponseDependsOnForceAt (framework : ResponseFramework T) (observable : T.Observable)
    (protocol : T.Perturbation) (force : T.Force) (system : T.System) (source time : T.Time) (regime : T.Regime) : Prop :=
  framework.forceProtocolPresentAt protocol force system source regime ∧
    framework.observableResponsePresentAt observable system time regime ∧
      framework.responseKernelSupportsAt system observable force source time regime

def correlationSpectralSliceAt (framework : ResponseFramework T) (frequency : T.Frequency) :
    ThermalTransitionSpectrum.TransitionSlice :=
  framework.correlationSpectralFamily.sliceAt frequency

/-- The same spectral fibre before the source's invariant subtraction. -/
def originalObservableSliceAt (framework : ResponseFramework T) (frequency : T.Frequency) :
    ThermalTransitionSpectrum.TransitionSlice :=
  { framework.correlationSpectralSliceAt frequency with
    firstOperator := framework.observableMatrixElement framework.conjugateObservable
    secondOperator := framework.observableMatrixElement framework.selectedObservable }

def originalObservableSpectralFamily (framework : ResponseFramework T) :
    ThermalTransitionSpectrum.SpectralFamily T.Frequency :=
  { framework.correlationSpectralFamily with
    firstOperator := framework.observableMatrixElement framework.conjugateObservable
    secondOperator := framework.observableMatrixElement framework.selectedObservable }

def staticAdmittancesEqualAt (framework : ResponseFramework T)
    (system : T.System) (force : T.Force) (observable : T.Observable) : Prop :=
  framework.admittanceComplexValue (framework.isolatedStaticAdmittanceAt system force observable) =
    framework.admittanceComplexValue (framework.isothermalAdmittanceAt system force observable)

def StaticFrequencyReadoutAt (framework : ResponseFramework T) : Prop :=
  framework.angularFrequencyValue framework.staticFrequency = 0 ∧
    framework.admittanceComplexValue
        (framework.admittanceValueAt framework.selectedSystem framework.selectedForce
          framework.selectedObservable framework.staticFrequency) =
      framework.admittanceComplexValue
        (framework.isolatedStaticAdmittanceAt framework.selectedSystem framework.selectedForce
          framework.selectedObservable)

/-- The separate canonical calculations in (3.15)-(3.16), with the same
Hamiltonian, observables, and temperature. Neither equality of susceptibilities
nor invariant factorization is an input to this representation. -/
def CanonicalStaticReadoutAt (framework : ResponseFramework T) : Prop :=
  StaticCanonicalResponse.Admissible framework.originalObservableSpectralFamily ∧
    framework.originalObservableSpectralFamily.ensemble.energy =
      framework.hamiltonianEnergyValue framework.selectedHamiltonian ∧
    framework.originalObservableSpectralFamily.ensemble.inverseTemperature =
      framework.inverseTemperatureValue framework.selectedTemperature ∧
    framework.admittanceComplexValue
        (framework.isolatedStaticAdmittanceAt framework.selectedSystem framework.selectedForce
          framework.selectedObservable) =
      StaticCanonicalResponse.isolatedStaticAdmittance framework.originalObservableSpectralFamily ∧
    framework.admittanceComplexValue
        (framework.isothermalAdmittanceAt framework.selectedSystem framework.selectedForce
          framework.selectedObservable) =
      StaticCanonicalResponse.isothermalAdmittance framework.originalObservableSpectralFamily ∧
    framework.StaticFrequencyReadoutAt

/-- Selected quantum operators are identified before any canonical-state or
energy-basis assumptions are imposed. Section 2 does not require Gibbs data. -/
def SelectedQuantumDensitySystemAt (framework : ResponseFramework T) : Prop :=
  framework.quantumResponseData.hbar = framework.reducedPlanckConstant ∧
    framework.quantumResponseData.hamiltonian = framework.quantumHamiltonianAt framework.selectedHamiltonian ∧
    framework.quantumResponseData.coupling = framework.quantumObservableAt framework.conjugateObservable ∧
    framework.quantumResponseData.equilibrium =
      framework.equilibriumDensityOperatorAt framework.selectedSystem framework.selectedTemperature ∧
    framework.quantumResponseData.observable = framework.quantumObservableAt framework.selectedObservable

/-- The section-3 canonical density and section-4 double series represent
the section-2 operators themselves. Ordinary energy-basis traces, propagator
actions, and summability are lower mathematical inputs, not an FDT output. -/
def CanonicalOperatorRepresentationAt (framework : ResponseFramework T) : Prop :=
  QuantumDensity.EnergyBasis.RepresentsOperatorsAt framework.originalObservableSpectralFamily
      framework.operatorEnergyBasis framework.quantumResponseData ∧
    framework.SelectedQuantumDensitySystemAt ∧
    (∀ observable, framework.operatorEnergyBasis.coefficients (framework.quantumObservableAt observable) =
      framework.observableMatrixElement observable) ∧
    framework.correlationSpectralFamily.ensemble.inverseTemperature =
      framework.inverseTemperatureValue framework.selectedTemperature

def selectedRelaxationFunction (framework : ResponseFramework T) : Real -> Complex :=
  framework.relaxationFunctionValue (framework.relaxationValueAt framework.selectedSystem
    framework.conjugateObservable framework.selectedObservable framework.selectedFrequency)

noncomputable def selectedCanonicalRelaxation (framework : ResponseFramework T) : Real -> Complex :=
  Relaxation.canonicalRelaxation framework.originalObservableSpectralFamily framework.quantumResponseData.hbar

def canonicalDensityDescriptionAt (framework : ResponseFramework T)
    (system : T.System) (temperature : T.Temperature) : Prop :=
  system = framework.selectedSystem ∧ temperature = framework.selectedTemperature ∧
    0 < framework.inverseTemperatureValue temperature ∧ framework.SelectedQuantumDensitySystemAt ∧
    framework.operatorEnergyBasis.OrthonormalAt ∧ framework.correlationSpectralFamily.ensemble.Normalizable ∧
    framework.operatorEnergyBasis.HamiltonianActionAt framework.quantumResponseData ∧
    framework.operatorEnergyBasis.CanonicalDensityActionAt framework.quantumResponseData ∧
    framework.correlationSpectralFamily.ensemble.inverseTemperature = framework.inverseTemperatureValue temperature

def perturbationRemovedAt (framework : ResponseFramework T)
    (protocol : T.Perturbation) (system : T.System) : Prop :=
  protocol = framework.selectedPerturbation ∧ system = framework.selectedSystem ∧
    ∀ decay, 0 < decay -> ∀ source, 0 < source -> framework.removalForceValueAt protocol system decay source = 0

/-- The force is switched on in the remote past and cut off at zero. The
weak equation is required after the cutoff, not at its discontinuity. This
is isolated dynamical preparation, not a perturbed-Gibbs equilibration. -/
def RemovedDensityPreparationAt (framework : ResponseFramework T) : Prop :=
  framework.removalProbeAmplitude ≠ 0 ∧ ∀ decay, 0 < decay ->
    let force := framework.removalForceValueAt framework.selectedPerturbation framework.selectedSystem decay
    force = Relaxation.removedForce decay framework.removalProbeAmplitude ∧
    framework.quantumResponseData.RetardedBoundaryAt force ∧
    (∀ time, 0 ≤ time -> framework.quantumResponseData.DensityCalculationAt force time) ∧
    ∀ time, 0 < time -> framework.quantumResponseData.LinearizedEquationAt force time

/-- The reported time curve is read from the actual first-order density
limit. No canonical correlation or tail identity is supplied here. -/
def RemovedDensityReadoutAt (framework : ResponseFramework T) : Prop :=
  ∀ time, 0 ≤ time -> Tendsto (fun decay => framework.quantumResponseData.meanVariation
    (framework.removalForceValueAt framework.selectedPerturbation framework.selectedSystem decay) time)
      (𝓝[>] 0) (𝓝 ((framework.removalProbeAmplitude : Complex) * framework.selectedRelaxationFunction time))

def relaxationValueRepresentsAt (framework : ResponseFramework T) (value : T.RelaxationValue)
    (system : T.System) (left right : T.Observable) (frequency : T.Frequency) : Prop :=
  system = framework.selectedSystem ∧ left = framework.conjugateObservable ∧
    right = framework.selectedObservable ∧ frequency = framework.selectedFrequency ∧
    ∀ time, 0 ≤ time -> framework.relaxationFunctionValue value time = framework.selectedCanonicalRelaxation time

def relaxationFunctionCalculatedAt (framework : ResponseFramework T) (system : T.System) : Prop :=
  system = framework.selectedSystem ∧
    Relaxation.AbelTailAt framework.quantumResponseData.kernel framework.selectedRelaxationFunction ∧
    ∀ decay, 0 < decay ->
      let force := framework.removalForceValueAt framework.selectedPerturbation system decay
      framework.quantumResponseData.RetardedBoundaryAt force ∧
      (∀ time, 0 < time -> framework.quantumResponseData.LinearizedEquationAt force time) ∧
      ∀ time, 0 ≤ time ->
        Retarded.FiniteAt framework.quantumResponseData.kernel (fun source => (force source : Complex)) time ∧
        framework.quantumResponseData.meanVariation force time =
          ((framework.removalProbeAmplitude : Complex) * Complex.exp ((decay : Complex) * time)) *
            Relaxation.regulatedTail framework.quantumResponseData.kernel decay time ∧
        framework.quantumResponseData.trace (framework.quantumResponseData.firstOrderDensity force time) = 0

def RelaxationFourierDomainsAt (framework : ResponseFramework T) : Prop :=
  (∀ time, 0 ≤ time -> DifferentiableAt Real framework.quantumResponseData.kernel time) ∧
    ∀ decay, 0 < decay ->
      Relaxation.FourierDerivativeDomainAt framework.quantumResponseData.kernel
        (deriv framework.quantumResponseData.kernel) decay (framework.angularFrequencyValue framework.selectedFrequency) ∧
      Relaxation.FourierDerivativeDomainAt framework.selectedCanonicalRelaxation
        (fun time => -framework.quantumResponseData.kernel time) decay
          (framework.angularFrequencyValue framework.selectedFrequency)

/-- The two regulated forms of (3.5) retain their convergence domains. At
zero frequency the Abel tail gives the static value directly; no finite
half-line transform of the relaxation function is required there. This
transform is distinct from the full spectral coefficient of section 4. -/
def admittanceFromRelaxationCalculatedAt (framework : ResponseFramework T) (system : T.System) : Prop :=
  let kernel := framework.quantumResponseData.kernel
  let relaxation := framework.selectedRelaxationFunction
  let frequency := framework.angularFrequencyValue framework.selectedFrequency
  let gain := framework.admittanceComplexValue (framework.admittanceValueAt system
    framework.selectedForce framework.selectedObservable framework.selectedFrequency)
  system = framework.selectedSystem ∧
    (∀ decay, 0 < decay -> Periodic.RegulatedFiniteAt kernel decay frequency ∧
      Periodic.RegulatedFiniteAt relaxation decay frequency ∧
      Periodic.regulatedAdmittance kernel decay frequency =
        (kernel 0 + Periodic.regulatedAdmittance (deriv kernel) decay frequency) /
          ((decay : Complex) + Complex.I * frequency) ∧
      Periodic.regulatedAdmittance kernel decay frequency = relaxation 0 -
        ((decay : Complex) + Complex.I * frequency) * Periodic.regulatedAdmittance relaxation decay frequency) ∧
    (frequency = 0 -> gain = relaxation 0) ∧
    (frequency ≠ 0 -> ∃ transform, Periodic.AbelLimitAt relaxation frequency transform ∧
      gain = relaxation 0 - (Complex.I * frequency) * transform)

/-- Sections 2-4 use one energy representation of the selected Hamiltonian.
The two fixed matrix kernels are those of the selected observables after
subtracting their full invariant energy blocks, as in (3.11)-(3.12), (4.5).
These representation equalities do not prove existence of a spectral basis. -/
def FixedCorrelationSystemAt (framework : ResponseFramework T) : Prop :=
  framework.correlationSpectralFamily.ensemble.energy =
      framework.hamiltonianEnergyValue framework.selectedHamiltonian ∧
    framework.correlationSpectralFamily.firstOperator =
      ThermalTransitionSpectrum.TransitionSlice.dynamicPart
        framework.correlationSpectralFamily.ensemble
        (framework.observableMatrixElement framework.conjugateObservable) ∧
    framework.correlationSpectralFamily.secondOperator =
      ThermalTransitionSpectrum.TransitionSlice.dynamicPart
        framework.correlationSpectralFamily.ensemble
        (framework.observableMatrixElement framework.selectedObservable) ∧
    framework.CanonicalOperatorRepresentationAt

def CanonicalOperatorResponseAt (framework : ResponseFramework T) : Prop :=
  ∀ time, framework.quantumResponseData.kernel time =
    QuantumDensity.EnergyBasis.responseKernel framework.correlationSpectralFamily framework.reducedPlanckConstant time

theorem the_identified_correlation_spectrum_has_the_same_operator_response
    (framework : ResponseFramework T) (identification : framework.FixedCorrelationSystemAt) :
    framework.CanonicalOperatorResponseAt := by
  have representation := identification.2.2.2
  have projection : QuantumDensity.EnergyBasis.dynamicFamily framework.originalObservableSpectralFamily =
      framework.correlationSpectralFamily := by
    dsimp only [QuantumDensity.EnergyBasis.dynamicFamily, originalObservableSpectralFamily]
    rw [← identification.2.1, ← identification.2.2.1]
  intro time
  calc
    framework.quantumResponseData.kernel time =
        QuantumDensity.EnergyBasis.responseKernel framework.originalObservableSpectralFamily
          framework.quantumResponseData.hbar time :=
      QuantumDensity.EnergyBasis.the_canonical_energy_representation_derives_the_operator_response_kernel
        framework.originalObservableSpectralFamily framework.operatorEnergyBasis
          framework.quantumResponseData representation.1 time
    _ = QuantumDensity.EnergyBasis.responseKernel
        (QuantumDensity.EnergyBasis.dynamicFamily framework.originalObservableSpectralFamily)
          framework.quantumResponseData.hbar time :=
      (QuantumDensity.EnergyBasis.invariant_subtraction_preserves_the_actual_canonical_response_kernel _ _ _).symm
    _ = _ := by rw [projection, representation.2.1.1]

theorem the_actual_selected_hamiltonian_commutes_exactly_with_invariant_observables
    (framework : ResponseFramework T) (identification : framework.FixedCorrelationSystemAt)
    (observable : T.Observable) :
    QuantumDensity.commutator (framework.quantumHamiltonianAt framework.selectedHamiltonian)
        (framework.quantumObservableAt observable) = 0 ↔
      ThermalTransitionSpectrum.TransitionSlice.invariantPart framework.correlationSpectralFamily.ensemble
        (framework.observableMatrixElement observable) = framework.observableMatrixElement observable := by
  have representation := identification.2.2.2
  have coefficients := framework.operatorEnergyBasis.the_same_hamiltonian_has_the_selected_energy_commutator
    framework.quantumResponseData representation.1.2.2.1 (framework.quantumObservableAt observable)
  rw [representation.2.1.2.1, representation.2.2.1 observable] at coefficients
  have invariant := ThermalTransitionSpectrum.TransitionSlice.commuting_with_energy_iff_invariant_part
    framework.correlationSpectralFamily.ensemble (framework.observableMatrixElement observable)
  constructor
  · intro commutes
    apply invariant.mp
    rw [← coefficients, commutes, map_zero]
  · intro fixed
    apply representation.1.1.1
    rw [map_zero]
    exact coefficients.trans (invariant.mpr fixed)

/-- The double sum on p. 579 must reconstruct both ordered state-pair
spectra on every measurable sub-band. Atomic lines and continuous densities
can use different reference measures; ordinary Fourier-density normalization
is a further condition, not a consequence of the local thermal ratio. -/
def CanonicalBandSpectralIdentificationAt (framework : ResponseFramework T) : Prop :=
  framework.correlationBandResolution.ReconstructsCanonicalOn framework.correlationEnergyWindow ∧
    framework.correlationSpectralFamily.ensemble.Normalizable ∧
    framework.correlationSpectralFamily.ensemble.inverseTemperature =
      framework.inverseTemperatureValue framework.selectedTemperature ∧
    framework.correlationBandResolution.energyGap =
      (fun frequency => framework.reducedPlanckConstant * framework.angularFrequencyValue frequency) ∧
    ∀ frequency, framework.selectedFrequencySector frequency ↔
      framework.correlationBandResolution.energyGap frequency ∈ framework.correlationEnergyWindow

def ContinuousFourierBandReferenceAt (framework : ResponseFramework T) : Prop :=
  framework.correlationBandResolution.UsesAngularFrequencyReferenceOn
    framework.angularFrequencyValue framework.reducedPlanckConstant framework.correlationEnergyWindow

/--
The equation-(2.8)-(2.10) readout is tied to Kubo's selected system, force,
observable pair, equilibrium density, flow, and real force protocol.
The abstract paper types remain distinct from the real-valued source readout
until these bridges are supplied.
-/
def AfterEffectFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : ResponseFramework T) : Prop :=
  let readout := framework.afterEffectFormulaReadout
  readout.source.phaseRegion = framework.classicalPhaseRegionAt framework.selectedSystem ∧
    readout.source.hamiltonian = framework.classicalHamiltonianValueAt framework.selectedHamiltonian ∧
    readout.source.coupling = framework.classicalObservableValueAt framework.conjugateObservable ∧
    readout.source.equilibrium =
      framework.classicalEquilibriumDensityAt framework.selectedSystem framework.selectedTemperature ∧
    readout.source.observable = framework.classicalObservableValueAt framework.selectedObservable ∧
    readout.source.flow = framework.classicalNaturalFlowAt framework.selectedHamiltonian ∧
    readout.forceAmplitudeValueAt =
      framework.forceProfileAt framework.selectedPerturbation framework.selectedForce framework.selectedSystem

def SelectedFirstOrderDensitySystemAt (framework : ResponseFramework T) : Prop :=
  framework.AfterEffectFormulaReadoutRepresentsSelectedPhysicsAt ∧
    framework.SelectedQuantumDensitySystemAt

/-- The finite printed response uses the selected physical data and actual
past-time volume. It is derived from the density solution, not supplied as
a source-calculation result. -/
def EquationsTwoEightThroughTenFormulaAt (framework : ResponseFramework T) : Prop :=
  framework.AfterEffectFormulaReadoutRepresentsSelectedPhysicsAt ∧
    framework.afterEffectFormulaReadout.EquationsTwoEightThroughTenAt framework.timeNotLaterThan

/-- Kubo's equation (4.9), written as the oscillator energy
`E_β(ω) = (ℏω / 2) coth(βℏω / 2)`. The quotient of `cosh` and `sinh`
keeps the displayed nonzero-frequency formula explicit without importing a
separate coth abbreviation. At `ℏω = 0`, the removable static continuation
`1 / β` is retained explicitly rather than accepting Lean's totalized
division value at `sinh 0`. -/
noncomputable def quantumOscillatorEnergyValueAt
    (framework : ResponseFramework T)
    (temperature : T.Temperature)
    (frequency : T.Frequency) : ℝ :=
  let hbarOmega :=
    framework.reducedPlanckConstant *
      framework.angularFrequencyValue frequency
  let betaHbarOmegaOverTwo :=
    framework.inverseTemperatureValue temperature * hbarOmega / 2
  if hbarOmega = 0 then
    1 / framework.inverseTemperatureValue temperature
  else
    hbarOmega / 2 *
      (Real.cosh betaHbarOmegaOverTwo /
        Real.sinh betaHbarOmegaOverTwo)

/-- Section 4, (3.8), (4.4)-(4.9), and the spectral-series argument on p. 579.
These are the separate canonical spectral representations of the two Fourier
transforms, not their fluctuation-dissipation equality. The energy selection
E_final-E_initial=hbar*omega uses the negative Fourier convention in (4.7).
The printed opposite sign in the final integral of (4.14) is not silently
identified with this reconstruction. No zero-frequency delta or observation
bridge is obtained from these nonzero-gap representations. -/
def CorrelationSpectralIdentificationAt (framework : ResponseFramework T) : Prop :=
  framework.FixedCorrelationSystemAt ∧
  0 < framework.reducedPlanckConstant ∧
    0 < framework.inverseTemperatureValue framework.selectedTemperature ∧
    (∀ frequency, framework.selectedFrequencySector frequency →
      framework.reducedPlanckConstant * framework.angularFrequencyValue frequency ≠ 0 →
        let slice := framework.correlationSpectralSliceAt frequency
        let gap := framework.reducedPlanckConstant * framework.angularFrequencyValue frequency
        slice.ThermalAt gap ∧
          slice.ensemble.inverseTemperature =
            framework.inverseTemperatureValue framework.selectedTemperature ∧
          framework.symmetrizedSpectrumComplexValue
              (framework.correlationValueAt framework.selectedSystem
                framework.conjugateObservable framework.selectedObservable frequency) =
            slice.symmetrizedSpectrum ∧
          framework.relaxationSpectrumComplexValue
              (framework.relaxationValueAt framework.selectedSystem
                framework.conjugateObservable framework.selectedObservable frequency) =
            slice.relaxationSpectrum gap) ∧
    framework.CanonicalBandSpectralIdentificationAt

def NonzeroCorrelationFluctuationDissipationAt (framework : ResponseFramework T) : Prop :=
  ∀ frequency, framework.selectedFrequencySector frequency →
    framework.reducedPlanckConstant * framework.angularFrequencyValue frequency ≠ 0 →
      framework.symmetrizedSpectrumComplexValue
          (framework.correlationValueAt framework.selectedSystem
            framework.conjugateObservable framework.selectedObservable frequency) =
        (framework.quantumOscillatorEnergyValueAt framework.selectedTemperature frequency : Complex) *
          framework.relaxationSpectrumComplexValue
            (framework.relaxationValueAt framework.selectedSystem
              framework.conjugateObservable framework.selectedObservable frequency)

theorem canonical_spectral_representations_derive_theorem_three
    (framework : ResponseFramework T)
    (identification : framework.CorrelationSpectralIdentificationAt) :
    framework.NonzeroCorrelationFluctuationDissipationAt := by
  intro frequency selected nonzero
  rcases identification.2.2.2.1 frequency selected nonzero with
    ⟨thermal, beta, correlation, relaxation⟩
  rw [correlation, relaxation]
  have computed := (framework.correlationSpectralSliceAt frequency)
    |>.canonical_symmetrized_fluctuation_dissipation
      (framework.reducedPlanckConstant * framework.angularFrequencyValue frequency)
      thermal nonzero
  rw [ThermalTransitionSpectrum.oscillator_energy_eq_hyperbolic_factor
    thermal.2.1 nonzero, beta] at computed
  simpa only [quantumOscillatorEnergyValueAt, if_neg nonzero] using computed

theorem active_kubo_transition_spectrum_is_nonvacuous
    (framework : ResponseFramework T)
    (identification : framework.CorrelationSpectralIdentificationAt)
    (frequency : T.Frequency) (selected : framework.selectedFrequencySector frequency)
    (nonzero : framework.reducedPlanckConstant * framework.angularFrequencyValue frequency ≠ 0)
    (active : (framework.correlationSpectralSliceAt frequency).forwardSpectrum ≠ 0) :
    (framework.correlationSpectralSliceAt frequency).NonvacuousAt
      (framework.reducedPlanckConstant * framework.angularFrequencyValue frequency) :=
  ⟨(identification.2.2.2.1 frequency selected nonzero).1, nonzero, active⟩

theorem identified_observables_have_no_invariant_energy_blocks
    (framework : ResponseFramework T)
    (identification : framework.CorrelationSpectralIdentificationAt) :
    ThermalTransitionSpectrum.TransitionSlice.invariantPart
        framework.correlationSpectralFamily.ensemble
        framework.correlationSpectralFamily.firstOperator = 0 ∧
      ThermalTransitionSpectrum.TransitionSlice.invariantPart
        framework.correlationSpectralFamily.ensemble
        framework.correlationSpectralFamily.secondOperator = 0 := by
  rw [identification.1.2.1, identification.1.2.2.1]
  exact ⟨ThermalTransitionSpectrum.TransitionSlice.dynamic_part_has_no_invariant_block _ _,
    ThermalTransitionSpectrum.TransitionSlice.dynamic_part_has_no_invariant_block _ _⟩

theorem identified_dynamic_spectrum_has_no_zero_gap_weight
    (framework : ResponseFramework T)
    (identification : framework.CorrelationSpectralIdentificationAt) :
    framework.correlationSpectralFamily.canonicalForwardBand {0} = 0 ∧
      framework.correlationSpectralFamily.canonicalResponseBand {0} = 0 := by
  have projected := framework.identified_observables_have_no_invariant_energy_blocks identification
  have measurableEnergy := identification.2.2.2.2.1.2.2.1
  have invariant : framework.correlationSpectralFamily.invariantCorrelationWeight = 0 := by
    unfold ThermalTransitionSpectrum.SpectralFamily.invariantCorrelationWeight
      ThermalTransitionSpectrum.SpectralFamily.invariantPairIntegrand
    rw [projected.1]
    simp
  constructor
  · rw [← framework.correlationSpectralFamily.invariant_correlation_is_zero_gap_band measurableEnergy,
      invariant]
  · rw [framework.correlationSpectralFamily.canonical_response_zero_band_is_beta_invariant_weight
      measurableEnergy, invariant, mul_zero]

theorem selected_hamiltonian_commutation_characterizes_invariant_observables
    (framework : ResponseFramework T) (identification : framework.FixedCorrelationSystemAt)
    (observable : T.Observable) :
    (fun initial final =>
      ((framework.hamiltonianEnergyValue framework.selectedHamiltonian initial -
        framework.hamiltonianEnergyValue framework.selectedHamiltonian final : Real) : Complex) *
        framework.observableMatrixElement observable initial final) = 0 ↔
      ThermalTransitionSpectrum.TransitionSlice.invariantPart
          framework.correlationSpectralFamily.ensemble (framework.observableMatrixElement observable) =
        framework.observableMatrixElement observable := by
  rw [← identification.1]
  exact ThermalTransitionSpectrum.TransitionSlice.commuting_with_energy_iff_invariant_part
    framework.correlationSpectralFamily.ensemble (framework.observableMatrixElement observable)

theorem original_nonzero_spectra_equal_invariant_subtracted_spectra
    (framework : ResponseFramework T)
    (identification : framework.CorrelationSpectralIdentificationAt)
    (frequency : T.Frequency) (selected : framework.selectedFrequencySector frequency)
    (nonzero : framework.reducedPlanckConstant * framework.angularFrequencyValue frequency ≠ 0) :
    (framework.originalObservableSliceAt frequency).forwardSpectrum =
        (framework.correlationSpectralSliceAt frequency).forwardSpectrum ∧
      (framework.originalObservableSliceAt frequency).backwardSpectrum =
        (framework.correlationSpectralSliceAt frequency).backwardSpectrum := by
  have projection : (framework.originalObservableSliceAt frequency).withoutInvariantParts =
      framework.correlationSpectralSliceAt frequency := by
    dsimp only [originalObservableSliceAt, correlationSpectralSliceAt,
      ThermalTransitionSpectrum.TransitionSlice.withoutInvariantParts,
      ThermalTransitionSpectrum.SpectralFamily.sliceAt]
    rw [← identification.1.2.1, ← identification.1.2.2.1]
  have unchanged := (framework.originalObservableSliceAt frequency)
    |>.nonzero_spectra_survive_invariant_subtraction
      (framework.reducedPlanckConstant * framework.angularFrequencyValue frequency)
      (identification.2.2.2.1 frequency selected nonzero).1.2.2.1 nonzero
  rw [projection] at unchanged
  exact ⟨unchanged.1.symm, unchanged.2.symm⟩

theorem identified_nonzero_fourier_lines_use_the_fixed_hamiltonian
    (framework : ResponseFramework T)
    (identification : framework.CorrelationSpectralIdentificationAt)
    (frequency : T.Frequency) (selected : framework.selectedFrequencySector frequency)
    (nonzero : framework.reducedPlanckConstant * framework.angularFrequencyValue frequency ≠ 0)
    (time : Real) :
    let slice := framework.correlationSpectralSliceAt frequency
    (fun transition =>
      Complex.exp (-Complex.I * ((framework.angularFrequencyValue frequency * time : Real) : Complex)) *
        slice.orderedTwoTimeIntegrand framework.reducedPlanckConstant 0 time transition)
      =ᵐ[slice.transitionMeasure] slice.forwardIntegrand := by
  exact (framework.correlationSpectralSliceAt frequency)
    |>.negative_fourier_kernel_selects_the_energy_gap
      framework.reducedPlanckConstant (framework.angularFrequencyValue frequency) time
      (ne_of_gt identification.2.1)
      (identification.2.2.2.1 frequency selected nonzero).1.2.2.1

theorem active_correlation_family_has_one_canonical_state
    (framework : ResponseFramework T)
    (identification : framework.CorrelationSpectralIdentificationAt)
    (frequency : T.Frequency) (selected : framework.selectedFrequencySector frequency)
    (nonzero : framework.reducedPlanckConstant * framework.angularFrequencyValue frequency ≠ 0)
    (active : (framework.correlationSpectralSliceAt frequency).forwardSpectrum ≠ 0) :
    MeasureTheory.IsProbabilityMeasure framework.correlationSpectralFamily.ensemble.law :=
  framework.correlationSpectralFamily.common_system_has_one_canonical_law frequency
    (framework.reducedPlanckConstant * framework.angularFrequencyValue frequency)
    (framework.active_kubo_transition_spectrum_is_nonvacuous
      identification frequency selected nonzero active)

theorem identified_correlation_bands_reconstruct_both_spectral_measures
    (framework : ResponseFramework T)
    (identification : framework.CorrelationSpectralIdentificationAt) :
    framework.correlationBandResolution.forwardSpectralMeasure framework.correlationEnergyWindow =
        framework.correlationSpectralFamily.canonicalForwardSpectralMeasure
          framework.correlationEnergyWindow ∧
      framework.correlationBandResolution.backwardSpectralMeasure framework.correlationEnergyWindow =
        framework.correlationSpectralFamily.canonicalBackwardSpectralMeasure
          framework.correlationEnergyWindow :=
  framework.correlationBandResolution.reconstruction_identifies_full_spectral_measures
    framework.correlationEnergyWindow identification.2.2.2.2.1

theorem identified_nonzero_band_is_thermal
    (framework : ResponseFramework T)
    (identification : framework.CorrelationSpectralIdentificationAt)
    (band : Set Real) (included : band ⊆ framework.correlationEnergyWindow)
    (nonzero : ∀ gap ∈ band, gap ≠ 0) :
    framework.correlationSpectralFamily.ThermalOn
      (fun frequency => framework.correlationBandResolution.energyGap frequency ∈ band)
      framework.correlationBandResolution.energyGap := by
  have bands := identification.2.2.2.2
  intro frequency inBand
  have selected := (bands.2.2.2.2 frequency).mpr (included inBand)
  have gap := congrFun bands.2.2.2.1 frequency
  have nonzeroFrequency :
      framework.reducedPlanckConstant * framework.angularFrequencyValue frequency ≠ 0 := by
    rw [← gap]
    exact nonzero _ inBand
  rw [gap]
  exact (identification.2.2.2.1 frequency selected nonzeroFrequency).1

theorem canonical_band_spectrum_has_theorem_three_weight
    (framework : ResponseFramework T)
    (identification : framework.CorrelationSpectralIdentificationAt)
    (band : Set Real) (measurableBand : MeasurableSet band)
    (included : band ⊆ framework.correlationEnergyWindow)
    (nonzero : ∀ gap ∈ band, gap ≠ 0) :
    (framework.correlationSpectralFamily.canonicalForwardBand band +
        framework.correlationSpectralFamily.canonicalBackwardBand band) / 2 =
      framework.correlationBandResolution.weightedRelaxationBand band ∧
      framework.correlationBandResolution.WeightedRelaxationIntegrableOn band := by
  have reconstruction := identification.2.2.2.2.1
  have thermal := framework.identified_nonzero_band_is_thermal identification band included nonzero
  exact ⟨framework.correlationBandResolution.canonical_band_noise_is_weighted_resolved_relaxation
      framework.correlationEnergyWindow band reconstruction measurableBand included thermal nonzero,
    framework.correlationBandResolution.thermal_band_has_integrable_weighted_relaxation band
      (reconstruction.2.2.2 band measurableBand included).1 thermal nonzero⟩

noncomputable def thermalWeightedRelaxationBandValue (framework : ResponseFramework T)
    (band : Set Real) : Complex :=
  letI : MeasurableSpace T.Frequency := framework.correlationBandResolution.frequencyMeasurable
  ∫ frequency in framework.correlationBandResolution.frequencyBand band,
    (framework.quantumOscillatorEnergyValueAt framework.selectedTemperature frequency : Complex) *
      framework.relaxationSpectrumComplexValue
        (framework.relaxationValueAt framework.selectedSystem framework.conjugateObservable
          framework.selectedObservable frequency) ∂framework.correlationBandResolution.frequencyMeasure

theorem canonical_band_spectrum_equals_integrated_paper_relaxation
    (framework : ResponseFramework T)
    (identification : framework.CorrelationSpectralIdentificationAt)
    (band : Set Real) (measurableBand : MeasurableSet band)
    (included : band ⊆ framework.correlationEnergyWindow)
    (nonzero : ∀ gap ∈ band, gap ≠ 0) :
    (framework.correlationSpectralFamily.canonicalForwardBand band +
        framework.correlationSpectralFamily.canonicalBackwardBand band) / 2 =
      framework.thermalWeightedRelaxationBandValue band := by
  letI : MeasurableSpace T.Frequency := framework.correlationBandResolution.frequencyMeasurable
  have bands := identification.2.2.2.2
  have admissible := (bands.1.2.2.2 band measurableBand included).1
  calc
    _ = framework.correlationBandResolution.weightedRelaxationBand band :=
      (framework.canonical_band_spectrum_has_theorem_three_weight
        identification band measurableBand included nonzero).1
    _ = _ := by
      unfold ThermalTransitionSpectrum.BandResolution.weightedRelaxationBand
        thermalWeightedRelaxationBandValue
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem (admissible.1 measurableBand)]
        with frequency inBand
      have selected := (bands.2.2.2.2 frequency).mpr (included inBand)
      have gap := congrFun bands.2.2.2.1 frequency
      have nonzeroFrequency :
          framework.reducedPlanckConstant * framework.angularFrequencyValue frequency ≠ 0 := by
        rw [← gap]
        exact nonzero _ inBand
      have readouts := identification.2.2.2.1 frequency selected nonzeroFrequency
      dsimp only [correlationSpectralSliceAt] at readouts
      rw [gap, ← readouts.2.2.2, bands.2.2.1,
        ThermalTransitionSpectrum.oscillator_energy_eq_hyperbolic_factor
          identification.2.2.1 nonzeroFrequency]
      simp only [quantumOscillatorEnergyValueAt, if_neg nonzeroFrequency]

theorem active_identified_band_has_nonzero_canonical_weight
    (framework : ResponseFramework T)
    (identification : framework.CorrelationSpectralIdentificationAt)
    (band : Set Real) (measurableBand : MeasurableSet band)
    (included : band ⊆ framework.correlationEnergyWindow)
    (active : framework.correlationBandResolution.forwardBand band ≠ 0) :
    framework.correlationBandResolution.NonvacuousBandAt framework.correlationEnergyWindow band ∧
      framework.correlationSpectralFamily.canonicalForwardBand band ≠ 0 := by
  have bands := identification.2.2.2.2
  have temperature : 0 < framework.correlationSpectralFamily.ensemble.inverseTemperature := by
    rw [bands.2.2.1]
    exact identification.2.2.1
  have physical : framework.correlationBandResolution.NonvacuousBandAt
      framework.correlationEnergyWindow band :=
    ⟨bands.1, bands.2.1, temperature, measurableBand, included, active⟩
  exact ⟨physical, framework.correlationBandResolution.nonvacuous_band_has_nonzero_canonical_weight
    framework.correlationEnergyWindow band physical⟩

/-- Symmetric real conductivity part, defined by the component swap rather
than stored as a predicate or unexplained value label. -/
noncomputable def symmetricRealConductivityPartValueAt
    (framework : ResponseFramework T)
    (system : T.System)
    (left right : T.Component)
    (frequency : T.Frequency) : ℝ :=
  (framework.realPartOfConductivityValue
      (framework.conductivityAt system left right frequency) +
    framework.realPartOfConductivityValue
      (framework.conductivityAt system right left frequency)) / 2

/-- Antisymmetric imaginary conductivity part, defined by the component
swap used in Kubo's symmetric/antisymmetric tensor decomposition. -/
noncomputable def antisymmetricImaginaryConductivityPartValueAt
    (framework : ResponseFramework T)
    (system : T.System)
    (left right : T.Component)
    (frequency : T.Frequency) : ℝ :=
  (framework.imaginaryPartOfConductivityValue
      (framework.conductivityAt system left right frequency) -
    framework.imaginaryPartOfConductivityValue
      (framework.conductivityAt system right left frequency)) / 2

/-- Symmetric current-correlation spectrum coefficient from the left/right
component average. -/
noncomputable def symmetricCurrentCorrelationSpectrumValueAt
    (framework : ResponseFramework T)
    (system : T.System)
    (left right : T.Component)
    (frequency : T.Frequency) : ℝ :=
  (framework.currentCorrelationSpectrumCoefficientValue
      (framework.currentCorrelationAt system left right frequency) +
    framework.currentCorrelationSpectrumCoefficientValue
      (framework.currentCorrelationAt system right left frequency)) / 2

/-- The real coefficient of `gᵃ / i`, obtained from the antisymmetric
left/right current-correlation combination. -/
noncomputable def antisymmetricCurrentCorrelationDividedByIValueAt
    (framework : ResponseFramework T)
    (system : T.System)
    (left right : T.Component)
    (frequency : T.Frequency) : ℝ :=
  (framework.currentCorrelationDividedByIValue
      (framework.currentCorrelationAt system left right frequency) -
    framework.currentCorrelationDividedByIValue
      (framework.currentCorrelationAt system right left frequency)) / 2

/-- The value-level tensor decomposition has the exchange parity claimed by
the superscripts `s` and `a`. -/
theorem theorem_five_tensor_parts_have_component_exchange_parity
    (framework : ResponseFramework T)
    (system : T.System)
    (left right : T.Component)
    (frequency : T.Frequency) :
    framework.symmetricRealConductivityPartValueAt
        system left right frequency =
      framework.symmetricRealConductivityPartValueAt
        system right left frequency ∧
    framework.antisymmetricImaginaryConductivityPartValueAt
        system left right frequency =
      -framework.antisymmetricImaginaryConductivityPartValueAt
        system right left frequency ∧
    framework.symmetricCurrentCorrelationSpectrumValueAt
        system left right frequency =
      framework.symmetricCurrentCorrelationSpectrumValueAt
        system right left frequency ∧
    framework.antisymmetricCurrentCorrelationDividedByIValueAt
        system left right frequency =
      -framework.antisymmetricCurrentCorrelationDividedByIValueAt
        system right left frequency := by
  constructor
  · simp [symmetricRealConductivityPartValueAt]
    ring
  constructor
  · simp [antisymmetricImaginaryConductivityPartValueAt]
    ring
  constructor
  · simp [symmetricCurrentCorrelationSpectrumValueAt]
    ring
  · simp [antisymmetricCurrentCorrelationDividedByIValueAt]
    ring

/--
Kubo's Theorem 5, equations (7.7a)-(7.7b), for the selected component pair.
The second real-valued spectrum is explicitly the coefficient represented by
`gᵃ / i`; this avoids pretending that the paper's purely imaginary
antisymmetric spectrum is an ordinary real noise value.
-/
def ConductivityTheoremFiveFormulaAt
    (framework : ResponseFramework T)
    (system : T.System)
    (left right : T.Component)
    (temperature : T.Temperature)
    (frequency : T.Frequency) : Prop :=
  framework.quantumOscillatorEnergyValueAt temperature frequency *
      framework.symmetricRealConductivityPartValueAt
        system left right frequency =
    Real.pi *
      framework.symmetricCurrentCorrelationSpectrumValueAt
        system left right frequency ∧
    framework.quantumOscillatorEnergyValueAt temperature frequency *
        framework.antisymmetricImaginaryConductivityPartValueAt
          system left right frequency =
      Real.pi *
        framework.antisymmetricCurrentCorrelationDividedByIValueAt
          system left right frequency

/-- Kubo's equation (7.6), with the operator order kept explicit:
`Ψ_{μν}(t) = Tr ρ {j_ν(0) j_μ(t)}`. The operator algebra and trace
evaluation remain imported mathematical data, but the density insertion,
zero-time right current, time-evolved left current, and ordered product are
not compressed into a named correlation predicate. -/
def CurrentCorrelationTraceFormulaAt
    (framework : ResponseFramework T)
    (system : T.System)
    (temperature : T.Temperature)
    (left right : T.Component) : Prop :=
  ∀ time,
    framework.currentCorrelationTimeValueAt system left right time =
      framework.operatorTraceValue
        (framework.orderedOperatorProduct
          (framework.equilibriumDensityOperatorAt system temperature)
          (framework.orderedOperatorProduct
            (framework.currentOperatorAt system right framework.zeroTime)
            (framework.currentOperatorAt system left time)))

/-- Symmetric time-domain current correlator used in equation (7.7a). -/
noncomputable def symmetricCurrentCorrelationTimePartValueAt
    (framework : ResponseFramework T)
    (system : T.System)
    (left right : T.Component)
    (time : T.Time) : ℂ :=
  (framework.currentCorrelationTimeValueAt system left right time +
    framework.currentCorrelationTimeValueAt system right left time) / 2

/-- Antisymmetric time-domain current correlator used in equation (7.7b). -/
noncomputable def antisymmetricCurrentCorrelationTimePartValueAt
    (framework : ResponseFramework T)
    (system : T.System)
    (left right : T.Component)
    (time : T.Time) : ℂ :=
  (framework.currentCorrelationTimeValueAt system left right time -
    framework.currentCorrelationTimeValueAt system right left time) / 2

/-- The time-domain parts used in the transform formulas have the component
exchange parity indicated by Kubo's `s` and `a` superscripts. -/
theorem current_correlation_time_parts_have_component_exchange_parity
    (framework : ResponseFramework T)
    (system : T.System)
    (left right : T.Component)
    (time : T.Time) :
    framework.symmetricCurrentCorrelationTimePartValueAt
        system left right time =
      framework.symmetricCurrentCorrelationTimePartValueAt
        system right left time ∧
    framework.antisymmetricCurrentCorrelationTimePartValueAt
        system left right time =
      -framework.antisymmetricCurrentCorrelationTimePartValueAt
        system right left time := by
  constructor
  · simp [symmetricCurrentCorrelationTimePartValueAt]
    ring
  · simp [antisymmetricCurrentCorrelationTimePartValueAt]
    ring

/-- The second equalities in Kubo's equations (7.7a)-(7.7b): the symmetric
and antisymmetric spectrum coefficients used by Theorem 5 are the cosine and
negative sine half-line transforms of the equation-(7.6) correlator. The
half-line integral evaluations are imported mathematical data; their signs,
tensor parts, `π` factors, and dependence on the same time correlator remain
explicit paper logic. -/
def CurrentCorrelationSpectrumTransformFormulaAt
    (framework : ResponseFramework T)
    (system : T.System)
    (left right : T.Component) : Prop :=
  ∀ frequency,
    framework.selectedFrequencySector frequency →
      (Real.pi : ℂ) *
          framework.symmetricCurrentCorrelationSpectrumValueAt
            system left right frequency =
        framework.halfLineCosineIntegralValue
          (fun time =>
            framework.symmetricCurrentCorrelationTimePartValueAt
              system left right time)
          frequency ∧
        (Real.pi : ℂ) *
            framework.antisymmetricCurrentCorrelationDividedByIValueAt
              system left right frequency =
          -framework.halfLineSineIntegralValue
            (fun time =>
              framework.antisymmetricCurrentCorrelationTimePartValueAt
                system left right time)
            frequency

/-- Kubo's selected after-effect problem with explicit temporal support. -/
def toResponseCausalityContext
    (framework : ResponseFramework T) :
    ResponseCausalityContext
      T.System T.Perturbation T.Force T.Observable T.Time T.Regime where
  notLaterThan := framework.timeNotLaterThan
  stimulusPresentAt := framework.forceProtocolPresentAt
  responsePresentAt := framework.observableResponsePresentAt
  responseDependsOnAt := framework.observableResponseDependsOnForceAt
  responseKernelSupportsAt := fun system sourceTime responseTime regime =>
    framework.responseKernelSupportsAt
      system framework.selectedObservable framework.selectedForce
        sourceTime responseTime regime

def RetardedAfterEffectAt
    (framework : ResponseFramework T) : Prop :=
  framework.toResponseCausalityContext.RetardedResponseAt
    framework.selectedPerturbation framework.selectedForce
      framework.selectedObservable framework.selectedSystem
        framework.nearEquilibriumRegime

/--
Exact temporal-support output of Kubo's pulse superposition formula.  The
classical and quantum integrations in equations (2.8)-(2.22) remain imported.

Primary-source anchor: pp. 572-574, equations (2.8)-(2.22), Theorem 1.
-/
def AfterEffectKernelCalculation
    (framework : ResponseFramework T) : Prop :=
  framework.toResponseCausalityContext.KernelPastSupportedAt
      framework.selectedSystem framework.nearEquilibriumRegime ∧
    framework.toResponseCausalityContext.KernelRepresentsResponseAt
        framework.selectedPerturbation framework.selectedForce
          framework.selectedObservable framework.selectedSystem
            framework.nearEquilibriumRegime ∧
      framework.toResponseCausalityContext.KernelResponseWitnessAt
        framework.selectedPerturbation framework.selectedForce
          framework.selectedObservable framework.selectedSystem
            framework.nearEquilibriumRegime

theorem after_effect_kernel_calculation_realizes_retarded_response
    (framework : ResponseFramework T)
    (calculation : framework.AfterEffectKernelCalculation) :
    framework.RetardedAfterEffectAt :=
  framework.toResponseCausalityContext
    |>.retarded_kernel_representation_with_witness_realizes_retarded_response
      framework.selectedPerturbation framework.selectedForce
        framework.selectedObservable framework.selectedSystem
          framework.nearEquilibriumRegime
      calculation.1 calculation.2.1 calculation.2.2

def LinearResponseSetup (framework : ResponseFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedSystem framework.nearEquilibriumRegime ∧
    framework.equilibriumAt
        framework.selectedSystem framework.selectedTemperature
          framework.nearEquilibriumRegime ∧
      framework.isolatedAt
          framework.selectedSystem framework.nearEquilibriumRegime ∧
        framework.naturalMotionGeneratedBy
            framework.selectedHamiltonian framework.selectedSystem
              framework.nearEquilibriumRegime ∧
          framework.weakPerturbationAt
              framework.selectedPerturbation framework.selectedSystem
                framework.nearEquilibriumRegime ∧
            framework.perturbationIsHamiltonianForceTermAt
                framework.selectedPerturbation framework.selectedHamiltonian
                  framework.selectedForce framework.conjugateObservable
                    framework.selectedSystem ∧
              framework.perturbationIntroducedAdiabaticallyAt
                  framework.selectedPerturbation framework.selectedSystem ∧
                framework.observableSelectedForResponseAt
                    framework.selectedObservable framework.selectedSystem ∧
                  framework.linearApproximationUsedAt
                    framework.selectedSystem framework.selectedPerturbation

/-- Source (2.5)-(2.6) and (2.11)-(2.12): linearized density equations and
their retarded solutions, not the final observable-response formulas. -/
def DensityResponseCalculationAt (framework : ResponseFramework T) : Prop :=
  let readout := framework.afterEffectFormulaReadout
  let quantum := framework.quantumResponseData
  framework.SelectedFirstOrderDensitySystemAt ∧ readout.source.NaturalMotionAt ∧
    framework.QuantumResponseDomainsAt ∧ (∀ time,
      readout.source.LinearizedEquationAt readout.forceAmplitudeValueAt time ∧
      readout.source.DensityCalculationAt readout.forceAmplitudeValueAt time ∧
      quantum.LinearizedEquationAt readout.forceAmplitudeValueAt time ∧
      quantum.DensityCalculationAt readout.forceAmplitudeValueAt time) ∧
    readout.source.ObservableDomainAt ∧ readout.source.RetardedBoundaryAt readout.forceAmplitudeValueAt ∧
    quantum.RetardedBoundaryAt readout.forceAmplitudeValueAt

def FirstOrderEnsembleResponseAt (framework : ResponseFramework T) : Prop :=
  framework.classicalResponseFunctionCalculatedAt framework.selectedSystem ∧
    framework.quantumResponseFunctionCalculatedAt framework.selectedSystem ∧
    framework.responseIsAfterEffectSuperpositionAt framework.selectedSystem ∧
    framework.EquationsTwoEightThroughTenFormulaAt

/-- Theorem 1's time-domain deduction does not need a finite periodic
admittance, a canonical Gibbs state, or an empirical observation bridge. -/
theorem first_order_density_inputs_derive_the_ensemble_response
    (framework : ResponseFramework T) (inputs : framework.DensityResponseCalculationAt) :
    framework.FirstOrderEnsembleResponseAt := by
  rcases inputs with ⟨identified, natural, domains, densities, observableDomain, classicalBoundary, quantumBoundary⟩
  rcases domains with ⟨physical, quantumNatural, traceRule, cyclicity, starRule, realityDomain,
    couplingDensity, traceDomains⟩
  have domains : framework.QuantumResponseDomainsAt :=
    ⟨physical, quantumNatural, traceRule, cyclicity, starRule, realityDomain, couplingDensity, traceDomains⟩
  rcases physical with ⟨hbar, hamiltonian, coupling, equilibrium, observable, normalized,
    stationary, densityDomain, observableAdmitted, identityAdmitted, squareDomain, positive, meanDomain⟩
  have physical : framework.quantumResponseData.PhysicalAt :=
    ⟨hbar, hamiltonian, coupling, equilibrium, observable, normalized, stationary,
      densityDomain, observableAdmitted, identityAdmitted, squareDomain, positive, meanDomain⟩
  have formulas := framework.afterEffectFormulaReadout.the_density_calculation_derives_the_printed_after_effect_formulas
    natural observableDomain (fun time => (densities time).2.1)
  have quantum := fun time => framework.quantumResponseData.the_weak_density_solution_derives_the_quantum_after_effect_response
    traceRule cyclicity observableAdmitted framework.afterEffectFormulaReadout.forceAmplitudeValueAt time
      (densities time).2.2.2
  have realKernel := framework.quantumResponseData.admitted_hermitian_observables_have_a_real_quantum_response_kernel
    physical quantumNatural traceRule starRule realityDomain
  refine ⟨⟨rfl, natural, observableDomain, classicalBoundary, ?_⟩,
    ⟨rfl, domains, quantumBoundary, realKernel, ?_⟩,
    ⟨rfl, formulas.2.2.2.2.2.2.1, fun time => (quantum time).2⟩, identified.1, formulas⟩
  · intro time
    have finite := framework.afterEffectFormulaReadout.source.the_joint_source_domain_makes_both_measured_integrals_finite
      natural framework.afterEffectFormulaReadout.forceAmplitudeValueAt time (densities time).2.1
    exact ⟨(densities time).1, finite.1, finite.2,
      framework.afterEffectFormulaReadout.source.the_density_solution_and_phase_volume_derive_the_after_effect_response
        natural framework.afterEffectFormulaReadout.forceAmplitudeValueAt time (densities time).2.1,
      framework.afterEffectFormulaReadout.source.a_retarded_density_solution_with_no_net_source_preserves_total_probability
        natural framework.afterEffectFormulaReadout.forceAmplitudeValueAt time (densities time).2.1⟩
  · intro time
    refine ⟨(densities time).2.2.1, (quantum time).1, (quantum time).2,
      framework.quantumResponseData.the_weak_density_solution_preserves_first_order_trace_normalization
        quantumNatural traceRule cyclicity identityAdmitted couplingDensity
          framework.afterEffectFormulaReadout.forceAmplitudeValueAt time (densities time).2.2.2, ?_⟩
    rw [(quantum time).2]
    exact Retarded.real_past_kernel_and_real_force_have_a_real_response _ _ time (quantum time).1 realKernel

/-- The linearized classical equation retains its exact quadratic residual;
it is not silently promoted to the finite-amplitude Liouville equation. -/
theorem first_order_ensemble_response_retains_the_classical_generator_residual
    (framework : ResponseFramework T) (response : framework.FirstOrderEnsembleResponseAt)
    (amplitude time : Real) (point : T.PhasePoint)
    (inPhase : point ∈ framework.afterEffectFormulaReadout.source.phaseRegion) :
    let data := framework.afterEffectFormulaReadout.source
    let force := framework.afterEffectFormulaReadout.forceAmplitudeValueAt
    HasDerivAt (fun elapsed => data.truncatedDensity force amplitude elapsed point)
      (CanonicalPhase.poisson (data.perturbedHamiltonian force amplitude time)
        (data.truncatedDensity force amplitude time) point + amplitude ^ 2 * force time *
        CanonicalPhase.poisson data.coupling (data.firstOrderDensity force time) point) time :=
  framework.afterEffectFormulaReadout.source.the_linearized_solution_retains_its_actual_quadratic_liouville_residual
    response.1.2.1 framework.afterEffectFormulaReadout.forceAmplitudeValueAt amplitude time point inPhase
      (response.1.2.2.2.2 time).1

theorem first_order_ensemble_response_retains_the_quantum_generator_residual
    (framework : ResponseFramework T) (response : framework.FirstOrderEnsembleResponseAt)
    (amplitude time : Real) (test : T.Operator) (admitted : framework.quantumResponseData.testAdmissible test) :
    let data := framework.quantumResponseData
    let force := framework.afterEffectFormulaReadout.forceAmplitudeValueAt
    HasDerivAt (fun elapsed => data.trace (data.truncatedDensity force amplitude elapsed * test))
      ((1 / (Complex.I * (data.hbar : Complex))) *
        data.trace (QuantumDensity.commutator (data.perturbedHamiltonian force amplitude time)
          (data.truncatedDensity force amplitude time) * test) +
        ((amplitude ^ 2 * force time : Real) : Complex) * (1 / (Complex.I * (data.hbar : Complex))) *
          data.trace (QuantumDensity.commutator data.coupling (data.firstOrderDensity force time) * test)) time := by
  rcases response.2.1.2.1.1 with ⟨_hbar, _hamiltonian, _coupling, _density, _observable, _trace, stationary, _rest⟩
  exact framework.quantumResponseData.the_linearized_quantum_solution_retains_its_actual_quadratic_residual
    stationary framework.afterEffectFormulaReadout.forceAmplitudeValueAt amplitude time
      (response.2.1.2.2.2.2 time).1 test admitted

/-- This identifies an ensemble value with Tr(delta rho B), not with the
answer's convolution and not with a continuously observed trajectory. -/
def SelectedResponseDensityReadoutAt (framework : ResponseFramework T) : Prop :=
  ∀ time, framework.responseFunctionValue
    (framework.responseValueAt framework.selectedSystem framework.selectedForce
      framework.selectedObservable framework.selectedFrequency) time =
    framework.quantumResponseData.meanVariation framework.afterEffectFormulaReadout.forceAmplitudeValueAt time

/-- The finite steady gain is read from the switched density variation.
Its real and imaginary quadratures are separately physical real forces.
No Fourier-transform value is provided by this source input. -/
def PeriodicDensityReadoutAt (framework : ResponseFramework T) : Prop :=
  let amplitude := framework.harmonicProbeAmplitude
  let frequency := framework.angularFrequencyValue framework.selectedFrequency
  let classical := framework.afterEffectFormulaReadout.source
  let quantum := framework.quantumResponseData
  amplitude ≠ 0 ∧
    (∀ decay, 0 < decay -> ∀ time,
      classical.DensityCalculationAt (fun source => (Periodic.switchedHarmonicForce amplitude decay frequency source).re) time ∧
      classical.DensityCalculationAt (fun source => (Periodic.switchedHarmonicForce amplitude decay frequency source).im) time ∧
      quantum.DensityCalculationAt (fun source => (Periodic.switchedHarmonicForce amplitude decay frequency source).re) time ∧
      quantum.DensityCalculationAt (fun source => (Periodic.switchedHarmonicForce amplitude decay frequency source).im) time) ∧
    Tendsto (fun decay => Retarded.complexification
      (fun force time => (classical.meanVariation force time : Complex))
      (Periodic.switchedHarmonicForce amplitude decay frequency) 0) (𝓝[>] 0)
      (𝓝 (amplitude * framework.classicalAdmittanceAt framework.selectedSystem framework.selectedForce
        framework.selectedObservable framework.selectedFrequency)) ∧
    Tendsto (fun decay => Retarded.complexification quantum.meanVariation
      (Periodic.switchedHarmonicForce amplitude decay frequency) 0) (𝓝[>] 0)
      (𝓝 (amplitude * framework.admittanceComplexValue
        (framework.admittanceValueAt framework.selectedSystem framework.selectedForce
          framework.selectedObservable framework.selectedFrequency)))

theorem switched_density_readouts_derive_both_abel_admittances
    (framework : ResponseFramework T)
    (natural : framework.afterEffectFormulaReadout.source.NaturalMotionAt)
    (domains : framework.QuantumResponseDomainsAt) (readout : framework.PeriodicDensityReadoutAt) :
    framework.periodicAdmittanceCalculatedAt framework.selectedSystem framework.selectedFrequency := by
  rcases readout with ⟨nonzero, calculations, classicalSteady, quantumSteady⟩
  rcases domains with ⟨physical, _natural, traceRule, cyclicity, _rest⟩
  rcases physical with ⟨_hbar, _hamiltonian, _coupling, _density, _observable,
    _trace, _stationary, _domain, observableAdmitted, _rest⟩
  have classicalResponse := fun decay (positive : 0 < decay) time =>
    framework.afterEffectFormulaReadout.source.two_real_force_density_calculations_derive_the_complexified_classical_response
      natural (Periodic.switchedHarmonicForce framework.harmonicProbeAmplitude decay
        (framework.angularFrequencyValue framework.selectedFrequency)) time
          (calculations decay positive time).1 (calculations decay positive time).2.1
  have quantumResponse := fun decay (positive : 0 < decay) time =>
    framework.quantumResponseData.two_real_force_density_calculations_derive_the_complexified_quantum_response
      traceRule cyclicity observableAdmitted (Periodic.switchedHarmonicForce framework.harmonicProbeAmplitude decay
        (framework.angularFrequencyValue framework.selectedFrequency)) time
          (calculations decay positive time).2.2.1 (calculations decay positive time).2.2.2
  refine ⟨rfl, ?_, ?_⟩
  · apply Periodic.the_nonzero_steady_response_readout_derives_the_abel_admittance
      _ framework.harmonicProbeAmplitude _ _ nonzero (fun decay positive => (classicalResponse decay positive 0).1)
    apply classicalSteady.congr'
    filter_upwards [self_mem_nhdsWithin] with decay positive
    exact (classicalResponse decay positive 0).2
  · apply Periodic.the_nonzero_steady_response_readout_derives_the_abel_admittance
      _ framework.harmonicProbeAmplitude _ _ nonzero (fun decay positive => (quantumResponse decay positive 0).1)
    apply quantumSteady.congr'
    filter_upwards [self_mem_nhdsWithin] with decay positive
    exact (quantumResponse decay positive 0).2

/-- Equation (2.20), as a fixed-time switched limit of actual density means.
The finite steady calibration is additional to the time-domain response.
No uniform-in-time limit or finite-amplitude exactness is asserted. -/
theorem the_finite_steady_calibration_predicts_both_actual_fixed_time_density_means
    (framework : ResponseFramework T)
    (natural : framework.afterEffectFormulaReadout.source.NaturalMotionAt)
    (domains : framework.QuantumResponseDomainsAt) (readout : framework.PeriodicDensityReadoutAt)
    (time : Real) :
    let amplitude := framework.harmonicProbeAmplitude
    let frequency := framework.angularFrequencyValue framework.selectedFrequency
    Tendsto (fun decay => Retarded.complexification
      (fun force time => (framework.afterEffectFormulaReadout.source.meanVariation force time : Complex))
      (Periodic.switchedHarmonicForce amplitude decay frequency) time) (𝓝[>] 0)
      (𝓝 (amplitude * Complex.exp (Complex.I * frequency * time) *
        framework.classicalAdmittanceAt framework.selectedSystem framework.selectedForce
          framework.selectedObservable framework.selectedFrequency)) ∧
    Tendsto (fun decay => Retarded.complexification framework.quantumResponseData.meanVariation
      (Periodic.switchedHarmonicForce amplitude decay frequency) time) (𝓝[>] 0)
      (𝓝 (amplitude * Complex.exp (Complex.I * frequency * time) * framework.admittanceComplexValue
        (framework.admittanceValueAt framework.selectedSystem framework.selectedForce
          framework.selectedObservable framework.selectedFrequency))) := by
  have gains := framework.switched_density_readouts_derive_both_abel_admittances natural domains readout
  rcases domains with ⟨physical, _natural, traceRule, cyclicity, _rest⟩
  rcases physical with ⟨_hbar, _hamiltonian, _coupling, _density, _observable,
    _trace, _stationary, _domain, observableAdmitted, _rest⟩
  constructor
  · apply (Periodic.the_abel_admittance_predicts_every_fixed_time_in_the_switched_limit
      _ framework.harmonicProbeAmplitude _ _ time gains.2.1).congr'
    filter_upwards [self_mem_nhdsWithin] with decay positive
    exact (framework.afterEffectFormulaReadout.source.two_real_force_density_calculations_derive_the_complexified_classical_response
      natural (Periodic.switchedHarmonicForce framework.harmonicProbeAmplitude decay
        (framework.angularFrequencyValue framework.selectedFrequency)) time
          (readout.2.1 decay positive time).1 (readout.2.1 decay positive time).2.1).2.symm
  · apply (Periodic.the_abel_admittance_predicts_every_fixed_time_in_the_switched_limit
      _ framework.harmonicProbeAmplitude _ _ time gains.2.2).congr'
    filter_upwards [self_mem_nhdsWithin] with decay positive
    exact (framework.quantumResponseData.two_real_force_density_calculations_derive_the_complexified_quantum_response
      traceRule cyclicity observableAdmitted (Periodic.switchedHarmonicForce framework.harmonicProbeAmplitude decay
        (framework.angularFrequencyValue framework.selectedFrequency)) time
          (readout.2.1 decay positive time).2.2.1 (readout.2.1 decay positive time).2.2.2).2.symm

/-- The complex notation describes two real force calculations. Its real
part is the response to the real harmonic force, not a complex Hamiltonian. -/
theorem the_real_harmonic_force_has_the_real_part_of_the_fixed_time_density_response
    (framework : ResponseFramework T)
    (natural : framework.afterEffectFormulaReadout.source.NaturalMotionAt)
    (domains : framework.QuantumResponseDomainsAt) (readout : framework.PeriodicDensityReadoutAt)
    (time : Real) :
    let amplitude := framework.harmonicProbeAmplitude
    let frequency := framework.angularFrequencyValue framework.selectedFrequency
    Tendsto (fun decay => framework.afterEffectFormulaReadout.source.meanVariation
      (fun source => (Periodic.switchedHarmonicForce amplitude decay frequency source).re) time) (𝓝[>] 0)
      (𝓝 (amplitude * Complex.exp (Complex.I * frequency * time) *
        framework.classicalAdmittanceAt framework.selectedSystem framework.selectedForce
          framework.selectedObservable framework.selectedFrequency).re) ∧
    Tendsto (fun decay => (framework.quantumResponseData.meanVariation
      (fun source => (Periodic.switchedHarmonicForce amplitude decay frequency source).re) time).re) (𝓝[>] 0)
      (𝓝 (amplitude * Complex.exp (Complex.I * frequency * time) * framework.admittanceComplexValue
        (framework.admittanceValueAt framework.selectedSystem framework.selectedForce
          framework.selectedObservable framework.selectedFrequency)).re) := by
  have limits := framework.the_finite_steady_calibration_predicts_both_actual_fixed_time_density_means
    natural domains readout time
  rcases domains with ⟨physical, quantumNatural, traceRule, cyclicity, starRule, realityDomain, _rest⟩
  have realKernel := framework.quantumResponseData.admitted_hermitian_observables_have_a_real_quantum_response_kernel
    physical quantumNatural traceRule starRule realityDomain
  rcases physical with ⟨_hbar, _hamiltonian, _coupling, _density, _observable,
    _trace, _stationary, _domain, observableAdmitted, _rest⟩
  constructor
  · simpa only [Function.comp_def, Retarded.complexification, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, sub_zero, add_zero] using (Complex.continuous_re.tendsto _).comp limits.1
  · apply ((Complex.continuous_re.tendsto _).comp limits.2).congr'
    filter_upwards [self_mem_nhdsWithin] with decay positive
    have imaginaryResponse := framework.quantumResponseData.the_weak_density_solution_derives_the_quantum_after_effect_response
      traceRule cyclicity observableAdmitted
        (fun source => (Periodic.switchedHarmonicForce framework.harmonicProbeAmplitude decay
          (framework.angularFrequencyValue framework.selectedFrequency) source).im) time
            (readout.2.1 decay positive time).2.2.2
    have realImaginaryResponse : (framework.quantumResponseData.meanVariation
        (fun source => (Periodic.switchedHarmonicForce framework.harmonicProbeAmplitude decay
          (framework.angularFrequencyValue framework.selectedFrequency) source).im) time).im = 0 := by
      rw [imaginaryResponse.2]
      exact Retarded.real_past_kernel_and_real_force_have_a_real_response _ _ time imaginaryResponse.1 realKernel
    simp only [Function.comp_def, Retarded.complexification, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, realImaginaryResponse, sub_zero, add_zero]

theorem a_density_derived_nonzero_mean_supplies_the_actual_retarded_kernel_witness
    (framework : ResponseFramework T) (response : framework.FirstOrderEnsembleResponseAt)
    (active : ∃ time, framework.quantumResponseData.meanVariation
      framework.afterEffectFormulaReadout.forceAmplitudeValueAt time ≠ 0) :
    framework.AfterEffectKernelCalculation := by
  refine ⟨?_, ?_, ?_⟩
  · intro source time support
    exact support.2.2.2.2.1
  · intro source time
    rfl
  · obtain ⟨time, nonzero⟩ := active
    have formula := (response.2.1.2.2.2.2 time).2.2.1
    have nonzeroIntegral : Retarded.convolution framework.quantumResponseData.kernel
        (fun source => (framework.afterEffectFormulaReadout.forceAmplitudeValueAt source : Complex)) time ≠ 0 := by
      rwa [← formula]
    obtain ⟨source, inPast, forceNonzero, kernelNonzero⟩ :=
      Retarded.a_nonzero_response_has_an_actual_past_contribution _ _ time nonzeroIntegral
    refine ⟨source, time, ⟨rfl, rfl, rfl, rfl, ?_⟩, ⟨rfl, rfl, rfl, nonzero⟩,
      ⟨rfl, rfl, rfl, rfl, inPast, kernelNonzero⟩⟩
    exact fun zero => forceNonzero (by rw [zero]; rfl)

def LinearResponseCalculation (framework : ResponseFramework T) : Prop :=
  framework.LinearResponseSetup -> framework.DensityResponseCalculationAt ∧
    framework.SelectedResponseDensityReadoutAt ∧ framework.PeriodicDensityReadoutAt ∧
    ∃ time, framework.quantumResponseData.meanVariation framework.afterEffectFormulaReadout.forceAmplitudeValueAt time ≠ 0

def EstablishedLinearResponse (framework : ResponseFramework T) : Prop :=
  framework.LinearResponseSetup ∧
    framework.classicalResponseFunctionCalculatedAt
        framework.selectedSystem ∧
      framework.quantumResponseFunctionCalculatedAt
          framework.selectedSystem ∧
        framework.responseIsAfterEffectSuperpositionAt
            framework.selectedSystem ∧
          framework.AfterEffectKernelCalculation ∧
            framework.RetardedAfterEffectAt ∧
              framework.periodicAdmittanceCalculatedAt
                  framework.selectedSystem framework.selectedFrequency ∧
                framework.responseValueRepresentsAt
                    (framework.responseValueAt
                      framework.selectedSystem framework.selectedForce
                        framework.selectedObservable framework.selectedFrequency)
                    framework.selectedSystem framework.selectedForce
                      framework.selectedObservable framework.selectedFrequency ∧
                  framework.admittanceValueRepresentsAt
                    (framework.admittanceValueAt
                      framework.selectedSystem framework.selectedForce
                        framework.selectedObservable framework.selectedFrequency)
                    framework.selectedSystem framework.selectedForce
                      framework.selectedObservable framework.selectedFrequency /\
                    framework.EquationsTwoEightThroughTenFormulaAt

theorem first_order_response_and_steady_readouts_establish_finite_linear_response
    (framework : ResponseFramework T)
    (setup : framework.LinearResponseSetup)
    (response : framework.FirstOrderEnsembleResponseAt)
    (densityReadout : framework.SelectedResponseDensityReadoutAt)
    (periodicReadout : framework.PeriodicDensityReadoutAt)
    (active : ∃ time, framework.quantumResponseData.meanVariation framework.afterEffectFormulaReadout.forceAmplitudeValueAt time ≠ 0) :
    framework.EstablishedLinearResponse := by
  have afterEffectKernelCalculation :=
    framework.a_density_derived_nonzero_mean_supplies_the_actual_retarded_kernel_witness response active
  have retardedResponse :=
    framework.after_effect_kernel_calculation_realizes_retarded_response
      afterEffectKernelCalculation
  have periodic := framework.switched_density_readouts_derive_both_abel_admittances
    response.1.2.1 response.2.1.2.1 periodicReadout
  refine ⟨setup, response.1, response.2.1, response.2.2.1, afterEffectKernelCalculation,
    retardedResponse, periodic, ⟨rfl, rfl, rfl, rfl, ?_⟩,
    ⟨rfl, rfl, rfl, periodic.2.2⟩, response.2.2.2⟩
  intro time
  have quantum := response.2.1.2.2.2.2 time
  exact ⟨quantum.2.1, (densityReadout time).trans quantum.2.2.1⟩

/-- Exact identities for the first-order coefficient. The omitted quadratic
generator is retained separately; no finite-amplitude or observed-trajectory
exactness follows from this theorem. -/
theorem weak_hamiltonian_perturbation_yields_exact_ensemble_response
    (framework : ResponseFramework T) (setup : framework.LinearResponseSetup)
    (calculation : framework.LinearResponseCalculation) : framework.EstablishedLinearResponse := by
  obtain ⟨densityInputs, densityReadout, periodicReadout, active⟩ := calculation setup
  exact framework.first_order_response_and_steady_readouts_establish_finite_linear_response setup
    (framework.first_order_density_inputs_derive_the_ensemble_response densityInputs) densityReadout periodicReadout active

/--
The response calculation retains Kubo's printed equations (2.8)-(2.10) rather
than only a named after-effect-superposition status.
-/
theorem linear_response_calculation_retains_equations_two_eight_through_ten
    (framework : ResponseFramework T)
    (setup : framework.LinearResponseSetup)
    (calculation : framework.LinearResponseCalculation) :
    framework.EquationsTwoEightThroughTenFormulaAt := by
  exact (framework.first_order_density_inputs_derive_the_ensemble_response (calculation setup).1).2.2.2

theorem established_linear_response_realizes_retarded_after_effect
    (framework : ResponseFramework T)
    (response : framework.EstablishedLinearResponse) :
    framework.RetardedAfterEffectAt :=
  response.2.2.2.2.2.1

def OperationalInterpretationAssessment
    (framework : ResponseFramework T) : Prop :=
  framework.macroscopicObservableAt
      framework.selectedObservable framework.selectedSystem ∧
    framework.quantumEnsembleDescriptionAt
        framework.selectedSystem framework.nearEquilibriumRegime ∧
      framework.continuousObservationOfParticularMacroscopicSystemAt
          framework.selectedSystem framework.selectedObservable ∧
        framework.ensembleResponseIdentifiedWithObservedVariationAt
            framework.selectedSystem framework.selectedObservable ∧
          framework.observationBridgeIntroducedWithoutProofAt
              framework.selectedSystem framework.selectedObservable ∧
            framework.exactMacroscopicObservationConditionUnknownAt
                framework.selectedSystem framework.selectedObservable ∧
              framework.opticalAdmittanceHasDistinctOperationalReadoutAt
                  framework.selectedSystem framework.selectedObservable ∧
                  framework.operationalReadoutBridgeUnresolvedAt
                    framework.selectedSystem framework.selectedObservable ∧
                  framework.higherOrderResponseFormallyAvailableAt
                      framework.selectedSystem framework.selectedPerturbation ∧
                    ¬framework.heatAndMassGradientTransportCompletedInPaper () ∧
                      framework.heatAndMassGradientTransportDeferredToContinuation
                        ()

theorem operational_assessment_retains_continuous_particular_observation
    (framework : ResponseFramework T)
    (assessment : framework.OperationalInterpretationAssessment) :
    framework.continuousObservationOfParticularMacroscopicSystemAt
      framework.selectedSystem framework.selectedObservable :=
  assessment.2.2.1

def OperationalScopeConclusion
    (framework : ResponseFramework T) : Prop :=
  framework.EstablishedLinearResponse ∧
    framework.OperationalInterpretationAssessment

theorem ensemble_formula_and_operational_bridge_remain_distinct
    (framework : ResponseFramework T)
    (response : framework.EstablishedLinearResponse)
    (assessment : framework.OperationalInterpretationAssessment) :
    framework.OperationalScopeConclusion :=
  ⟨response, assessment⟩

def RelaxationSetup (framework : ResponseFramework T) : Prop :=
  framework.canonicalDensityDescriptionAt
      framework.selectedSystem framework.selectedTemperature ∧
    framework.perturbationRemovedAt
      framework.selectedPerturbation framework.selectedSystem

def ErgodicBathBridge (framework : ResponseFramework T) : Prop :=
  framework.observedQuantitiesErgodicAt
      framework.selectedSystem framework.conjugateObservable
        framework.selectedObservable ∧
    framework.bathLargeRelativeToObservedSectorAt
      framework.selectedSystem framework.conjugateObservable
        framework.selectedObservable

def StaticEqualityBridge (framework : ResponseFramework T) : Prop :=
  framework.ErgodicBathBridge →
    StaticCanonicalResponse.InvariantFactorization framework.originalObservableSpectralFamily

def RelaxationCalculation (framework : ResponseFramework T) : Prop :=
  framework.EstablishedLinearResponse →
    framework.RelaxationSetup →
      framework.CanonicalOperatorRepresentationAt ∧
      (∀ time, 0 ≤ time -> QuantumDensity.EnergyBasis.CanonicalDifferentiationAt
        framework.originalObservableSpectralFamily framework.quantumResponseData.hbar time) ∧
      Relaxation.CanonicalTailDomainAt framework.originalObservableSpectralFamily
        framework.quantumResponseData.hbar framework.quantumResponseData.kernel ∧
      framework.RemovedDensityPreparationAt ∧ framework.RemovedDensityReadoutAt ∧
      framework.RelaxationFourierDomainsAt

theorem the_removed_density_readout_identifies_the_canonical_relaxation
    (framework : ResponseFramework T) (domains : framework.QuantumResponseDomainsAt)
    (tail : Relaxation.AbelTailAt framework.quantumResponseData.kernel framework.selectedCanonicalRelaxation)
    (preparation : framework.RemovedDensityPreparationAt) (readout : framework.RemovedDensityReadoutAt) :
    ∀ time, 0 ≤ time -> framework.selectedRelaxationFunction time = framework.selectedCanonicalRelaxation time := by
  obtain ⟨_hbar, _hamiltonian, _coupling, _rho, _observable, _normalized, _stationary, _trace,
    observableAdmitted, _rest⟩ := domains.1
  intro time after
  apply Relaxation.a_nonzero_density_readout_identifies_the_actual_abel_relaxation
    framework.quantumResponseData domains.2.2.1 domains.2.2.2.1 observableAdmitted
    framework.selectedCanonicalRelaxation tail framework.removalProbeAmplitude time preparation.1 after
  · intro decay positive
    simpa only [(preparation.2 decay positive).1] using (preparation.2 decay positive).2.2.1 time after
  · apply (readout time after).congr'
    filter_upwards [self_mem_nhdsWithin] with decay positive
    rw [(preparation.2 decay positive).1]

theorem the_prepared_density_derives_the_reported_relaxation_function
    (framework : ResponseFramework T) (domains : framework.QuantumResponseDomainsAt)
    (tail : Relaxation.AbelTailAt framework.quantumResponseData.kernel framework.selectedCanonicalRelaxation)
    (preparation : framework.RemovedDensityPreparationAt)
    (identified : ∀ time, 0 ≤ time -> framework.selectedRelaxationFunction time = framework.selectedCanonicalRelaxation time) :
    framework.relaxationFunctionCalculatedAt framework.selectedSystem := by
  obtain ⟨_hbar, _hamiltonian, _coupling, _rho, _observable, _normalized, _stationary, _trace,
    observableAdmitted, identityAdmitted, _rest⟩ := domains.1
  refine ⟨rfl, Relaxation.equal_after_removal_readouts_preserve_the_abel_tail _ _ _
    (fun time after => (identified time after).symm) tail, ?_⟩
  intro decay positive
  obtain ⟨profile, boundary, calculations, equations⟩ := preparation.2 decay positive
  refine ⟨boundary, equations, ?_⟩
  intro time after
  have calculation := calculations time after
  have finite := framework.quantumResponseData.the_weak_density_solution_derives_the_quantum_after_effect_response
    domains.2.2.1 domains.2.2.2.1 observableAdmitted _ time calculation
  refine ⟨finite.1, ?_, framework.quantumResponseData.the_weak_density_solution_preserves_first_order_trace_normalization
    domains.2.1 domains.2.2.1 domains.2.2.2.1 identityAdmitted domains.2.2.2.2.2.2.1 _ time calculation⟩
  rw [finite.2, profile]
  exact Relaxation.the_removed_force_response_is_the_regulated_tail _ decay framework.removalProbeAmplitude time after

theorem the_same_response_gain_derives_both_relaxation_admittance_formulas
    (framework : ResponseFramework T)
    (tail : Relaxation.AbelTailAt framework.quantumResponseData.kernel framework.selectedCanonicalRelaxation)
    (differentiate : ∀ time, 0 ≤ time -> HasDerivAt framework.selectedCanonicalRelaxation
      (-framework.quantumResponseData.kernel time) time)
    (domains : framework.RelaxationFourierDomainsAt)
    (identified : ∀ time, 0 ≤ time -> framework.selectedRelaxationFunction time = framework.selectedCanonicalRelaxation time)
    (gain : Periodic.AbelLimitAt framework.quantumResponseData.kernel
      (framework.angularFrequencyValue framework.selectedFrequency)
      (framework.admittanceComplexValue (framework.admittanceValueAt framework.selectedSystem
        framework.selectedForce framework.selectedObservable framework.selectedFrequency))) :
    framework.admittanceFromRelaxationCalculatedAt framework.selectedSystem := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro decay positive
    have equality := Relaxation.equal_positive_time_readouts_have_the_same_regulated_transform
      framework.selectedRelaxationFunction framework.selectedCanonicalRelaxation identified decay
        (framework.angularFrequencyValue framework.selectedFrequency)
    refine ⟨(domains.2 decay positive).1.1, equality.1.mpr (domains.2 decay positive).2.1,
      Relaxation.the_differentiated_kernel_derives_the_original_admittance_quotient _ _ _ _ positive
        (fun time after => (domains.1 time after).hasDerivAt) (domains.2 decay positive).1, ?_⟩
    rw [identified 0 le_rfl, equality.2]
    exact Relaxation.the_relaxation_derivative_derives_the_regulated_admittance _ _ _ _ differentiate
      (domains.2 decay positive).2
  · intro static
    rw [identified 0 le_rfl]
    exact Relaxation.zero_frequency_admittance_is_the_relaxation_origin _ _ _ tail (by simpa only [static] using gain)
  · intro nonzero
    have transform := Relaxation.a_nonzero_frequency_response_gain_recovers_the_relaxation_transform
      _ _ _ nonzero _ differentiate (fun decay positive => (domains.2 decay positive).2) gain
    refine ⟨_, Relaxation.equal_positive_time_readouts_preserve_the_abel_transform _ _
      (fun time after => (identified time after).symm) _ _ transform, ?_⟩
    rw [identified 0 le_rfl]
    exact Relaxation.two_finite_abel_limits_derive_the_source_relaxation_admittance
      _ _ _ _ _ differentiate (fun decay positive => (domains.2 decay positive).2) gain transform

def CanonicalRelaxationConclusion (framework : ResponseFramework T) : Prop :=
  framework.EstablishedLinearResponse ∧
    framework.RelaxationSetup ∧
      framework.relaxationFunctionCalculatedAt framework.selectedSystem ∧
        framework.admittanceFromRelaxationCalculatedAt
            framework.selectedSystem ∧
          framework.relaxationValueRepresentsAt
              (framework.relaxationValueAt
                framework.selectedSystem framework.conjugateObservable
                  framework.selectedObservable framework.selectedFrequency)
              framework.selectedSystem framework.conjugateObservable
                framework.selectedObservable framework.selectedFrequency

theorem canonical_relaxation_establishes_relaxation_function
    (framework : ResponseFramework T)
    (response : framework.EstablishedLinearResponse)
    (setup : framework.RelaxationSetup)
    (calculation : framework.RelaxationCalculation) :
    framework.CanonicalRelaxationConclusion := by
  obtain ⟨represented, differentiate, tailDomain, preparation, readout, fourierDomain⟩ := calculation response setup
  have quantum := response.2.2.1
  have periodic := response.2.2.2.2.2.2.1
  have tail := Relaxation.the_canonical_operator_correlations_derive_force_removal_relaxation
    framework.originalObservableSpectralFamily framework.operatorEnergyBasis framework.quantumResponseData
    represented.1 differentiate tailDomain
  have derivative := fun time after => Relaxation.the_canonical_relaxation_derivative_retains_the_same_operator_response
    framework.originalObservableSpectralFamily framework.operatorEnergyBasis framework.quantumResponseData
    represented.1 time (differentiate time after)
  have identified := framework.the_removed_density_readout_identifies_the_canonical_relaxation
    quantum.2.1 tail preparation readout
  exact ⟨response, setup,
    framework.the_prepared_density_derives_the_reported_relaxation_function quantum.2.1 tail preparation identified,
    framework.the_same_response_gain_derives_both_relaxation_admittance_formulas
      tail derivative fourierDomain identified periodic.2.2,
    ⟨rfl, rfl, rfl, rfl, identified⟩⟩

theorem canonical_relaxation_retains_the_actual_invariant_subtracted_time_function
    (framework : ResponseFramework T) (relaxation : framework.CanonicalRelaxationConclusion)
    (time : Real) (after : 0 ≤ time) :
    framework.selectedRelaxationFunction time =
      QuantumDensity.EnergyBasis.canonicalTimeCorrelation framework.originalObservableSpectralFamily
        framework.quantumResponseData.hbar time -
      (framework.originalObservableSpectralFamily.ensemble.inverseTemperature : Complex) *
        framework.originalObservableSpectralFamily.invariantCorrelationWeight :=
  relaxation.2.2.2.2.2.2.2.2 time after

theorem canonical_relaxation_has_the_actual_isolated_static_gain
    (framework : ResponseFramework T) (relaxation : framework.CanonicalRelaxationConclusion) :
    Periodic.AbelLimitAt framework.quantumResponseData.kernel 0
      (StaticCanonicalResponse.isolatedStaticAdmittance framework.originalObservableSpectralFamily) := by
  have gain := Relaxation.the_abel_relaxation_origin_has_a_finite_static_gain _ _ relaxation.2.2.1.2.1
  have origin := framework.canonical_relaxation_retains_the_actual_invariant_subtracted_time_function relaxation 0 le_rfl
  change framework.selectedRelaxationFunction 0 =
    Relaxation.canonicalRelaxation framework.originalObservableSpectralFamily framework.quantumResponseData.hbar 0 at origin
  rw [origin, StaticCanonicalResponse.the_relaxation_origin_is_the_isolated_static_state_pair_integral] at gain
  exact gain

def StaticResponseCalculation (framework : ResponseFramework T) : Prop :=
  framework.CanonicalRelaxationConclusion →
    framework.isolatedStaticAdmittanceRepresentsAt
        (framework.isolatedStaticAdmittanceAt
          framework.selectedSystem framework.selectedForce
            framework.selectedObservable)
        framework.selectedSystem framework.selectedForce
          framework.selectedObservable ∧
      framework.isothermalAdmittanceRepresentsAt
          (framework.isothermalAdmittanceAt
            framework.selectedSystem framework.selectedForce
              framework.selectedObservable)
          framework.selectedSystem framework.selectedForce
            framework.selectedObservable ∧
        framework.isolatedAndIsothermalMayDifferAt
            framework.selectedSystem framework.selectedForce
              framework.selectedObservable ∧
          framework.idealMagneticIsolationShowsDifferenceAt
              framework.magneticSystem ∧
            framework.markovianBathApproximationQualifiedAt
                framework.magneticSystem ∧
              framework.combinedSystemTreatmentRequiredWhenApproximationFailsAt
                  framework.magneticSystem ∧
                framework.rigorousMarkovReductionProofDeferredAt
                  framework.magneticSystem ∧
                  framework.CanonicalStaticReadoutAt

def StaticResponseConclusion (framework : ResponseFramework T) : Prop :=
  framework.CanonicalRelaxationConclusion ∧
    framework.isolatedStaticAdmittanceRepresentsAt
        (framework.isolatedStaticAdmittanceAt
          framework.selectedSystem framework.selectedForce
            framework.selectedObservable)
        framework.selectedSystem framework.selectedForce
          framework.selectedObservable ∧
      framework.isothermalAdmittanceRepresentsAt
          (framework.isothermalAdmittanceAt
            framework.selectedSystem framework.selectedForce
              framework.selectedObservable)
          framework.selectedSystem framework.selectedForce
            framework.selectedObservable ∧
        framework.isolatedAndIsothermalMayDifferAt
            framework.selectedSystem framework.selectedForce
              framework.selectedObservable ∧
          framework.idealMagneticIsolationShowsDifferenceAt
              framework.magneticSystem ∧
            framework.markovianBathApproximationQualifiedAt
                framework.magneticSystem ∧
              framework.combinedSystemTreatmentRequiredWhenApproximationFailsAt
                  framework.magneticSystem ∧
                framework.rigorousMarkovReductionProofDeferredAt
                    framework.magneticSystem ∧
                  framework.CanonicalStaticReadoutAt ∧
                  (framework.ErgodicBathBridge →
                    framework.staticAdmittancesEqualAt
                      framework.selectedSystem framework.selectedForce
                        framework.selectedObservable)

theorem static_limit_calculation_separates_static_and_isothermal_response
    (framework : ResponseFramework T)
    (relaxation : framework.CanonicalRelaxationConclusion)
    (calculation : framework.StaticResponseCalculation)
    (equalityBridge : framework.StaticEqualityBridge) :
    framework.StaticResponseConclusion := by
  rcases calculation relaxation with
    ⟨isolated, isothermal, mayDiffer, idealDifference, markovQualified,
      combinedTreatment, proofDeferred, physical⟩
  refine
    ⟨relaxation, isolated, isothermal, mayDiffer, idealDifference,
      markovQualified, combinedTreatment, proofDeferred, physical, ?_⟩
  intro bath
  unfold staticAdmittancesEqualAt
  rw [physical.2.2.2.1, physical.2.2.2.2.1]
  exact (StaticCanonicalResponse.static_equality_iff_invariant_factorization
    framework.originalObservableSpectralFamily physical.1.2.1).mpr (equalityBridge bath)

theorem static_response_difference_is_actual_invariant_covariance
    (framework : ResponseFramework T) (static : framework.StaticResponseConclusion) :
    framework.admittanceComplexValue
        (framework.isothermalAdmittanceAt framework.selectedSystem framework.selectedForce
          framework.selectedObservable) -
      framework.admittanceComplexValue
        (framework.isolatedStaticAdmittanceAt framework.selectedSystem framework.selectedForce
          framework.selectedObservable) =
      (framework.originalObservableSpectralFamily.ensemble.inverseTemperature : Complex) *
        (framework.originalObservableSpectralFamily.invariantCorrelationWeight -
          framework.originalObservableSpectralFamily.ensemble.operatorMean
              framework.originalObservableSpectralFamily.firstOperator *
            framework.originalObservableSpectralFamily.ensemble.operatorMean
              framework.originalObservableSpectralFamily.secondOperator) := by
  have physical := static.2.2.2.2.2.2.2.2.1
  rw [physical.2.2.2.1, physical.2.2.2.2.1]
  exact StaticCanonicalResponse.static_difference_is_invariant_covariance
    framework.originalObservableSpectralFamily

theorem static_response_equality_requires_exact_invariant_factorization
    (framework : ResponseFramework T) (static : framework.StaticResponseConclusion) :
    framework.staticAdmittancesEqualAt framework.selectedSystem framework.selectedForce
        framework.selectedObservable ↔
      StaticCanonicalResponse.InvariantFactorization framework.originalObservableSpectralFamily := by
  have physical := static.2.2.2.2.2.2.2.2.1
  unfold staticAdmittancesEqualAt
  rw [physical.2.2.2.1, physical.2.2.2.2.1]
  exact StaticCanonicalResponse.static_equality_iff_invariant_factorization
    framework.originalObservableSpectralFamily physical.1.2.1

theorem static_response_uses_a_normalized_canonical_state
    (framework : ResponseFramework T) (static : framework.StaticResponseConclusion) :
    MeasureTheory.IsProbabilityMeasure framework.originalObservableSpectralFamily.ensemble.law :=
  framework.originalObservableSpectralFamily.ensemble.canonical_law_is_probability
    static.2.2.2.2.2.2.2.2.1.1.1

/-- Zero driving frequency is not the zero internal energy-gap atom. The
isolated static admittance integrates the nonzero-gap canonical response. -/
theorem static_frequency_response_uses_nonzero_internal_gaps
    (framework : ResponseFramework T) (static : framework.StaticResponseConclusion) :
    framework.angularFrequencyValue framework.staticFrequency = 0 ∧
      framework.admittanceComplexValue
          (framework.admittanceValueAt framework.selectedSystem framework.selectedForce
            framework.selectedObservable framework.staticFrequency) =
        framework.originalObservableSpectralFamily.canonicalResponseBand ({0}ᶜ) := by
  have physical := static.2.2.2.2.2.2.2.2.1
  refine ⟨physical.2.2.2.2.2.1, ?_⟩
  rw [physical.2.2.2.2.2.2, physical.2.2.2.1]
  exact StaticCanonicalResponse.isolated_static_response_integrates_nonzero_internal_gaps
    framework.originalObservableSpectralFamily physical.1

def CorrelationSetup (framework : ResponseFramework T) : Prop :=
  framework.centeredObservableAt
      framework.conjugateObservable framework.selectedSystem ∧
    framework.centeredObservableAt
      framework.selectedObservable framework.selectedSystem

/--
The section 4 correlation calculation needed by the linear-response transport
route. It deliberately excludes the subsequent zero-Planck classical-limit
calculation, which belongs to Kubo's separate classical-recovery extension.
-/
def CorrelationTransportCalculation
    (framework : ResponseFramework T) : Prop :=
  framework.CanonicalRelaxationConclusion →
    framework.CorrelationSetup →
      framework.symmetrizedEquilibriumCorrelationCalculatedAt
          framework.selectedSystem framework.conjugateObservable
            framework.selectedObservable ∧
        framework.relaxationCorrelationRelationCalculatedAt
            framework.selectedSystem framework.conjugateObservable
              framework.selectedObservable ∧
          framework.quantumOscillatorFactorIncludedAt
              framework.selectedTemperature framework.selectedFrequency ∧
            framework.correlationRepresentsStationaryFluctuationAt
                (framework.correlationValueAt
                  framework.selectedSystem framework.conjugateObservable
                    framework.selectedObservable framework.selectedFrequency)
                framework.selectedSystem framework.conjugateObservable
                  framework.selectedObservable framework.selectedFrequency ∧
              framework.correlationObservationBridgeQualifiedAt
                framework.selectedSystem framework.conjugateObservable
                  framework.selectedObservable ∧
                framework.CorrelationSpectralIdentificationAt

/-- The exact correlation-to-transport output before classical recovery. -/
def CorrelationTransportConclusion
    (framework : ResponseFramework T) : Prop :=
  framework.CanonicalRelaxationConclusion ∧
    framework.CorrelationSetup ∧
      framework.symmetrizedEquilibriumCorrelationCalculatedAt
          framework.selectedSystem framework.conjugateObservable
            framework.selectedObservable ∧
        framework.relaxationCorrelationRelationCalculatedAt
            framework.selectedSystem framework.conjugateObservable
              framework.selectedObservable ∧
          framework.quantumOscillatorFactorIncludedAt
              framework.selectedTemperature framework.selectedFrequency ∧
            framework.correlationRepresentsStationaryFluctuationAt
                (framework.correlationValueAt
                  framework.selectedSystem framework.conjugateObservable
                    framework.selectedObservable framework.selectedFrequency)
                framework.selectedSystem framework.conjugateObservable
                  framework.selectedObservable framework.selectedFrequency ∧
              framework.correlationObservationBridgeQualifiedAt
                framework.selectedSystem framework.conjugateObservable
                  framework.selectedObservable ∧
                framework.CorrelationSpectralIdentificationAt ∧
                  framework.NonzeroCorrelationFluctuationDissipationAt ∧
                    framework.CanonicalOperatorResponseAt

/--
The equilibrium correlation and relaxation calculation supplies Kubo's
transport relation without assuming or deriving its classical limit.

Primary-source anchor: pp. 575-579, sections 3-4, through Theorem 3 before the
classical-limit specialization.
-/
theorem equilibrium_correlation_calculation_yields_transport_relation
    (framework : ResponseFramework T)
    (relaxation : framework.CanonicalRelaxationConclusion)
    (setup : framework.CorrelationSetup)
    (calculation : framework.CorrelationTransportCalculation) :
    framework.CorrelationTransportConclusion := by
  rcases calculation relaxation setup with
    ⟨correlation, relation, oscillatorFactor, stationary, observationScope, spectral⟩
  exact
    ⟨relaxation, setup, correlation, relation, oscillatorFactor,
      stationary, observationScope, spectral,
        framework.canonical_spectral_representations_derive_theorem_three spectral,
        framework.the_identified_correlation_spectrum_has_the_same_operator_response spectral.1⟩

theorem correlation_transport_route_retains_canonical_band_fdt
    (framework : ResponseFramework T)
    (transport : framework.CorrelationTransportConclusion)
    (band : Set Real) (measurableBand : MeasurableSet band)
    (included : band ⊆ framework.correlationEnergyWindow)
    (nonzero : ∀ gap ∈ band, gap ≠ 0) :
    (framework.correlationSpectralFamily.canonicalForwardBand band +
        framework.correlationSpectralFamily.canonicalBackwardBand band) / 2 =
      framework.thermalWeightedRelaxationBandValue band :=
  framework.canonical_band_spectrum_equals_integrated_paper_relaxation
    transport.2.2.2.2.2.2.2.1 band measurableBand included nonzero

theorem correlation_transport_route_derives_the_operator_canonical_derivative
    (framework : ResponseFramework T)
    (transport : framework.CorrelationTransportConclusion) (time : Real)
    (differentiate : QuantumDensity.EnergyBasis.CanonicalDifferentiationAt
      framework.originalObservableSpectralFamily framework.reducedPlanckConstant time) :
    HasDerivAt (QuantumDensity.EnergyBasis.canonicalTimeCorrelation
      framework.originalObservableSpectralFamily framework.reducedPlanckConstant)
      (-framework.quantumResponseData.kernel time) time := by
  have representation := transport.2.2.2.2.2.2.2.1.1.2.2.2
  have selectedDifferentiation : QuantumDensity.EnergyBasis.CanonicalDifferentiationAt
      framework.originalObservableSpectralFamily framework.quantumResponseData.hbar time := by
    simpa only [representation.2.1.1] using differentiate
  simpa only [representation.2.1.1] using
    QuantumDensity.EnergyBasis.the_canonical_time_derivative_is_the_negative_operator_response
      framework.originalObservableSpectralFamily framework.operatorEnergyBasis
      framework.quantumResponseData representation.1 time selectedDifferentiation

def CorrelationCalculation (framework : ResponseFramework T) : Prop :=
  framework.CanonicalRelaxationConclusion →
    framework.CorrelationSetup →
      framework.symmetrizedEquilibriumCorrelationCalculatedAt
          framework.selectedSystem framework.conjugateObservable
            framework.selectedObservable ∧
        framework.relaxationCorrelationRelationCalculatedAt
            framework.selectedSystem framework.conjugateObservable
              framework.selectedObservable ∧
          framework.quantumOscillatorFactorIncludedAt
              framework.selectedTemperature framework.selectedFrequency ∧
            framework.zeroPlanckConstantLimitSelectedAt
                framework.selectedSystem framework.selectedTemperature
                  framework.selectedFrequency framework.nearEquilibriumRegime ∧
              framework.quantumCorrelationKernelClassicalLimitCalculatedAt
                  framework.selectedSystem framework.conjugateObservable
                    framework.selectedObservable framework.selectedTemperature
                      framework.selectedFrequency ∧
                framework.correlationRepresentsStationaryFluctuationAt
                  (framework.correlationValueAt
                    framework.selectedSystem framework.conjugateObservable
                      framework.selectedObservable framework.selectedFrequency)
                  framework.selectedSystem framework.conjugateObservable
                    framework.selectedObservable framework.selectedFrequency ∧
                  framework.correlationObservationBridgeQualifiedAt
                    framework.selectedSystem framework.conjugateObservable
                      framework.selectedObservable ∧
                    framework.CorrelationSpectralIdentificationAt

/-- The full section 4 calculation contains the narrower transport route. -/
theorem full_correlation_calculation_supplies_transport_calculation
    (framework : ResponseFramework T)
    (calculation : framework.CorrelationCalculation) :
    framework.CorrelationTransportCalculation := by
  intro relaxation setup
  rcases calculation relaxation setup with
    ⟨correlation, relation, oscillatorFactor, _limitSelected,
      _kernelLimit, stationary, observationScope, spectral⟩
  exact
    ⟨correlation, relation, oscillatorFactor, stationary, observationScope, spectral⟩

def ClassicalCorrelationLimitBridge
    (framework : ResponseFramework T) : Prop :=
  framework.CorrelationSetup →
    framework.zeroPlanckConstantLimitSelectedAt
        framework.selectedSystem framework.selectedTemperature
          framework.selectedFrequency framework.nearEquilibriumRegime →
      framework.quantumCorrelationKernelClassicalLimitCalculatedAt
          framework.selectedSystem framework.conjugateObservable
            framework.selectedObservable framework.selectedTemperature
              framework.selectedFrequency →
        framework.classicalCorrelationLimitRecoveredAt
          framework.selectedSystem framework.conjugateObservable
            framework.selectedObservable

def CorrelationResponseConclusion
    (framework : ResponseFramework T) : Prop :=
  framework.CanonicalRelaxationConclusion ∧
    framework.CorrelationSetup ∧
      framework.symmetrizedEquilibriumCorrelationCalculatedAt
          framework.selectedSystem framework.conjugateObservable
            framework.selectedObservable ∧
        framework.relaxationCorrelationRelationCalculatedAt
            framework.selectedSystem framework.conjugateObservable
              framework.selectedObservable ∧
          framework.quantumOscillatorFactorIncludedAt
              framework.selectedTemperature framework.selectedFrequency ∧
            framework.classicalCorrelationLimitRecoveredAt
                framework.selectedSystem framework.conjugateObservable
                  framework.selectedObservable ∧
              framework.correlationRepresentsStationaryFluctuationAt
                  (framework.correlationValueAt
                    framework.selectedSystem framework.conjugateObservable
                      framework.selectedObservable framework.selectedFrequency)
                  framework.selectedSystem framework.conjugateObservable
                    framework.selectedObservable framework.selectedFrequency ∧
                framework.correlationObservationBridgeQualifiedAt
                  framework.selectedSystem framework.conjugateObservable
                    framework.selectedObservable ∧
                  framework.CorrelationSpectralIdentificationAt ∧
                    framework.NonzeroCorrelationFluctuationDissipationAt ∧
                      framework.CanonicalOperatorResponseAt

theorem equilibrium_correlation_calculation_yields_response_relation
    (framework : ResponseFramework T)
    (relaxation : framework.CanonicalRelaxationConclusion)
    (setup : framework.CorrelationSetup)
    (calculation : framework.CorrelationCalculation)
    (classicalLimitBridge : framework.ClassicalCorrelationLimitBridge) :
    framework.CorrelationResponseConclusion := by
  rcases calculation relaxation setup with
    ⟨correlation, relation, oscillatorFactor, limitSelected,
      kernelLimit, stationary, observationScope, spectral⟩
  exact
    ⟨relaxation, setup, correlation, relation, oscillatorFactor,
      classicalLimitBridge setup limitSelected kernelLimit,
        stationary, observationScope, spectral,
          framework.canonical_spectral_representations_derive_theorem_three spectral,
          framework.the_identified_correlation_spectrum_has_the_same_operator_response spectral.1⟩

def toClassicalCorrelationRecoveryContext
    (framework : ResponseFramework T) :
    ClassicalRecoveryContext
      KuboQuantumCorrelationDescription KuboClassicalCorrelationDescription
        T.Regime T.Regime where
  classicalDescriptionOf := fun _ => .canonicalClassicalCorrelation
  quantumDescriptionValidAt := fun quantum regime =>
    quantum = .symmetrizedQuantumCorrelation ∧
      regime = framework.nearEquilibriumRegime ∧
        framework.CanonicalRelaxationConclusion ∧
          framework.CorrelationSetup ∧
            framework.symmetrizedEquilibriumCorrelationCalculatedAt
                framework.selectedSystem framework.conjugateObservable
                  framework.selectedObservable ∧
              framework.quantumOscillatorFactorIncludedAt
                framework.selectedTemperature framework.selectedFrequency
  controlConditionAt := fun quantum quantumRegime classicalRegime =>
    quantum = .symmetrizedQuantumCorrelation ∧
      quantumRegime = framework.nearEquilibriumRegime ∧
        classicalRegime = framework.nearEquilibriumRegime ∧
          framework.zeroPlanckConstantLimitSelectedAt
            framework.selectedSystem framework.selectedTemperature
              framework.selectedFrequency framework.nearEquilibriumRegime
  recoveryCalculationAt :=
    fun quantum classical quantumRegime classicalRegime =>
      quantum = .symmetrizedQuantumCorrelation ∧
        classical = .canonicalClassicalCorrelation ∧
          quantumRegime = framework.nearEquilibriumRegime ∧
            classicalRegime = framework.nearEquilibriumRegime ∧
              framework.quantumCorrelationKernelClassicalLimitCalculatedAt
                framework.selectedSystem framework.conjugateObservable
                  framework.selectedObservable framework.selectedTemperature
                    framework.selectedFrequency
  classicalBehaviorAt := fun classical regime =>
    classical = .canonicalClassicalCorrelation ∧
      regime = framework.nearEquilibriumRegime ∧
        framework.classicalCorrelationLimitRecoveredAt
          framework.selectedSystem framework.conjugateObservable
            framework.selectedObservable

theorem correlation_inputs_make_classical_recovery_route_applicable
    (framework : ResponseFramework T)
    (relaxation : framework.CanonicalRelaxationConclusion)
    (setup : framework.CorrelationSetup)
    (calculation : framework.CorrelationCalculation)
    (classicalLimitBridge : framework.ClassicalCorrelationLimitBridge) :
    framework.toClassicalCorrelationRecoveryContext.RouteApplicableAt
      .symmetrizedQuantumCorrelation framework.nearEquilibriumRegime
        framework.nearEquilibriumRegime := by
  rcases calculation relaxation setup with
    ⟨correlation, _relation, oscillatorFactor, limitSelected,
      kernelLimit, _stationary, _observationScope, _spectral⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨rfl, rfl, relaxation, setup, correlation, oscillatorFactor⟩
  · exact ⟨rfl, rfl, rfl, limitSelected⟩
  · exact ⟨rfl, rfl, rfl, rfl, kernelLimit⟩
  · intro sharedSetup sharedCalculation
    exact
      ⟨rfl, rfl,
        classicalLimitBridge sharedSetup.1.2.2.2.1
          sharedSetup.2.2.2.2 sharedCalculation.2.2.2.2⟩

theorem kubo_correlation_limit_realizes_controlled_classical_recovery
    (framework : ResponseFramework T)
    (relaxation : framework.CanonicalRelaxationConclusion)
    (setup : framework.CorrelationSetup)
    (calculation : framework.CorrelationCalculation)
    (classicalLimitBridge : framework.ClassicalCorrelationLimitBridge) :
    framework.toClassicalCorrelationRecoveryContext.EstablishedAt
      .symmetrizedQuantumCorrelation framework.nearEquilibriumRegime
        framework.nearEquilibriumRegime :=
  applicable_route_establishes_controlled_classical_recovery
    framework.toClassicalCorrelationRecoveryContext
      .symmetrizedQuantumCorrelation framework.nearEquilibriumRegime
        framework.nearEquilibriumRegime
          (framework
            |>.correlation_inputs_make_classical_recovery_route_applicable
              relaxation setup calculation classicalLimitBridge)

def toLinearResponseTransportContext
    (framework : ResponseFramework T) :
    LinearResponseTransportContext
      T.System T.Regime T.Temperature T.Perturbation T.Force T.Observable
        T.Frequency T.CorrelationValue T.AdmittanceValue where
  validity := framework.validity
  selectedSystem := framework.selectedSystem
  selectedRegime := framework.nearEquilibriumRegime
  selectedTemperature := framework.selectedTemperature
  selectedProtocol := framework.selectedPerturbation
  selectedForce := framework.selectedForce
  selectedFlux := framework.selectedObservable
  selectedKernelSector := fun frequency =>
    frequency = framework.selectedFrequency
  responseKernelAt := fun system observable _force frequency =>
    framework.correlationValueAt
      system framework.conjugateObservable observable frequency
  transportValueAt := fun system observable force =>
    framework.admittanceValueAt
      system force observable framework.selectedFrequency
  equilibriumAt := framework.equilibriumAt
  linearResponseRegimeAt := fun system regime =>
    system = framework.selectedSystem ∧
      regime = framework.nearEquilibriumRegime ∧
        framework.LinearResponseSetup
  protocolAdmissibleAt := fun protocol force system regime =>
    protocol = framework.selectedPerturbation ∧
      force = framework.selectedForce ∧
        system = framework.selectedSystem ∧
          regime = framework.nearEquilibriumRegime ∧
            framework.weakPerturbationAt protocol system regime ∧
              framework.perturbationIntroducedAdiabaticallyAt protocol system
  fluxReadoutSelectedAt := fun observable system regime =>
    observable = framework.selectedObservable ∧
      system = framework.selectedSystem ∧
        regime = framework.nearEquilibriumRegime ∧
          framework.observableSelectedForResponseAt observable system
  causalLinearResponseAt := fun system protocol force observable regime =>
    system = framework.selectedSystem ∧
      protocol = framework.selectedPerturbation ∧
        force = framework.selectedForce ∧
          observable = framework.selectedObservable ∧
            regime = framework.nearEquilibriumRegime ∧
              framework.responseIsAfterEffectSuperpositionAt system ∧
                framework.toResponseCausalityContext.RetardedResponseAt
                  protocol force observable system regime
  equilibriumCorrelationRepresentsKernelAt :=
    fun value system observable force frequency regime =>
      force = framework.selectedForce ∧
        regime = framework.nearEquilibriumRegime ∧
          framework.correlationRepresentsStationaryFluctuationAt
            value system framework.conjugateObservable observable frequency
  transportFromKernelFamilyAt :=
    fun transport kernel system observable force regime =>
      regime = framework.nearEquilibriumRegime ∧
        transport =
            framework.admittanceValueAt
              system force observable framework.selectedFrequency ∧
          kernel framework.selectedFrequency =
            framework.correlationValueAt
              system framework.conjugateObservable observable
                framework.selectedFrequency ∧
            framework.admittanceFromRelaxationCalculatedAt system ∧
              framework.relaxationCorrelationRelationCalculatedAt
                system framework.conjugateObservable observable
  transportValueRepresentsAt :=
    fun value system observable force regime =>
      regime = framework.nearEquilibriumRegime ∧
        framework.admittanceValueRepresentsAt
          value system force observable framework.selectedFrequency
  responseCalculation := fun system =>
    system = framework.selectedSystem ∧ framework.EstablishedLinearResponse
  equilibriumKernelCalculation := fun system =>
    system = framework.selectedSystem ∧
      framework.CorrelationTransportConclusion
  transportCalculation := fun system =>
    system = framework.selectedSystem ∧
      framework.CorrelationTransportConclusion

/--
The exact proof-free shared model selected by Kubo's response route.
-/
def linearResponseTransportModel
    (framework : ResponseFramework T) :
    LinearResponseTransportCalculationModel
      T.System T.Regime T.Temperature T.Perturbation T.Force T.Observable
        T.Frequency T.CorrelationValue T.AdmittanceValue :=
  framework.toLinearResponseTransportContext.calculationModel

theorem linear_response_transport_model_retains_paper_semantics
    (framework : ResponseFramework T) :
    framework.toLinearResponseTransportContext
      |>.SelectedLinearResponseTransportSemanticsAt
        framework.linearResponseTransportModel :=
  rfl

/--
Kubo's shared model retains the selected system, near-equilibrium regime,
temperature, perturbing protocol, generalized force, and responding
observable as six distinct physical indices.

Primary-source anchors: sections 2-4, especially equations (2.1)-(2.10) and
the correlation formulas of section 4.
-/
theorem linear_response_transport_model_retains_all_physical_indices
    (framework : ResponseFramework T) :
    framework.linearResponseTransportModel.system =
        framework.selectedSystem ∧
      framework.linearResponseTransportModel.regime =
          framework.nearEquilibriumRegime ∧
        framework.linearResponseTransportModel.temperature =
            framework.selectedTemperature ∧
          framework.linearResponseTransportModel.protocol =
              framework.selectedPerturbation ∧
            framework.linearResponseTransportModel.force =
                framework.selectedForce ∧
              framework.linearResponseTransportModel.flux =
                  framework.selectedObservable := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
Kubo's response calculation, exact response theory, and represented
near-equilibrium system remain distinct. Representation retains Kubo's
operational assessment, including the unproved observation bridge and unknown
exact macroscopic condition.

Primary-source anchors: sections 2-4 for the exact response, relaxation, and
correlation formalism; section 8 for the operational qualifications.
-/
def toLinearResponseTransportInterpretation
    (framework : ResponseFramework T) :
    LinearResponseTransportInterpretation
      KuboResponseTheory KuboResponseWorld
      T.System T.Regime T.Temperature T.Perturbation T.Force T.Observable
        T.Frequency T.CorrelationValue T.AdmittanceValue where
  theoryUsesLinearResponseModel :=
    fun theory model =>
      theory = .exactLinearResponseTheory ∧
        model = framework.linearResponseTransportModel ∧
          framework.LinearResponseSetup
  linearResponseModelRepresentsWorld :=
    fun model world =>
      model = framework.linearResponseTransportModel ∧
        world = .operationallyInterpretedEquilibriumSystem ∧
          model.Setup ∧
            framework.OperationalInterpretationAssessment
  theoryClaim :=
    fun theory model claim =>
      theory = .exactLinearResponseTheory ∧
        model = framework.linearResponseTransportModel ∧
          (framework.toLinearResponseTransportContext
            |>.ClaimHoldsAt model claim)
  physicalClaim :=
    fun world model claim =>
      world = .operationallyInterpretedEquilibriumSystem ∧
        model = framework.linearResponseTransportModel ∧
          (framework.toLinearResponseTransportContext
            |>.ClaimHoldsAt model claim)

/-!
The source relation retains the exact linear-response, canonical-relaxation,
and narrow equilibrium-correlation calculation chain. It contains no
established response, correlation conclusion, or shared transport endpoint.
-/
def kuboLinearResponseTransportDerivationObtains
    (framework : ResponseFramework T) :
    KuboLinearResponseTransportDerivation -> Prop
  | .canonicalResponseRelaxationAndCorrelationAdmittance =>
      framework.LinearResponseSetup ∧
        framework.LinearResponseCalculation ∧
          framework.RelaxationSetup ∧
            framework.RelaxationCalculation ∧
              framework.CorrelationSetup ∧
                framework.CorrelationTransportCalculation

theorem kubo_inputs_make_shared_linear_response_transport_route_applicable
    (framework : ResponseFramework T)
    (response : framework.EstablishedLinearResponse)
    (correlation : framework.CorrelationTransportConclusion) :
    framework.toLinearResponseTransportContext
      |>.RouteApplicableAt framework.linearResponseTransportModel := by
  let shared := framework.toLinearResponseTransportContext
  let model := framework.linearResponseTransportModel
  have selected :
      shared.SelectedLinearResponseTransportSemanticsAt model :=
    framework.linear_response_transport_model_retains_paper_semantics
  have setup : model.Setup := by
    exact
      ⟨response.1.1, response.1.2.1,
        ⟨rfl, rfl, response.1⟩,
        ⟨rfl, rfl, rfl, rfl,
          response.1.2.2.2.2.1,
          response.1.2.2.2.2.2.2.1⟩,
        ⟨rfl, rfl, rfl, response.1.2.2.2.2.2.2.2.1⟩,
        ⟨framework.selectedFrequency, rfl⟩⟩
  have responseCalculation :
      model.responseCalculation model.system :=
    ⟨rfl, response⟩
  have kernelCalculation :
      model.equilibriumKernelCalculation model.system :=
    ⟨rfl, correlation⟩
  have transportCalculation :
      model.transportCalculation model.system :=
    ⟨rfl, correlation⟩
  have responseBridge : model.ResponseBridge := by
    intro _calculation
    exact
      ⟨rfl, rfl, rfl, rfl, rfl, response.2.2.2.1,
        framework.established_linear_response_realizes_retarded_after_effect
          response⟩
  have kernelBridge : model.EquilibriumKernelBridge := by
    intro _calculation frequency selected
    subst frequency
    exact ⟨rfl, rfl, correlation.2.2.2.2.2.1⟩
  have transportBridge : model.TransportBridge := by
    intro _calculation
    constructor
    · exact
        ⟨rfl, rfl, rfl, correlation.1.2.2.2.1,
          correlation.2.2.2.1⟩
    · exact ⟨rfl, response.2.2.2.2.2.2.2.2.1⟩
  exact
    shared.setup_calculations_and_bridges_make_route_applicable
      selected setup responseCalculation kernelCalculation
        transportCalculation responseBridge kernelBridge transportBridge

/--
Kubo's exact response and core equilibrium-correlation route directly realize
the shared derivational reduction without consuming the established shared
transport endpoint or the separate classical-limit extension.

Primary-source anchors: p. 570, where linear-response admittance is reduced to
equilibrium time-fluctuation calculation; pp. 572-579, Theorems 1-3.
-/
theorem kubo_routes_realize_equilibrium_transport_derivational_reduction
    (framework : ResponseFramework T)
    (response : framework.EstablishedLinearResponse)
    (correlation : framework.CorrelationTransportConclusion) :
    framework.linearResponseTransportModel
      |>.DirectEquilibriumTransportDerivationalReductionAt :=
  framework.toLinearResponseTransportContext
    |>.applicable_route_realizes_equilibrium_transport_derivational_reduction
      (framework
        |>.kubo_inputs_make_shared_linear_response_transport_route_applicable
          response correlation)

/--
The source-ordered response, relaxation, and correlation calculations realize
the reduction directly. No broader correlation conclusion or classical-limit
bridge is a premise.
-/
theorem kubo_source_inputs_realize_equilibrium_transport_derivational_reduction
    (framework : ResponseFramework T)
    (responseSetup : framework.LinearResponseSetup)
    (responseCalculation : framework.LinearResponseCalculation)
    (relaxationSetup : framework.RelaxationSetup)
    (relaxationCalculation : framework.RelaxationCalculation)
    (correlationSetup : framework.CorrelationSetup)
    (correlationCalculation : framework.CorrelationTransportCalculation) :
    framework.linearResponseTransportModel
      |>.DirectEquilibriumTransportDerivationalReductionAt := by
  have response :=
    framework.weak_hamiltonian_perturbation_yields_exact_ensemble_response
      responseSetup responseCalculation
  have relaxation :=
    framework.canonical_relaxation_establishes_relaxation_function
      response relaxationSetup relaxationCalculation
  have correlation :=
    framework.equilibrium_correlation_calculation_yields_transport_relation
      relaxation correlationSetup correlationCalculation
  exact
    framework.toLinearResponseTransportContext
      |>.applicable_route_realizes_equilibrium_transport_derivational_reduction
        (framework
          |>.kubo_inputs_make_shared_linear_response_transport_route_applicable
            response correlation)

/-!
JPSJ pp. 572-579: the weak Hamiltonian response, canonical relaxation, and
equilibrium-correlation/admittance calculations realize the source-sensitive
transport reduction without consuming the ordinary reduction or a completed
shared endpoint.
-/
theorem
    kubo_source_inputs_realize_source_equilibrium_transport_derivational_reduction
    (framework : ResponseFramework T)
    (responseSetup : framework.LinearResponseSetup)
    (responseCalculation : framework.LinearResponseCalculation)
    (relaxationSetup : framework.RelaxationSetup)
    (relaxationCalculation : framework.RelaxationCalculation)
    (correlationSetup : framework.CorrelationSetup)
    (correlationCalculation : framework.CorrelationTransportCalculation) :
    framework.linearResponseTransportModel
      |>.DirectSourceEquilibriumTransportDerivationalReductionAt
        .canonicalResponseRelaxationAndCorrelationAdmittance
        framework.kuboLinearResponseTransportDerivationObtains := by
  have response :=
    framework.weak_hamiltonian_perturbation_yields_exact_ensemble_response
      responseSetup responseCalculation
  have relaxation :=
    framework.canonical_relaxation_establishes_relaxation_function
      response relaxationSetup relaxationCalculation
  have correlation :=
    framework.equilibrium_correlation_calculation_yields_transport_relation
      relaxation correlationSetup correlationCalculation
  have route :=
    framework
      |>.kubo_inputs_make_shared_linear_response_transport_route_applicable
        response correlation
  exact
    framework.toLinearResponseTransportContext
      |>.source_derivation_and_applicable_route_realize_source_equilibrium_transport_derivational_reduction
        framework.linearResponseTransportModel
        .canonicalResponseRelaxationAndCorrelationAdmittance
        framework.kuboLinearResponseTransportDerivationObtains
        ⟨responseSetup, responseCalculation, relaxationSetup,
          relaxationCalculation, correlationSetup, correlationCalculation⟩
        route

/--
Kubo's raw weak-response, relaxation, and correlation-admittance chain also
realizes the ordinary shared structural explanation. This remains separate
from both the derivational-reduction label and the completed transport result.
-/
theorem
    kubo_source_inputs_realize_structural_linear_response_transport_explanation
    (framework : ResponseFramework T)
    (responseSetup : framework.LinearResponseSetup)
    (responseCalculation : framework.LinearResponseCalculation)
    (relaxationSetup : framework.RelaxationSetup)
    (relaxationCalculation : framework.RelaxationCalculation)
    (correlationSetup : framework.CorrelationSetup)
    (correlationCalculation : framework.CorrelationTransportCalculation) :
    framework.toLinearResponseTransportContext
      |>.DirectStructuralLinearResponseTransportExplanationAt
        framework.linearResponseTransportModel := by
  have response :=
    framework.weak_hamiltonian_perturbation_yields_exact_ensemble_response
      responseSetup responseCalculation
  have relaxation :=
    framework.canonical_relaxation_establishes_relaxation_function
      response relaxationSetup relaxationCalculation
  have correlation :=
    framework.equilibrium_correlation_calculation_yields_transport_relation
      relaxation correlationSetup correlationCalculation
  exact
    framework.toLinearResponseTransportContext
      |>.applicable_route_realizes_structural_linear_response_transport_explanation
        (framework
          |>.kubo_inputs_make_shared_linear_response_transport_route_applicable
            response correlation)

/--
The typed Kubo source reconstructs the raw shared route from its response,
relaxation, and narrow correlation calculations rather than storing a
completed transport endpoint.
-/
theorem
    kubo_source_derivation_makes_shared_linear_response_transport_route_applicable
    (framework : ResponseFramework T)
    (source :
      framework.kuboLinearResponseTransportDerivationObtains
        .canonicalResponseRelaxationAndCorrelationAdmittance) :
    framework.toLinearResponseTransportContext
      |>.RouteApplicableAt framework.linearResponseTransportModel := by
  rcases source with
    ⟨responseSetup, responseCalculation, relaxationSetup,
      relaxationCalculation, correlationSetup, correlationCalculation⟩
  have response :=
    framework.weak_hamiltonian_perturbation_yields_exact_ensemble_response
      responseSetup responseCalculation
  have relaxation :=
    framework.canonical_relaxation_establishes_relaxation_function
      response relaxationSetup relaxationCalculation
  have correlation :=
    framework.equilibrium_correlation_calculation_yields_transport_relation
      relaxation correlationSetup correlationCalculation
  exact
    framework
      |>.kubo_inputs_make_shared_linear_response_transport_route_applicable
        response correlation

/--
Kubo's typed source chain realizes the source-sensitive structural explanation
without consuming the ordinary reduction or broader classical-limit route.
-/
theorem
    kubo_source_inputs_realize_source_structural_linear_response_transport_explanation
    (framework : ResponseFramework T)
    (source :
      framework.kuboLinearResponseTransportDerivationObtains
        .canonicalResponseRelaxationAndCorrelationAdmittance) :
    framework.toLinearResponseTransportContext
      |>.DirectSourceStructuralLinearResponseTransportExplanationAt
        framework.linearResponseTransportModel
          .canonicalResponseRelaxationAndCorrelationAdmittance
            framework.kuboLinearResponseTransportDerivationObtains :=
  framework.toLinearResponseTransportContext
    |>.source_derivation_and_applicable_route_realize_source_structural_linear_response_transport_explanation
      framework.linearResponseTransportModel
      .canonicalResponseRelaxationAndCorrelationAdmittance
      framework.kuboLinearResponseTransportDerivationObtains source
      (framework
        |>.kubo_source_derivation_makes_shared_linear_response_transport_route_applicable
          source)

theorem kubo_routes_realize_shared_linear_response_transport
    (framework : ResponseFramework T)
    (response : framework.EstablishedLinearResponse)
    (correlation : framework.CorrelationTransportConclusion) :
    framework.toLinearResponseTransportContext
      |>.EstablishedLinearResponseTransportAt
        framework.linearResponseTransportModel := by
  let shared := framework.toLinearResponseTransportContext
  have applicable :
      shared.RouteApplicableAt framework.linearResponseTransportModel :=
    framework
      |>.kubo_inputs_make_shared_linear_response_transport_route_applicable
        response correlation
  exact
    shared.applicable_route_establishes_linear_response_transport
      applicable

/--
Kubo's selected frequency witnesses a nonempty correlation sector, so the
response, stationary-correlation, and admittance route is exercised at an
actual frequency rather than established by an empty universal claim.

Primary-source anchors: pp. 572-574, equations (2.1)-(2.24), Theorem 1;
pp. 575-578, equations (3.1)-(3.25); pp. 578-579, equations (4.1)-(4.16),
Theorem 3.
-/
theorem kubo_routes_exhibit_nonvacuous_shared_linear_response_transport
    (framework : ResponseFramework T)
    (response : framework.EstablishedLinearResponse)
    (correlation : framework.CorrelationTransportConclusion) :
    framework.linearResponseTransportModel
      |>.NonvacuousLinearResponseTransportAt := by
  exact
    framework.toLinearResponseTransportContext
      |>.established_transport_exhibits_nonvacuous_kernel_route
        (framework.kubo_routes_realize_shared_linear_response_transport
          response correlation)

/--
The completed shared transport route retains Kubo's independently checked
after-effect temporal support through the paper-local response-causality
context. No ordering semantics is inferred from the technical field name.

Primary-source anchor: pp. 572-574, equations (2.8)-(2.22), Theorem 1.
-/
theorem kubo_shared_transport_realizes_retarded_after_effect
    (framework : ResponseFramework T)
    (response : framework.EstablishedLinearResponse)
    (correlation : framework.CorrelationTransportConclusion) :
    framework.RetardedAfterEffectAt := by
  exact
    framework.toLinearResponseTransportContext
      |>.established_transport_with_retarded_response_semantics_realizes_retarded_response
        framework.toResponseCausalityContext
        (framework.kubo_routes_realize_shared_linear_response_transport
          response correlation)
        (fun causalResponse => causalResponse.2.2.2.2.2.2)

theorem kubo_response_inputs_establish_theory_model_grounding
    (framework : ResponseFramework T)
    (responseSetup : framework.LinearResponseSetup)
    (assessment : framework.OperationalInterpretationAssessment) :
    framework.toLinearResponseTransportContext
      |>.TheoryModelGroundingAt
        framework.toLinearResponseTransportInterpretation
        .exactLinearResponseTheory
        .operationallyInterpretedEquilibriumSystem
        framework.linearResponseTransportModel := by
  let shared := framework.toLinearResponseTransportContext
  let interpretation := framework.toLinearResponseTransportInterpretation
  have theoryUse :
      interpretation
        |>.theoryUsesLinearResponseModel
          .exactLinearResponseTheory framework.linearResponseTransportModel :=
    ⟨rfl, rfl, responseSetup⟩
  have setup : framework.linearResponseTransportModel.Setup := by
    exact
      ⟨responseSetup.1, responseSetup.2.1,
        ⟨rfl, rfl, responseSetup⟩,
        ⟨rfl, rfl, rfl, rfl,
          responseSetup.2.2.2.2.1,
          responseSetup.2.2.2.2.2.2.1⟩,
        ⟨rfl, rfl, rfl, responseSetup.2.2.2.2.2.2.2.1⟩,
        ⟨framework.selectedFrequency, rfl⟩⟩
  have represents :
      interpretation
        |>.linearResponseModelRepresentsWorld
          framework.linearResponseTransportModel
          .operationallyInterpretedEquilibriumSystem :=
    ⟨rfl, rfl, setup, assessment⟩
  apply
    shared.theory_model_inputs_establish_grounding
      interpretation .exactLinearResponseTheory
        .operationallyInterpretedEquilibriumSystem
          framework.linearResponseTransportModel
  · exact framework.linear_response_transport_model_retains_paper_semantics
  · exact setup
  · exact theoryUse
  · exact represents
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩

theorem kubo_route_establishes_theory_model_grounded_transport
    (framework : ResponseFramework T)
    (response : framework.EstablishedLinearResponse)
    (correlation : framework.CorrelationTransportConclusion)
    (assessment : framework.OperationalInterpretationAssessment) :
    framework.toLinearResponseTransportContext
      |>.TheoryModelGroundedLinearResponseTransportAt
        framework.toLinearResponseTransportInterpretation
        .exactLinearResponseTheory
        .operationallyInterpretedEquilibriumSystem
        framework.linearResponseTransportModel := by
  have established :=
    framework.kubo_routes_realize_shared_linear_response_transport
      response correlation
  exact
    framework.toLinearResponseTransportContext
      |>.established_transport_and_grounding_establish_theory_model_grounded_transport
        framework.toLinearResponseTransportInterpretation
        established
        (framework
          |>.kubo_response_inputs_establish_theory_model_grounding
            response.1 assessment)

theorem grounded_kubo_transport_transfers_every_shared_claim
    (framework : ResponseFramework T)
    (grounded :
      framework.toLinearResponseTransportContext
        |>.TheoryModelGroundedLinearResponseTransportAt
          framework.toLinearResponseTransportInterpretation
          .exactLinearResponseTheory
          .operationallyInterpretedEquilibriumSystem
          framework.linearResponseTransportModel) :
    ∀ claim : LinearResponseTransportClaim,
      (framework.toLinearResponseTransportContext.toTheoryModelContext
          framework.toLinearResponseTransportInterpretation
          |>.theoryEntails
            (linearResponseTransportTheoryAt
              KuboResponseTheory.exactLinearResponseTheory
              framework.linearResponseTransportModel)
            claim ()) ∧
        (framework.toLinearResponseTransportContext.toTheoryModelContext
          framework.toLinearResponseTransportInterpretation
          |>.trueIn
            (linearResponseTransportWorldAt
              KuboResponseWorld.operationallyInterpretedEquilibriumSystem
              framework.linearResponseTransportModel)
            claim ()) :=
  framework.toLinearResponseTransportContext
    |>.grounded_transport_transfers_all_claims_to_theory_and_world
      grounded

def ApplicationSetup (framework : ResponseFramework T) : Prop :=
  framework.magneticFieldPerturbsMomentAt
      framework.selectedField framework.magneticMoment
        framework.magneticSystem ∧
    framework.electricFieldPerturbsChargePositionAt
        framework.electricForce framework.conductionSystem ∧
      framework.observableSelectedForResponseAt
          framework.magneticMoment framework.magneticSystem ∧
        framework.observableSelectedForResponseAt
          framework.electricCurrent framework.conductionSystem

def ApplicationCalculation (framework : ResponseFramework T) : Prop :=
  framework.CorrelationResponseConclusion →
    framework.ApplicationSetup →
      framework.exactMagneticSusceptibilityCalculatedAt
          framework.magneticSystem ∧
        framework.exactConductivityCalculatedAt
            framework.conductionSystem ∧
          framework.susceptibilityValueRepresentsAt
              (framework.magneticSusceptibilityAt
                framework.magneticSystem framework.leftComponent
                  framework.rightComponent framework.selectedFrequency)
              framework.magneticSystem framework.leftComponent
                framework.rightComponent framework.selectedFrequency ∧
            framework.conductivityValueRepresentsAt
                (framework.conductivityAt
                  framework.conductionSystem framework.leftComponent
                    framework.rightComponent framework.selectedFrequency)
                framework.conductionSystem framework.leftComponent
                  framework.rightComponent framework.selectedFrequency ∧
              framework.transportEquationIsApproximationAt
                  framework.conductionSystem ∧
                framework.exactFormulaAvailableWithoutTransportEquationAt
                    framework.conductionSystem ∧
                  framework.strongFieldApplicationDeferredAt
                    framework.conductionSystem

def ExactApplicationConclusion (framework : ResponseFramework T) : Prop :=
  framework.CorrelationResponseConclusion ∧
    framework.ApplicationSetup ∧
      framework.exactMagneticSusceptibilityCalculatedAt
          framework.magneticSystem ∧
        framework.exactConductivityCalculatedAt
            framework.conductionSystem ∧
          framework.susceptibilityValueRepresentsAt
              (framework.magneticSusceptibilityAt
                framework.magneticSystem framework.leftComponent
                  framework.rightComponent framework.selectedFrequency)
              framework.magneticSystem framework.leftComponent
                framework.rightComponent framework.selectedFrequency ∧
            framework.conductivityValueRepresentsAt
                (framework.conductivityAt
                  framework.conductionSystem framework.leftComponent
                    framework.rightComponent framework.selectedFrequency)
                framework.conductionSystem framework.leftComponent
                  framework.rightComponent framework.selectedFrequency ∧
              framework.transportEquationIsApproximationAt
                  framework.conductionSystem ∧
                framework.exactFormulaAvailableWithoutTransportEquationAt
                    framework.conductionSystem ∧
                  framework.strongFieldApplicationDeferredAt
                    framework.conductionSystem

theorem magnetic_and_conduction_applications_retain_exact_abstract_formulas
    (framework : ResponseFramework T)
    (correlation : framework.CorrelationResponseConclusion)
    (setup : framework.ApplicationSetup)
    (calculation : framework.ApplicationCalculation) :
    framework.ExactApplicationConclusion :=
  ⟨correlation, setup, calculation correlation setup⟩

def ReciprocitySetup (framework : ResponseFramework T) : Prop :=
  framework.timeReversalAdmissibleAt
      framework.conductionSystem framework.selectedField ∧
    framework.fieldReversalCalculatedAt
      framework.selectedField framework.reversedField ∧
      framework.reciprocityFormulaData.reverseField
          framework.selectedField = framework.reversedField ∧
        framework.reciprocityFormulaData.HasPhysicalTimeReversalSignsAt
          framework.leftComponent framework.rightComponent ∧
          framework.reciprocityFormulaData.FrequencyReversalIsInvolutive ∧
            framework.reciprocityFormulaData.FieldReversalIsInvolutive

def ReciprocityCalculation (framework : ResponseFramework T) : Prop :=
  framework.ExactApplicationConclusion →
    framework.ReciprocitySetup →
      framework.reciprocityFormulaData.HasFrequencyParityAt
          framework.conductionSystem ∧
        framework.reciprocityFormulaData.HasFieldReversedReciprocityAt
          framework.conductionSystem ∧
          framework.reciprocityFormulaData.timeReversalSign
              framework.leftComponent *
              framework.reciprocityFormulaData.timeReversalSign
                framework.rightComponent = 1

def ReciprocityConclusion (framework : ResponseFramework T) : Prop :=
  framework.ExactApplicationConclusion ∧
    framework.ReciprocitySetup ∧
      framework.reciprocityFormulaData.HasFrequencyParityAt
          framework.conductionSystem ∧
        framework.reciprocityFormulaData.HasFieldReversedReciprocityAt
          framework.conductionSystem ∧
          framework.reciprocityFormulaData.HasSelectedTensorFieldParityAt
            framework.conductionSystem framework.leftComponent
              framework.rightComponent

theorem time_reversal_calculation_yields_field_reversed_reciprocity
    (framework : ResponseFramework T)
    (application : framework.ExactApplicationConclusion)
    (setup : framework.ReciprocitySetup)
    (calculation : framework.ReciprocityCalculation) :
    framework.ReciprocityConclusion := by
  have formulas := calculation application setup
  exact ⟨application, setup, formulas.1, formulas.2.1,
    framework.reciprocityFormulaData
      |>.field_reversed_reciprocity_and_even_parity_yield_selected_tensor_field_parity
        framework.conductionSystem framework.leftComponent
          framework.rightComponent formulas.2.1 formulas.2.2⟩

def ConductivityFDTSetup (framework : ResponseFramework T) : Prop :=
  framework.validity.validAt
      framework.conductionSystem framework.nearEquilibriumRegime ∧
    framework.equilibriumAt
        framework.conductionSystem framework.selectedTemperature
          framework.nearEquilibriumRegime ∧
      0 < framework.inverseTemperatureValue framework.selectedTemperature ∧
        framework.linearDissipativeAt
            framework.conductionSystem framework.nearEquilibriumRegime ∧
          framework.generalizedElectricForceFor
              framework.electricForce framework.conductionSystem ∧
            framework.spontaneousCurrentFluctuationAt
                framework.conductionSystem framework.electricForce
                  framework.nearEquilibriumRegime ∧
              framework.selectedFrequencySector framework.selectedFrequency

def ConductivityFDTCalculation (framework : ResponseFramework T) : Prop :=
  framework.ExactApplicationConclusion →
    framework.ConductivityFDTSetup →
      framework.exactConductivityCalculatedAt framework.conductionSystem ∧
        framework.currentCorrelationCalculatedAt framework.conductionSystem ∧
          framework.CurrentCorrelationTraceFormulaAt
              framework.conductionSystem framework.selectedTemperature
                framework.leftComponent framework.rightComponent ∧
            framework.CurrentCorrelationSpectrumTransformFormulaAt
                framework.conductionSystem framework.leftComponent
                  framework.rightComponent ∧
              framework.fluctuationDissipationCalculatedAt
                  framework.conductionSystem ∧
                (∀ frequency,
                  framework.selectedFrequencySector frequency →
                    framework.conductivityValueRepresentsAt
                      (framework.conductivityAt
                        framework.conductionSystem framework.leftComponent
                          framework.rightComponent frequency)
                      framework.conductionSystem framework.leftComponent
                        framework.rightComponent frequency) ∧
                  (∀ frequency,
                    framework.selectedFrequencySector frequency →
                      framework.currentCorrelationValueRepresentsAt
                        (framework.currentCorrelationAt
                          framework.conductionSystem framework.leftComponent
                            framework.rightComponent frequency)
                        framework.conductionSystem framework.electricForce
                          frequency ∧
                      framework.symmetrizedCurrentCorrelationSpectrumAt
                        (framework.currentCorrelationAt
                          framework.conductionSystem framework.leftComponent
                            framework.rightComponent frequency)
                        framework.conductionSystem framework.leftComponent
                          framework.rightComponent frequency) ∧
                    (∀ frequency,
                      framework.selectedFrequencySector frequency →
                        framework.ConductivityTheoremFiveFormulaAt
                          framework.conductionSystem framework.leftComponent
                            framework.rightComponent
                              framework.selectedTemperature frequency) ∧
                    (∀ frequency,
                      framework.selectedFrequencySector frequency →
                        framework.currentCorrelationAt
                            framework.conductionSystem framework.leftComponent
                              framework.rightComponent frequency =
                          framework.correlationPredictedFromConductivityAt
                            framework.selectedTemperature frequency
                              (framework.conductivityAt
                                framework.conductionSystem framework.leftComponent
                                  framework.rightComponent frequency)) ∧
                      framework.symmetricStaticConductivityFromCorrelationAt
                          framework.conductionSystem ∧
                        framework.antisymmetricQuantumKernelRequiredAt
                            framework.conductionSystem ∧
                          framework.nyquistCurrentNoiseSpecializationAt
                            framework.conductionSystem

def toEquilibriumNoiseDissipationContext
    (framework : ResponseFramework T) :
    EquilibriumNoiseDissipationContext
      T.System T.Regime T.Temperature T.Frequency T.Force
        T.ConductivityValue T.CorrelationValue where
  validity := framework.validity
  selectedSystem := framework.conductionSystem
  selectedRegime := framework.nearEquilibriumRegime
  selectedTemperature := framework.selectedTemperature
  selectedForce := framework.electricForce
  selectedFrequencySector := framework.selectedFrequencySector
  dissipationValueAt := fun system frequency =>
    framework.conductivityAt system framework.leftComponent
      framework.rightComponent frequency
  noiseValueAt := fun system _ frequency =>
    framework.currentCorrelationAt system framework.leftComponent
      framework.rightComponent frequency
  noisePredictedFromDissipationAt :=
    framework.correlationPredictedFromConductivityAt
  equilibriumAt := framework.equilibriumAt
  linearDissipativeAt := framework.linearDissipativeAt
  generalizedForceFor := framework.generalizedElectricForceFor
  spontaneousEquilibriumFluctuationAt :=
    framework.spontaneousCurrentFluctuationAt
  dissipationValueRepresentsAt := fun value system frequency =>
    framework.conductivityValueRepresentsAt value system
      framework.leftComponent framework.rightComponent frequency
  noiseValueRepresentsAt := framework.currentCorrelationValueRepresentsAt
  noiseValueConventionAt := fun value system _ frequency =>
    framework.symmetrizedCurrentCorrelationSpectrumAt
      value system framework.leftComponent framework.rightComponent frequency
  dissipationCalculation := framework.exactConductivityCalculatedAt
  equilibriumNoiseCalculation := framework.currentCorrelationCalculatedAt
  noiseDissipationRelationCalculation :=
    framework.fluctuationDissipationCalculatedAt

def equilibriumNoiseDissipationModel
    (framework : ResponseFramework T) :
    EquilibriumNoiseDissipationCalculationModel
      T.System T.Regime T.Temperature T.Frequency T.Force
        T.ConductivityValue T.CorrelationValue :=
  framework.toEquilibriumNoiseDissipationContext.calculationModel

theorem equilibrium_noise_dissipation_model_retains_exact_paper_semantics
    (framework : ResponseFramework T) :
    framework.toEquilibriumNoiseDissipationContext
      |>.SelectedEquilibriumNoiseDissipationSemanticsAt
        framework.equilibriumNoiseDissipationModel :=
  rfl

/--
Kubo's paper-local interpretation distinguishes the conductivity-correlation
calculation from the exact linear-response theory using it and from the
near-equilibrium conducting system represented by its current fluctuations.

Primary-source anchors: sections 2-4 for the exact response and correlation
formalism; sections 6-7 for conductivity and fluctuation-dissipation.
-/
def toEquilibriumNoiseDissipationInterpretation
    (framework : ResponseFramework T) :
    EquilibriumNoiseDissipationInterpretation
      KuboNoiseTheory KuboNoiseWorld
      T.System T.Regime T.Temperature T.Frequency T.Force
        T.ConductivityValue T.CorrelationValue where
  theoryUsesNoiseDissipationModel := fun theory calculation =>
    theory = .exactLinearResponseTheory ∧
      calculation = framework.equilibriumNoiseDissipationModel ∧
        framework.ApplicationSetup
  noiseDissipationModelRepresentsWorld :=
    fun calculation world =>
      world = .selectedEquilibriumConductor ∧
        calculation = framework.equilibriumNoiseDissipationModel ∧
          framework.validity.validAt
              framework.conductionSystem framework.nearEquilibriumRegime ∧
            framework.equilibriumAt
                framework.conductionSystem framework.selectedTemperature
                  framework.nearEquilibriumRegime ∧
              framework.linearDissipativeAt
                  framework.conductionSystem framework.nearEquilibriumRegime ∧
                framework.generalizedElectricForceFor
                    framework.electricForce framework.conductionSystem ∧
                  framework.spontaneousCurrentFluctuationAt
                    framework.conductionSystem framework.electricForce
                      framework.nearEquilibriumRegime
  theoryClaim := fun _ calculation claim =>
    framework.toEquilibriumNoiseDissipationContext
      |>.ClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toEquilibriumNoiseDissipationContext
      |>.ClaimHoldsAt calculation claim

/--
Paper-local predecessor and calculation contracts for Kubo's Section 7
conductivity theorem. The response/correlation result is retained separately
from the application and fluctuation-dissipation calculations that consume it.
-/
def KuboNoiseDissipationDerivationObtains
    (framework : ResponseFramework T) :
    KuboNoiseDissipationDerivation → Prop
  | .responseCorrelationConductivityTheorem =>
      framework.CorrelationResponseConclusion ∧
        framework.ApplicationSetup ∧
          framework.ApplicationCalculation ∧
            framework.ConductivityFDTSetup ∧
              framework.ConductivityFDTCalculation

def ConductivityFDTConclusion (framework : ResponseFramework T) : Prop :=
  framework.ExactApplicationConclusion ∧
    framework.ConductivityFDTSetup ∧
      (framework.toEquilibriumNoiseDissipationContext
        |>.EstablishedEquilibriumNoiseDissipationAt
          framework.equilibriumNoiseDissipationModel) ∧
        framework.CurrentCorrelationTraceFormulaAt
            framework.conductionSystem framework.selectedTemperature
              framework.leftComponent framework.rightComponent ∧
          framework.CurrentCorrelationSpectrumTransformFormulaAt
              framework.conductionSystem framework.leftComponent
                framework.rightComponent ∧
            (∀ frequency,
              framework.selectedFrequencySector frequency →
                framework.ConductivityTheoremFiveFormulaAt
                  framework.conductionSystem framework.leftComponent
                    framework.rightComponent
                      framework.selectedTemperature frequency) ∧
              framework.symmetricStaticConductivityFromCorrelationAt
                  framework.conductionSystem ∧
                framework.antisymmetricQuantumKernelRequiredAt
                    framework.conductionSystem ∧
                  framework.nyquistCurrentNoiseSpecializationAt
                    framework.conductionSystem

theorem kubo_inputs_make_shared_noise_dissipation_route_applicable
    (framework : ResponseFramework T)
    (application : framework.ExactApplicationConclusion)
    (setup : framework.ConductivityFDTSetup)
    (calculation : framework.ConductivityFDTCalculation) :
    (framework.toEquilibriumNoiseDissipationContext
      |>.RouteApplicableAt
        framework.equilibriumNoiseDissipationModel) := by
  let shared := framework.toEquilibriumNoiseDissipationContext
  rcases calculation application setup with
    ⟨dissipation, noise, _traceFormula, _spectrumTransform, relation,
      dissipationReadout, noiseReadout, _theoremFiveFormula,
      relationReadout, _, _, _⟩
  have sharedSetup :
      framework.equilibriumNoiseDissipationModel.Setup := by
    exact
      ⟨setup.1, setup.2.1, setup.2.2.2.1, setup.2.2.2.2.1,
        setup.2.2.2.2.2.1,
        ⟨framework.selectedFrequency, setup.2.2.2.2.2.2⟩⟩
  have dissipationBridge :
      framework.equilibriumNoiseDissipationModel
        |>.DissipationReadoutBridge := by
    intro _
    exact dissipationReadout
  have noiseBridge :
      framework.equilibriumNoiseDissipationModel
        |>.NoiseReadoutBridge := by
    intro _
    exact fun frequency inSector => (noiseReadout frequency inSector).1
  have conventionBridge :
      framework.equilibriumNoiseDissipationModel
        |>.NoiseConventionBridge := by
    intro _
    exact fun frequency inSector => (noiseReadout frequency inSector).2
  have relationBridge :
      framework.equilibriumNoiseDissipationModel
        |>.NoiseDissipationRelationBridge := by
    intro _
    exact relationReadout
  exact
    shared.setup_calculations_and_bridges_make_route_applicable
      framework.equilibrium_noise_dissipation_model_retains_exact_paper_semantics
      sharedSetup dissipation noise relation dissipationBridge noiseBridge
        conventionBridge relationBridge

/-
Source: JPSJ 12 (1957), pp. 581-583, equations (7.1)-(7.18) and Theorem 5.
The correlation-response predecessor first supplies the exact conductivity
application; the Section 7 calculation then relates it to the symmetrized
current correlation.
-/
theorem kubo_section_seven_inputs_make_shared_noise_dissipation_route_applicable
    (framework : ResponseFramework T)
    (correlation : framework.CorrelationResponseConclusion)
    (applicationSetup : framework.ApplicationSetup)
    (applicationCalculation : framework.ApplicationCalculation)
    (fdtSetup : framework.ConductivityFDTSetup)
    (fdtCalculation : framework.ConductivityFDTCalculation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.RouteApplicableAt framework.equilibriumNoiseDissipationModel := by
  have application :=
    framework.magnetic_and_conduction_applications_retain_exact_abstract_formulas
      correlation applicationSetup applicationCalculation
  exact
    framework.kubo_inputs_make_shared_noise_dissipation_route_applicable
      application fdtSetup fdtCalculation

/--
Kubo 1957, pp. 581-583, especially Eq. (7.6) and Theorem 5: the exact
application result, inhabited conductivity setup, and conductivity/current-
correlation calculation directly realize the shared structural explanation
with Kubo's symmetrized noise convention. No established shared relation is
consumed.
-/
theorem kubo_source_inputs_realize_structural_noise_dissipation_explanation
    (framework : ResponseFramework T)
    (application : framework.ExactApplicationConclusion)
    (setup : framework.ConductivityFDTSetup)
    (calculation : framework.ConductivityFDTCalculation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.DirectStructuralNoiseDissipationExplanationAt
        framework.equilibriumNoiseDissipationModel :=
  framework.toEquilibriumNoiseDissipationContext
    |>.applicable_route_realizes_structural_noise_dissipation_explanation
      (framework.kubo_inputs_make_shared_noise_dissipation_route_applicable
        application setup calculation)

/--
Kubo's response/correlation and conductivity inputs realize the typed
source-sensitive explanation without assuming an established shared result.
-/
theorem
    kubo_section_seven_inputs_realize_source_structural_noise_dissipation_explanation
    (framework : ResponseFramework T)
    (correlation : framework.CorrelationResponseConclusion)
    (applicationSetup : framework.ApplicationSetup)
    (applicationCalculation : framework.ApplicationCalculation)
    (fdtSetup : framework.ConductivityFDTSetup)
    (fdtCalculation : framework.ConductivityFDTCalculation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.DirectSourceStructuralNoiseDissipationExplanationAt
        framework.equilibriumNoiseDissipationModel
          .responseCorrelationConductivityTheorem
            framework.KuboNoiseDissipationDerivationObtains := by
  have applicable :=
    framework
      |>.kubo_section_seven_inputs_make_shared_noise_dissipation_route_applicable
        correlation applicationSetup applicationCalculation fdtSetup
          fdtCalculation
  exact
    framework.toEquilibriumNoiseDissipationContext
      |>.source_derivation_and_applicable_route_realize_structural_noise_dissipation_explanation
        .responseCorrelationConductivityTheorem
          framework.KuboNoiseDissipationDerivationObtains
            ⟨correlation, applicationSetup, applicationCalculation,
              fdtSetup, fdtCalculation⟩ applicable

/--
Kubo's general response system and selected observable are not identified
with the conductor and electric current of his Section 7 application.
Likewise, the general admittance value and frequency-resolved conductivity
retain their different types and paper-local representations.
-/
def kuboResponseNoiseHandoff (framework : ResponseFramework T) :
    LinearResponseNoiseDissipationHandoff
      T.System T.Regime T.Temperature T.Perturbation T.Force T.Observable
        T.Frequency T.CorrelationValue T.AdmittanceValue
          T.System T.Regime T.Temperature T.Frequency T.Force
            T.ConductivityValue T.CorrelationValue where
  responseModel := framework.linearResponseTransportModel
  noiseModel := framework.equilibriumNoiseDissipationModel
  responseSystemSupportsNoiseSystemAt := fun responseSystem noiseSystem =>
    responseSystem = framework.selectedSystem /\
      noiseSystem = framework.conductionSystem /\
        framework.observableSelectedForResponseAt
          framework.electricCurrent noiseSystem
  responseRegimeSupportsNoiseRegimeAt := fun responseRegime noiseRegime =>
    responseRegime = framework.nearEquilibriumRegime /\
      noiseRegime = framework.nearEquilibriumRegime
  responseTemperatureMatchesNoiseTemperatureAt :=
    fun responseTemperature noiseTemperature =>
      responseTemperature = framework.selectedTemperature /\
        noiseTemperature = framework.selectedTemperature
  responseForceSupportsNoiseForceAt := fun responseForce noiseForce =>
    responseForce = framework.selectedForce /\
      noiseForce = framework.electricForce /\
        framework.electricFieldPerturbsChargePositionAt
          noiseForce framework.conductionSystem
  responseFluxGeneratesNoiseAt := fun observable noiseSystem noiseForce =>
    observable = framework.selectedObservable /\
      noiseSystem = framework.conductionSystem /\
        noiseForce = framework.electricForce /\
          framework.observableSelectedForResponseAt
            framework.electricCurrent noiseSystem
  kernelArgumentForFrequency := fun _ => framework.selectedFrequency
  kernelFrequencyCompatibleAt := fun responseFrequency noiseFrequency =>
    responseFrequency = framework.selectedFrequency /\
      framework.selectedFrequencySector noiseFrequency
  responseTransportSupportsDissipationAt :=
    fun admittance conductivity responseSystem noiseSystem frequency =>
      admittance = framework.admittanceValueAt
          responseSystem framework.selectedForce framework.selectedObservable
            framework.selectedFrequency /\
        conductivity = framework.conductivityAt
            noiseSystem framework.leftComponent framework.rightComponent
              frequency /\
          framework.exactConductivityCalculatedAt noiseSystem /\
            framework.conductivityValueRepresentsAt conductivity noiseSystem
              framework.leftComponent framework.rightComponent frequency
  selectedNoiseConventionCompatibleAt :=
    fun value noiseSystem noiseForce frequency =>
      noiseForce = framework.electricForce /\
        framework.symmetrizedCurrentCorrelationSpectrumAt value noiseSystem
          framework.leftComponent framework.rightComponent frequency

/--
The joining derivation retains the actual conductivity application, trace,
spectral transform, frequency-resolved Theorem 5, static limit, quantum
antisymmetric kernel, and Nyquist specialization.
-/
def kuboResponseNoiseHandoffDerivationObtains
    (framework : ResponseFramework T) :
    KuboResponseNoiseHandoffDerivation -> Prop
  | .correlationConductivityAndSymmetrizedCurrentSpectrum =>
      framework.CorrelationResponseConclusion /\
        framework.ExactApplicationConclusion /\
          framework.CurrentCorrelationTraceFormulaAt
              framework.conductionSystem framework.selectedTemperature
                framework.leftComponent framework.rightComponent /\
            framework.CurrentCorrelationSpectrumTransformFormulaAt
                framework.conductionSystem framework.leftComponent
                  framework.rightComponent /\
              (forall frequency,
                framework.selectedFrequencySector frequency ->
                  framework.ConductivityTheoremFiveFormulaAt
                    framework.conductionSystem framework.leftComponent
                      framework.rightComponent framework.selectedTemperature
                        frequency) /\
                framework.symmetricStaticConductivityFromCorrelationAt
                    framework.conductionSystem /\
                  framework.antisymmetricQuantumKernelRequiredAt
                      framework.conductionSystem /\
                    framework.nyquistCurrentNoiseSpecializationAt
                      framework.conductionSystem

/-- Full correlation response contains the narrower pre-limit transport route. -/
theorem correlation_response_retains_pre_limit_transport_conclusion
    (framework : ResponseFramework T)
    (correlation : framework.CorrelationResponseConclusion) :
    framework.CorrelationTransportConclusion := by
  rcases correlation with
    ⟨relaxation, setup, symmetrized, relation, oscillator,
      _classicalRecovery, stationary, observation⟩
  exact ⟨relaxation, setup, symmetrized, relation, oscillator,
    stationary, observation⟩

/--
The application calculation aligns the distinct physical carriers and
conductivity coefficient; the independent Section 7 calculation supplies
every selected symmetrized frequency readout.
-/
theorem kubo_conductivity_inputs_realize_response_noise_compatibility
    (framework : ResponseFramework T)
    (correlation : framework.CorrelationResponseConclusion)
    (applicationSetup : framework.ApplicationSetup)
    (applicationCalculation : framework.ApplicationCalculation)
    (fdtSetup : framework.ConductivityFDTSetup)
    (fdtCalculation : framework.ConductivityFDTCalculation) :
    framework.kuboResponseNoiseHandoff
      |>.SelectedResponseNoiseDissipationCompatibilityAt := by
  have application :=
    framework.magnetic_and_conduction_applications_retain_exact_abstract_formulas
      correlation applicationSetup applicationCalculation
  obtain ⟨conductivity, _current, _trace, _transform, _relation,
      conductivityReadout, currentReadout, _theoremFive,
      _frequencyRelation, _static, _antisymmetric, _nyquist⟩ :=
    fdtCalculation application fdtSetup
  refine ⟨⟨rfl, rfl, applicationSetup.2.2.2⟩,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨rfl, rfl, applicationSetup.2.1⟩,
    ⟨rfl, rfl, rfl, applicationSetup.2.2.2⟩, ?_⟩
  intro frequency inSector
  exact ⟨rfl, ⟨rfl, inSector⟩,
    ⟨rfl, rfl, conductivity, conductivityReadout frequency inSector⟩,
    ⟨rfl, (currentReadout frequency inSector).2⟩⟩

/-- Section 6 application and Section 7 calculation provide the joining data. -/
theorem kubo_conductivity_inputs_realize_response_noise_handoff_derivation
    (framework : ResponseFramework T)
    (correlation : framework.CorrelationResponseConclusion)
    (applicationSetup : framework.ApplicationSetup)
    (applicationCalculation : framework.ApplicationCalculation)
    (fdtSetup : framework.ConductivityFDTSetup)
    (fdtCalculation : framework.ConductivityFDTCalculation) :
    framework.kuboResponseNoiseHandoffDerivationObtains
      .correlationConductivityAndSymmetrizedCurrentSpectrum := by
  have application :=
    framework.magnetic_and_conduction_applications_retain_exact_abstract_formulas
      correlation applicationSetup applicationCalculation
  obtain ⟨_conductivity, _current, trace, transform, _relation,
      _conductivityReadout, _currentReadout, theoremFive,
      _frequencyRelation, static, antisymmetric, nyquist⟩ :=
    fdtCalculation application fdtSetup
  exact ⟨correlation, application, trace, transform, theoremFive,
    static, antisymmetric, nyquist⟩

/--
Kubo's actual causal-response derivation, independently derived conductivity
fluctuation theorem, and explicit conductor/symmetrized-spectrum handoff
compose without identifying their coefficient types or selected systems.
-/
theorem
    kubo_response_and_conductivity_inputs_realize_source_sensitive_noise_composition
    (framework : ResponseFramework T)
    (responseSource :
      framework.kuboLinearResponseTransportDerivationObtains
        .canonicalResponseRelaxationAndCorrelationAdmittance)
    (correlation : framework.CorrelationResponseConclusion)
    (applicationSetup : framework.ApplicationSetup)
    (applicationCalculation : framework.ApplicationCalculation)
    (fdtSetup : framework.ConductivityFDTSetup)
    (fdtCalculation : framework.ConductivityFDTCalculation) :
    framework.kuboResponseNoiseHandoff
      |>.SourceSensitiveResponseGroundedNoiseDissipationAt
        framework.toLinearResponseTransportContext
          framework.toEquilibriumNoiseDissipationContext
            .canonicalResponseRelaxationAndCorrelationAdmittance
              framework.kuboLinearResponseTransportDerivationObtains
                .responseCorrelationConductivityTheorem
                  framework.KuboNoiseDissipationDerivationObtains
                    .correlationConductivityAndSymmetrizedCurrentSpectrum
                      framework.kuboResponseNoiseHandoffDerivationObtains := by
  have responseEstablished :=
    framework.kubo_routes_realize_shared_linear_response_transport
      correlation.1.1
        (framework.correlation_response_retains_pre_limit_transport_conclusion
          correlation)
  have noiseApplicable :=
    framework.kubo_section_seven_inputs_make_shared_noise_dissipation_route_applicable
      correlation applicationSetup applicationCalculation fdtSetup
        fdtCalculation
  have noiseEstablished :=
    framework.toEquilibriumNoiseDissipationContext
      |>.applicable_route_establishes_equilibrium_noise_dissipation
        noiseApplicable
  have compatibility :=
    framework.kubo_conductivity_inputs_realize_response_noise_compatibility
      correlation applicationSetup applicationCalculation fdtSetup
        fdtCalculation
  refine ⟨⟨responseEstablished.2, noiseEstablished.2, compatibility⟩, ?_⟩
  exact
    framework.kuboResponseNoiseHandoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_response_noise_handoff
        framework.toLinearResponseTransportContext
          framework.toEquilibriumNoiseDissipationContext
            KuboLinearResponseTransportDerivation.canonicalResponseRelaxationAndCorrelationAdmittance
              framework.kuboLinearResponseTransportDerivationObtains
                KuboNoiseDissipationDerivation.responseCorrelationConductivityTheorem
                  framework.KuboNoiseDissipationDerivationObtains
                    KuboResponseNoiseHandoffDerivation.correlationConductivityAndSymmetrizedCurrentSpectrum
                      framework.kuboResponseNoiseHandoffDerivationObtains
                        rfl rfl compatibility
                          (framework
                            |>.kubo_source_inputs_realize_source_structural_linear_response_transport_explanation
                              responseSource)
                          (framework
                            |>.kubo_section_seven_inputs_realize_source_structural_noise_dissipation_explanation
                              correlation applicationSetup
                                applicationCalculation fdtSetup fdtCalculation)
                          (framework
                            |>.kubo_conductivity_inputs_realize_response_noise_handoff_derivation
                              correlation applicationSetup
                                applicationCalculation fdtSetup fdtCalculation)

/--
The composed route retains the printed Theorem 5 at every selected frequency,
the symmetrized current spectrum, trace and spectral transform, genuinely
quantum antisymmetric kernel, and Nyquist specialization.
-/
theorem
    source_sensitive_kubo_response_noise_composition_retains_exact_formula_and_symmetrized_spectrum
    (framework : ResponseFramework T)
    (sourceSensitive :
      framework.kuboResponseNoiseHandoff
        |>.SourceSensitiveResponseGroundedNoiseDissipationAt
          framework.toLinearResponseTransportContext
            framework.toEquilibriumNoiseDissipationContext
              .canonicalResponseRelaxationAndCorrelationAdmittance
                framework.kuboLinearResponseTransportDerivationObtains
                  .responseCorrelationConductivityTheorem
                    framework.KuboNoiseDissipationDerivationObtains
                      .correlationConductivityAndSymmetrizedCurrentSpectrum
                        framework.kuboResponseNoiseHandoffDerivationObtains) :
    (forall frequency,
      framework.selectedFrequencySector frequency ->
        framework.ConductivityTheoremFiveFormulaAt
            framework.conductionSystem framework.leftComponent
              framework.rightComponent framework.selectedTemperature
                frequency /\
          framework.symmetrizedCurrentCorrelationSpectrumAt
            (framework.currentCorrelationAt framework.conductionSystem
              framework.leftComponent framework.rightComponent frequency)
            framework.conductionSystem framework.leftComponent
              framework.rightComponent frequency) /\
      framework.CurrentCorrelationTraceFormulaAt
          framework.conductionSystem framework.selectedTemperature
            framework.leftComponent framework.rightComponent /\
        framework.CurrentCorrelationSpectrumTransformFormulaAt
            framework.conductionSystem framework.leftComponent
              framework.rightComponent /\
          framework.antisymmetricQuantumKernelRequiredAt
              framework.conductionSystem /\
            framework.nyquistCurrentNoiseSpecializationAt
              framework.conductionSystem := by
  have joining :=
    framework.kuboResponseNoiseHandoff
      |>.source_sensitive_response_noise_handoff_exposes_handoff_derivation
        framework.toLinearResponseTransportContext
          framework.toEquilibriumNoiseDissipationContext sourceSensitive.2
  obtain ⟨_correlation, _application, trace, transform,
      theoremFive, _static, antisymmetric, nyquist⟩ := joining
  refine ⟨?_, trace, transform, antisymmetric, nyquist⟩
  intro frequency inSector
  have convention :=
    sourceSensitive.1.2.2.2.2.2.2.2 frequency inSector |>.2.2.2
  exact ⟨theoremFive frequency inSector, convention.2⟩

theorem kubo_conductivity_realizes_shared_noise_dissipation
    (framework : ResponseFramework T)
    (application : framework.ExactApplicationConclusion)
    (setup : framework.ConductivityFDTSetup)
    (calculation : framework.ConductivityFDTCalculation) :
    (framework.toEquilibriumNoiseDissipationContext
      |>.EstablishedEquilibriumNoiseDissipationAt
        framework.equilibriumNoiseDissipationModel) := by
  rcases calculation application setup with
    ⟨dissipation, noise, _traceFormula, _spectrumTransform, relation,
      dissipationReadout, noiseReadout, _theoremFiveFormula,
      relationReadout, _, _, _⟩
  have sharedSetup :
      framework.equilibriumNoiseDissipationModel.Setup :=
    ⟨setup.1, setup.2.1, setup.2.2.2.1, setup.2.2.2.2.1,
      setup.2.2.2.2.2.1,
      ⟨framework.selectedFrequency, setup.2.2.2.2.2.2⟩⟩
  exact
    ⟨framework
        |>.equilibrium_noise_dissipation_model_retains_exact_paper_semantics,
      sharedSetup,
      dissipation,
      noise,
      relation,
      dissipationReadout,
      (fun frequency inSector =>
        (noiseReadout frequency inSector).1),
      (fun frequency inSector =>
        (noiseReadout frequency inSector).2),
      relationReadout⟩

/--
Kubo's complete conductivity, equilibrium current-correlation, symmetrized-
convention, and frequency-resolved relation route structurally explains its
represented current-noise relation. It does not identify ordered and
symmetrized correlations or promote the calculation to observed noise.
-/
theorem kubo_conductivity_realizes_structural_noise_dissipation_explanation
    (framework : ResponseFramework T)
    (application : framework.ExactApplicationConclusion)
    (setup : framework.ConductivityFDTSetup)
    (calculation : framework.ConductivityFDTCalculation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.DirectStructuralNoiseDissipationExplanationAt
        framework.equilibriumNoiseDissipationModel :=
  framework.toEquilibriumNoiseDissipationContext
    |>.established_relation_realizes_structural_noise_dissipation_explanation
      (framework.kubo_conductivity_realizes_shared_noise_dissipation
        application setup calculation)

/--
Kubo 1957, p. 582, Eq. (7.6) and Theorem 5: the symmetrized equilibrium
current-correlation value and conductivity are related at a selected actual
frequency. The theorem retains Kubo's convention and does not identify the
shared route with an ordered correlation or a convention-free spectrum.
-/
theorem kubo_route_exhibits_nonvacuous_shared_noise_dissipation
    (framework : ResponseFramework T)
    (application : framework.ExactApplicationConclusion)
    (setup : framework.ConductivityFDTSetup)
    (calculation : framework.ConductivityFDTCalculation) :
    framework.equilibriumNoiseDissipationModel
      |>.NonvacuousEquilibriumNoiseDissipationAt :=
  framework.toEquilibriumNoiseDissipationContext
    |>.established_relation_exhibits_nonvacuous_frequency_resolved_route
      (framework.kubo_conductivity_realizes_shared_noise_dissipation
        application setup calculation)

/--
The shared result retains Kubo's symmetrized current-correlation spectrum for
the selected tensor components. It therefore cannot be silently re-read as an
ordered or convention-free noise spectrum.

Primary-source anchor: journal p. 582, equation (7.6) and Theorem 5.
-/
theorem shared_relation_retains_symmetrized_current_correlation_spectrum
    (framework : ResponseFramework T)
    (established :
      framework.toEquilibriumNoiseDissipationContext
        |>.EstablishedEquilibriumNoiseDissipationAt
          framework.equilibriumNoiseDissipationModel) :
    ∀ frequency,
      framework.selectedFrequencySector frequency →
        framework.symmetrizedCurrentCorrelationSpectrumAt
          (framework.currentCorrelationAt
            framework.conductionSystem framework.leftComponent
              framework.rightComponent frequency)
          framework.conductionSystem framework.leftComponent
            framework.rightComponent frequency :=
  framework.toEquilibriumNoiseDissipationContext
    |>.established_relation_exposes_selected_noise_value_convention established

theorem kubo_inputs_establish_theory_model_grounding
    (framework : ResponseFramework T)
    (applicationSetup : framework.ApplicationSetup)
    (valid :
      framework.validity.validAt
        framework.conductionSystem framework.nearEquilibriumRegime)
    (equilibrium :
      framework.equilibriumAt
        framework.conductionSystem framework.selectedTemperature
          framework.nearEquilibriumRegime)
    (linear :
      framework.linearDissipativeAt
        framework.conductionSystem framework.nearEquilibriumRegime)
    (force :
      framework.generalizedElectricForceFor
        framework.electricForce framework.conductionSystem)
    (fluctuation :
      framework.spontaneousCurrentFluctuationAt
        framework.conductionSystem framework.electricForce
          framework.nearEquilibriumRegime)
    (frequencyInSector :
      framework.selectedFrequencySector framework.selectedFrequency) :
    framework.toEquilibriumNoiseDissipationContext
      |>.TheoryModelGroundingAt
        framework.toEquilibriumNoiseDissipationInterpretation
        .exactLinearResponseTheory
        .selectedEquilibriumConductor
        framework.equilibriumNoiseDissipationModel := by
  have theoryUse :
      framework.toEquilibriumNoiseDissipationInterpretation
        |>.theoryUsesNoiseDissipationModel
          .exactLinearResponseTheory
          framework.equilibriumNoiseDissipationModel :=
    ⟨rfl, rfl, applicationSetup⟩
  have represents :
      framework.toEquilibriumNoiseDissipationInterpretation
        |>.noiseDissipationModelRepresentsWorld
          framework.equilibriumNoiseDissipationModel
          .selectedEquilibriumConductor :=
    ⟨rfl, rfl, valid, equilibrium, linear, force, fluctuation⟩
  exact
    framework.toEquilibriumNoiseDissipationContext
      |>.theory_model_inputs_establish_grounding
        framework.toEquilibriumNoiseDissipationInterpretation
        .exactLinearResponseTheory
        .selectedEquilibriumConductor
        framework.equilibriumNoiseDissipationModel
        ⟨framework
            |>.equilibrium_noise_dissipation_model_retains_exact_paper_semantics,
          ⟨valid, equilibrium, linear, force, fluctuation,
            ⟨framework.selectedFrequency, frequencyInSector⟩⟩⟩
        theoryUse represents
        (fun _claim modelConclusion => modelConclusion)
        (fun _claim modelConclusion => modelConclusion)

theorem kubo_route_establishes_theory_model_grounded_noise_dissipation
    (framework : ResponseFramework T)
    (application : framework.ExactApplicationConclusion)
    (setup : framework.ConductivityFDTSetup)
    (calculation : framework.ConductivityFDTCalculation) :
    framework.toEquilibriumNoiseDissipationContext
      |>.TheoryModelGroundedEquilibriumNoiseDissipationAt
        framework.toEquilibriumNoiseDissipationInterpretation
        .exactLinearResponseTheory
        .selectedEquilibriumConductor
        framework.equilibriumNoiseDissipationModel := by
  have established :=
    framework.kubo_conductivity_realizes_shared_noise_dissipation
      application setup calculation
  exact
    framework.toEquilibriumNoiseDissipationContext
      |>.established_relation_and_grounding_establish_theory_model_grounded_relation
        framework.toEquilibriumNoiseDissipationInterpretation
        established
        (framework
          |>.kubo_inputs_establish_theory_model_grounding
            application.2.1
            setup.1
            setup.2.1
            setup.2.2.2.1
            setup.2.2.2.2.1
            setup.2.2.2.2.2.1
            setup.2.2.2.2.2.2)

theorem grounded_kubo_relation_transfers_every_shared_claim
    (framework : ResponseFramework T)
    (grounded :
      framework.toEquilibriumNoiseDissipationContext
        |>.TheoryModelGroundedEquilibriumNoiseDissipationAt
          framework.toEquilibriumNoiseDissipationInterpretation
          .exactLinearResponseTheory
          .selectedEquilibriumConductor
          framework.equilibriumNoiseDissipationModel) :
    ∀ claim : EquilibriumNoiseDissipationClaim,
      (framework.toEquilibriumNoiseDissipationContext.toTheoryModelContext
          framework.toEquilibriumNoiseDissipationInterpretation
          |>.theoryEntails
            (equilibriumNoiseDissipationTheoryAt
              KuboNoiseTheory.exactLinearResponseTheory
              framework.equilibriumNoiseDissipationModel)
            claim ()) ∧
        (framework.toEquilibriumNoiseDissipationContext.toTheoryModelContext
          framework.toEquilibriumNoiseDissipationInterpretation
          |>.trueIn
            (equilibriumNoiseDissipationWorldAt
              KuboNoiseWorld.selectedEquilibriumConductor
              framework.equilibriumNoiseDissipationModel)
            claim ()) :=
  framework.toEquilibriumNoiseDissipationContext
    |>.grounded_relation_transfers_all_claims_to_theory_and_world
      grounded

theorem conductivity_correlation_calculation_establishes_kubo_fdt
    (framework : ResponseFramework T)
    (application : framework.ExactApplicationConclusion)
    (setup : framework.ConductivityFDTSetup)
    (calculation : framework.ConductivityFDTCalculation) :
    framework.ConductivityFDTConclusion := by
  have shared :=
    framework.kubo_conductivity_realizes_shared_noise_dissipation
      application setup calculation
  rcases calculation application setup with
    ⟨_, _, traceFormula, spectrumTransform, _, _, _, theoremFiveFormula,
      _, staticSymmetric, antisymmetricCaution, nyquist⟩
  exact
    ⟨application, setup, shared, traceFormula, spectrumTransform,
      theoremFiveFormula, staticSymmetric, antisymmetricCaution, nyquist⟩

/-- The established Section 7 result retains the ordered equilibrium trace
that defines Kubo's current correlator before its frequency-space use. -/
theorem conductivity_fdt_conclusion_retains_current_correlation_trace_formula
    (framework : ResponseFramework T)
    (fdt : framework.ConductivityFDTConclusion) :
    framework.CurrentCorrelationTraceFormulaAt
      framework.conductionSystem framework.selectedTemperature
        framework.leftComponent framework.rightComponent :=
  fdt.2.2.2.1

/-- The established Section 7 result retains the cosine/sine transform
relations tying Theorem 5's spectrum coefficients to equation (7.6). -/
theorem
    conductivity_fdt_conclusion_retains_current_correlation_spectrum_transform_formula
    (framework : ResponseFramework T)
    (fdt : framework.ConductivityFDTConclusion) :
    framework.CurrentCorrelationSpectrumTransformFormulaAt
      framework.conductionSystem framework.leftComponent
        framework.rightComponent :=
  fdt.2.2.2.2.1

/-- The established Section 7 result retains Kubo's actual Theorem 5
relations at every selected frequency, not only the shared typed
correlation-prediction equality. -/
theorem conductivity_fdt_conclusion_retains_theorem_five_formula
    (framework : ResponseFramework T)
    (fdt : framework.ConductivityFDTConclusion) :
    ∀ frequency,
      framework.selectedFrequencySector frequency →
        framework.ConductivityTheoremFiveFormulaAt
          framework.conductionSystem framework.leftComponent
            framework.rightComponent
              framework.selectedTemperature frequency :=
  fdt.2.2.2.2.2.1

/--
The normalized shared noise-dissipation statement is retained inside Kubo's
full Section 7 conclusion. Downstream source-map steps may therefore consume
the certified FDT result itself instead of replaying the conductivity
calculation.
-/
theorem conductivity_fdt_conclusion_realizes_shared_noise_dissipation
    (framework : ResponseFramework T)
    (fdt : framework.ConductivityFDTConclusion) :
    framework.toEquilibriumNoiseDissipationContext
      |>.EstablishedEquilibriumNoiseDissipationAt
        framework.equilibriumNoiseDissipationModel :=
  fdt.2.2.1

def SumRuleCalculation (framework : ResponseFramework T) : Prop :=
  framework.ExactApplicationConclusion →
    framework.ConductivityFDTConclusion →
      framework.fullFrequencySumRuleCalculatedAt
          framework.conductionSystem ∧
        framework.fullFrequencySumRuleRepresentsAt
            (framework.fullFrequencySumRuleValueAt framework.conductionSystem)
              framework.conductionSystem ∧
          framework.sumRuleIndependentOfInteractionAt
              framework.conductionSystem ∧
            framework.sumRuleIndependentOfTemperatureAt
                framework.conductionSystem ∧
              framework.sumRuleIndependentOfStatisticsAt
                  framework.conductionSystem ∧
                framework.sumRuleValidWithMagneticFieldAt
                    framework.conductionSystem ∧
                  framework.singleBandProjectionRequiresModifiedRuleAt
                      framework.conductionSystem ∧
                    framework.antisymmetricSumRuleRequiresFieldOrRotationAt
                        framework.conductionSystem ∧
                      framework.magneticAbsorptionSumRuleCalculatedAt
                          framework.magneticSystem ∧
                        framework.integratedCircularAbsorptionDeterminesGyromagneticRatioAt
                          framework.magneticSystem

def SumRuleConclusion (framework : ResponseFramework T) : Prop :=
  framework.ExactApplicationConclusion ∧
    framework.ConductivityFDTConclusion ∧
      framework.fullFrequencySumRuleCalculatedAt
          framework.conductionSystem ∧
        framework.fullFrequencySumRuleRepresentsAt
            (framework.fullFrequencySumRuleValueAt framework.conductionSystem)
              framework.conductionSystem ∧
          framework.sumRuleIndependentOfInteractionAt
              framework.conductionSystem ∧
            framework.sumRuleIndependentOfTemperatureAt
                framework.conductionSystem ∧
              framework.sumRuleIndependentOfStatisticsAt
                  framework.conductionSystem ∧
                framework.sumRuleValidWithMagneticFieldAt
                    framework.conductionSystem ∧
                  framework.singleBandProjectionRequiresModifiedRuleAt
                      framework.conductionSystem ∧
                    framework.antisymmetricSumRuleRequiresFieldOrRotationAt
                        framework.conductionSystem ∧
                      framework.magneticAbsorptionSumRuleCalculatedAt
                          framework.magneticSystem ∧
                        framework.integratedCircularAbsorptionDeterminesGyromagneticRatioAt
                          framework.magneticSystem

theorem exact_admittance_formulas_yield_scoped_sum_rules
    (framework : ResponseFramework T)
    (application : framework.ExactApplicationConclusion)
    (fdt : framework.ConductivityFDTConclusion)
    (calculation : framework.SumRuleCalculation) :
    framework.SumRuleConclusion :=
  ⟨application, fdt, calculation application fdt⟩

def EinsteinSetup (framework : ResponseFramework T) : Prop :=
  framework.independentParticleClassicalLimitAt
      framework.conductionSystem ∧
    framework.velocityCorrelationDecaysAt framework.conductionSystem

def EinsteinCalculation (framework : ResponseFramework T) : Prop :=
  framework.ConductivityFDTConclusion →
    framework.EinsteinSetup →
      framework.conductivityDiffusionRelationCalculatedAt
          framework.conductionSystem ∧
        framework.simpleEinsteinRelationAt framework.conductionSystem ∧
          framework.interactingDensityFluctuationRelationCalculatedAt
              framework.conductionSystem ∧
            framework.interactingEinsteinRelationAt framework.conductionSystem ∧
              framework.diffusionValueRepresentsAt
                  (framework.diffusionAt
                    framework.conductionSystem framework.leftComponent
                      framework.rightComponent)
                  framework.conductionSystem framework.leftComponent
                    framework.rightComponent ∧
                framework.degenerateFermiTemperatureFactorCancelsAt
                    framework.conductionSystem ∧
                  framework.gasAndCondensedPhaseDiffusionApplicationDeferredAt
                    framework.conductionSystem

def EinsteinRelationConclusion (framework : ResponseFramework T) : Prop :=
  framework.ConductivityFDTConclusion ∧
    framework.EinsteinSetup ∧
      framework.conductivityDiffusionRelationCalculatedAt
          framework.conductionSystem ∧
        framework.simpleEinsteinRelationAt framework.conductionSystem ∧
          framework.interactingDensityFluctuationRelationCalculatedAt
              framework.conductionSystem ∧
            framework.interactingEinsteinRelationAt framework.conductionSystem ∧
              framework.diffusionValueRepresentsAt
                  (framework.diffusionAt
                    framework.conductionSystem framework.leftComponent
                      framework.rightComponent)
                  framework.conductionSystem framework.leftComponent
                    framework.rightComponent ∧
                framework.degenerateFermiTemperatureFactorCancelsAt
                    framework.conductionSystem ∧
                  framework.gasAndCondensedPhaseDiffusionApplicationDeferredAt
                    framework.conductionSystem

theorem conductivity_correlation_yields_einstein_relations
    (framework : ResponseFramework T)
    (fdt : framework.ConductivityFDTConclusion)
    (setup : framework.EinsteinSetup)
    (calculation : framework.EinsteinCalculation) :
    framework.EinsteinRelationConclusion :=
  ⟨fdt, setup, calculation fdt setup⟩

namespace Countermodels

structure ReducedWeakResponseModel where
  temperature : Real
  perturbationStrength : Real
  linearThreshold : Real
  forceAmplitude : Real
  responseCalculationCount : Nat

def weakLinearResponseSetupAvailable
    (model : ReducedWeakResponseModel) : Prop :=
  0 < model.temperature ∧
    0 < model.perturbationStrength ∧
      model.perturbationStrength < model.linearThreshold ∧
        model.forceAmplitude ≠ 0

def linearResponseCalculationCompleted
    (model : ReducedWeakResponseModel) : Prop :=
  0 < model.responseCalculationCount

def weakSetupWithoutCalculation : ReducedWeakResponseModel :=
  { temperature := 1
    perturbationStrength := 1
    linearThreshold := 2
    forceAmplitude := 1
    responseCalculationCount := 0 }

structure ReducedObservationBridgeModel where
  ensembleEvaluationCount : Nat
  macroscopicReadoutCount : Nat
  operationalCalibrationCount : Nat
  continuousObservationCount : Nat
  ensembleResponseValue : Real
  observedResponseValue : Real

def exactEnsembleResponseAvailable
    (model : ReducedObservationBridgeModel) : Prop :=
  0 < model.ensembleEvaluationCount

def macroscopicObservableAvailable
    (model : ReducedObservationBridgeModel) : Prop :=
  0 < model.macroscopicReadoutCount

def ensembleResponseIdentifiedWithObservation
    (model : ReducedObservationBridgeModel) : Prop :=
  0 < model.operationalCalibrationCount ∧
    model.ensembleResponseValue = model.observedResponseValue

def continuousParticularObservationAvailable
    (model : ReducedObservationBridgeModel) : Prop :=
  0 < model.continuousObservationCount

def ensembleWithoutOperationalObservation :
    ReducedObservationBridgeModel :=
  { ensembleEvaluationCount := 1
    macroscopicReadoutCount := 1
    operationalCalibrationCount := 0
    continuousObservationCount := 0
    ensembleResponseValue := 1
    observedResponseValue := 0 }

def identifiedWithoutContinuousObservation :
    ReducedObservationBridgeModel :=
  { ensembleEvaluationCount := 1
    macroscopicReadoutCount := 1
    operationalCalibrationCount := 1
    continuousObservationCount := 0
    ensembleResponseValue := 1
    observedResponseValue := 1 }

def canonicalEquilibriumAvailable {Frequency : Type*}
    (family : ThermalTransitionSpectrum.SpectralFamily Frequency) : Prop :=
  StaticCanonicalResponse.Admissible family

noncomputable abbrev canonicalWithDistinctStaticValues : ThermalTransitionSpectrum.SpectralFamily Unit :=
  ThermalTransitionSpectrum.Countermodels.staticInvariantFamily

structure ReducedClassicalLimitModel where
  planckLimitValue : Real
  quantumKernelLimitValue : Real
  classicalKernelTarget : Real
  recoveredCorrelationValue : Real

def zeroPlanckConstantLimitSelected
    (model : ReducedClassicalLimitModel) : Prop :=
  model.planckLimitValue = 0

def quantumKernelClassicalLimitCalculated
    (model : ReducedClassicalLimitModel) : Prop :=
  model.quantumKernelLimitValue = model.classicalKernelTarget

def classicalCorrelationRecovered
    (model : ReducedClassicalLimitModel) : Prop :=
  model.recoveredCorrelationValue = model.classicalKernelTarget

def kernelLimitWithoutClassicalRecovery :
    ReducedClassicalLimitModel :=
  { planckLimitValue := 0
    quantumKernelLimitValue := 1
    classicalKernelTarget := 1
    recoveredCorrelationValue := 0 }

structure ReducedTransportApproximationModel where
  exactFormulaEvaluationCount : Nat
  exactConductivityValue : Real
  transportPredictionValue : Real
  markovApproximationError : Real
  admissibleError : Real

def exactAbstractFormulaAvailable
    (model : ReducedTransportApproximationModel) : Prop :=
  0 < model.exactFormulaEvaluationCount

def transportEquationJustified
    (model : ReducedTransportApproximationModel) : Prop :=
  0 ≤ model.markovApproximationError ∧
    model.markovApproximationError ≤ model.admissibleError ∧
      model.transportPredictionValue = model.exactConductivityValue

def exactFormulaWithoutTransportJustification :
    ReducedTransportApproximationModel :=
  { exactFormulaEvaluationCount := 1
    exactConductivityValue := 1
    transportPredictionValue := 0
    markovApproximationError := 2
    admissibleError := 1 }

structure ReducedFrequencySumRuleModel where
  fullSpectrumWeight : Real
  fullSumRuleValue : Real
  projectedBandWeight : Real

def fullFrequencySumRuleAvailable
    (model : ReducedFrequencySumRuleModel) : Prop :=
  0 ≤ model.fullSpectrumWeight ∧
    model.fullSpectrumWeight = model.fullSumRuleValue

def unchangedRuleHoldsInProjectedBand
    (model : ReducedFrequencySumRuleModel) : Prop :=
  model.projectedBandWeight = model.fullSumRuleValue

def fullRuleWithModifiedBand : ReducedFrequencySumRuleModel :=
  { fullSpectrumWeight := 2
    fullSumRuleValue := 2
    projectedBandWeight := 1 }

structure ReducedEinsteinRelationModel where
  chargeSquared : Real
  particleDensity : Real
  thermalEnergy : Real
  diffusionValue : Real
  densityFluctuationFactor : Real
  simpleConductivityValue : Real
  interactingConductivityValue : Real

def simpleEinsteinRelationAvailable
    (model : ReducedEinsteinRelationModel) : Prop :=
  0 < model.thermalEnergy ∧
    0 ≤ model.chargeSquared ∧
      0 ≤ model.particleDensity ∧
        0 ≤ model.diffusionValue ∧
          model.simpleConductivityValue =
            model.chargeSquared * model.particleDensity *
              model.diffusionValue / model.thermalEnergy

def interactingEinsteinRelationAvailable
    (model : ReducedEinsteinRelationModel) : Prop :=
  0 < model.thermalEnergy ∧
    0 ≤ model.chargeSquared ∧
      0 ≤ model.densityFluctuationFactor ∧
        0 ≤ model.diffusionValue ∧
          model.interactingConductivityValue =
            model.chargeSquared * model.densityFluctuationFactor *
              model.diffusionValue / model.thermalEnergy

def simpleWithoutInteractingRelation :
    ReducedEinsteinRelationModel :=
  { chargeSquared := 1
    particleDensity := 1
    thermalEnergy := 1
    diffusionValue := 1
    densityFluctuationFactor := 2
    simpleConductivityValue := 1
    interactingConductivityValue := 1 }

theorem weak_linear_response_setup_does_not_perform_the_calculation :
    weakLinearResponseSetupAvailable weakSetupWithoutCalculation ∧
      ¬linearResponseCalculationCompleted
        weakSetupWithoutCalculation := by
  norm_num [weakLinearResponseSetupAvailable,
    linearResponseCalculationCompleted, weakSetupWithoutCalculation]

theorem exact_ensemble_response_does_not_supply_operational_observation :
    exactEnsembleResponseAvailable
        ensembleWithoutOperationalObservation ∧
      ¬ensembleResponseIdentifiedWithObservation
        ensembleWithoutOperationalObservation := by
  norm_num [exactEnsembleResponseAvailable,
    ensembleResponseIdentifiedWithObservation,
    ensembleWithoutOperationalObservation]

theorem
    macroscopic_identification_does_not_supply_continuous_particular_observation :
    macroscopicObservableAvailable
        identifiedWithoutContinuousObservation ∧
      exactEnsembleResponseAvailable
          identifiedWithoutContinuousObservation ∧
        ensembleResponseIdentifiedWithObservation
            identifiedWithoutContinuousObservation ∧
          ¬continuousParticularObservationAvailable
            identifiedWithoutContinuousObservation := by
  norm_num [macroscopicObservableAvailable,
    exactEnsembleResponseAvailable,
    ensembleResponseIdentifiedWithObservation,
    continuousParticularObservationAvailable,
    identifiedWithoutContinuousObservation]

theorem canonical_equilibrium_does_not_identify_static_and_isothermal_values :
    canonicalEquilibriumAvailable canonicalWithDistinctStaticValues ∧
      StaticCanonicalResponse.isolatedStaticAdmittance canonicalWithDistinctStaticValues ≠
        StaticCanonicalResponse.isothermalAdmittance canonicalWithDistinctStaticValues := by
  letI : MeasureTheory.IsFiniteMeasure canonicalWithDistinctStaticValues.canonicalPairMeasure := by
    change MeasureTheory.IsFiniteMeasure
      ((MeasureTheory.Measure.count.prod MeasureTheory.Measure.count) : MeasureTheory.Measure (Fin 2 × Fin 2))
    infer_instance
  refine ⟨⟨ThermalTransitionSpectrum.Countermodels.degenerate_ensemble_is_normalized.1,
    by change (0 : Real) < 1; norm_num, by infer_instance, measurable_of_finite _,
    MeasureTheory.Integrable.of_finite, MeasureTheory.Integrable.of_finite,
    MeasureTheory.Integrable.of_finite, MeasureTheory.Integrable.of_finite⟩, ?_⟩
  have values := ThermalTransitionSpectrum.Countermodels.static_invariant_state_pair_integrals_are_computed
  have mean := ThermalTransitionSpectrum.Countermodels.centered_invariant_operator_has_nonzero_static_fluctuation.1
  change StaticCanonicalResponse.isolatedStaticAdmittance
      ThermalTransitionSpectrum.Countermodels.staticInvariantFamily ≠
    StaticCanonicalResponse.isothermalAdmittance
      ThermalTransitionSpectrum.Countermodels.staticInvariantFamily
  rw [isolatedStaticAdmittance, isothermalAdmittance, values.2.2, values.2.1]
  change (1 : Complex) - 1 * 1 ≠ 1 - 1 *
    (ThermalTransitionSpectrum.Countermodels.degenerateEnsemble.operatorMean
        ThermalTransitionSpectrum.Countermodels.pauliZ *
      ThermalTransitionSpectrum.Countermodels.degenerateEnsemble.operatorMean
        ThermalTransitionSpectrum.Countermodels.pauliZ)
  rw [mean]
  norm_num
  change (0 : Complex) ≠ (1 : Complex)
  exact zero_ne_one

theorem no_zero_gap_atom_does_not_mean_zero_static_admittance :
    ThermalTransitionSpectrum.Countermodels.twoLevelSelfSlice.NonvacuousSelfAt (Real.log 2) ∧
      ThermalTransitionSpectrum.Countermodels.twoFrequencyFamily.canonicalForwardBand {0} = 0 ∧
      StaticCanonicalResponse.isolatedStaticAdmittance
        ThermalTransitionSpectrum.Countermodels.twoFrequencyFamily ≠ 0 := by
  have values := ThermalTransitionSpectrum.Countermodels.off_diagonal_canonical_static_response_is_not_a_zero_gap_atom
  refine ⟨ThermalTransitionSpectrum.Countermodels.actual_two_level_self_noise_is_nonvacuous,
    values.2.1, ?_⟩
  rw [StaticCanonicalResponse.isolatedStaticAdmittance, values.1, values.2.2, mul_zero, sub_zero]
  apply Complex.ofReal_ne_zero.mpr
  exact div_ne_zero (by norm_num)
    (mul_ne_zero (by norm_num) (ne_of_gt (Real.log_pos (by norm_num))))

theorem kernel_limit_calculation_does_not_by_itself_establish_classical_recovery :
    zeroPlanckConstantLimitSelected
        kernelLimitWithoutClassicalRecovery ∧
      quantumKernelClassicalLimitCalculated
          kernelLimitWithoutClassicalRecovery ∧
        ¬classicalCorrelationRecovered
          kernelLimitWithoutClassicalRecovery := by
  norm_num [zeroPlanckConstantLimitSelected,
    quantumKernelClassicalLimitCalculated,
    classicalCorrelationRecovered, kernelLimitWithoutClassicalRecovery]

theorem exact_abstract_formula_does_not_justify_transport_equation :
    exactAbstractFormulaAvailable
        exactFormulaWithoutTransportJustification ∧
      ¬transportEquationJustified
        exactFormulaWithoutTransportJustification := by
  norm_num [exactAbstractFormulaAvailable,
    transportEquationJustified,
    exactFormulaWithoutTransportJustification]

/-- Two physically distinct selected frequencies with a value-level FDT predictor. -/
structure ReducedFrequencyRelationReadout where
  selectedFrequency : Nat
  frequencyValueAt : Nat -> Real
  selectedFrequencySector : Nat -> Prop
  conductivityValueAt : Nat -> Real
  currentCorrelationValueAt : Nat -> Real
  correlationPredictedFromConductivityAt : Nat -> Real -> Real

def twoDistinctFrequenciesInSelectedSector
    (readout : ReducedFrequencyRelationReadout) : Prop :=
  readout.frequencyValueAt 0 ≠ readout.frequencyValueAt 1 ∧
    readout.selectedFrequencySector 0 ∧
      readout.selectedFrequencySector 1

def correlationRelationAtSelectedFrequency
    (readout : ReducedFrequencyRelationReadout) : Prop :=
  readout.currentCorrelationValueAt readout.selectedFrequency =
    readout.correlationPredictedFromConductivityAt readout.selectedFrequency
      (readout.conductivityValueAt readout.selectedFrequency)

def correlationRelationAcrossSelectedSector
    (readout : ReducedFrequencyRelationReadout) : Prop :=
  ∀ frequency,
    readout.selectedFrequencySector frequency ->
      readout.currentCorrelationValueAt frequency =
        readout.correlationPredictedFromConductivityAt frequency
          (readout.conductivityValueAt frequency)

def relationWithoutFrequencyScope : ReducedFrequencyRelationReadout where
  selectedFrequency := 0
  frequencyValueAt := fun frequency => if frequency = 1 then 2 else 1
  selectedFrequencySector := fun frequency =>
    frequency = 0 ∨ frequency = 1
  conductivityValueAt := fun frequency => if frequency = 1 then 2 else 1
  currentCorrelationValueAt := fun frequency => if frequency = 1 then 0 else 1
  correlationPredictedFromConductivityAt := fun _ value => value

theorem relation_at_one_frequency_does_not_establish_the_full_sector :
    twoDistinctFrequenciesInSelectedSector relationWithoutFrequencyScope ∧
      correlationRelationAtSelectedFrequency relationWithoutFrequencyScope ∧
        ¬correlationRelationAcrossSelectedSector
          relationWithoutFrequencyScope := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [twoDistinctFrequenciesInSelectedSector,
      relationWithoutFrequencyScope]
  · norm_num [correlationRelationAtSelectedFrequency,
      relationWithoutFrequencyScope]
  · intro sectorRelation
    have atOne := sectorRelation 1 (Or.inr rfl)
    norm_num [relationWithoutFrequencyScope] at atOne

/-- A scalar specialization of Kubo's ordered trace and its spectrum transforms. -/
structure ReducedCurrentCorrelationFormulaReadout where
  equilibriumDensityTraceWeight : Real
  rightCurrentAtZero : Real
  leftCurrentAt : Real -> Real
  currentCorrelationTimeValueAt : Real -> Real
  symmetricCurrentSpectrumValue : Real
  antisymmetricCurrentSpectrumDividedByIValue : Real
  cosineTransformValue : Real
  sineTransformValue : Real

def namedSymmetrizedCurrentSpectrumAvailable
    (readout : ReducedCurrentCorrelationFormulaReadout) : Prop :=
  0 < readout.equilibriumDensityTraceWeight ∧
    readout.rightCurrentAtZero ≠ 0 ∧
      0 < readout.symmetricCurrentSpectrumValue

def orderedCurrentCorrelationTraceFormula
    (readout : ReducedCurrentCorrelationFormulaReadout) : Prop :=
  ∀ time,
    readout.currentCorrelationTimeValueAt time =
      readout.equilibriumDensityTraceWeight * readout.rightCurrentAtZero *
        readout.leftCurrentAt time

def currentCorrelationSpectrumTransformFormula
    (readout : ReducedCurrentCorrelationFormulaReadout) : Prop :=
  Real.pi * readout.symmetricCurrentSpectrumValue =
      readout.cosineTransformValue ∧
    Real.pi * readout.antisymmetricCurrentSpectrumDividedByIValue =
      -readout.sineTransformValue

def spectrumWithoutCurrentTraceFormula :
    ReducedCurrentCorrelationFormulaReadout where
  equilibriumDensityTraceWeight := 1
  rightCurrentAtZero := 1
  leftCurrentAt := fun _ => 1
  currentCorrelationTimeValueAt := fun _ => 0
  symmetricCurrentSpectrumValue := 1
  antisymmetricCurrentSpectrumDividedByIValue := 0
  cosineTransformValue := 0
  sineTransformValue := 0

theorem named_current_spectrum_does_not_supply_current_trace_formula :
    namedSymmetrizedCurrentSpectrumAvailable
        spectrumWithoutCurrentTraceFormula ∧
      ¬orderedCurrentCorrelationTraceFormula
        spectrumWithoutCurrentTraceFormula := by
  constructor
  · norm_num [namedSymmetrizedCurrentSpectrumAvailable,
      spectrumWithoutCurrentTraceFormula]
  · intro traceFormula
    have atZero := traceFormula 0
    norm_num [spectrumWithoutCurrentTraceFormula] at atZero

def traceWithoutSpectrumTransformFormula :
    ReducedCurrentCorrelationFormulaReadout where
  equilibriumDensityTraceWeight := 1
  rightCurrentAtZero := 1
  leftCurrentAt := fun _ => 1
  currentCorrelationTimeValueAt := fun _ => 1
  symmetricCurrentSpectrumValue := 0
  antisymmetricCurrentSpectrumDividedByIValue := 0
  cosineTransformValue := 1
  sineTransformValue := 0

theorem current_trace_does_not_supply_spectrum_transform_formula :
    orderedCurrentCorrelationTraceFormula
        traceWithoutSpectrumTransformFormula ∧
      ¬currentCorrelationSpectrumTransformFormula
        traceWithoutSpectrumTransformFormula := by
  constructor
  · intro time
    norm_num [traceWithoutSpectrumTransformFormula]
  · intro transformFormula
    norm_num [currentCorrelationSpectrumTransformFormula,
      traceWithoutSpectrumTransformFormula] at transformFormula

/-- A value-level tensor readout for Kubo's oscillator factor and Theorem 5. -/
structure ReducedTheoremFiveReadout where
  inverseTemperature : Real
  reducedPlanckConstant : Real
  frequencyValueAt : Nat -> Real
  selectedFrequencySector : Nat -> Prop
  typedCorrelationValueAt : Nat -> Real
  typedPredictionValueAt : Nat -> Real
  symmetricRealConductivityValueAt : Nat -> Real
  antisymmetricImaginaryConductivityValueAt : Nat -> Real
  symmetricCurrentSpectrumValueAt : Nat -> Real
  antisymmetricCurrentSpectrumDividedByIValueAt : Nat -> Real

noncomputable def reducedQuantumOscillatorEnergyAt
    (readout : ReducedTheoremFiveReadout) (frequency : Nat) : Real :=
  let hbarOmega :=
    readout.reducedPlanckConstant * readout.frequencyValueAt frequency
  let betaHbarOmegaOverTwo :=
    readout.inverseTemperature * hbarOmega / 2
  if hbarOmega = 0 then
    1 / readout.inverseTemperature
  else
    hbarOmega / 2 *
      (Real.cosh betaHbarOmegaOverTwo /
        Real.sinh betaHbarOmegaOverTwo)

def typedCorrelationPredictionAcrossSelectedSector
    (readout : ReducedTheoremFiveReadout) : Prop :=
  0 < readout.inverseTemperature ∧
    readout.frequencyValueAt 0 ≠ readout.frequencyValueAt 1 ∧
      readout.selectedFrequencySector 0 ∧
        readout.selectedFrequencySector 1 ∧
          ∀ frequency,
            readout.selectedFrequencySector frequency ->
              readout.typedCorrelationValueAt frequency =
                readout.typedPredictionValueAt frequency

def theoremFiveTensorFormulaAcrossSelectedSector
    (readout : ReducedTheoremFiveReadout) : Prop :=
  0 < readout.inverseTemperature ∧
    ∀ frequency,
      readout.selectedFrequencySector frequency ->
        reducedQuantumOscillatorEnergyAt readout frequency *
            readout.symmetricRealConductivityValueAt frequency =
          Real.pi * readout.symmetricCurrentSpectrumValueAt frequency ∧
          reducedQuantumOscillatorEnergyAt readout frequency *
              readout.antisymmetricImaginaryConductivityValueAt frequency =
            Real.pi *
              readout.antisymmetricCurrentSpectrumDividedByIValueAt frequency

noncomputable def typedRelationWithoutTheoremFiveFormula :
    ReducedTheoremFiveReadout where
  inverseTemperature := 1
  reducedPlanckConstant := 0
  frequencyValueAt := fun frequency => if frequency = 1 then 1 else -1
  selectedFrequencySector := fun frequency =>
    frequency = 0 ∨ frequency = 1
  typedCorrelationValueAt := fun _ => 0
  typedPredictionValueAt := fun _ => 0
  symmetricRealConductivityValueAt := fun _ => 0
  antisymmetricImaginaryConductivityValueAt := fun _ => 0
  symmetricCurrentSpectrumValueAt := fun _ => 1
  antisymmetricCurrentSpectrumDividedByIValueAt := fun _ => 0

theorem typed_correlation_prediction_does_not_supply_theorem_five_formula :
    typedCorrelationPredictionAcrossSelectedSector
        typedRelationWithoutTheoremFiveFormula ∧
      ¬theoremFiveTensorFormulaAcrossSelectedSector
        typedRelationWithoutTheoremFiveFormula := by
  constructor
  · norm_num [typedCorrelationPredictionAcrossSelectedSector,
      typedRelationWithoutTheoremFiveFormula]
  · intro formulas
    have atZero := formulas.2 0 (Or.inl rfl)
    norm_num [theoremFiveTensorFormulaAcrossSelectedSector,
      reducedQuantumOscillatorEnergyAt,
      typedRelationWithoutTheoremFiveFormula] at atZero
    exact (ne_of_gt Real.pi_pos) atZero.symm

theorem a_full_frequency_rule_does_not_transfer_unchanged_to_one_band :
    fullFrequencySumRuleAvailable fullRuleWithModifiedBand ∧
      ¬unchangedRuleHoldsInProjectedBand
        fullRuleWithModifiedBand := by
  norm_num [fullFrequencySumRuleAvailable,
    unchangedRuleHoldsInProjectedBand, fullRuleWithModifiedBand]

theorem the_simple_einstein_relation_does_not_supply_the_interacting_relation :
    simpleEinsteinRelationAvailable simpleWithoutInteractingRelation ∧
      ¬interactingEinsteinRelationAvailable
        simpleWithoutInteractingRelation := by
  norm_num [simpleEinsteinRelationAvailable,
    interactingEinsteinRelationAvailable,
    simpleWithoutInteractingRelation]

/--
A field-insensitive admittance can obey field-reversed reciprocity while its
real part still fails the `ω ↦ -ω` equation.
-/
def fieldReciprocityWithoutFrequencyParity :
    ReciprocityFormulaData Unit Unit Bool Bool where
  reverseFrequency := Bool.not
  reverseField := Bool.not
  timeReversalSign := fun _ => 1
  realAdmittancePartAt :=
    fun _ _ _ frequency _ => if frequency then 3 else 1
  imaginaryAdmittancePartAt := fun _ _ _ _ _ => 0

theorem field_reciprocity_does_not_supply_frequency_parity :
    fieldReciprocityWithoutFrequencyParity.HasFieldReversedReciprocityAt () ∧
      ¬fieldReciprocityWithoutFrequencyParity.HasFrequencyParityAt () := by
  constructor
  · intro left right frequency field
    cases left
    cases right
    cases frequency <;> cases field <;>
      norm_num [fieldReciprocityWithoutFrequencyParity]
  · intro frequencyParity
    have atFalse := (frequencyParity () () false false).1
    norm_num [fieldReciprocityWithoutFrequencyParity] at atFalse

end Countermodels

end ResponseFramework

namespace SectionFourSpectralReading

open ThermalTransitionSpectrum
open ThermalTransitionSpectrum.TransitionSlice
open ThermalTransitionSpectrum.Countermodels

/-- For a self-correlation, changing the Fourier sign exchanges the two
ordered line weights. The last integral printed in (4.14) has the opposite
sign to (4.7) and the immediately preceding calculation. Keeping its thermal
prefactor while exchanging only that line weight is a distinct reading. -/
def LiteralMixedSignSelfReading (slice : TransitionSlice) (gap : Real) : Prop :=
  slice.relaxationSpectrum gap =
    ((1 - (Real.exp (-slice.ensemble.inverseTemperature * gap) : Complex)) /
      (gap : Complex)) * slice.backwardSpectrum

/-- This finite spectral control does not presume an ordinary integrable
Fourier transform of an undamped finite system. It compares line coefficients
under the two energy selections and does not diagnose the author's intent. -/
theorem canonical_self_spectrum_rejects_the_literal_mixed_sign_reading :
    twoLevelSelfSlice.NonvacuousSelfAt (Real.log 2) ∧
      ¬LiteralMixedSignSelfReading twoLevelSelfSlice (Real.log 2) := by
  refine ⟨actual_two_level_self_noise_is_nonvacuous, ?_⟩
  intro mixed
  have consistent := twoLevelSelfSlice.relaxation_spectrum_from_ordered_weight
    (Real.log 2) two_level_transition_is_thermal.2.2.1
  have gapNonzero : Real.log (2 : Real) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have numerator := thermal_denominator_nonzero (show (0 : Real) < 1 by norm_num) gapNonzero
  have numeratorComplex : (1 - (Real.exp (-(1 : Real) * Real.log 2) : Complex)) ≠ 0 := by
    exact_mod_cast numerator
  have gapComplex : (Real.log 2 : Complex) ≠ 0 := by exact_mod_cast gapNonzero
  have weights := mul_left_cancel₀ (div_ne_zero numeratorComplex gapComplex)
    (consistent.symm.trans mixed)
  rw [two_level_ordered_and_symmetrized_spectra.1,
    two_level_ordered_and_symmetrized_spectra.2.1] at weights
  have realWeights := congrArg Complex.re weights
  norm_num at realWeights

end SectionFourSpectralReading

end PhysicsLogic.Papers.Kubo1957

/-!
Kubo (1957), pp. 576-577, (3.15)-(3.17), (3.21)-(3.22): for finite diagonal
observables, the isothermal coefficient is the derivative of actual normalized
populations. The isolated coefficient removes their invariant contribution.
This finite commuting specialization does not construct a thermal reservoir or
replace the paper's noncommuting operator and continuum response arguments.
-/

namespace PhysicsLogic.Papers.Kubo1957.FiniteCanonicalPreparation

open PhysicsLogic.Framework
open ThermalTransitionSpectrum
open MeasureTheory
open scoped BigOperators
noncomputable section

variable {State : Type} [Fintype State] [Nonempty State] [DecidableEq State]

def family (data : FiniteCanonicalData State) (coupling observable : State → Real) :
    SpectralFamily (State × State) :=
  CanonicalOperatorCorrelation.Finite.family data.energy data.beta
    (Matrix.diagonal (fun state => (coupling state : Complex)))
    (Matrix.diagonal (fun state => (observable state : Complex)))

omit [Nonempty State] [DecidableEq State] in
theorem the_energy_basis_density_is_the_same_canonical_probability
    (data : FiniteCanonicalData State) (state : State) :
    (CanonicalOperatorCorrelation.Finite.ensemble data.energy data.beta).density state =
      data.probability state := by
  change Real.exp (-data.beta * data.energy state) /
    (∫ point : State, Real.exp (-data.beta * data.energy point) ∂(@Measure.count State ⊤)) = _
  rw [integral_count]
  rfl

theorem the_diagonal_operator_mean_is_the_actual_population_mean
    (data : FiniteCanonicalData State) (observable : State → Real) :
    (CanonicalOperatorCorrelation.Finite.ensemble data.energy data.beta).operatorMean
      (Matrix.diagonal (fun state => (observable state : Complex))) = (data.mean observable : Complex) := by
  change (∫ state : State, ((CanonicalOperatorCorrelation.Finite.ensemble data.energy data.beta).density state : Complex) *
    Matrix.diagonal (fun point => (observable point : Complex)) state state ∂(@Measure.count State ⊤)) = _
  rw [integral_count]
  simp only [Matrix.diagonal_apply_eq, the_energy_basis_density_is_the_same_canonical_probability,
    FiniteCanonicalData.mean, Complex.ofReal_sum, Complex.ofReal_mul]

theorem diagonal_response_pairs_retain_only_same_state_population_weights
    (data : FiniteCanonicalData State) (coupling observable : State → Real) (initial final : State) :
    (family data coupling observable).canonicalResponsePairIntegrand (initial, final) =
      if initial = final then
        (data.beta : Complex) * (data.probability initial * (coupling initial * observable initial) : Real) else 0 := by
  classical
  by_cases same : initial = final
  · subst final
    simp [SpectralFamily.canonicalResponsePairIntegrand, SpectralFamily.canonicalForwardIntegrand,
      SpectralFamily.pairEnergyGap, family, CanonicalOperatorCorrelation.Finite.family,
      canonical_thermal_kernel_at_zero, the_energy_basis_density_is_the_same_canonical_probability]
  · simp [SpectralFamily.canonicalResponsePairIntegrand, SpectralFamily.canonicalForwardIntegrand,
      family, CanonicalOperatorCorrelation.Finite.family, same, Ne.symm same]

theorem diagonal_invariant_pairs_retain_the_same_population_weights
    (data : FiniteCanonicalData State) (coupling observable : State → Real) (initial final : State) :
    (family data coupling observable).invariantPairIntegrand (initial, final) =
      if initial = final then
        (data.probability initial * (coupling initial * observable initial) : Real) else 0 := by
  classical
  by_cases same : initial = final
  · subst final
    simp [SpectralFamily.invariantPairIntegrand, TransitionSlice.invariantPart,
      family, CanonicalOperatorCorrelation.Finite.family,
      the_energy_basis_density_is_the_same_canonical_probability]
  · simp [SpectralFamily.invariantPairIntegrand, TransitionSlice.invariantPart,
      family, CanonicalOperatorCorrelation.Finite.family, same, Ne.symm same]

theorem the_diagonal_canonical_band_is_beta_times_the_actual_cross_moment
    (data : FiniteCanonicalData State) (coupling observable : State → Real) :
    (family data coupling observable).canonicalResponseBand Set.univ =
      (data.beta * data.mean (fun state => coupling state * observable state) : Real) := by
  simp only [SpectralFamily.canonicalResponseBand, Set.preimage_univ, Measure.restrict_univ]
  rw [show family data coupling observable = CanonicalOperatorCorrelation.Finite.family data.energy data.beta
    (Matrix.diagonal (fun state => (coupling state : Complex)))
    (Matrix.diagonal (fun state => (observable state : Complex))) from rfl,
    CanonicalOperatorCorrelation.Finite.finite_pair_integrals_are_the_actual_double_sums]
  change (∑ initial : State, ∑ final : State, (family data coupling observable).canonicalResponsePairIntegrand (initial, final)) = _
  simp_rw [diagonal_response_pairs_retain_only_same_state_population_weights]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
  rfl

theorem the_diagonal_invariant_weight_is_the_actual_cross_moment
    (data : FiniteCanonicalData State) (coupling observable : State → Real) :
    (family data coupling observable).invariantCorrelationWeight =
      (data.mean (fun state => coupling state * observable state) : Complex) := by
  unfold SpectralFamily.invariantCorrelationWeight
  rw [show family data coupling observable = CanonicalOperatorCorrelation.Finite.family data.energy data.beta
    (Matrix.diagonal (fun state => (coupling state : Complex)))
    (Matrix.diagonal (fun state => (observable state : Complex))) from rfl,
    CanonicalOperatorCorrelation.Finite.finite_pair_integrals_are_the_actual_double_sums]
  change (∑ initial : State, ∑ final : State, (family data coupling observable).invariantPairIntegrand (initial, final)) = _
  simp_rw [diagonal_invariant_pairs_retain_the_same_population_weights]
  simp only [apply_ite, Complex.ofReal_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Complex.ofReal_sum]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem a_positive_temperature_finite_preparation_is_admissible
    (data : FiniteCanonicalData State) (coupling observable : State → Real)
    (temperature : 0 < data.beta) :
    StaticCanonicalResponse.Admissible (family data coupling observable) := by
  letI : MeasurableSpace State := ⊤
  refine ⟨CanonicalOperatorCorrelation.Finite.the_finite_partition_is_positive data.energy data.beta,
    temperature, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp [family, CanonicalOperatorCorrelation.Finite.family,
    CanonicalOperatorCorrelation.Finite.ensemble, SpectralFamily.canonicalPairMeasure]
  all_goals first | exact Integrable.of_finite | exact measurable_of_countable _ | infer_instance

theorem diagonal_isolated_static_response_vanishes_without_changing_populations
    (data : FiniteCanonicalData State) (coupling observable : State → Real) :
    StaticCanonicalResponse.isolatedStaticAdmittance (family data coupling observable) = 0 := by
  rw [StaticCanonicalResponse.isolatedStaticAdmittance,
    the_diagonal_canonical_band_is_beta_times_the_actual_cross_moment,
    the_diagonal_invariant_weight_is_the_actual_cross_moment]
  change ((data.beta * data.mean (fun state => coupling state * observable state) : Real) : Complex) -
    (data.beta : Complex) * (data.mean (fun state => coupling state * observable state) : Complex) = 0
  push_cast
  ring

theorem diagonal_isothermal_response_is_the_actual_canonical_covariance
    (data : FiniteCanonicalData State) (coupling observable : State → Real) :
    StaticCanonicalResponse.isothermalAdmittance (family data coupling observable) =
      (data.beta * data.covariance coupling observable : Real) := by
  rw [StaticCanonicalResponse.isothermalAdmittance,
    the_diagonal_canonical_band_is_beta_times_the_actual_cross_moment]
  change ((data.beta * data.mean (fun state => coupling state * observable state) : Real) : Complex) -
    (data.beta : Complex) *
      ((CanonicalOperatorCorrelation.Finite.ensemble data.energy data.beta).operatorMean
        (Matrix.diagonal (fun state => (coupling state : Complex))) *
      (CanonicalOperatorCorrelation.Finite.ensemble data.energy data.beta).operatorMean
        (Matrix.diagonal (fun state => (observable state : Complex)))) = _
  rw [the_diagonal_operator_mean_is_the_actual_population_mean,
    the_diagonal_operator_mean_is_the_actual_population_mean]
  simp only [FiniteCanonicalData.covariance]
  push_cast
  ring

theorem isothermal_admittance_is_the_actual_normalized_preparation_derivative
    (data : FiniteCanonicalData State) (coupling observable : State → Real)
    (temperature : 0 < data.beta) :
    StaticCanonicalResponse.Admissible (family data coupling observable) ∧
      data.NonvacuousFieldResponseAt coupling observable 0 ∧
      HasDerivAt (fun field => (data.withField coupling field).mean observable)
        (StaticCanonicalResponse.isothermalAdmittance (family data coupling observable)).re 0 ∧
      StaticCanonicalResponse.isolatedStaticAdmittance (family data coupling observable) = 0 := by
  refine ⟨a_positive_temperature_finite_preparation_is_admissible data coupling observable temperature,
    data.normalized_canonical_preparation_realizes_the_field_response coupling observable 0 temperature,
    ?_, diagonal_isolated_static_response_vanishes_without_changing_populations data coupling observable⟩
  rw [diagonal_isothermal_response_is_the_actual_canonical_covariance]
  exact data.zero_field_response_is_the_original_connected_correlation coupling observable

/-- The finite commuting specialization of (3.16), with a genuine approximation
regime. The radius depends on the ensemble and the selected observables; no
thermodynamic-limit uniformity or numerical cutoff is inferred. -/
theorem the_isothermal_coefficient_controls_a_local_preparation_prediction
    (data : FiniteCanonicalData State) (coupling observable : State → Real)
    (temperature : 0 < data.beta) (tolerance : Real) (positive : 0 < tolerance) :
    StaticCanonicalResponse.Admissible (family data coupling observable) ∧
      data.NonvacuousFieldResponseAt coupling observable 0 ∧
      ∃ radius : Real, 0 < radius ∧
        data.preparationApproximationContext.ControlledApproximation
          (fun field => data.mean observable + field *
            (StaticCanonicalResponse.isothermalAdmittance (family data coupling observable)).re)
          (fun field => (data.withField coupling field).mean observable)
          radius (fun field => |field| < radius) (tolerance * radius) := by
  have response := isothermal_admittance_is_the_actual_normalized_preparation_derivative
    data coupling observable temperature
  obtain ⟨radius, control⟩ := data.every_positive_tolerance_has_a_model_dependent_preparation_window
    coupling observable tolerance positive
  refine ⟨response.1, response.2.1, radius, control.1, ?_⟩
  rw [diagonal_isothermal_response_is_the_actual_canonical_covariance]
  exact data.a_preparation_window_controls_actual_predictions coupling observable radius tolerance
    temperature control

end
end PhysicsLogic.Papers.Kubo1957.FiniteCanonicalPreparation
