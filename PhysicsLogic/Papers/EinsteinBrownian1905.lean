import PhysicsLogic.Framework.RandomDisplacementDiffusion
import PhysicsLogic.Framework.ThermalDragBrownianTransport
import PhysicsLogic.Philosophy.Probability
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Formal Logic of Einstein's 1905 Brownian-Motion Paper

This module parses Einstein's argument from dilute suspended particles to
osmotic pressure, a drift-diffusion relation, a mesoscopic transition law,
Gaussian displacement statistics, and an experimental determination of the
molecular count.

Thermodynamic integrals, Stokes drag, the physical continuum reduction,
the independent-particle diffusion transfer, the point-source PDE solution,
and numerical evaluation remain explicit theorem hypotheses. Gaussian
moments, finite-step residual identities, interval probabilities, and finite
particle statistics are derived from actual functions and measures using
imported mathematics. The molecular-count proposal has a conditional
finite-readout realization with separate calibration and sampling-accuracy
inputs; neither a completed experiment nor a confidence guarantee is inferred.

Actual independent stationary increments derive convolution and the exact
finite-step second moment at selected mesh times. Finite-step and retained
continuum histories share a selected population and aligned initial positions,
not identical later laws. Density-error transfer remains conditional on
explicit integrability and error bounds. The exact finite-step moment supports
the proposed molecular-count inference without an exactly Gaussian displacement law;
this is a checked corollary, not a new source calculation or diffusion limit.

The source-sensitive thermal-drag adapter constructs its route in Einstein's
own dependency order: dilute molecular-statistical osmosis supplies the
pressure premise of stationary force balance, while the mesoscopic transition
law and point-source solution independently supply diffusion and spread. It
does not accept an established diffusion or transport endpoint as a premise.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EinsteinBrownian1905

open PhysicsLogic.Philosophy.Probability
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Philosophy.Probability
open PhysicsLogic.Framework

namespace GaussianDisplacement

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory

def varianceParameter (diffusion time : Real) : NNReal := Real.toNNReal (2 * diffusion * time)

def density (diffusion time position : Real) : Real :=
  1 / (Real.sqrt (4 * Real.pi * diffusion) * Real.sqrt time) *
    Real.exp (-(position ^ 2) / (4 * diffusion * time))

def observation (diffusion time : Real) : StochasticDisplacement.Observation Real 1 where
  law := gaussianReal 0 (varianceParameter diffusion time)
  displacement := fun position _axis => position

def observationFromDensity (frequency : Real -> Real) : StochasticDisplacement.Observation Real 1 where
  law := volume.withDensity (fun position => ENNReal.ofReal (frequency position))
  displacement := fun position _axis => position

theorem variance_parameter_retains_positive_diffusive_value (diffusion time : Real)
    (diffusionPositive : 0 < diffusion) (timePositive : 0 < time) :
    (varianceParameter diffusion time : Real) = 2 * diffusion * time /\
      0 < varianceParameter diffusion time := by
  have positive : 0 < 2 * diffusion * time := by positivity
  exact ⟨Real.coe_toNNReal _ positive.le, Real.toNNReal_pos.mpr positive⟩

theorem gaussian_pdf_is_printed_density (diffusion time : Real)
    (diffusionPositive : 0 < diffusion) (timePositive : 0 < time) (position : Real) :
    gaussianPDFReal 0 (varianceParameter diffusion time) position = density diffusion time position := by
  have variance := (variance_parameter_retains_positive_diffusive_value diffusion time diffusionPositive timePositive).1
  have normalization : 2 * Real.pi * (varianceParameter diffusion time : Real) =
      (4 * Real.pi * diffusion) * time := by rw [variance]; ring
  have exponent : 2 * (varianceParameter diffusion time : Real) = 4 * diffusion * time := by
    rw [variance]
    ring
  unfold gaussianPDFReal density
  rw [normalization, Real.sqrt_mul (by positivity : 0 <= 4 * Real.pi * diffusion), exponent]
  simp only [sub_zero, one_div]

theorem printed_density_is_positive (diffusion time : Real)
    (diffusionPositive : 0 < diffusion) (timePositive : 0 < time) (position : Real) :
    0 < density diffusion time position := by
  rw [← gaussian_pdf_is_printed_density diffusion time diffusionPositive timePositive]
  exact gaussianPDFReal_pos _ _ _
    (ne_of_gt (variance_parameter_retains_positive_diffusive_value diffusion time diffusionPositive timePositive).2)

theorem printed_density_is_integrable_and_normalized (diffusion time : Real)
    (diffusionPositive : 0 < diffusion) (timePositive : 0 < time) :
    Integrable (density diffusion time) volume /\ (∫ position, density diffusion time position) = 1 := by
  have same : density diffusion time = gaussianPDFReal 0 (varianceParameter diffusion time) :=
    funext fun position => (gaussian_pdf_is_printed_density diffusion time diffusionPositive timePositive position).symm
  rw [same]
  exact ⟨integrable_gaussianPDFReal _ _, integral_gaussianPDFReal_eq_one _
    (ne_of_gt (variance_parameter_retains_positive_diffusive_value diffusion time diffusionPositive timePositive).2)⟩

theorem gaussian_observation_is_physical (diffusion time : Real) :
    (observation diffusion time).PhysicalAt := by
  change IsProbabilityMeasure (gaussianReal 0 (varianceParameter diffusion time)) /\
    ∀ _axis : Fin 1, MemLp (fun position : Real => position) 2 (gaussianReal 0 (varianceParameter diffusion time))
  exact ⟨inferInstance, fun _ => memLp_id_gaussianReal 2⟩

theorem gaussian_observation_has_actual_second_moment (diffusion time : Real)
    (diffusionPositive : 0 < diffusion) (timePositive : 0 < time) :
    (observation diffusion time).meanSquare = 2 * diffusion * time := by
  have secondMoment : (∫ position : Real, position ^ 2 ∂gaussianReal 0 (varianceParameter diffusion time)) =
      (varianceParameter diffusion time : Real) := by
    have variance := variance_fun_id_gaussianReal (μ := 0) (v := varianceParameter diffusion time)
    rw [variance_eq_integral measurable_id'.aemeasurable] at variance
    simpa only [integral_id_gaussianReal, sub_zero] using variance
  simpa only [StochasticDisplacement.Observation.meanSquare, observation,
    StochasticDisplacement.squaredLength, Fin.sum_univ_one,
    (variance_parameter_retains_positive_diffusive_value diffusion time diffusionPositive timePositive).1] using secondMoment

theorem gaussian_observation_has_actual_rms (diffusion time : Real)
    (diffusionPositive : 0 < diffusion) (timePositive : 0 < time) :
    (observation diffusion time).rms = Real.sqrt (2 * diffusion * time) := by
  unfold StochasticDisplacement.Observation.rms
  rw [gaussian_observation_has_actual_second_moment diffusion time diffusionPositive timePositive]

theorem gaussian_observation_realizes_nonvacuous_spreading (diffusion time : Real)
    (diffusionPositive : 0 < diffusion) (timePositive : 0 < time) :
    (observation diffusion time).NonvacuousSpreadingAt := by
  apply StochasticDisplacement.Observation.physical_positive_moment_realizes_nonvacuous_spreading
    _ (gaussian_observation_is_physical diffusion time)
  rw [gaussian_observation_has_actual_second_moment diffusion time diffusionPositive timePositive]
  positivity

theorem gaussian_observation_has_zero_mean_vector (diffusion time : Real) :
    (observation diffusion time).meanVector = 0 := by
  funext axis
  change (∫ position : Real, position ∂gaussianReal 0 (varianceParameter diffusion time)) = 0
  exact integral_id_gaussianReal

theorem gaussian_observation_has_actual_positive_dispersion (diffusion time : Real)
    (diffusionPositive : 0 < diffusion) (timePositive : 0 < time) :
    (observation diffusion time).PositiveDispersionAt := by
  refine ⟨gaussian_observation_is_physical diffusion time, ?_⟩
  rw [StochasticDisplacement.Observation.zero_mean_identifies_raw_and_centered_second_moments
    _ (gaussian_observation_has_zero_mean_vector diffusion time),
    gaussian_observation_has_actual_second_moment diffusion time diffusionPositive timePositive]
  positivity

theorem positive_density_does_not_give_positive_singleton_probability (diffusion time : Real)
    (diffusionPositive : 0 < diffusion) (timePositive : 0 < time) (position : Real) :
    0 < density diffusion time position /\ (observation diffusion time).law {position} = 0 := by
  letI : NoAtoms (gaussianReal 0 (varianceParameter diffusion time)) :=
    noAtoms_gaussianReal (ne_of_gt
      (variance_parameter_retains_positive_diffusive_value diffusion time diffusionPositive timePositive).2)
  refine ⟨printed_density_is_positive diffusion time diffusionPositive timePositive position, ?_⟩
  change (gaussianReal 0 (varianceParameter diffusion time)) {position} = 0
  exact measure_singleton position

/-- The point-source initial law is Dirac. Substituting zero time into the
totalized positive-time density expression instead gives the zero measure. -/
theorem zero_time_point_source_is_not_the_positive_time_density (diffusion : Real) :
    (observation diffusion 0).law = Measure.dirac 0 /\
      (observationFromDensity (density diffusion 0)).law = 0 := by
  simp [observation, varianceParameter, gaussianReal_zero_var, observationFromDensity, density]

theorem printed_frequency_identifies_the_actual_probability_law
    (frequency : Real -> Real) (diffusion time : Real)
    (diffusionPositive : 0 < diffusion) (timePositive : 0 < time)
    (formula : ∀ position, frequency position = density diffusion time position) :
    observationFromDensity frequency = observation diffusion time := by
  have frequencyEquality : frequency = gaussianPDFReal 0 (varianceParameter diffusion time) :=
    funext fun position => (formula position).trans
      (gaussian_pdf_is_printed_density diffusion time diffusionPositive timePositive position).symm
  have varianceNonzero :=
    ne_of_gt (variance_parameter_retains_positive_diffusive_value diffusion time diffusionPositive timePositive).2
  unfold observationFromDensity observation
  rw [frequencyEquality, gaussianReal_of_var_ne_zero _ varianceNonzero]
  rfl

/-- A finite-resolution displacement outcome. Its endpoints are data;
nonemptiness and separation from another outcome are separate conditions. -/
structure DisplacementBin where
  lower : Real
  upper : Real

def DisplacementBin.region (bin : DisplacementBin) : Set Real := Set.Ioo bin.lower bin.upper

def DisplacementBin.NonemptyAt (bin : DisplacementBin) : Prop := bin.lower < bin.upper

theorem displacement_bin_is_measurable (bin : DisplacementBin) : MeasurableSet bin.region :=
  measurableSet_Ioo

theorem nonempty_displacement_bin_has_positive_gaussian_probability
    (diffusion time : Real) (diffusionPositive : 0 < diffusion) (timePositive : 0 < time)
    (bin : DisplacementBin) (nonemptyBin : bin.NonemptyAt) :
    0 < (observation diffusion time).law bin.region := by
  have varianceNonzero := ne_of_gt
    (variance_parameter_retains_positive_diffusive_value diffusion time diffusionPositive timePositive).2
  have volumePositive : 0 < volume bin.region := by
    rw [DisplacementBin.region, Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr nonemptyBin
  apply pos_iff_ne_zero.mpr
  intro zero
  exact (ne_of_gt volumePositive) (gaussianReal_absolutelyContinuous' 0 varianceNonzero zero)

theorem bounded_displacement_bin_has_probability_less_than_one
    (diffusion time : Real) (diffusionPositive : 0 < diffusion) (timePositive : 0 < time)
    (bin : DisplacementBin) : (observation diffusion time).law bin.region < 1 := by
  let outside : DisplacementBin := ⟨bin.upper, bin.upper + 1⟩
  have outsidePositive := nonempty_displacement_bin_has_positive_gaussian_probability
    diffusion time diffusionPositive timePositive outside (by dsimp [outside, DisplacementBin.NonemptyAt]; linarith)
  have outsideSubset : outside.region ⊆ bin.regionᶜ := by
    intro position outsideMem insideMem
    exact (not_lt_of_ge outsideMem.1.le) insideMem.2
  change gaussianReal 0 (varianceParameter diffusion time) bin.region < 1
  by_contra notLess
  have bounded : gaussianReal 0 (varianceParameter diffusion time) bin.region <= 1 := by
    simpa using (measure_mono (μ := gaussianReal 0 (varianceParameter diffusion time))
      (Set.subset_univ bin.region))
  have full : gaussianReal 0 (varianceParameter diffusion time) bin.region = 1 :=
    le_antisymm bounded (le_of_not_gt notLess)
  have emptyComplement := (prob_compl_eq_zero_iff (displacement_bin_is_measurable bin)).mpr full
  have impossible := measure_mono (μ := gaussianReal 0 (varianceParameter diffusion time)) outsideSubset
  rw [emptyComplement] at impossible
  exact (not_le_of_gt outsidePositive) impossible

theorem disjoint_nonempty_bins_are_distinct (first second : DisplacementBin)
    (firstNonempty : first.NonemptyAt) (separated : Disjoint first.region second.region) :
    first ≠ second := by
  intro same
  have midpoint : (first.lower + first.upper) / 2 ∈ first.region := by
    constructor <;> dsimp [DisplacementBin.NonemptyAt] at firstNonempty <;> linarith
  exact Set.disjoint_left.mp separated midpoint (same ▸ midpoint)

end

end GaussianDisplacement

universe u

/-- The selected mesoscopic resolution and observation window. The lower
time floor records the source's "not too small" requirement; it does not
derive probabilistic independence. No numerical separation ratio is supplied
by the original paper. -/
structure MesoscopicClock where
  decorrelationFloor : Real
  stepDuration : Real
  observationDuration : Real
  relativeStepBound : Real
  observationSteps : Nat

namespace MesoscopicClock

def AdmissibleAt (clock : MesoscopicClock) : Prop :=
  0 < clock.decorrelationFloor /\ clock.decorrelationFloor <= clock.stepDuration /\
    0 < clock.relativeStepBound /\ clock.relativeStepBound < 1 /\
    0 < clock.observationDuration /\
    clock.stepDuration <= clock.relativeStepBound * clock.observationDuration /\
    clock.observationDuration = (clock.observationSteps : Real) * clock.stepDuration

theorem admissible_clock_has_positive_step (clock : MesoscopicClock)
    (admissible : clock.AdmissibleAt) : 0 < clock.stepDuration :=
  lt_of_lt_of_le admissible.1 admissible.2.1

theorem admissible_clock_separates_step_and_observation (clock : MesoscopicClock)
    (admissible : clock.AdmissibleAt) : clock.stepDuration < clock.observationDuration := by
  have gapPositive : 0 < 1 - clock.relativeStepBound := sub_pos.mpr admissible.2.2.2.1
  have observationPositive := admissible.2.2.2.2.1
  have separated : 0 < (1 - clock.relativeStepBound) * clock.observationDuration := by positivity
  nlinarith [admissible.2.2.2.2.2.1]

theorem admissible_clock_has_more_than_one_step (clock : MesoscopicClock)
    (admissible : clock.AdmissibleAt) : 1 < clock.observationSteps := by
  have positive := clock.admissible_clock_has_positive_step admissible
  have separated := clock.admissible_clock_separates_step_and_observation admissible
  rw [admissible.2.2.2.2.2.2] at separated
  by_contra notMore
  have bound : clock.observationSteps <= 1 := Nat.le_of_not_gt notMore
  have castBound : (clock.observationSteps : Real) <= 1 := by exact_mod_cast bound
  nlinarith

theorem admissible_clock_retains_the_selected_ratio (clock : MesoscopicClock)
    (admissible : clock.AdmissibleAt) :
    clock.stepDuration / clock.observationDuration <= clock.relativeStepBound :=
  (div_le_iff₀ admissible.2.2.2.2.1).mpr admissible.2.2.2.2.2.1

end MesoscopicClock

namespace ParticleRelativeCoordinates

open MeasureTheory ProbabilityTheory

/-- Original p. 558 uses a separate, time-independent origin for each
particle. A history law describes possible motions, not a finite empirical
histogram identified with a continuous density. -/
structure Trajectories (Particle : Type u) where
  History : Type u
  historyMeasurableSpace : MeasurableSpace History
  law : @Measure History historyMeasurableSpace
  position : Particle -> Real -> History -> Real

attribute [instance] Trajectories.historyMeasurableSpace

namespace Trajectories

variable {Particle : Type u}

def relativePosition (paths : Trajectories Particle) (particle : Particle)
    (time : Real) (history : paths.History) : Real :=
  paths.position particle time history - paths.position particle 0 history

noncomputable def displacementLaw (paths : Trajectories Particle)
    (particle : Particle) (time : Real) : Measure Real :=
  paths.law.map (paths.relativePosition particle time)

def PhysicalAt (paths : Trajectories Particle) : Prop :=
  IsProbabilityMeasure paths.law /\
    ∀ particle time, Measurable (paths.relativePosition particle time)

/-- Independence between particles is distinct from independence between
successive increments of one particle, as stated separately on p. 556. -/
def IndependentParticleMotionsAt (paths : Trajectories Particle) : Prop :=
  iIndepFun (fun particle history time => paths.relativePosition particle time history) paths.law

def translated (paths : Trajectories Particle) (offset : Particle -> Real) :
    Trajectories Particle where
  History := paths.History
  historyMeasurableSpace := paths.historyMeasurableSpace
  law := paths.law
  position := fun particle time history => paths.position particle time history + offset particle

theorem initial_relative_position_is_zero (paths : Trajectories Particle)
    (particle : Particle) (history : paths.History) :
    paths.relativePosition particle 0 history = 0 := sub_self _

theorem relative_positions_ignore_individual_constant_origins (paths : Trajectories Particle)
    (offset : Particle -> Real) (particle : Particle) (time : Real) (history : paths.History) :
    (paths.translated offset).relativePosition particle time history =
      paths.relativePosition particle time history := by
  simp [relativePosition, translated]

theorem initial_displacement_law_is_dirac (paths : Trajectories Particle)
    (physical : paths.PhysicalAt) (particle : Particle) :
    paths.displacementLaw particle 0 = Measure.dirac 0 := by
  letI := physical.1
  have zero : paths.relativePosition particle 0 = fun _ => 0 :=
    funext fun history => paths.initial_relative_position_is_zero particle history
  rw [displacementLaw, zero, Measure.map_const, measure_univ, one_smul]

theorem changing_individual_origins_preserves_displacement_laws (paths : Trajectories Particle)
    (offset : Particle -> Real) (particle : Particle) (time : Real) :
    (paths.translated offset).displacementLaw particle time = paths.displacementLaw particle time := by
  change paths.law.map ((paths.translated offset).relativePosition particle time) =
    paths.law.map (paths.relativePosition particle time)
  congr 1
  funext history
  exact paths.relative_positions_ignore_individual_constant_origins offset particle time history

def meshIncrement (paths : Trajectories Particle) (particle : Particle)
    (duration : Real) (step : Nat) (history : paths.History) : Real :=
  paths.relativePosition particle ((step + 1 : Nat) * duration) history -
    paths.relativePosition particle (step * duration) history

def meshProcess (paths : Trajectories Particle) (particle : Particle) (duration : Real) :
    StochasticDisplacement.Process paths.History 1 where
  law := paths.law
  increment := fun step history _axis => paths.meshIncrement particle duration step history

def IndependentMeshIncrementsAt (paths : Trajectories Particle) (duration : Real) : Prop :=
  ∀ particle, iIndepFun (paths.meshIncrement particle duration) paths.law

def StationaryMeshLawAt (paths : Trajectories Particle) (duration : Real)
    (stepLaw : Measure Real) : Prop :=
  ∀ particle step, paths.law.map (paths.meshIncrement particle duration step) = stepLaw

theorem mesh_increment_is_measurable (paths : Trajectories Particle) (physical : paths.PhysicalAt)
    (particle : Particle) (duration : Real) (step : Nat) :
    Measurable (paths.meshIncrement particle duration step) :=
  (physical.2 _ _).sub (physical.2 _ _)

theorem mesh_increments_sum_to_the_same_trajectory (paths : Trajectories Particle)
    (particle : Particle) (duration : Real) (count : Nat) (history : paths.History) :
    (∑ step ∈ Finset.range count, paths.meshIncrement particle duration step history) =
      paths.relativePosition particle (count * duration) history := by
  induction count with
  | zero => simp [relativePosition]
  | succ count induction =>
    rw [Finset.sum_range_succ, induction]
    simp only [meshIncrement]
    ring

theorem mesh_observation_is_the_actual_relative_position (paths : Trajectories Particle)
    (particle : Particle) (duration : Real) (count : Nat) (history : paths.History) :
    (StochasticDisplacement.observationAt (paths.meshProcess particle duration) count).displacement history 0 =
      paths.relativePosition particle (count * duration) history :=
  paths.mesh_increments_sum_to_the_same_trajectory particle duration count history

theorem independent_mesh_increments_separate_the_past_and_next_step
    (paths : Trajectories Particle) (physical : paths.PhysicalAt)
    (duration : Real) (independent : paths.IndependentMeshIncrementsAt duration)
    (particle : Particle) (count : Nat) :
    IndepFun (paths.relativePosition particle (count * duration))
      (paths.meshIncrement particle duration count) paths.law := by
  have pastIndependent := (independent particle).indepFun_sum_range_succ
    (fun step => paths.mesh_increment_is_measurable physical particle duration step) count
  have telescoping : (∑ step ∈ Finset.range count, paths.meshIncrement particle duration step) =
      paths.relativePosition particle (count * duration) := by
    funext history
    simpa only [Finset.sum_apply] using
      paths.mesh_increments_sum_to_the_same_trajectory particle duration count history
  rw [telescoping] at pastIndependent
  exact pastIndependent

theorem independent_stationary_mesh_laws_give_actual_convolution
    (paths : Trajectories Particle) (physical : paths.PhysicalAt)
    (duration : Real) (independent : paths.IndependentMeshIncrementsAt duration)
    (stepLaw : Measure Real) (stationary : paths.StationaryMeshLawAt duration stepLaw)
    (particle : Particle) (count : Nat) :
    paths.displacementLaw particle ((count + 1 : Nat) * duration) =
      (paths.displacementLaw particle (count * duration)).conv stepLaw := by
  letI := physical.1
  have separated := paths.independent_mesh_increments_separate_the_past_and_next_step
    physical duration independent particle count
  have addition := separated.map_add_eq_map_conv_map (physical.2 _ _)
    (paths.mesh_increment_is_measurable physical particle duration count)
  rw [stationary particle count] at addition
  have same : (paths.relativePosition particle (count * duration) +
      paths.meshIncrement particle duration count) =
      paths.relativePosition particle ((count + 1 : Nat) * duration) := by
    funext history
    simp only [Pi.add_apply, meshIncrement]
    ring
  simpa only [same, displacementLaw] using addition

theorem a_common_mesh_kernel_determines_common_relative_laws
    (paths : Trajectories Particle) (physical : paths.PhysicalAt)
    (duration : Real) (independent : paths.IndependentMeshIncrementsAt duration)
    (stepLaw : Measure Real) (stationary : paths.StationaryMeshLawAt duration stepLaw)
    (first second : Particle) (count : Nat) :
    paths.displacementLaw first (count * duration) = paths.displacementLaw second (count * duration) := by
  induction count with
  | zero => simp only [Nat.cast_zero, zero_mul,
      paths.initial_displacement_law_is_dirac physical]
  | succ count induction =>
    rw [paths.independent_stationary_mesh_laws_give_actual_convolution
      physical duration independent stepLaw stationary first count,
      paths.independent_stationary_mesh_laws_give_actual_convolution
        physical duration independent stepLaw stationary second count, induction]

theorem independent_mesh_process_has_pairwise_independent_steps
    (paths : Trajectories Particle) (duration : Real)
    (independent : paths.IndependentMeshIncrementsAt duration) (particle : Particle) (count : Nat) :
    StochasticDisplacement.PairwiseIndependentStepsAt (paths.meshProcess particle duration) count := by
  intro first _firstMem second _secondMem different
  have scalar := (independent particle).indepFun different
  exact scalar.comp
    (by fun_prop : Measurable (fun value : Real => fun _axis : Fin 1 => value))
    (by fun_prop : Measurable (fun value : Real => fun _axis : Fin 1 => value))

noncomputable def positionLaw (paths : Trajectories Particle)
    (particle : Particle) (time : Real) : Measure Real :=
  paths.law.map (paths.position particle time)

def FixedOriginsAt (paths : Trajectories Particle) (origins : Particle -> Real) : Prop :=
  ∀ particle history, paths.position particle 0 history = origins particle

theorem fixed_origins_recover_actual_positions (paths : Trajectories Particle)
    (origins : Particle -> Real) (fixed : paths.FixedOriginsAt origins)
    (particle : Particle) (time : Real) :
    paths.position particle time =
      fun history => paths.relativePosition particle time history + origins particle := by
  funext history
  simp [relativePosition, fixed particle history]

theorem fixed_origins_give_measurable_positions (paths : Trajectories Particle)
    (physical : paths.PhysicalAt) (origins : Particle -> Real) (fixed : paths.FixedOriginsAt origins)
    (particle : Particle) (time : Real) : Measurable (paths.position particle time) := by
  rw [paths.fixed_origins_recover_actual_positions origins fixed particle time]
  exact (physical.2 _ _).add_const _

theorem position_law_is_the_shifted_displacement_law (paths : Trajectories Particle)
    (physical : paths.PhysicalAt) (origins : Particle -> Real) (fixed : paths.FixedOriginsAt origins)
    (particle : Particle) (time : Real) :
    paths.positionLaw particle time =
      (paths.displacementLaw particle time).map (fun displacement => displacement + origins particle) := by
  rw [positionLaw, paths.fixed_origins_recover_actual_positions origins fixed particle time,
    displacementLaw]
  exact (Measure.map_map (measurable_id.add_const (origins particle))
    (physical.2 particle time)).symm

noncomputable def positionCountMeasure (paths : Trajectories Particle)
    (particles : Finset Particle) (time : Real) : Measure Real :=
  ∑ particle ∈ particles, paths.positionLaw particle time

theorem actual_position_count_measure_has_selected_population_mass
    (paths : Trajectories Particle) (physical : paths.PhysicalAt)
    (origins : Particle -> Real) (fixed : paths.FixedOriginsAt origins)
    (particles : Finset Particle) (time : Real) :
    paths.positionCountMeasure particles time Set.univ = (particles.card : ENNReal) := by
  letI := physical.1
  simp only [positionCountMeasure, Measure.finset_sum_apply]
  have masses (particle : Particle) : paths.positionLaw particle time Set.univ = 1 := by
    rw [positionLaw, Measure.map_apply
      (paths.fixed_origins_give_measurable_positions physical origins fixed particle time) MeasurableSet.univ]
    simp
  simp [masses]

theorem fixed_origin_initial_position_law_is_dirac (paths : Trajectories Particle)
    (physical : paths.PhysicalAt) (origins : Particle -> Real) (fixed : paths.FixedOriginsAt origins)
    (particle : Particle) :
    paths.positionLaw particle 0 = Measure.dirac (origins particle) := by
  rw [paths.position_law_is_the_shifted_displacement_law physical origins fixed particle 0,
    paths.initial_displacement_law_is_dirac physical particle]
  simpa only [id_eq, zero_add] using Measure.map_dirac
    (measurable_id.add_const (origins particle)) (0 : Real)

noncomputable def expectedBinCount (paths : Trajectories Particle)
    (particles : Finset Particle) (time : Real) (bin : Set Real) : ENNReal :=
  ∑ particle ∈ particles, paths.law {history | paths.relativePosition particle time history ∈ bin}

noncomputable def realizedBinCount (paths : Trajectories Particle)
    (particles : Finset Particle) (time : Real) (bin : Set Real) (history : paths.History) : ENNReal :=
  ∑ particle ∈ particles, {sample | paths.relativePosition particle time sample ∈ bin}.indicator 1 history

theorem expected_bin_count_is_the_integral_of_realized_counts
    (paths : Trajectories Particle) (physical : paths.PhysicalAt)
    (particles : Finset Particle) (time : Real) (bin : Set Real) (measurableBin : MeasurableSet bin) :
    paths.expectedBinCount particles time bin = ∫⁻ history, paths.realizedBinCount particles time bin history ∂paths.law := by
  have measurableEvent (particle : Particle) :
      MeasurableSet {history | paths.relativePosition particle time history ∈ bin} :=
    physical.2 particle time measurableBin
  unfold expectedBinCount realizedBinCount
  rw [lintegral_finset_sum particles (μ := paths.law)
    (f := fun particle => {sample | paths.relativePosition particle time sample ∈ bin}.indicator 1)
    (fun particle _ => measurable_const.indicator (measurableEvent particle))]
  simp_rw [lintegral_indicator_one (measurableEvent _)]

/-- Linearity of expected counts needs equal one-particle laws, not particle
independence. It does not identify a realized finite histogram with a density. -/
theorem common_displacement_law_determines_expected_bin_counts
    (paths : Trajectories Particle) (physical : paths.PhysicalAt)
    (particles : Finset Particle) (time : Real) (commonLaw : Measure Real)
    (sameLaw : ∀ particle ∈ particles, paths.displacementLaw particle time = commonLaw)
    (bin : Set Real) (measurableBin : MeasurableSet bin) :
    paths.expectedBinCount particles time bin = (particles.card : ENNReal) * commonLaw bin := by
  unfold expectedBinCount
  have each (particle : Particle) (selected : particle ∈ particles) :
      paths.law {history | paths.relativePosition particle time history ∈ bin} = commonLaw bin := by
    rw [← sameLaw particle selected]
    exact (Measure.map_apply (physical.2 particle time) measurableBin).symm
  simp_rw [Finset.sum_congr rfl each]
  simp

/-- The arithmetic mean of actual squared displacements in one finite
history, as distinguished from its ensemble expectation on p. 559. -/
noncomputable def sampleMeanSquare (paths : Trajectories Particle)
    (particles : Finset Particle) (time : Real) (history : paths.History) : Real :=
  (∑ particle ∈ particles, paths.relativePosition particle time history ^ 2) / particles.card

noncomputable def sampleRMS (paths : Trajectories Particle)
    (particles : Finset Particle) (time : Real) (history : paths.History) : Real :=
  Real.sqrt (paths.sampleMeanSquare particles time history)

theorem sample_mean_square_is_nonnegative (paths : Trajectories Particle)
    (particles : Finset Particle) (time : Real) (history : paths.History) :
    0 <= paths.sampleMeanSquare particles time history := by
  exact div_nonneg (Finset.sum_nonneg fun particle _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem finite_sample_rms_squares_to_the_observed_arithmetic_mean (paths : Trajectories Particle)
    (particles : Finset Particle) (time : Real) (history : paths.History) :
    paths.sampleRMS particles time history ^ 2 = paths.sampleMeanSquare particles time history :=
  Real.sq_sqrt (paths.sample_mean_square_is_nonnegative particles time history)

theorem gaussian_displacement_law_gives_integrable_squares (paths : Trajectories Particle)
    (physical : paths.PhysicalAt) (particle : Particle) (diffusion time : Real)
    (law : paths.displacementLaw particle time = (GaussianDisplacement.observation diffusion time).law) :
    Integrable (fun history => paths.relativePosition particle time history ^ 2) paths.law := by
  have moment : MemLp (fun position : Real => position) 2
      (paths.law.map (paths.relativePosition particle time)) := by
    change MemLp (fun position : Real => position) 2 (paths.displacementLaw particle time)
    rw [law]
    exact memLp_id_gaussianReal 2
  exact (moment.comp_of_map (physical.2 particle time).aemeasurable).integrable_sq

theorem gaussian_displacement_law_fixes_actual_square_expectation (paths : Trajectories Particle)
    (physical : paths.PhysicalAt) (particle : Particle) (diffusion time : Real)
    (diffusionPositive : 0 < diffusion) (timePositive : 0 < time)
    (law : paths.displacementLaw particle time = (GaussianDisplacement.observation diffusion time).law) :
    (∫ history, paths.relativePosition particle time history ^ 2 ∂paths.law) = 2 * diffusion * time := by
  have moment := GaussianDisplacement.gaussian_observation_has_actual_second_moment
    diffusion time diffusionPositive timePositive
  simp only [StochasticDisplacement.Observation.meanSquare, GaussianDisplacement.observation,
    StochasticDisplacement.squaredLength, Fin.sum_univ_one] at moment
  rw [← integral_map (physical.2 particle time).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun position : Real => position ^ 2)
      (paths.law.map (paths.relativePosition particle time)))]
  change (∫ position : Real, position ^ 2 ∂paths.displacementLaw particle time) = _
  rw [law]
  exact moment

/-- Equal one-particle moments determine this expectation without requiring
independence. They do not determine the realized arithmetic mean. -/
theorem finite_sample_square_expectation_equals_the_common_moment (paths : Trajectories Particle)
    (particles : Finset Particle) (nonemptyParticles : particles.Nonempty) (time target : Real)
    (integrable : ∀ particle ∈ particles,
      Integrable (fun history => paths.relativePosition particle time history ^ 2) paths.law)
    (moments : ∀ particle ∈ particles,
      (∫ history, paths.relativePosition particle time history ^ 2 ∂paths.law) = target) :
    (∫ history, paths.sampleMeanSquare particles time history ∂paths.law) = target := by
  unfold sampleMeanSquare
  rw [integral_div, integral_finset_sum particles integrable]
  simp_rw [Finset.sum_congr rfl moments]
  have countNonzero : (particles.card : Real) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Finset.card_pos.mpr nonemptyParticles))
  simp [countNonzero]

/-- A possible finite displacement record, not an assertion that the
experiment proposed on p. 560 has already been performed. -/
structure DisplacementReadout (paths : Trajectories Particle) where
  history : paths.History
  displacement : Particle -> Real
  measurementTolerance : Real
  samplingTolerance : Real

namespace DisplacementReadout

variable {paths : Trajectories Particle}

noncomputable def meanSquare (readout : paths.DisplacementReadout) (particles : Finset Particle) : Real :=
  (∑ particle ∈ particles, readout.displacement particle ^ 2) / particles.card

noncomputable def rms (readout : paths.DisplacementReadout) (particles : Finset Particle) : Real :=
  Real.sqrt (readout.meanSquare particles)

def totalTolerance (readout : paths.DisplacementReadout) : Real :=
  readout.measurementTolerance + readout.samplingTolerance

/-- Instrument calibration and sampling accuracy constrain different
comparisons. Neither follows from the Gaussian ensemble mean alone. -/
def AccuracyAt (readout : paths.DisplacementReadout)
    (particles : Finset Particle) (time target : Real) : Prop :=
  0 <= readout.measurementTolerance /\ 0 <= readout.samplingTolerance /\
    |readout.meanSquare particles - paths.sampleMeanSquare particles time readout.history| <=
      readout.measurementTolerance /\
    |paths.sampleMeanSquare particles time readout.history - target| <= readout.samplingTolerance /\
    readout.totalTolerance < readout.meanSquare particles

noncomputable def molecularCountEstimate (readout : paths.DisplacementReadout)
    (particles : Finset Particle) (scale : Real) : Real := scale / readout.meanSquare particles

noncomputable def molecularCountLowerBound (readout : paths.DisplacementReadout)
    (particles : Finset Particle) (scale : Real) : Real :=
  scale / (readout.meanSquare particles + readout.totalTolerance)

noncomputable def molecularCountUpperBound (readout : paths.DisplacementReadout)
    (particles : Finset Particle) (scale : Real) : Real :=
  scale / (readout.meanSquare particles - readout.totalTolerance)

theorem recorded_rms_squares_to_the_recorded_arithmetic_mean
    (readout : paths.DisplacementReadout) (particles : Finset Particle) :
    readout.rms particles ^ 2 = readout.meanSquare particles := by
  apply Real.sq_sqrt
  exact div_nonneg (Finset.sum_nonneg fun particle _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem calibration_and_sampling_accuracy_bound_the_ensemble_moment
    (readout : paths.DisplacementReadout) (particles : Finset Particle) (time target : Real)
    (accuracy : readout.AccuracyAt particles time target) :
    0 < readout.meanSquare particles - readout.totalTolerance /\
      readout.meanSquare particles - readout.totalTolerance <= target /\
      target <= readout.meanSquare particles + readout.totalTolerance := by
  have error : |readout.meanSquare particles - target| <= readout.totalTolerance :=
    (abs_sub_le _ (paths.sampleMeanSquare particles time readout.history) _).trans
      (add_le_add accuracy.2.2.1 accuracy.2.2.2.1)
  rcases abs_le.mp error with ⟨lower, upper⟩
  exact ⟨sub_pos.mpr accuracy.2.2.2.2, by linarith, by linarith⟩

theorem accuracy_gives_a_positive_estimate_and_inverse_moment_interval
    (readout : paths.DisplacementReadout) (particles : Finset Particle) (time target scale : Real)
    (scalePositive : 0 < scale) (accuracy : readout.AccuracyAt particles time target) :
    0 < readout.molecularCountEstimate particles scale /\
      readout.molecularCountLowerBound particles scale <= scale / target /\
      scale / target <= readout.molecularCountUpperBound particles scale := by
  have interval := readout.calibration_and_sampling_accuracy_bound_the_ensemble_moment
    particles time target accuracy
  have toleranceNonnegative : 0 <= readout.totalTolerance := add_nonneg accuracy.1 accuracy.2.1
  have recordPositive : 0 < readout.meanSquare particles := lt_of_le_of_lt toleranceNonnegative accuracy.2.2.2.2
  have targetPositive : 0 < target := lt_of_lt_of_le interval.1 interval.2.1
  have upperPositive : 0 < readout.meanSquare particles + readout.totalTolerance :=
    add_pos_of_pos_of_nonneg recordPositive toleranceNonnegative
  refine ⟨div_pos scalePositive recordPositive, ?_, ?_⟩
  · apply (div_le_div_iff₀ upperPositive targetPositive).2
    exact mul_le_mul_of_nonneg_left interval.2.2 scalePositive.le
  · apply (div_le_div_iff₀ targetPositive interval.1).2
    exact mul_le_mul_of_nonneg_left interval.2.1 scalePositive.le

theorem exact_inverse_estimate_requires_the_actual_ensemble_moment
    (readout : paths.DisplacementReadout) (particles : Finset Particle) (scale target : Real)
    (scaleNonzero : scale ≠ 0) :
    readout.molecularCountEstimate particles scale = scale / target ↔
      readout.meanSquare particles = target := by
  constructor
  · intro same
    change scale * (readout.meanSquare particles)⁻¹ = scale * target⁻¹ at same
    exact inv_injective (mul_left_cancel₀ scaleNonzero same)
  · intro same
    simp only [molecularCountEstimate, same]

end DisplacementReadout

end Trajectories

namespace Countermodels

noncomputable def separatedStationaryParticles : Trajectories Bool where
  History := Unit
  historyMeasurableSpace := inferInstance
  law := Measure.dirac ()
  position := fun particle _time _history => if particle then 1 else 0

theorem separated_particles_have_physical_displacement_laws : separatedStationaryParticles.PhysicalAt := by
  refine ⟨inferInstanceAs (IsProbabilityMeasure (Measure.dirac ())), ?_⟩
  intro particle time
  change Measurable (fun _ : Unit => (if particle then (1 : Real) else 0) - (if particle then 1 else 0))
  exact measurable_const

theorem point_source_displacements_do_not_imply_spatial_colocation :
    (separatedStationaryParticles.PhysicalAt /\
      ∀ particle, separatedStationaryParticles.displacementLaw particle 0 = Measure.dirac 0) /\
      ¬(∀ first second history,
        separatedStationaryParticles.position first 0 history = separatedStationaryParticles.position second 0 history) := by
  refine ⟨⟨separated_particles_have_physical_displacement_laws,
    separatedStationaryParticles.initial_displacement_law_is_dirac separated_particles_have_physical_displacement_laws⟩, ?_⟩
  intro colocated
  have impossible := colocated false true ()
  change (0 : Real) = 1 at impossible
  norm_num at impossible

noncomputable def fairCoinLaw : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true

theorem fair_coin_law_is_probability : IsProbabilityMeasure fairCoinLaw := by
  constructor
  norm_num [fairCoinLaw, Measure.add_apply, Measure.smul_apply]
  exact ENNReal.inv_two_add_inv_two

/-- A two-particle bin-count probe, not a Gaussian model. Its motions are
independent, its initial positions differ, and each particle enters the
selected bin with probability one half at the selected time. -/
noncomputable def independentBinTrials : Trajectories Bool where
  History := Bool × Bool
  historyMeasurableSpace := inferInstance
  law := fairCoinLaw.prod fairCoinLaw
  position := fun particle time history => (if particle then 1 else 0) +
    time * (if (if particle then history.2 else history.1) then 1 else 0)

theorem independent_trial_relative_position (particle : Bool) (time : Real) (history : Bool × Bool) :
    independentBinTrials.relativePosition particle time history =
      time * (if (if particle then history.2 else history.1) then 1 else 0) := by
  change (if particle then (1 : Real) else 0) + time * (if (if particle then history.2 else history.1) then 1 else 0) -
    ((if particle then 1 else 0) + 0 * (if (if particle then history.2 else history.1) then 1 else 0)) = _
  ring

theorem independent_trials_have_physical_displacement_laws : independentBinTrials.PhysicalAt := by
  letI := fair_coin_law_is_probability
  refine ⟨inferInstanceAs (IsProbabilityMeasure (fairCoinLaw.prod fairCoinLaw)), ?_⟩
  intro particle time
  change Measurable (fun history : Bool × Bool => independentBinTrials.relativePosition particle time history)
  simp_rw [independent_trial_relative_position]
  exact measurable_of_countable _

theorem trial_particle_motions_are_independent :
    IndepFun (fun history time => independentBinTrials.relativePosition false time history)
      (fun history time => independentBinTrials.relativePosition true time history) independentBinTrials.law := by
  letI := fair_coin_law_is_probability
  have independent := indepFun_prod (μ := fairCoinLaw) (ν := fairCoinLaw)
    (X := fun value : Bool => fun time : Real => time * (if value then 1 else 0))
    (Y := fun value : Bool => fun time : Real => time * (if value then 1 else 0))
    (measurable_of_countable _) (measurable_of_countable _)
  simpa [Trajectories.relativePosition, independentBinTrials] using independent

theorem independent_trial_expected_count_is_one :
    independentBinTrials.expectedBinCount Finset.univ 1 {1} = 1 := by
  letI := fair_coin_law_is_probability
  have firstEvent : {history | independentBinTrials.relativePosition false 1 history ∈ ({1} : Set Real)} =
      ({true} : Set Bool) ×ˢ Set.univ := by
    ext ⟨first, second⟩
    change independentBinTrials.relativePosition false 1 (first, second) = 1 ↔ first = true ∧ True
    rw [independent_trial_relative_position]
    cases first <;> norm_num
  have secondEvent : {history | independentBinTrials.relativePosition true 1 history ∈ ({1} : Set Real)} =
      Set.univ ×ˢ ({true} : Set Bool) := by
    ext ⟨first, second⟩
    change independentBinTrials.relativePosition true 1 (first, second) = 1 ↔ True ∧ second = true
    rw [independent_trial_relative_position]
    cases second <;> norm_num
  have each (particle : Bool) (_selected : particle ∈ (Finset.univ : Finset Bool)) :
      independentBinTrials.law {history | independentBinTrials.relativePosition particle 1 history ∈ ({1} : Set Real)} =
        (1 / 2 : ENNReal) := by
    cases particle
    · rw [firstEvent]
      change (fairCoinLaw.prod fairCoinLaw) (({true} : Set Bool) ×ˢ Set.univ) = 1 / 2
      rw [Measure.prod_prod, measure_univ, mul_one]
      norm_num [fairCoinLaw, Measure.add_apply, Measure.smul_apply]
    · rw [secondEvent]
      change (fairCoinLaw.prod fairCoinLaw) (Set.univ ×ˢ ({true} : Set Bool)) = 1 / 2
      rw [Measure.prod_prod, measure_univ, one_mul]
      norm_num [fairCoinLaw, Measure.add_apply, Measure.smul_apply]
  unfold Trajectories.expectedBinCount
  simp_rw [Finset.sum_congr rfl each]
  norm_num
  exact ENNReal.mul_inv_cancel (by norm_num) (by simp)

theorem independent_trial_empty_bin_has_positive_probability :
    independentBinTrials.law {(false, false)} = (1 / 4 : ENNReal) /\
      independentBinTrials.realizedBinCount Finset.univ 1 {1} (false, false) = 0 := by
  letI := fair_coin_law_is_probability
  constructor
  · change (fairCoinLaw.prod fairCoinLaw) {(false, false)} = 1 / 4
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    norm_num [fairCoinLaw, Measure.add_apply, Measure.smul_apply]
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  · norm_num [Trajectories.realizedBinCount, Fintype.univ_bool,
      independent_trial_relative_position]

theorem expected_count_does_not_fix_realized_count :
    (independentBinTrials.PhysicalAt /\
      IndepFun (fun history time => independentBinTrials.relativePosition false time history)
        (fun history time => independentBinTrials.relativePosition true time history) independentBinTrials.law /\
      independentBinTrials.expectedBinCount Finset.univ 1 {1} = 1) /\
      ¬(∀ᵐ history ∂independentBinTrials.law,
        independentBinTrials.realizedBinCount Finset.univ 1 {1} history =
          independentBinTrials.expectedBinCount Finset.univ 1 {1}) := by
  refine ⟨⟨independent_trials_have_physical_displacement_laws,
    trial_particle_motions_are_independent, independent_trial_expected_count_is_one⟩, ?_⟩
  intro fixedCount
  have zeroBad := ae_iff.mp fixedCount
  have contains : {(false, false)} ⊆
      {history | independentBinTrials.realizedBinCount Finset.univ 1 {1} history ≠
        independentBinTrials.expectedBinCount Finset.univ 1 {1}} := by
    apply Set.singleton_subset_iff.mpr
    change independentBinTrials.realizedBinCount Finset.univ 1 {1} (false, false) ≠
      independentBinTrials.expectedBinCount Finset.univ 1 {1}
    rw [independent_trial_empty_bin_has_positive_probability.2, independent_trial_expected_count_is_one]
    norm_num
  have bound := measure_mono (μ := independentBinTrials.law) contains
  rw [zeroBad, independent_trial_empty_bin_has_positive_probability.1] at bound
  norm_num at bound

noncomputable section
set_option backward.isDefEq.respectTransparency false

def aliasedPredictionBin (_label : Bool) : GaussianDisplacement.DisplacementBin := ⟨0, 1⟩

theorem distinct_labels_do_not_separate_actual_displacement_events :
    (IsProbabilityMeasure (GaussianDisplacement.observation 1 1).law /\
      (false : Bool) ≠ true /\
      ∀ label, (aliasedPredictionBin label).NonemptyAt /\
        0 < (GaussianDisplacement.observation 1 1).law (aliasedPredictionBin label).region) /\
      ¬Disjoint (aliasedPredictionBin false).region (aliasedPredictionBin true).region := by
  refine ⟨⟨inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 (GaussianDisplacement.varianceParameter 1 1))),
    by decide, ?_⟩, ?_⟩
  · intro label
    have nonemptyBin : (aliasedPredictionBin label).NonemptyAt := by
      norm_num [aliasedPredictionBin, GaussianDisplacement.DisplacementBin.NonemptyAt]
    exact ⟨nonemptyBin, GaussianDisplacement.nonempty_displacement_bin_has_positive_gaussian_probability
      1 1 (by norm_num) (by norm_num) _ nonemptyBin⟩
  · intro disjoint
    have midpoint : (1 / 2 : Real) ∈ (aliasedPredictionBin false).region := by
      norm_num [aliasedPredictionBin, GaussianDisplacement.DisplacementBin.region]
    exact Set.disjoint_left.mp disjoint midpoint midpoint

def originBin : GaussianDisplacement.DisplacementBin := ⟨-1, 1⟩
def remoteBin : GaussianDisplacement.DisplacementBin := ⟨1, 2⟩

theorem zero_time_point_source_does_not_supply_two_positive_bin_probabilities :
    (IsProbabilityMeasure (GaussianDisplacement.observation 1 0).law /\
      originBin.NonemptyAt /\ remoteBin.NonemptyAt /\ Disjoint originBin.region remoteBin.region) /\
      ¬(0 < (GaussianDisplacement.observation 1 0).law originBin.region /\
        0 < (GaussianDisplacement.observation 1 0).law remoteBin.region) := by
  refine ⟨⟨inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 (GaussianDisplacement.varianceParameter 1 0))),
    by norm_num [originBin, GaussianDisplacement.DisplacementBin.NonemptyAt],
    by norm_num [remoteBin, GaussianDisplacement.DisplacementBin.NonemptyAt], ?_⟩, ?_⟩
  · exact Set.disjoint_left.mpr fun _ first second => (not_lt_of_ge second.1.le) first.2
  · have remoteZero : (GaussianDisplacement.observation 1 0).law remoteBin.region = 0 := by
      norm_num [GaussianDisplacement.observation, GaussianDisplacement.varianceParameter,
        remoteBin, GaussianDisplacement.DisplacementBin.region, Measure.dirac_apply, measurableSet_Ioo]
    intro positive
    rw [remoteZero] at positive
    exact (lt_irrefl 0) positive.2

/-- A fixed-time Gaussian sampling probe. Its interpolation is not asserted
to be a Brownian process or an independent-increment construction. -/
def gaussianSamplingParticle : Trajectories Unit where
  History := Real
  historyMeasurableSpace := inferInstance
  law := gaussianReal 0 1
  position := fun _particle time history => time * history

theorem gaussian_sampling_particle_is_physical : gaussianSamplingParticle.PhysicalAt := by
  refine ⟨inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1)), ?_⟩
  intro particle time
  change Measurable (fun history : Real => time * history - 0 * history)
  fun_prop

theorem gaussian_sampling_displacement_law_at_one :
    gaussianSamplingParticle.displacementLaw () 1 = (GaussianDisplacement.observation (1 / 2) 1).law := by
  change (gaussianReal 0 1).map (fun history : Real => 1 * history - 0 * history) = _
  norm_num [GaussianDisplacement.observation, GaussianDisplacement.varianceParameter]

theorem gaussian_single_sample_mean_square (history : Real) :
    gaussianSamplingParticle.sampleMeanSquare {()} 1 history = history ^ 2 := by
  simp [Trajectories.sampleMeanSquare, Trajectories.relativePosition, gaussianSamplingParticle]

theorem gaussian_finite_sample_expectation_is_one :
    (∫ history, gaussianSamplingParticle.sampleMeanSquare {()} 1 history ∂gaussianSamplingParticle.law) = 1 := by
  have integrable := gaussianSamplingParticle.gaussian_displacement_law_gives_integrable_squares
    gaussian_sampling_particle_is_physical () (1 / 2) 1 gaussian_sampling_displacement_law_at_one
  have moment := gaussianSamplingParticle.gaussian_displacement_law_fixes_actual_square_expectation
    gaussian_sampling_particle_is_physical () (1 / 2) 1 (by norm_num) (by norm_num)
      gaussian_sampling_displacement_law_at_one
  norm_num at moment
  exact gaussianSamplingParticle.finite_sample_square_expectation_equals_the_common_moment
    {()} ⟨(), by simp⟩ 1 1 (by intro particle _; cases particle; exact integrable)
      (by intro particle _; cases particle; exact moment)

def exactSamplingReadout (history : Real) : gaussianSamplingParticle.DisplacementReadout where
  history := history
  displacement := fun _particle => history
  measurementTolerance := 0
  samplingTolerance := 0

def controlledSamplingReadout (history : Real) : gaussianSamplingParticle.DisplacementReadout :=
  { exactSamplingReadout history with samplingTolerance := |history ^ 2 - 1| }

theorem exact_gaussian_readout_has_no_instrument_error (history : Real) :
    (∀ particle, (exactSamplingReadout history).displacement particle =
      gaussianSamplingParticle.relativePosition particle 1 history) /\
      (exactSamplingReadout history).meanSquare {()} = gaussianSamplingParticle.sampleMeanSquare {()} 1 history := by
  simp [exactSamplingReadout, Trajectories.relativePosition, gaussianSamplingParticle,
    Trajectories.DisplacementReadout.meanSquare, Trajectories.sampleMeanSquare]

theorem gaussian_sampling_interval_has_positive_probability (lower upper : Real) (nonemptyInterval : lower < upper) :
    0 < gaussianSamplingParticle.law (Set.Ioo lower upper : Set Real) := by
  have positive := GaussianDisplacement.nonempty_displacement_bin_has_positive_gaussian_probability
    (1 / 2) 1 (by norm_num) (by norm_num) ⟨lower, upper⟩ nonemptyInterval
  norm_num [GaussianDisplacement.observation, GaussianDisplacement.varianceParameter,
    GaussianDisplacement.DisplacementBin.region] at positive
  exact positive

theorem small_gaussian_draw_has_noiseless_but_inaccurate_inverse_estimate
    (history : Real) (small : history ∈ Set.Ioo 0 (1 / 2 : Real)) :
    4 < (exactSamplingReadout history).molecularCountEstimate {()} 1 /\
      ¬(exactSamplingReadout history).AccuracyAt {()} 1 1 := by
  have squarePositive : 0 < history ^ 2 := sq_pos_of_pos small.1
  have squareSmall : history ^ 2 < 1 / 4 := by
    nlinarith [small.1, small.2, mul_pos small.1 (sub_pos.mpr small.2)]
  constructor
  · change 4 < 1 / ((∑ particle ∈ ({()} : Finset Unit), history ^ 2) / (({()} : Finset Unit).card : Real))
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
    apply (lt_div_iff₀ squarePositive).2
    linarith
  · intro accuracy
    have error := accuracy.2.2.2.1
    rw [gaussian_single_sample_mean_square] at error
    change |history ^ 2 - 1| <= 0 at error
    rw [abs_of_neg (by linarith : history ^ 2 - 1 < 0)] at error
    linarith

theorem perfect_calibration_does_not_guarantee_exact_molecular_count :
    (gaussianSamplingParticle.PhysicalAt /\
      (∫ history, gaussianSamplingParticle.sampleMeanSquare {()} 1 history ∂gaussianSamplingParticle.law) = 1 /\
      ∀ history, (exactSamplingReadout history).meanSquare {()} =
        gaussianSamplingParticle.sampleMeanSquare {()} 1 history) /\
      ¬(∀ᵐ history ∂gaussianSamplingParticle.law,
        (exactSamplingReadout history).molecularCountEstimate {()} 1 = 1) := by
  refine ⟨⟨gaussian_sampling_particle_is_physical, gaussian_finite_sample_expectation_is_one,
    fun history => (exact_gaussian_readout_has_no_instrument_error history).2⟩, ?_⟩
  intro exactRecovery
  have zeroBad := ae_iff.mp exactRecovery
  change (gaussianReal 0 1)
    {history : Real | (exactSamplingReadout history).molecularCountEstimate {()} 1 ≠ 1} = 0 at zeroBad
  have contains : Set.Ioo 0 (1 / 2 : Real) ⊆
      {history | (exactSamplingReadout history).molecularCountEstimate {()} 1 ≠ 1} := by
    intro history small same
    have tooLarge := (small_gaussian_draw_has_noiseless_but_inaccurate_inverse_estimate history small).1
    rw [same] at tooLarge
    norm_num at tooLarge
  have bound := measure_mono (μ := gaussianReal 0 1) contains
  rw [zeroBad] at bound
  exact (not_le_of_gt (gaussian_sampling_interval_has_positive_probability 0 (1 / 2) (by norm_num))) bound

theorem controlled_gaussian_readout_is_accurate_but_not_exact
    (history : Real) (large : 1 < history) :
    (controlledSamplingReadout history).AccuracyAt {()} 1 1 /\
      (controlledSamplingReadout history).molecularCountLowerBound {()} 1 <= 1 /\
      1 <= (controlledSamplingReadout history).molecularCountUpperBound {()} 1 /\
      (controlledSamplingReadout history).molecularCountEstimate {()} 1 < 1 := by
  have squareLarge : 1 < history ^ 2 := by nlinarith
  have accuracy : (controlledSamplingReadout history).AccuracyAt {()} 1 1 := by
    norm_num [Trajectories.DisplacementReadout.AccuracyAt,
      controlledSamplingReadout, exactSamplingReadout, Trajectories.DisplacementReadout.meanSquare,
      Trajectories.DisplacementReadout.totalTolerance, gaussian_single_sample_mean_square,
      abs_of_pos (sub_pos.mpr squareLarge)]
    linarith [le_abs_self history]
  have interval := (controlledSamplingReadout history).accuracy_gives_a_positive_estimate_and_inverse_moment_interval
    {()} 1 1 1 (by norm_num) accuracy
  refine ⟨accuracy, by simpa only [div_one] using interval.2.1,
    by simpa only [div_one] using interval.2.2, ?_⟩
  change 1 / ((∑ particle ∈ ({()} : Finset Unit), history ^ 2) / (({()} : Finset Unit).card : Real)) < 1
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
  exact (div_lt_iff₀ (lt_trans (by norm_num) squareLarge)).mpr (by simpa only [one_mul] using squareLarge)

theorem finite_accuracy_intervals_do_not_make_recovery_exact :
    (gaussianSamplingParticle.PhysicalAt /\
      0 < gaussianSamplingParticle.law (Set.Ioo 1 2 : Set Real) /\
      ∀ history ∈ Set.Ioo (1 : Real) 2,
        (controlledSamplingReadout history).AccuracyAt {()} 1 1 /\
        (controlledSamplingReadout history).molecularCountLowerBound {()} 1 <= 1 /\
        1 <= (controlledSamplingReadout history).molecularCountUpperBound {()} 1) /\
      ¬(∀ᵐ history ∂gaussianSamplingParticle.law,
        (controlledSamplingReadout history).AccuracyAt {()} 1 1 ->
          (controlledSamplingReadout history).molecularCountEstimate {()} 1 = 1) := by
  refine ⟨⟨gaussian_sampling_particle_is_physical,
    gaussian_sampling_interval_has_positive_probability 1 2 (by norm_num), ?_⟩, ?_⟩
  · intro history selected
    have result := controlled_gaussian_readout_is_accurate_but_not_exact history selected.1
    exact ⟨result.1, result.2.1, result.2.2.1⟩
  · intro exactRecovery
    have zeroBad := ae_iff.mp exactRecovery
    change (gaussianReal 0 1)
      {history : Real | ¬((controlledSamplingReadout history).AccuracyAt {()} 1 1 ->
        (controlledSamplingReadout history).molecularCountEstimate {()} 1 = 1)} = 0 at zeroBad
    have contains : Set.Ioo (1 : Real) 2 ⊆
        {history | ¬((controlledSamplingReadout history).AccuracyAt {()} 1 1 ->
          (controlledSamplingReadout history).molecularCountEstimate {()} 1 = 1)} := by
      intro history selected recovery
      have result := controlled_gaussian_readout_is_accurate_but_not_exact history selected.1
      exact (ne_of_lt result.2.2.2) (recovery result.1)
    have bound := measure_mono (μ := gaussianReal 0 1) contains
    rw [zeroBad] at bound
    exact (not_le_of_gt (gaussian_sampling_interval_has_positive_probability 1 2 (by norm_num))) bound

end

noncomputable def separatedClock : MesoscopicClock where
  decorrelationFloor := 1 / 10
  stepDuration := 1
  observationDuration := 10
  relativeStepBound := 1 / 5
  observationSteps := 10

set_option backward.isDefEq.respectTransparency false in
theorem separated_clock_is_admissible : separatedClock.AdmissibleAt := by
  norm_num [separatedClock, MesoscopicClock.AdmissibleAt]

theorem standard_gaussian_square_integral_is_one :
    (∫ value : Real, value ^ 2 ∂gaussianReal 0 1) = 1 := by
  have moment := gaussian_finite_sample_expectation_is_one
  change (∫ value : Real, gaussianSamplingParticle.sampleMeanSquare {()} 1 value ∂gaussianReal 0 1) = 1 at moment
  simp_rw [gaussian_single_sample_mean_square] at moment
  exact moment

theorem a_nonconstant_gaussian_is_not_independent_of_itself :
    ¬IndepFun (id : Real -> Real) id (gaussianReal 0 1) := by
  intro independent
  have cross := independent.integral_fun_mul_eq_mul_integral
    measurable_id.aestronglyMeasurable measurable_id.aestronglyMeasurable
  simp only [id_eq, ← pow_two, standard_gaussian_square_integral_is_one,
    integral_id_gaussianReal] at cross
  norm_num at cross

theorem gaussian_sampling_mesh_increment (particle : Unit) (step : Nat) :
    gaussianSamplingParticle.meshIncrement particle 1 step = (id : Real -> Real) := by
  funext history
  simp only [Trajectories.meshIncrement, Trajectories.relativePosition, gaussianSamplingParticle,
    Nat.cast_add, Nat.cast_one, mul_one, zero_mul, sub_zero, id_eq]
  ring

theorem repeated_gaussian_mesh_has_stationary_step_laws :
    gaussianSamplingParticle.StationaryMeshLawAt 1 (gaussianReal 0 1) := by
  intro particle step
  rw [gaussian_sampling_mesh_increment]
  exact Measure.map_id

theorem repeated_gaussian_mesh_is_not_independent :
    ¬gaussianSamplingParticle.IndependentMeshIncrementsAt 1 := by
  intro independent
  have firstTwo := (independent ()).indepFun (by decide : (0 : Nat) ≠ 1)
  apply a_nonconstant_gaussian_is_not_independent_of_itself
  rw [gaussian_sampling_mesh_increment, gaussian_sampling_mesh_increment] at firstTwo
  exact firstTwo

theorem separated_clocks_and_stationary_marginals_do_not_supply_independence :
    separatedClock.AdmissibleAt /\ gaussianSamplingParticle.PhysicalAt /\
      gaussianSamplingParticle.StationaryMeshLawAt separatedClock.stepDuration (gaussianReal 0 1) /\
      ¬gaussianSamplingParticle.IndependentMeshIncrementsAt separatedClock.stepDuration :=
  ⟨separated_clock_is_admissible, gaussian_sampling_particle_is_physical,
    repeated_gaussian_mesh_has_stationary_step_laws, repeated_gaussian_mesh_is_not_independent⟩

/-- Every positive-time marginal has the diffusion-model Gaussian law, but
one common Gaussian variable drives the entire history. -/
noncomputable def gaussianMarginalPaths : Trajectories Unit where
  History := Real
  historyMeasurableSpace := inferInstance
  law := gaussianReal 0 1
  position := fun _particle time history => Real.sqrt time * history

theorem gaussian_marginal_paths_are_physical : gaussianMarginalPaths.PhysicalAt := by
  refine ⟨inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1)), ?_⟩
  intro particle time
  change Measurable (fun history : Real => Real.sqrt time * history - Real.sqrt 0 * history)
  fun_prop

theorem gaussian_marginal_paths_have_fixed_origins :
    gaussianMarginalPaths.FixedOriginsAt (fun _particle => 0) := by
  intro particle history
  simp [gaussianMarginalPaths]

theorem gaussian_marginal_paths_match_every_diffusive_one_time_law
    (time : Real) (timePositive : 0 < time) :
    gaussianMarginalPaths.displacementLaw () time =
      (GaussianDisplacement.observation (1 / 2) time).law := by
  change (gaussianReal 0 1).map
    (fun history : Real => Real.sqrt time * history - Real.sqrt 0 * history) = _
  simp only [Real.sqrt_zero, zero_mul, sub_zero]
  rw [gaussianReal_map_const_mul]
  have variance : (⟨Real.sqrt time ^ 2, sq_nonneg _⟩ : NNReal) =
      GaussianDisplacement.varianceParameter (1 / 2) time := by
    apply Subtype.ext
    change Real.sqrt time ^ 2 = (GaussianDisplacement.varianceParameter (1 / 2) time : Real)
    rw [Real.sq_sqrt timePositive.le,
      (GaussianDisplacement.variance_parameter_retains_positive_diffusive_value
        (1 / 2) time (by norm_num) timePositive).1]
    ring
  simp only [mul_zero, mul_one, variance, GaussianDisplacement.observation]

set_option backward.isDefEq.respectTransparency false in
theorem gaussian_marginal_paths_fail_mesh_independence :
    ¬gaussianMarginalPaths.IndependentMeshIncrementsAt 1 := by
  intro independent
  have past := gaussianMarginalPaths.independent_mesh_increments_separate_the_past_and_next_step
    gaussian_marginal_paths_are_physical 1 independent () 1
  have current : gaussianMarginalPaths.relativePosition () 1 = (id : Real -> Real) := by
    funext history
    simp [Trajectories.relativePosition, gaussianMarginalPaths]
  have increment : gaussianMarginalPaths.meshIncrement () 1 1 =
      fun history : Real => (Real.sqrt 2 - 1) * history := by
    funext history
    change Real at history
    dsimp only [Trajectories.meshIncrement, Trajectories.relativePosition, gaussianMarginalPaths]
    norm_num
    ring
  simp only [Nat.cast_one, one_mul] at past
  rw [current, increment] at past
  change IndepFun (id : Real -> Real) (fun history : Real => (Real.sqrt 2 - 1) * history)
    (gaussianReal 0 1) at past
  have coefficientPositive : 0 < Real.sqrt 2 - 1 := by
    nlinarith [Real.sq_sqrt (show (0 : Real) <= 2 by norm_num), Real.sqrt_nonneg 2]
  have restored := past.comp measurable_id (measurable_id.div_const (Real.sqrt 2 - 1))
  apply a_nonconstant_gaussian_is_not_independent_of_itself
  convert restored using 1
  funext history
  simp only [Function.comp_apply, id_eq]
  symm
  exact mul_div_cancel_left₀ history (ne_of_gt coefficientPositive)

theorem all_gaussian_marginals_do_not_determine_independent_dynamics :
    gaussianMarginalPaths.PhysicalAt /\
      (∀ time, 0 < time -> gaussianMarginalPaths.displacementLaw () time =
        (GaussianDisplacement.observation (1 / 2) time).law) /\
      ¬gaussianMarginalPaths.IndependentMeshIncrementsAt 1 :=
  ⟨gaussian_marginal_paths_are_physical,
    gaussian_marginal_paths_match_every_diffusive_one_time_law,
    gaussian_marginal_paths_fail_mesh_independence⟩

noncomputable def shiftedGaussianMarginalPaths : Trajectories Unit :=
  gaussianMarginalPaths.translated (fun _particle => 3)

theorem shifted_gaussian_paths_are_physical : shiftedGaussianMarginalPaths.PhysicalAt := by
  refine ⟨gaussian_marginal_paths_are_physical.1, ?_⟩
  intro particle time
  have same : shiftedGaussianMarginalPaths.relativePosition particle time =
      gaussianMarginalPaths.relativePosition particle time := by
    funext history
    exact gaussianMarginalPaths.relative_positions_ignore_individual_constant_origins _ particle time history
  rw [same]
  exact gaussian_marginal_paths_are_physical.2 particle time

theorem shifted_gaussian_paths_have_shifted_origins :
    shiftedGaussianMarginalPaths.FixedOriginsAt (fun _particle => 3) := by
  intro particle history
  simp [shiftedGaussianMarginalPaths, Trajectories.translated, gaussianMarginalPaths]

theorem equal_relative_laws_and_population_mass_do_not_align_initial_profiles :
    gaussianMarginalPaths.PhysicalAt /\ shiftedGaussianMarginalPaths.PhysicalAt /\
      (∀ time, shiftedGaussianMarginalPaths.displacementLaw () time =
        gaussianMarginalPaths.displacementLaw () time) /\
      (∀ time, gaussianMarginalPaths.positionCountMeasure {()} time Set.univ = 1 /\
        shiftedGaussianMarginalPaths.positionCountMeasure {()} time Set.univ = 1) /\
      gaussianMarginalPaths.positionCountMeasure {()} 0 ≠
        shiftedGaussianMarginalPaths.positionCountMeasure {()} 0 := by
  refine ⟨gaussian_marginal_paths_are_physical, shifted_gaussian_paths_are_physical,
    fun time => gaussianMarginalPaths.changing_individual_origins_preserves_displacement_laws _ () time, ?_, ?_⟩
  · intro time
    have first := gaussianMarginalPaths.actual_position_count_measure_has_selected_population_mass
      gaussian_marginal_paths_are_physical _ gaussian_marginal_paths_have_fixed_origins {()} time
    have second := shiftedGaussianMarginalPaths.actual_position_count_measure_has_selected_population_mass
      shifted_gaussian_paths_are_physical _ shifted_gaussian_paths_have_shifted_origins {()} time
    simpa only [Finset.card_singleton, Nat.cast_one] using And.intro first second
  · intro same
    simp only [Trajectories.positionCountMeasure, Finset.sum_singleton] at same
    rw [gaussianMarginalPaths.fixed_origin_initial_position_law_is_dirac
      gaussian_marginal_paths_are_physical _ gaussian_marginal_paths_have_fixed_origins,
      shiftedGaussianMarginalPaths.fixed_origin_initial_position_law_is_dirac
        shifted_gaussian_paths_are_physical _ shifted_gaussian_paths_have_shifted_origins] at same
    have singleton := congrArg (fun law : Measure Real => law {0}) same
    norm_num [Measure.dirac_apply, Set.mem_singleton_iff] at singleton

end Countermodels
end ParticleRelativeCoordinates

namespace FiniteStepExpansion

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

/-- The finite-step density and the density of a retained continuum model are
separate instances of this data. No equality between them is built in. -/
structure Model where
  density : Real -> Real -> Real
  kernel : Real -> Real
  duration : Real

namespace Model

def timeDerivative (model : Model) (position time : Real) : Real :=
  deriv (model.density position) time

def firstSpatialDerivative (model : Model) (position time : Real) : Real :=
  deriv (fun location => model.density location time) position

def secondSpatialDerivative (model : Model) (position time : Real) : Real :=
  deriv (fun location => model.firstSpatialDerivative location time) position

def diffusion (model : Model) : Real :=
  (1 / model.duration) * ∫ displacement, (displacement ^ 2 / 2) * model.kernel displacement

def PhysicalKernelAt (model : Model) : Prop :=
  0 < model.duration /\ (∀ displacement, 0 <= model.kernel displacement) /\
    Integrable model.kernel volume /\ (∫ displacement, model.kernel displacement) = 1 /\
    (∀ displacement, model.kernel displacement = model.kernel (-displacement)) /\
    Integrable (fun displacement => displacement * model.kernel displacement) volume /\
    Integrable (fun displacement => (displacement ^ 2 / 2) * model.kernel displacement) volume /\
    0 < model.diffusion

def stepLaw (model : Model) : Measure Real :=
  volume.withDensity (fun displacement => ENNReal.ofReal (model.kernel displacement))

theorem physical_kernel_defines_a_probability_law (model : Model) (physical : model.PhysicalKernelAt) :
    IsProbabilityMeasure model.stepLaw := by
  constructor
  rw [stepLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal physical.2.2.1 (ae_of_all _ physical.2.1), physical.2.2.2.1]
  norm_num

def SmoothAt (model : Model) (position time : Real) : Prop :=
  DifferentiableAt Real (model.density position) time /\
    DifferentiableAt Real (fun location => model.density location time) position /\
    DifferentiableAt Real (fun location => model.firstSpatialDerivative location time) position

def transitionIntegrand (model : Model) (position time displacement : Real) : Real :=
  model.density (position + displacement) time * model.kernel displacement

def ExactTransitionAt (model : Model) (position time : Real) : Prop :=
  Integrable (model.transitionIntegrand position time) volume /\
    model.density position (time + model.duration) = ∫ displacement, model.transitionIntegrand position time displacement

def retainedSpatialPolynomial (model : Model) (position time displacement : Real) : Real :=
  model.density position time + displacement * model.firstSpatialDerivative position time +
    (displacement ^ 2 / 2) * model.secondSpatialDerivative position time

def temporalResidual (model : Model) (position time : Real) : Real :=
  model.density position (time + model.duration) - model.density position time -
    model.duration * model.timeDerivative position time

def spatialResidual (model : Model) (position time displacement : Real) : Real :=
  model.density (position + displacement) time - model.retainedSpatialPolynomial position time displacement

def integratedSpatialResidual (model : Model) (position time : Real) : Real :=
  ∫ displacement, model.spatialResidual position time displacement * model.kernel displacement

/-- The source's retained first temporal and second spatial orders. This is
a balance imposed on the reduced description, not an assertion that the
remainders of the finite-step description vanish. -/
def RetainedBalanceAt (model : Model) (position time : Real) : Prop :=
  model.density position time + model.duration * model.timeDerivative position time =
    ∫ displacement, model.retainedSpatialPolynomial position time displacement * model.kernel displacement

theorem symmetric_kernel_has_zero_first_moment (model : Model)
    (physical : model.PhysicalKernelAt) :
    (∫ displacement, displacement * model.kernel displacement) = 0 := by
  have reflected := integral_neg_eq_self (fun displacement : Real => displacement * model.kernel displacement) volume
  have odd : (fun displacement : Real => -displacement * model.kernel (-displacement)) =
      (fun displacement => -(displacement * model.kernel displacement)) := by
    funext displacement
    rw [← physical.2.2.2.2.1 displacement]
    ring
  rw [odd, integral_neg] at reflected
  linarith

theorem physical_kernel_integral_is_the_weighted_density_integral (model : Model)
    (physical : model.PhysicalKernelAt) (observable : Real -> Real) :
    (∫ displacement, observable displacement ∂model.stepLaw) =
      ∫ displacement, model.kernel displacement * observable displacement := by
  have measurableDensity := physical.2.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [stepLaw, integral_withDensity_eq_integral_toReal_smul₀ measurableDensity
    (ae_of_all _ fun displacement => ENNReal.ofReal_lt_top) observable]
  simp only [ENNReal.toReal_ofReal (physical.2.1 _), smul_eq_mul]

theorem physical_step_law_has_zero_mean (model : Model) (physical : model.PhysicalKernelAt) :
    (∫ displacement : Real, displacement ∂model.stepLaw) = 0 := by
  rw [model.physical_kernel_integral_is_the_weighted_density_integral physical]
  simpa only [mul_comm] using model.symmetric_kernel_has_zero_first_moment physical

theorem physical_step_law_has_integrable_squared_displacement (model : Model)
    (physical : model.PhysicalKernelAt) :
    Integrable (fun displacement : Real => displacement ^ 2) model.stepLaw := by
  have weightedSquare : Integrable (fun displacement => model.kernel displacement * displacement ^ 2) := by
    convert physical.2.2.2.2.2.2.1.const_mul (2 : Real) using 1
    funext displacement
    ring
  have measurableDensity := physical.2.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  apply (integrable_withDensity_iff_integrable_smul₀' measurableDensity
    (ae_of_all _ fun displacement => ENNReal.ofReal_lt_top)).2
  simpa only [ENNReal.toReal_ofReal (physical.2.1 _), smul_eq_mul] using weightedSquare

theorem physical_step_law_has_square_integrable_displacement (model : Model)
    (physical : model.PhysicalKernelAt) : MemLp (fun displacement : Real => displacement) 2 model.stepLaw :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
    (model.physical_step_law_has_integrable_squared_displacement physical)

theorem physical_step_law_has_the_source_second_moment (model : Model)
    (physical : model.PhysicalKernelAt) :
    (∫ displacement : Real, displacement ^ 2 ∂model.stepLaw) =
      2 * model.diffusion * model.duration := by
  rw [model.physical_kernel_integral_is_the_weighted_density_integral physical]
  calc
    _ = ∫ displacement, 2 * ((displacement ^ 2 / 2) * model.kernel displacement) := by
      apply integral_congr_ae
      filter_upwards [] with displacement
      ring
    _ = 2 * ∫ displacement, (displacement ^ 2 / 2) * model.kernel displacement :=
      integral_const_mul _ _
    _ = _ := by
      rw [diffusion]
      field_simp [ne_of_gt physical.1]

theorem actual_mesh_steps_have_probability_moments (model : Model)
    (physical : model.PhysicalKernelAt) {Particle : Type u}
    (paths : ParticleRelativeCoordinates.Trajectories Particle) (historyPhysical : paths.PhysicalAt)
    (stationary : paths.StationaryMeshLawAt model.duration model.stepLaw) (particle : Particle) (count : Nat) :
    StochasticDisplacement.ProbabilityMomentDataAt (paths.meshProcess particle model.duration) count := by
  refine ⟨historyPhysical.1, ?_⟩
  intro step _stepMem _axis
  have moment : MemLp (fun displacement : Real => displacement) 2
      (paths.law.map (paths.meshIncrement particle model.duration step)) := by
    rw [stationary particle step]
    exact model.physical_step_law_has_square_integrable_displacement physical
  exact moment.comp_of_map (paths.mesh_increment_is_measurable historyPhysical particle model.duration step).aemeasurable

theorem actual_mesh_steps_are_centered (model : Model)
    (physical : model.PhysicalKernelAt) {Particle : Type u}
    (paths : ParticleRelativeCoordinates.Trajectories Particle) (historyPhysical : paths.PhysicalAt)
    (stationary : paths.StationaryMeshLawAt model.duration model.stepLaw) (particle : Particle) (count : Nat) :
    StochasticDisplacement.CenteredStepsAt (paths.meshProcess particle model.duration) count := by
  intro step _stepMem _axis
  change (∫ history, paths.meshIncrement particle model.duration step history ∂paths.law) = 0
  rw [← integral_map (paths.mesh_increment_is_measurable historyPhysical particle model.duration step).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun displacement : Real => displacement)
      (paths.law.map (paths.meshIncrement particle model.duration step)))]
  rw [stationary particle step]
  exact model.physical_step_law_has_zero_mean physical

theorem actual_mesh_steps_have_the_source_second_moment (model : Model)
    (physical : model.PhysicalKernelAt) {Particle : Type u}
    (paths : ParticleRelativeCoordinates.Trajectories Particle) (historyPhysical : paths.PhysicalAt)
    (stationary : paths.StationaryMeshLawAt model.duration model.stepLaw) (particle : Particle) (step : Nat) :
    StochasticDisplacement.stepCrossMoment (paths.meshProcess particle model.duration) step step =
      2 * model.diffusion * model.duration := by
  simp only [StochasticDisplacement.stepCrossMoment, ParticleRelativeCoordinates.Trajectories.meshProcess,
    StochasticDisplacement.dotProduct, Fin.sum_univ_one, ← pow_two]
  rw [← integral_map (paths.mesh_increment_is_measurable historyPhysical particle model.duration step).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun displacement : Real => displacement ^ 2)
      (paths.law.map (paths.meshIncrement particle model.duration step)))]
  rw [stationary particle step]
  exact model.physical_step_law_has_the_source_second_moment physical

theorem actual_mesh_process_has_exact_linear_mean_square (model : Model)
    (physical : model.PhysicalKernelAt) {Particle : Type u}
    (paths : ParticleRelativeCoordinates.Trajectories Particle) (historyPhysical : paths.PhysicalAt)
    (independent : paths.IndependentMeshIncrementsAt model.duration)
    (stationary : paths.StationaryMeshLawAt model.duration model.stepLaw) (particle : Particle) (count : Nat) :
    StochasticDisplacement.meanSquareDisplacement (paths.meshProcess particle model.duration) count =
      (count : Real) * (2 * model.diffusion * model.duration) :=
  StochasticDisplacement.independent_centered_steps_give_linear_mean_square _ count
    (model.actual_mesh_steps_have_probability_moments physical paths historyPhysical stationary particle count)
    (model.actual_mesh_steps_are_centered physical paths historyPhysical stationary particle count)
    (paths.independent_mesh_process_has_pairwise_independent_steps model.duration independent particle count)
    _ (fun step _ => model.actual_mesh_steps_have_the_source_second_moment physical paths historyPhysical stationary particle step)

theorem actual_mesh_history_has_exact_diffusive_square_expectation (model : Model)
    (physical : model.PhysicalKernelAt) {Particle : Type u}
    (paths : ParticleRelativeCoordinates.Trajectories Particle) (historyPhysical : paths.PhysicalAt)
    (independent : paths.IndependentMeshIncrementsAt model.duration)
    (stationary : paths.StationaryMeshLawAt model.duration model.stepLaw) (particle : Particle) (count : Nat) :
    Integrable (fun history => paths.relativePosition particle (count * model.duration) history ^ 2) paths.law /\
      (∫ history, paths.relativePosition particle (count * model.duration) history ^ 2 ∂paths.law) =
        2 * model.diffusion * (count * model.duration) := by
  have momentData := model.actual_mesh_steps_have_probability_moments physical paths historyPhysical stationary particle count
  have observation := StochasticDisplacement.probability_moment_data_gives_physical_prefix_observation
    (paths.meshProcess particle model.duration) count momentData
  have squares := (observation.2 0).integrable_sq
  change Integrable (fun history =>
    (StochasticDisplacement.observationAt (paths.meshProcess particle model.duration) count).displacement history 0 ^ 2) paths.law at squares
  simp_rw [paths.mesh_observation_is_the_actual_relative_position] at squares
  refine ⟨squares, ?_⟩
  have mean := model.actual_mesh_process_has_exact_linear_mean_square physical paths historyPhysical
    independent stationary particle count
  simp only [StochasticDisplacement.meanSquareDisplacement, StochasticDisplacement.squaredLength,
    Fin.sum_univ_one, StochasticDisplacement.prefixDisplacement,
    ParticleRelativeCoordinates.Trajectories.meshProcess] at mean
  simp_rw [paths.mesh_increments_sum_to_the_same_trajectory] at mean
  rw [mean]
  ring

theorem retained_polynomial_is_integrable (model : Model) (physical : model.PhysicalKernelAt)
    (position time : Real) :
    Integrable (fun displacement => model.retainedSpatialPolynomial position time displacement *
      model.kernel displacement) volume := by
  have expansion : (fun displacement => model.retainedSpatialPolynomial position time displacement * model.kernel displacement) =
      (fun displacement => model.density position time * model.kernel displacement +
        model.firstSpatialDerivative position time * (displacement * model.kernel displacement) +
        model.secondSpatialDerivative position time * ((displacement ^ 2 / 2) * model.kernel displacement)) := by
    funext displacement
    unfold retainedSpatialPolynomial
    ring
  rw [expansion]
  exact ((physical.2.2.1.const_mul _).add (physical.2.2.2.2.2.1.const_mul _)).add
    (physical.2.2.2.2.2.2.1.const_mul _)

theorem integrating_retained_orders_gives_diffusion_term (model : Model)
    (physical : model.PhysicalKernelAt) (position time : Real) :
    (∫ displacement, model.retainedSpatialPolynomial position time displacement * model.kernel displacement) =
      model.density position time + model.duration * model.diffusion * model.secondSpatialDerivative position time := by
  have expansion : (fun displacement => model.retainedSpatialPolynomial position time displacement * model.kernel displacement) =
      (fun displacement => model.density position time * model.kernel displacement +
        model.firstSpatialDerivative position time * (displacement * model.kernel displacement) +
        model.secondSpatialDerivative position time * ((displacement ^ 2 / 2) * model.kernel displacement)) := by
    funext displacement
    unfold retainedSpatialPolynomial
    ring
  have baseIntegrable := physical.2.2.1.const_mul (model.density position time)
  have firstIntegrable := physical.2.2.2.2.2.1.const_mul (model.firstSpatialDerivative position time)
  have secondIntegrable := physical.2.2.2.2.2.2.1.const_mul (model.secondSpatialDerivative position time)
  have split : (∫ displacement, model.density position time * model.kernel displacement +
        model.firstSpatialDerivative position time * (displacement * model.kernel displacement) +
        model.secondSpatialDerivative position time * ((displacement ^ 2 / 2) * model.kernel displacement)) =
      (∫ displacement, model.density position time * model.kernel displacement +
        model.firstSpatialDerivative position time * (displacement * model.kernel displacement)) +
      ∫ displacement, model.secondSpatialDerivative position time * ((displacement ^ 2 / 2) * model.kernel displacement) := by
    simpa only [Pi.add_apply] using integral_add (baseIntegrable.add firstIntegrable) secondIntegrable
  rw [expansion, split, integral_add baseIntegrable firstIntegrable]
  simp only [integral_const_mul, physical.2.2.2.1, symmetric_kernel_has_zero_first_moment model physical,
    mul_one, mul_zero, add_zero]
  unfold diffusion
  field_simp [ne_of_gt physical.1]

theorem finite_step_balance_retains_actual_residual (model : Model)
    (physical : model.PhysicalKernelAt) (position time : Real)
    (transition : model.ExactTransitionAt position time) :
    model.timeDerivative position time - model.diffusion * model.secondSpatialDerivative position time =
      (model.integratedSpatialResidual position time - model.temporalResidual position time) / model.duration := by
  have residual : model.integratedSpatialResidual position time =
      model.density position (time + model.duration) -
        (model.density position time + model.duration * model.diffusion * model.secondSpatialDerivative position time) := by
    have integrand : (fun displacement => model.spatialResidual position time displacement * model.kernel displacement) =
        (fun displacement => model.transitionIntegrand position time displacement -
          model.retainedSpatialPolynomial position time displacement * model.kernel displacement) := by
      funext displacement
      simp only [spatialResidual, transitionIntegrand]
      ring
    unfold integratedSpatialResidual
    rw [integrand, integral_sub transition.1 (retained_polynomial_is_integrable model physical position time),
      ← transition.2, integrating_retained_orders_gives_diffusion_term model physical position time]
  rw [residual]
  unfold temporalResidual
  field_simp [ne_of_gt physical.1]
  ring

theorem retained_balance_derives_diffusion_equation (model : Model)
    (physical : model.PhysicalKernelAt) (position time : Real)
    (balance : model.RetainedBalanceAt position time) :
    model.timeDerivative position time = model.diffusion * model.secondSpatialDerivative position time := by
  rw [RetainedBalanceAt, integrating_retained_orders_gives_diffusion_term model physical position time] at balance
  have product : model.duration * (model.timeDerivative position time -
      model.diffusion * model.secondSpatialDerivative position time) = 0 := by nlinarith only [balance]
  exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left (ne_of_gt physical.1))

theorem exact_diffusion_requires_residual_cancellation (model : Model)
    (physical : model.PhysicalKernelAt) (position time : Real)
    (transition : model.ExactTransitionAt position time) :
    model.timeDerivative position time = model.diffusion * model.secondSpatialDerivative position time ↔
      model.integratedSpatialResidual position time = model.temporalResidual position time := by
  rw [← sub_eq_zero, finite_step_balance_retains_actual_residual model physical position time transition,
    div_eq_zero_iff, or_iff_left (ne_of_gt physical.1), sub_eq_zero]

theorem bounded_residuals_control_rate_error (model : Model) (physical : model.PhysicalKernelAt)
    (position time spatialTolerance temporalTolerance : Real)
    (transition : model.ExactTransitionAt position time)
    (spatialBound : |model.integratedSpatialResidual position time| <= model.duration * spatialTolerance)
    (temporalBound : |model.temporalResidual position time| <= model.duration * temporalTolerance) :
    |model.timeDerivative position time - model.diffusion * model.secondSpatialDerivative position time| <=
      spatialTolerance + temporalTolerance := by
  rw [finite_step_balance_retains_actual_residual model physical position time transition,
    abs_div, abs_of_pos physical.1]
  apply (div_le_iff₀ physical.1).2
  have triangle := abs_sub (model.integratedSpatialResidual position time) (model.temporalResidual position time)
  nlinarith only [triangle, spatialBound, temporalBound]

def timeRate (model : Model) (point : Real × Real) : Real := model.timeDerivative point.1 point.2

def diffusionRate (model : Model) (point : Real × Real) : Real :=
  model.diffusion * model.secondSpatialDerivative point.1 point.2

def PhysicalEvolutionOn (model : Model) (region : Set (Real × Real)) : Prop :=
  model.PhysicalKernelAt /\ region.Nonempty /\ ∀ point ∈ region,
    0 < point.2 /\ 0 <= model.density point.1 point.2 /\
      model.SmoothAt point.1 point.2 /\ model.ExactTransitionAt point.1 point.2

/-- This compares actual instantaneous rates. It supplies neither closeness
of entire density evolutions nor an empirical error estimate. -/
def rateApproximationContext (model : Model) :
    ApproximationContext ((Real × Real) -> Real) (Set (Real × Real)) (Real × Real) Real Real where
  predictions :=
    { observableIn := fun point region => point ∈ region
      predicts := fun description point value => value = description point }
  validity :=
    { validAt := fun description region => model.PhysicalEvolutionOn region /\
        (description = model.timeRate ∨ description = model.diffusionRate) }
  agreesWithin := fun accuracy approximate target => 0 <= accuracy /\ |approximate - target| <= accuracy

/-- Extra quantitative hypotheses turn the source's omitted terms into a
nonempty controlled rate comparison. The source itself gives no such bound. -/
theorem bounded_remainders_give_controlled_rate_approximation (model : Model)
    (region : Set (Real × Real)) (evolution : model.PhysicalEvolutionOn region)
    (spatialTolerance temporalTolerance : Real)
    (spatialNonnegative : 0 <= spatialTolerance) (temporalNonnegative : 0 <= temporalTolerance)
    (spatialBound : ∀ point ∈ region,
      |model.integratedSpatialResidual point.1 point.2| <= model.duration * spatialTolerance)
    (temporalBound : ∀ point ∈ region,
      |model.temporalResidual point.1 point.2| <= model.duration * temporalTolerance) :
    model.rateApproximationContext.ControlledApproximation model.diffusionRate model.timeRate
      region (fun point => 0 < point.2) (spatialTolerance + temporalTolerance) := by
  refine ⟨⟨evolution, Or.inr rfl⟩, ⟨evolution, Or.inl rfl⟩, ?_, ?_⟩
  · obtain ⟨point, inside⟩ := evolution.2.1
    exact ⟨point, model.timeRate point, (evolution.2.2 point inside).1, inside, rfl⟩
  · intro point _positiveTime inside target predicted
    change target = model.timeRate point at predicted
    subst target
    refine ⟨model.diffusionRate point, rfl, add_nonneg spatialNonnegative temporalNonnegative, ?_⟩
    rw [abs_sub_comm]
    exact model.bounded_residuals_control_rate_error evolution.1 point.1 point.2 spatialTolerance temporalTolerance
      (evolution.2.2 point inside).2.2.2 (spatialBound point inside) (temporalBound point inside)

theorem controlled_rate_approximation_has_an_actual_comparison (model : Model)
    (region : Set (Real × Real)) (accuracy : Real)
    (controlled : model.rateApproximationContext.ControlledApproximation model.diffusionRate model.timeRate
      region (fun point => 0 < point.2) accuracy) :
    ∃ point ∈ region, 0 < point.2 /\ |model.diffusionRate point - model.timeRate point| <= accuracy := by
  obtain ⟨point, target, approximate, positiveTime, inside, targetPrediction, approximatePrediction, agreement⟩ :=
    PhysicsLogic.Paradigm.ScaleAndRegime.controlled_approximation_contains_matched_prediction
      model.rateApproximationContext _ _ _ _ _ controlled
  change target = model.timeRate point at targetPrediction
  change approximate = model.diffusionRate point at approximatePrediction
  exact ⟨point, inside, positiveTime, by simpa only [← targetPrediction, ← approximatePrediction] using agreement.2⟩

end Model

namespace Countermodels

open ProbabilityTheory

/-- A positive spatially homogeneous local density with an unresolved
within-step time interpolation. This is not a finite-particle Gaussian
point-source solution. It tests the inference from finite-step balance. -/
def periodicDensity (amplitude : Real) : Model where
  density := fun _position time => 2 + amplitude * Real.sin (2 * Real.pi * time)
  kernel := gaussianPDFReal 0 2
  duration := 1

private theorem gaussian_weight_preserves_integrability (f : Real -> Real)
    (integrable : Integrable f (gaussianReal 0 2)) :
    Integrable (fun displacement => f displacement * gaussianPDFReal 0 2 displacement) volume := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (2 : NNReal) ≠ 0)] at integrable
  have weighted := (integrable_withDensity_iff (measurable_gaussianPDF 0 2)
    (ae_of_all _ fun _ => gaussianPDF_lt_top)).1 integrable
  simpa only [toReal_gaussianPDF] using weighted

theorem periodic_density_kernel_has_positive_diffusivity (amplitude : Real) :
    (periodicDensity amplitude).PhysicalKernelAt /\ (periodicDensity amplitude).diffusion = 1 := by
  have firstIntegrable : Integrable (fun displacement : Real => displacement) (gaussianReal 0 2) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  have squareIntegrable : Integrable (fun displacement : Real => displacement ^ 2) (gaussianReal 0 2) := by
    have squareMemLp : MemLp (fun displacement : Real => displacement) 2 (gaussianReal 0 2) := memLp_id_gaussianReal 2
    exact squareMemLp.integrable_sq
  have variance := variance_fun_id_gaussianReal (μ := 0) (v := 2)
  rw [variance_eq_integral measurable_id'.aemeasurable] at variance
  have secondMoment : (∫ displacement : Real, displacement ^ 2 ∂gaussianReal 0 2) = 2 := by
    simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_ofNat] using variance
  have halfSecondMoment : (∫ displacement : Real, (displacement ^ 2 / 2) * gaussianPDFReal 0 2 displacement) = 1 := by
    have integralLaw := integral_gaussianReal_eq_integral_smul
      (μ := 0) (v := 2) (f := fun displacement : Real => displacement ^ 2 / 2) (by norm_num)
    rw [integral_div, secondMoment] at integralLaw
    simpa only [smul_eq_mul, mul_comm, show (2 : Real) / 2 = 1 by norm_num] using integralLaw.symm
  have diffusion : (periodicDensity amplitude).diffusion = 1 := by
    change (1 / (1 : Real)) * (∫ displacement, (displacement ^ 2 / 2) * gaussianPDFReal 0 2 displacement) = 1
    rw [halfSecondMoment]
    norm_num
  refine ⟨⟨by norm_num [periodicDensity], gaussianPDFReal_nonneg 0 2,
    integrable_gaussianPDFReal 0 2, integral_gaussianPDFReal_eq_one 0 (by norm_num), ?_,
    gaussian_weight_preserves_integrability _ firstIntegrable,
    gaussian_weight_preserves_integrability _ (squareIntegrable.div_const 2), by rw [diffusion]; norm_num⟩, diffusion⟩
  intro displacement
  simp [periodicDensity, gaussianPDFReal]

theorem periodic_density_has_actual_derivatives (amplitude position time : Real) :
    (periodicDensity amplitude).timeDerivative position time = amplitude * Real.cos (2 * Real.pi * time) * (2 * Real.pi) /\
      (periodicDensity amplitude).firstSpatialDerivative position time = 0 /\
      (periodicDensity amplitude).secondSpatialDerivative position time = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have derivative := (((hasDerivAt_id time).const_mul (2 * Real.pi)).sin.const_mul amplitude).const_add 2
    simpa [Model.timeDerivative, periodicDensity, mul_assoc] using derivative.deriv
  · simp [Model.firstSpatialDerivative, periodicDensity]
  · simp [Model.secondSpatialDerivative, Model.firstSpatialDerivative, periodicDensity]

theorem periodic_density_is_smooth (amplitude position time : Real) :
    (periodicDensity amplitude).SmoothAt position time := by
  refine ⟨?_, ?_, ?_⟩
  · change DifferentiableAt Real (fun time => 2 + amplitude * Real.sin (2 * Real.pi * time)) time
    fun_prop
  · exact differentiableAt_const _
  · simp only [Model.firstSpatialDerivative, periodicDensity, deriv_const]
    exact differentiableAt_const _

theorem periodic_density_is_positive (amplitude : Real) (nonnegative : 0 <= amplitude)
    (small : amplitude <= 1) (position time : Real) : 0 < (periodicDensity amplitude).density position time := by
  have lower := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (2 * Real.pi * time)) nonnegative
  change 0 < 2 + amplitude * Real.sin (2 * Real.pi * time)
  nlinarith only [lower, small]

theorem periodic_density_satisfies_exact_finite_transition (amplitude position time : Real) :
    (periodicDensity amplitude).ExactTransitionAt position time := by
  refine ⟨(integrable_gaussianPDFReal 0 2).const_mul (2 + amplitude * Real.sin (2 * Real.pi * time)), ?_⟩
  change 2 + amplitude * Real.sin (2 * Real.pi * (time + 1)) =
    ∫ displacement, (2 + amplitude * Real.sin (2 * Real.pi * time)) * gaussianPDFReal 0 2 displacement
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 (by norm_num), mul_one,
    show 2 * Real.pi * (time + 1) = 2 * Real.pi * time + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

def selectedRegion : Set (Real × Real) := {(0, 1)}

theorem periodic_density_realizes_positive_finite_step_evolution (amplitude : Real)
    (nonnegative : 0 <= amplitude) (small : amplitude <= 1) :
    (periodicDensity amplitude).PhysicalEvolutionOn selectedRegion := by
  refine ⟨(periodic_density_kernel_has_positive_diffusivity amplitude).1, ⟨(0, 1), by simp [selectedRegion]⟩, ?_⟩
  intro point inside
  have pointEq : point = (0, 1) := inside
  subst point
  exact ⟨by norm_num, (periodic_density_is_positive amplitude nonnegative small 0 1).le,
    periodic_density_is_smooth amplitude 0 1, periodic_density_satisfies_exact_finite_transition amplitude 0 1⟩

theorem periodic_density_has_nonzero_diffusion_defect (amplitude : Real) (positive : 0 < amplitude) :
    (periodicDensity amplitude).timeDerivative 0 1 ≠
      (periodicDensity amplitude).diffusion * (periodicDensity amplitude).secondSpatialDerivative 0 1 := by
  rw [(periodic_density_has_actual_derivatives amplitude 0 1).1,
    (periodic_density_has_actual_derivatives amplitude 0 1).2.2]
  simp only [mul_one, Real.cos_two_pi, mul_zero]
  exact ne_of_gt (by positivity)

theorem periodic_density_retains_actual_remainders (amplitude : Real) :
    (periodicDensity amplitude).integratedSpatialResidual 0 1 = 0 /\
      (periodicDensity amplitude).temporalResidual 0 1 = -(2 * Real.pi * amplitude) := by
  have spatial : (periodicDensity amplitude).integratedSpatialResidual 0 1 = 0 := by
    simp [Model.integratedSpatialResidual, Model.spatialResidual, Model.retainedSpatialPolynomial,
      Model.firstSpatialDerivative, Model.secondSpatialDerivative, periodicDensity]
  have identity := (periodicDensity amplitude).finite_step_balance_retains_actual_residual
    (periodic_density_kernel_has_positive_diffusivity amplitude).1 0 1
    (periodic_density_satisfies_exact_finite_transition amplitude 0 1)
  rw [spatial, (periodic_density_has_actual_derivatives amplitude 0 1).1,
    (periodic_density_has_actual_derivatives amplitude 0 1).2.2] at identity
  change amplitude * Real.cos (2 * Real.pi * 1) * (2 * Real.pi) - _ * 0 =
    (0 - (periodicDensity amplitude).temporalResidual 0 1) / 1 at identity
  simp only [mul_one, Real.cos_two_pi, mul_zero, sub_zero, zero_sub, div_one] at identity
  exact ⟨spatial, by linarith only [identity]⟩

theorem finite_transition_does_not_imply_exact_diffusion :
    (periodicDensity 1).PhysicalEvolutionOn selectedRegion /\
      ¬((periodicDensity 1).timeDerivative 0 1 =
        (periodicDensity 1).diffusion * (periodicDensity 1).secondSpatialDerivative 0 1) :=
  ⟨periodic_density_realizes_positive_finite_step_evolution 1 (by norm_num) (by norm_num),
    periodic_density_has_nonzero_diffusion_defect 1 (by norm_num)⟩

theorem arbitrarily_small_rate_control_is_not_exact_diffusion (amplitude : Real)
    (positive : 0 < amplitude) (small : amplitude <= 1) :
    (periodicDensity amplitude).rateApproximationContext.ControlledApproximation
        (periodicDensity amplitude).diffusionRate (periodicDensity amplitude).timeRate selectedRegion
        (fun point => 0 < point.2) (2 * Real.pi * amplitude) /\
      ¬((periodicDensity amplitude).timeDerivative 0 1 =
        (periodicDensity amplitude).diffusion * (periodicDensity amplitude).secondSpatialDerivative 0 1) := by
  refine ⟨?_, periodic_density_has_nonzero_diffusion_defect amplitude positive⟩
  have control := (periodicDensity amplitude).bounded_remainders_give_controlled_rate_approximation selectedRegion
    (periodic_density_realizes_positive_finite_step_evolution amplitude positive.le small)
    0 (2 * Real.pi * amplitude) (by norm_num) (by positivity) ?_ ?_
  · simpa only [zero_add] using control
  · intro point inside
    have pointEq : point = (0, 1) := inside
    subst point
    rw [(periodic_density_retains_actual_remainders amplitude).1]
    simp
  · intro point inside
    have pointEq : point = (0, 1) := inside
    subst point
    rw [(periodic_density_retains_actual_remainders amplitude).2, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * Real.pi * amplitude)]
    simp [periodicDensity]

end Countermodels
end
end FiniteStepExpansion

namespace DensityModelComparison

open MeasureTheory

noncomputable def countMeasure (density : Real -> Real) : Measure Real :=
  volume.withDensity (fun position => ENNReal.ofReal (density position))

noncomputable def integratedAbsoluteError (finiteDensity continuumDensity : Real -> Real) : Real :=
  ∫ position, |finiteDensity position - continuumDensity position|

theorem actual_count_in_a_bin_is_the_density_integral
    (density : Real -> Real) (integrable : Integrable density)
    (nonnegative : ∀ position, 0 <= density position) (bin : Set Real) (measurableBin : MeasurableSet bin) :
    (countMeasure density).real bin = ∫ position in bin, density position := by
  rw [measureReal_def, countMeasure,
    withDensity_apply (μ := (volume : Measure Real)) (fun position : Real => ENNReal.ofReal (density position)) measurableBin,
    ← ofReal_integral_eq_lintegral_ofReal integrable.integrableOn
      (Filter.Eventually.of_forall nonnegative),
    ENNReal.toReal_ofReal (integral_nonneg nonnegative)]

theorem integrated_density_error_controls_actual_bin_counts
    (finiteDensity continuumDensity : Real -> Real)
    (finiteIntegrable : Integrable finiteDensity) (continuumIntegrable : Integrable continuumDensity)
    (finiteNonnegative : ∀ position, 0 <= finiteDensity position)
    (continuumNonnegative : ∀ position, 0 <= continuumDensity position)
    (bin : Set Real) (measurableBin : MeasurableSet bin) :
    |(countMeasure finiteDensity).real bin - (countMeasure continuumDensity).real bin| <=
      integratedAbsoluteError finiteDensity continuumDensity := by
  rw [actual_count_in_a_bin_is_the_density_integral finiteDensity finiteIntegrable finiteNonnegative bin measurableBin,
    actual_count_in_a_bin_is_the_density_integral continuumDensity continuumIntegrable continuumNonnegative bin measurableBin,
    ← integral_sub finiteIntegrable.integrableOn continuumIntegrable.integrableOn]
  calc
    _ <= ∫ position in bin, |finiteDensity position - continuumDensity position| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun position : Real => finiteDensity position - continuumDensity position)
    _ <= integratedAbsoluteError finiteDensity continuumDensity := by
      simpa only [Real.norm_eq_abs, integratedAbsoluteError] using
        setIntegral_le_integral (s := bin) (finiteIntegrable.sub continuumIntegrable).norm
          (Filter.Eventually.of_forall fun position => norm_nonneg (finiteDensity position - continuumDensity position))

theorem bounded_density_error_gives_an_actual_bin_count_interval
    (finiteDensity continuumDensity : Real -> Real)
    (finiteIntegrable : Integrable finiteDensity) (continuumIntegrable : Integrable continuumDensity)
    (finiteNonnegative : ∀ position, 0 <= finiteDensity position)
    (continuumNonnegative : ∀ position, 0 <= continuumDensity position)
    (error : Real) (controlled : integratedAbsoluteError finiteDensity continuumDensity <= error)
    (bin : Set Real) (measurableBin : MeasurableSet bin) :
    (countMeasure continuumDensity).real bin - error <= (countMeasure finiteDensity).real bin /\
      (countMeasure finiteDensity).real bin <= (countMeasure continuumDensity).real bin + error := by
  have bound := abs_le.mp (le_trans
    (integrated_density_error_controls_actual_bin_counts finiteDensity continuumDensity
      finiteIntegrable continuumIntegrable finiteNonnegative continuumNonnegative bin measurableBin) controlled)
  constructor <;> linarith [bound.1, bound.2]

theorem a_positive_continuum_bin_requires_a_smaller_transfer_error
    (finiteLaw continuumLaw : Measure Real) (bin : Set Real) (error : Real)
    (controlled : |finiteLaw.real bin - continuumLaw.real bin| <= error)
    (margin : error < continuumLaw.real bin) : 0 < finiteLaw bin := by
  have positive : 0 < finiteLaw.real bin := by
    have lower := (abs_le.mp controlled).1
    linarith
  exact (ENNReal.toReal_pos_iff.mp positive).1

namespace Countermodels

theorem constant_density_has_finite_local_bin_count (level : Real) (nonnegative : 0 <= level) :
    (countMeasure (fun _position => level)).real (Set.Ioo 0 1) = level := by
  simp [countMeasure, measureReal_def, withDensity_const, Measure.smul_apply,
    Real.volume_Ioo, ENNReal.toReal_ofReal nonnegative]

theorem a_totalized_zero_density_integral_is_not_an_error_estimate :
    (∀ position : Real, 0 < (fun _ => (1 : Real)) position /\
      0 < (fun _ => (2 : Real)) position) /\
      integratedAbsoluteError (fun _ => 1) (fun _ => 2) = 0 /\
      ¬Integrable (fun _position : Real => (1 : Real)) /\
      (countMeasure (fun _ => 1)).real (Set.Ioo 0 1) = 1 /\
      (countMeasure (fun _ => 2)).real (Set.Ioo 0 1) = 2 /\
      (countMeasure (fun _ => 1)).real (Set.Ioo 0 1) ≠
        (countMeasure (fun _ => 2)).real (Set.Ioo 0 1) := by
  refine ⟨by intro position; norm_num, ?_, ?_,
    constant_density_has_finite_local_bin_count 1 (by norm_num),
    constant_density_has_finite_local_bin_count 2 (by norm_num), ?_⟩
  · norm_num [integratedAbsoluteError, integral_const, measureReal_def, Real.volume_univ]
  · simp [integrable_const_iff, isFiniteMeasure_iff]
  · rw [constant_density_has_finite_local_bin_count 1 (by norm_num),
      constant_density_has_finite_local_bin_count 2 (by norm_num)]
    norm_num

end Countermodels
end DensityModelComparison

structure BrownianTypes where
  Description : Type u
  System : Type u
  Particle : Type u
  Fluid : Type u
  Membrane : Type u
  Distribution : Type u
  Equation : Type u
  Coefficient : Type u
  Force : Type u
  Mobility : Type u
  Time : Type u
  Displacement : Type u
  MolecularCount : Type u
  Regime : Type u
  Observation : Type u

structure BrownianPredictionState (T : BrownianTypes) where
  system : T.System
  time : T.Time
  regime : T.Regime

/-- Typed name for Einstein's transition-law and point-source route. -/
inductive EinsteinRandomDisplacementDiffusionDerivation where
  | symmetricTransitionExpansionAndPointSourceSolution
deriving DecidableEq, Repr

inductive EinsteinBrownianTheory where
  | molecularKineticTheory

inductive EinsteinBrownianWorld where
  | selectedSuspendedParticleProcess

/-- Einstein's paper-local source of the shared thermal-drag mechanism. -/
inductive EinsteinThermalDragDerivation where
  | osmoticPressureStokesFluxBalanceAndGaussianSpread
deriving DecidableEq, Repr

/-- The source-specific calculation joining Einstein's two Brownian routes. -/
inductive EinsteinDiffusionThermalDragHandoffDerivation where
  | symmetricGaussianDiffusionOsmoticStokesFluxBalanceAndExactCoefficient
deriving DecidableEq, Repr

structure BrownianFramework (T : BrownianTypes) where
  molecularKineticDescription : T.Description
  classicalThermodynamicDescription : T.Description
  selectedSystem : T.System
  selectedParticle : T.Particle
  suspendedParticles : Finset T.Particle
  selectedFluid : T.Fluid
  selectedMembrane : T.Membrane
  displacementDistribution : T.Distribution
  gaussianDistribution : T.Distribution
  diffusionEquation : T.Equation
  selectedDiffusionCoefficient : T.Coefficient
  selectedForce : T.Force
  stokesMobility : T.Mobility
  mesoscopicStepTime : T.Time
  observationTime : T.Time
  rmsDisplacement : T.Displacement
  firstPredictedDisplacement : T.Displacement
  secondPredictedDisplacement : T.Displacement
  selectedMolecularCount : T.MolecularCount
  proposedObservation : T.Observation
  diluteRegime : T.Regime
  mesoscopicRegime : T.Regime
  experimentalRegime : T.Regime

  gasConstantValue : Real
  absoluteTemperatureValue : Real
  fluidFrictionCoefficientValue : Real
  particleRadiusValue : Real
  forceValueAt : T.Force → Real → Real
  numberDensityValueAt : Real → Real
  numberDensityDerivativeValueAt : Real → Real
  diffusionCoefficientValueAt : T.Coefficient → Real
  molecularCountValueAt : T.MolecularCount → Real
  timeValueAt : T.Time -> Real
  decorrelationDurationValue : Real
  relativeStepBoundValue : Real
  observationStepCount : Nat
  predictionBinValueAt : T.Displacement -> GaussianDisplacement.DisplacementBin
  suspendedParticleCountValue : Real
  stepDisplacementDensityValueAt : T.Distribution → Real → Real
  finiteStepNumberDensityValueAtTime : T.System → Real → Real → Real
  numberDensityValueAtTime : T.System → Real → Real → Real
  relativeDisplacementCountDensityValueAtTime : T.System → Real → Real → Real
  initialParticlePositionValueAt : T.Particle -> Real
  mesoscopicParticleTrajectories : ParticleRelativeCoordinates.Trajectories T.Particle
  particleTrajectories : ParticleRelativeCoordinates.Trajectories T.Particle
  gaussianFrequencyDensityValueAt : T.Distribution → Real → Real → Real
  meanSquareDisplacementValueAt : T.System → Real → Real
  rmsDisplacementValueAt : T.Displacement → Real → Real

  validAt : T.Description → T.Regime → Prop
  diluteSuspension : T.System → T.Regime → Prop
  microscopicallyVisible : T.Particle → T.Regime → Prop
  particlesSufficientlySeparated : T.System → T.Regime → Prop
  membranePassesFluidButNotParticles :
    T.Membrane → T.Fluid → T.Particle → Prop
  molecularKineticTreatsSuspendedLikeDissolved :
    T.Description → T.System → T.Regime → Prop
  classicalThermodynamicsPredictsNoWallForce :
    T.Description → T.System → T.Membrane → T.Regime → Prop
  stateVariablesComplete : T.System → T.Regime → Prop
  phaseIntegralEvaluationSupplied : T.System → T.Regime → Prop
  suspensionHasIdealOsmoticPressure :
    T.System → T.Membrane → T.Regime → Prop

  forcePositionDependentButTimeIndependent :
    T.Force → T.Regime → Prop
  thermodynamicEquilibriumProfile : T.System → T.Regime → Prop
  osmoticGradientBalancesForce :
    T.System → T.Force → T.Regime → Prop
  forceProducesDriftAtMobility :
    T.Particle → T.Force → T.Mobility → T.Regime → Prop
  stokesMobilityCalculated :
    T.Particle → T.Fluid → T.Mobility → T.Regime → Prop
  diffusionProducesOpposingFlux :
    T.System → T.Coefficient → T.Regime → Prop
  driftAndDiffusiveFluxesCancel :
    T.System → T.Force → T.Coefficient → T.Regime → Prop
  coefficientSatisfiesEinsteinRelation :
    T.Coefficient → T.Mobility → T.MolecularCount → T.Regime → Prop

  displacementLawNormalized : T.Distribution → Prop
  displacementLawSymmetric : T.Distribution → Prop
  displacementLawConcentratedOnSmallSteps :
    T.Distribution → T.Regime → Prop
  finiteSecondMoment : T.Distribution → Prop
  transitionLawTaylorExpansionValid :
    T.Distribution → T.Time → T.Regime → Prop
  higherOrderStepTermsNegligible :
    T.Distribution → T.Time → T.Regime → Prop
  equationGovernsNumberDensity :
    T.Equation → T.System → T.Regime → Prop
  coefficientIsStepVarianceRate :
    T.Coefficient → T.Distribution → T.Time → T.Regime → Prop

  pointSourceInitialCondition :
    T.System → T.Distribution → T.Regime → Prop
  pointSourceSolutionCalculated :
    T.Equation → T.Distribution → T.Regime → Prop
  gaussianDisplacementLaw :
    T.Distribution → T.Coefficient → T.Time → T.Regime → Prop
  frequencyLawUsedPredictivelyAt :
    T.Distribution → T.System → T.Time → T.Regime → Prop
  oneDimensionalMeanSquareDisplacementLinear :
    T.System → T.Coefficient → T.Time → T.Regime → Prop
  rmsDisplacementIsSquareRootLaw :
    T.Displacement → T.Coefficient → T.Time → T.Regime → Prop

  numericalDisplacementEstimateCalculated :
    T.Particle → T.Fluid → T.Time → T.Displacement → T.Regime → Prop
  observationCanTestPredictedMotion :
    T.Observation → T.Displacement → T.Regime → Prop

  predictedMotionAlreadyObserved : T.Observation → Prop
  predictedMotionIdentifiedWithBrownianMotion : T.Observation → Prop
  confirmationWouldLimitClassicalThermodynamicExactness :
    T.Observation → T.Regime → Prop
  failureWouldCountAgainstMolecularKineticTheory :
    T.Observation → T.Description → T.Regime → Prop
  confirmationProvesUniqueMicroscopicMechanism :
    T.Observation → T.Regime → Prop

namespace BrownianFramework

variable {T : BrownianTypes}

def mesoscopicStepDurationValue (framework : BrownianFramework T) : Real :=
  framework.timeValueAt framework.mesoscopicStepTime

def observationDurationValue (framework : BrownianFramework T) : Real :=
  framework.timeValueAt framework.observationTime

def mesoscopicClock (framework : BrownianFramework T) : MesoscopicClock where
  decorrelationFloor := framework.decorrelationDurationValue
  stepDuration := framework.mesoscopicStepDurationValue
  observationDuration := framework.observationDurationValue
  relativeStepBound := framework.relativeStepBoundValue
  observationSteps := framework.observationStepCount

def stepTimeShortRelativeToObservation (framework : BrownianFramework T)
    (step observation : T.Time) (regime : T.Regime) : Prop :=
  step = framework.mesoscopicStepTime /\ observation = framework.observationTime /\
    regime = framework.mesoscopicRegime /\ framework.mesoscopicClock.AdmissibleAt

def successiveStepDisplacementsIndependent (framework : BrownianFramework T)
    (system : T.System) (step : T.Time) (regime : T.Regime) : Prop :=
  system = framework.selectedSystem /\ step = framework.mesoscopicStepTime /\
    regime = framework.mesoscopicRegime /\
    framework.mesoscopicParticleTrajectories.IndependentMeshIncrementsAt framework.mesoscopicStepDurationValue

def CountedPopulationAt (framework : BrownianFramework T) : Prop :=
  framework.selectedParticle ∈ framework.suspendedParticles /\
    framework.suspendedParticleCountValue = (framework.suspendedParticles.card : Real)

noncomputable def finiteStepExpansion (framework : BrownianFramework T) : FiniteStepExpansion.Model where
  density := framework.finiteStepNumberDensityValueAtTime framework.selectedSystem
  kernel := framework.stepDisplacementDensityValueAt framework.displacementDistribution
  duration := framework.mesoscopicStepDurationValue

noncomputable def retainedContinuumExpansion (framework : BrownianFramework T) : FiniteStepExpansion.Model where
  density := framework.numberDensityValueAtTime framework.selectedSystem
  kernel := framework.stepDisplacementDensityValueAt framework.displacementDistribution
  duration := framework.mesoscopicStepDurationValue

noncomputable def relativeContinuumExpansion (framework : BrownianFramework T) : FiniteStepExpansion.Model where
  density := framework.relativeDisplacementCountDensityValueAtTime framework.selectedSystem
  kernel := framework.stepDisplacementDensityValueAt framework.displacementDistribution
  duration := framework.mesoscopicStepDurationValue

noncomputable def numberDensityTimeDerivativeValueAt (framework : BrownianFramework T)
    (system : T.System) (position time : Real) : Real :=
  deriv (framework.numberDensityValueAtTime system position) time

noncomputable def numberDensitySecondSpatialDerivativeValueAt (framework : BrownianFramework T)
    (system : T.System) (position time : Real) : Real :=
  deriv (fun location => deriv (fun coordinate => framework.numberDensityValueAtTime system coordinate time) location) position

def validityContext
    (framework : BrownianFramework T) :
    ValidityContext T.Description T.Regime where
  validAt := framework.validAt

def DiluteSuspensionSetup (framework : BrownianFramework T) : Prop :=
  framework.validityContext.validAt
      framework.molecularKineticDescription framework.diluteRegime ∧
    framework.validityContext.validAt
      framework.classicalThermodynamicDescription framework.diluteRegime ∧
    framework.diluteSuspension
      framework.selectedSystem framework.diluteRegime ∧
    framework.microscopicallyVisible
      framework.selectedParticle framework.diluteRegime ∧
    framework.particlesSufficientlySeparated
      framework.selectedSystem framework.diluteRegime ∧
    framework.membranePassesFluidButNotParticles
      framework.selectedMembrane framework.selectedFluid
        framework.selectedParticle ∧
    framework.classicalThermodynamicsPredictsNoWallForce
      framework.classicalThermodynamicDescription framework.selectedSystem
        framework.selectedMembrane framework.diluteRegime ∧
    framework.molecularKineticTreatsSuspendedLikeDissolved
      framework.molecularKineticDescription framework.selectedSystem
        framework.diluteRegime

def OsmoticPressureCalculation
    (framework : BrownianFramework T) : Prop :=
  framework.DiluteSuspensionSetup →
    framework.stateVariablesComplete
        framework.selectedSystem framework.diluteRegime ∧
      framework.phaseIntegralEvaluationSupplied
        framework.selectedSystem framework.diluteRegime ∧
      framework.suspensionHasIdealOsmoticPressure
        framework.selectedSystem framework.selectedMembrane
          framework.diluteRegime

theorem classical_and_molecular_descriptions_yield_osmotic_contrast
    (framework : BrownianFramework T)
    (setup : framework.DiluteSuspensionSetup)
    (calculation : framework.OsmoticPressureCalculation) :
    framework.classicalThermodynamicsPredictsNoWallForce
        framework.classicalThermodynamicDescription framework.selectedSystem
          framework.selectedMembrane framework.diluteRegime ∧
      framework.stateVariablesComplete
          framework.selectedSystem framework.diluteRegime ∧
        framework.phaseIntegralEvaluationSupplied
          framework.selectedSystem framework.diluteRegime ∧
        framework.suspensionHasIdealOsmoticPressure
          framework.selectedSystem framework.selectedMembrane
            framework.diluteRegime :=
  ⟨setup.2.2.2.2.2.2.1, calculation setup⟩

def DynamicEquilibriumSetup (framework : BrownianFramework T) : Prop :=
  framework.suspensionHasIdealOsmoticPressure
      framework.selectedSystem framework.selectedMembrane
        framework.diluteRegime ∧
    framework.forcePositionDependentButTimeIndependent
      framework.selectedForce framework.diluteRegime ∧
    framework.thermodynamicEquilibriumProfile
      framework.selectedSystem framework.diluteRegime

/--
The raw force and stationary-profile conditions downstream of the osmotic
calculation. They do not assume the ideal osmotic-pressure output.
-/
def DynamicEquilibriumConditions (framework : BrownianFramework T) : Prop :=
  framework.forcePositionDependentButTimeIndependent
      framework.selectedForce framework.diluteRegime ∧
    framework.thermodynamicEquilibriumProfile
      framework.selectedSystem framework.diluteRegime

/--
Original p. 554, equation (1): at each selected one-dimensional position,
the force-density term is balanced by the osmotic density-gradient term.
The derivative value is supplied data; this definition does not silently
differentiate the selected number-density function.
-/
def equationOneThermodynamicBalanceValueAt
    (framework : BrownianFramework T) : Prop :=
  0 < framework.gasConstantValue ∧
    0 < framework.absoluteTemperatureValue ∧
      0 < framework.molecularCountValueAt framework.selectedMolecularCount ∧
        ∀ x : Real,
          -framework.forceValueAt framework.selectedForce x *
                framework.numberDensityValueAt x +
              (framework.gasConstantValue * framework.absoluteTemperatureValue /
                framework.molecularCountValueAt
                  framework.selectedMolecularCount) *
                framework.numberDensityDerivativeValueAt x = 0

/--
Original p. 555, equation (2): Stokes drift flux and opposing diffusive flux
cancel pointwise in the stationary profile. Positivity of the liquid friction
coefficient and particle radius keeps the displayed denominator physical.
-/
noncomputable def equationTwoDriftDiffusionBalanceValueAt
    (framework : BrownianFramework T) : Prop :=
  0 < framework.fluidFrictionCoefficientValue ∧
    0 < framework.particleRadiusValue ∧
      ∀ x : Real,
        framework.numberDensityValueAt x *
              framework.forceValueAt framework.selectedForce x /
              (6 * Real.pi * framework.fluidFrictionCoefficientValue *
                framework.particleRadiusValue) -
            framework.diffusionCoefficientValueAt
                framework.selectedDiffusionCoefficient *
              framework.numberDensityDerivativeValueAt x = 0

/--
Original p. 555, unnumbered display following equations (1) and (2):
eliminating a nontrivial stationary concentration profile fixes the selected
diffusion coefficient to RT/N times the inverse Stokes factor. The inherited
declaration name is retained for compatibility; the original display has no
equation number.
-/
noncomputable def equationEightDiffusionCoefficientValue
    (framework : BrownianFramework T) : Prop :=
  0 < framework.gasConstantValue ∧
    0 < framework.absoluteTemperatureValue ∧
      0 < framework.molecularCountValueAt framework.selectedMolecularCount ∧
        0 < framework.fluidFrictionCoefficientValue ∧
          0 < framework.particleRadiusValue ∧
            framework.diffusionCoefficientValueAt
                framework.selectedDiffusionCoefficient =
              (framework.gasConstantValue * framework.absoluteTemperatureValue /
                framework.molecularCountValueAt
                  framework.selectedMolecularCount) *
                (1 /
                  (6 * Real.pi * framework.fluidFrictionCoefficientValue *
                    framework.particleRadiusValue))

/-- Cancellation of the common stationary profile requires an actual
position at which its concentration gradient is nonzero. -/
def NontrivialEquilibriumDensityGradientAt
    (framework : BrownianFramework T) : Prop :=
  ∃ position : Real, framework.numberDensityDerivativeValueAt position ≠ 0

/-- Einstein's original p. 555 coefficient display follows from the two
preceding balance equations only for a nonconstant equilibrium profile. -/
theorem equilibrium_balances_and_nonzero_gradient_determine_diffusion_coefficient
    (framework : BrownianFramework T)
    (thermodynamic : framework.equationOneThermodynamicBalanceValueAt)
    (driftDiffusion : framework.equationTwoDriftDiffusionBalanceValueAt)
    (nontrivial : framework.NontrivialEquilibriumDensityGradientAt) :
    framework.equationEightDiffusionCoefficientValue := by
  rcases thermodynamic with
    ⟨gasPositive, temperaturePositive, countPositive, forceBalance⟩
  rcases driftDiffusion with ⟨frictionPositive, radiusPositive, fluxBalance⟩
  rcases nontrivial with ⟨position, gradientNonzero⟩
  refine
    ⟨gasPositive, temperaturePositive, countPositive,
      frictionPositive, radiusPositive, ?_⟩
  have stokesPositive :
      0 < 6 * Real.pi * framework.fluidFrictionCoefficientValue *
        framework.particleRadiusValue := by
    positivity
  have stokesNonzero :
      6 * Real.pi * framework.fluidFrictionCoefficientValue *
        framework.particleRadiusValue ≠ 0 :=
    ne_of_gt stokesPositive
  have forceProduct :
      framework.forceValueAt framework.selectedForce position *
          framework.numberDensityValueAt position =
        (framework.gasConstantValue * framework.absoluteTemperatureValue /
          framework.molecularCountValueAt framework.selectedMolecularCount) *
          framework.numberDensityDerivativeValueAt position := by
    linarith [forceBalance position]
  have driftQuotient :
      framework.numberDensityValueAt position *
          framework.forceValueAt framework.selectedForce position /
          (6 * Real.pi * framework.fluidFrictionCoefficientValue *
            framework.particleRadiusValue) =
        framework.diffusionCoefficientValueAt
            framework.selectedDiffusionCoefficient *
          framework.numberDensityDerivativeValueAt position := by
    linarith [fluxBalance position]
  have driftProduct := (div_eq_iff stokesNonzero).mp driftQuotient
  have equalProducts :
      (framework.diffusionCoefficientValueAt
          framework.selectedDiffusionCoefficient *
          (6 * Real.pi * framework.fluidFrictionCoefficientValue *
            framework.particleRadiusValue)) *
          framework.numberDensityDerivativeValueAt position =
        (framework.gasConstantValue * framework.absoluteTemperatureValue /
          framework.molecularCountValueAt framework.selectedMolecularCount) *
          framework.numberDensityDerivativeValueAt position := by
    calc
      _ = framework.numberDensityValueAt position *
            framework.forceValueAt framework.selectedForce position := by
          rw [driftProduct]
          ring
      _ = framework.forceValueAt framework.selectedForce position *
            framework.numberDensityValueAt position := by ring
      _ = _ := forceProduct
  have coefficientProduct := mul_right_cancel₀ gradientNonzero equalProducts
  calc
    framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient =
        (framework.gasConstantValue * framework.absoluteTemperatureValue /
          framework.molecularCountValueAt framework.selectedMolecularCount) /
          (6 * Real.pi * framework.fluidFrictionCoefficientValue *
            framework.particleRadiusValue) :=
      (eq_div_iff stokesNonzero).mpr coefficientProduct
    _ = _ := by ring

def DriftDiffusionCalculation (framework : BrownianFramework T) : Prop :=
  framework.DynamicEquilibriumSetup →
    framework.osmoticGradientBalancesForce
        framework.selectedSystem framework.selectedForce
          framework.diluteRegime ∧
      framework.stokesMobilityCalculated
        framework.selectedParticle framework.selectedFluid
          framework.stokesMobility framework.diluteRegime ∧
      framework.forceProducesDriftAtMobility
        framework.selectedParticle framework.selectedForce
          framework.stokesMobility framework.diluteRegime ∧
      framework.diffusionProducesOpposingFlux
        framework.selectedSystem framework.selectedDiffusionCoefficient
          framework.diluteRegime ∧
      framework.driftAndDiffusiveFluxesCancel
        framework.selectedSystem framework.selectedForce
          framework.selectedDiffusionCoefficient framework.diluteRegime ∧
      framework.coefficientSatisfiesEinsteinRelation
        framework.selectedDiffusionCoefficient framework.stokesMobility
          framework.selectedMolecularCount framework.diluteRegime ∧
      framework.equationOneThermodynamicBalanceValueAt ∧
      framework.equationTwoDriftDiffusionBalanceValueAt ∧
      framework.NontrivialEquilibriumDensityGradientAt

theorem osmotic_balance_stokes_drag_and_flux_cancellation_fix_diffusion
    (framework : BrownianFramework T)
    (setup : framework.DynamicEquilibriumSetup)
    (calculation : framework.DriftDiffusionCalculation) :
    framework.osmoticGradientBalancesForce
        framework.selectedSystem framework.selectedForce
          framework.diluteRegime ∧
      framework.stokesMobilityCalculated
        framework.selectedParticle framework.selectedFluid
          framework.stokesMobility framework.diluteRegime ∧
      framework.forceProducesDriftAtMobility
        framework.selectedParticle framework.selectedForce
          framework.stokesMobility framework.diluteRegime ∧
      framework.diffusionProducesOpposingFlux
        framework.selectedSystem framework.selectedDiffusionCoefficient
          framework.diluteRegime ∧
      framework.driftAndDiffusiveFluxesCancel
        framework.selectedSystem framework.selectedForce
          framework.selectedDiffusionCoefficient framework.diluteRegime ∧
      framework.coefficientSatisfiesEinsteinRelation
        framework.selectedDiffusionCoefficient framework.stokesMobility
          framework.selectedMolecularCount framework.diluteRegime ∧
      framework.equationOneThermodynamicBalanceValueAt ∧
      framework.equationTwoDriftDiffusionBalanceValueAt ∧
      framework.equationEightDiffusionCoefficientValue := by
  rcases calculation setup with
    ⟨osmoticBalance, mobility, drift, opposingFlux, fluxCancellation,
      coefficientRelation, thermodynamic, driftDiffusion, nontrivial⟩
  exact
    ⟨osmoticBalance, mobility, drift, opposingFlux, fluxCancellation,
      coefficientRelation, thermodynamic, driftDiffusion,
      framework
        |>.equilibrium_balances_and_nonzero_gradient_determine_diffusion_coefficient
          thermodynamic driftDiffusion nontrivial⟩

/-- The imported physical calculation supplies a nonconstant stationary
profile rather than silently assuming the coefficient it is meant to infer. -/
theorem drift_diffusion_calculation_retains_nontrivial_equilibrium_gradient
    (framework : BrownianFramework T)
    (setup : framework.DynamicEquilibriumSetup)
    (calculation : framework.DriftDiffusionCalculation) :
    framework.NontrivialEquilibriumDensityGradientAt :=
  (calculation setup).2.2.2.2.2.2.2.2

/--
The completed transport calculation retains the three displayed value-level
stages on pp. 554-555 rather than only the named Einstein relation.
-/
theorem drift_diffusion_calculation_retains_equations_one_two_and_eight
    (framework : BrownianFramework T)
    (setup : framework.DynamicEquilibriumSetup)
    (calculation : framework.DriftDiffusionCalculation) :
    framework.equationOneThermodynamicBalanceValueAt ∧
      framework.equationTwoDriftDiffusionBalanceValueAt ∧
        framework.equationEightDiffusionCoefficientValue :=
  (framework
    |>.osmotic_balance_stokes_drag_and_flux_cancellation_fix_diffusion
      setup calculation).2.2.2.2.2.2

/-- The finite-step model uses actual histories of the selected particles.
Stationarity identifies their increments with the same kernel used in the
source convolution; spatial and temporal independence are separate. -/
def MesoscopicPopulationInputAt (framework : BrownianFramework T) : Prop :=
  framework.mesoscopicParticleTrajectories.PhysicalAt /\
    framework.mesoscopicParticleTrajectories.IndependentParticleMotionsAt /\
    framework.mesoscopicParticleTrajectories.FixedOriginsAt framework.initialParticlePositionValueAt /\
    framework.mesoscopicParticleTrajectories.StationaryMeshLawAt framework.mesoscopicStepDurationValue
      framework.finiteStepExpansion.stepLaw /\
    framework.CountedPopulationAt

def MesoscopicStepSetup (framework : BrownianFramework T) : Prop :=
  framework.validityContext.validAt
      framework.molecularKineticDescription framework.mesoscopicRegime ∧
    framework.stepTimeShortRelativeToObservation
      framework.mesoscopicStepTime framework.observationTime
        framework.mesoscopicRegime ∧
    framework.successiveStepDisplacementsIndependent
      framework.selectedSystem framework.mesoscopicStepTime
        framework.mesoscopicRegime ∧
    framework.displacementLawNormalized framework.displacementDistribution ∧
    framework.displacementLawSymmetric framework.displacementDistribution ∧
    framework.displacementLawConcentratedOnSmallSteps
      framework.displacementDistribution framework.mesoscopicRegime ∧
    framework.finiteSecondMoment framework.displacementDistribution /\
    framework.MesoscopicPopulationInputAt

def ActualMesoscopicProcessResultAt (framework : BrownianFramework T) : Prop :=
  framework.mesoscopicClock.AdmissibleAt /\ framework.MesoscopicPopulationInputAt /\
    framework.mesoscopicParticleTrajectories.IndependentMeshIncrementsAt framework.mesoscopicStepDurationValue /\
    (∀ particle, framework.mesoscopicParticleTrajectories.displacementLaw particle 0 = MeasureTheory.Measure.dirac 0) /\
    ∀ particle count,
      framework.mesoscopicParticleTrajectories.displacementLaw particle
          ((count + 1 : Nat) * framework.mesoscopicStepDurationValue) =
        (framework.mesoscopicParticleTrajectories.displacementLaw particle
          (count * framework.mesoscopicStepDurationValue)).conv framework.finiteStepExpansion.stepLaw

theorem mesoscopic_setup_derives_actual_history_convolution
    (framework : BrownianFramework T) (setup : framework.MesoscopicStepSetup) :
    framework.ActualMesoscopicProcessResultAt := by
  have population := setup.2.2.2.2.2.2.2
  have independent := setup.2.2.1.2.2.2
  refine ⟨setup.2.1.2.2.2, population, independent,
    framework.mesoscopicParticleTrajectories.initial_displacement_law_is_dirac population.1, ?_⟩
  exact framework.mesoscopicParticleTrajectories.independent_stationary_mesh_laws_give_actual_convolution
    population.1 _ independent _ population.2.2.2.1

theorem mesoscopic_setup_uses_distinct_clock_readings
    (framework : BrownianFramework T) (setup : framework.MesoscopicStepSetup) :
    0 < framework.mesoscopicStepDurationValue /\
      framework.mesoscopicStepDurationValue < framework.observationDurationValue /\
      1 < framework.observationStepCount /\ framework.mesoscopicStepTime ≠ framework.observationTime := by
  have clock := (framework.mesoscopic_setup_derives_actual_history_convolution setup).1
  have separated := framework.mesoscopicClock.admissible_clock_separates_step_and_observation clock
  refine ⟨framework.mesoscopicClock.admissible_clock_has_positive_step clock, separated,
    framework.mesoscopicClock.admissible_clock_has_more_than_one_step clock, ?_⟩
  intro sameTime
  change framework.timeValueAt framework.mesoscopicStepTime <
    framework.timeValueAt framework.observationTime at separated
  rw [sameTime] at separated
  exact (lt_irrefl _) separated

def SharedMesoscopicStepControl
    (framework : BrownianFramework T) : Prop :=
  framework.stepTimeShortRelativeToObservation
      framework.mesoscopicStepTime framework.observationTime
        framework.mesoscopicRegime ∧
    framework.displacementLawNormalized framework.displacementDistribution ∧
    framework.displacementLawConcentratedOnSmallSteps
      framework.displacementDistribution framework.mesoscopicRegime ∧
    framework.finiteSecondMoment framework.displacementDistribution /\
    framework.MesoscopicPopulationInputAt

/--
Original p. 557 transition convolution integrand
`f(x + Delta, t) phi(Delta)`. Integrability stays explicit imported
mathematics.
-/
noncomputable def transitionConvolutionIntegrandValueAt
    (framework : BrownianFramework T)
    (position time displacement : Real) : Real :=
  framework.finiteStepNumberDensityValueAtTime framework.selectedSystem
      (position + displacement) time *
    framework.stepDisplacementDensityValueAt
      framework.displacementDistribution displacement

/-- Original p. 557 transition convolution integral. -/
noncomputable def transitionConvolutionIntegralValueAt
    (framework : BrownianFramework T)
    (position time : Real) : Real :=
  MeasureTheory.integral MeasureTheory.volume
    (framework.transitionConvolutionIntegrandValueAt position time)

/-- Original p. 558 second-moment integrand `(Delta^2 / 2) phi(Delta)`. -/
noncomputable def stepSecondMomentIntegrandValueAt
    (framework : BrownianFramework T) (displacement : Real) : Real :=
  displacement ^ 2 / 2 *
    framework.stepDisplacementDensityValueAt
      framework.displacementDistribution displacement

/-- Original p. 558 second-moment integral used to define `D`. -/
noncomputable def stepSecondMomentIntegralValueAt
    (framework : BrownianFramework T) : Real :=
  MeasureTheory.integral MeasureTheory.volume
    framework.stepSecondMomentIntegrandValueAt

/--
Original pp. 556-558 transition-law data. The finite-step density and the
retained continuum density are separate descriptions with the same kernel
and second-moment coefficient. The source reuses the symbol `f` after
truncation; that notation does not identify the two exact dynamics.
-/
def ActualFiniteStepInputAt (framework : BrownianFramework T) : Prop :=
  framework.finiteStepExpansion.PhysicalKernelAt /\
    framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient = framework.finiteStepExpansion.diffusion /\
    ∀ position time, 0 < time ->
      0 <= framework.finiteStepExpansion.density position time /\
        framework.finiteStepExpansion.SmoothAt position time /\
        framework.finiteStepExpansion.ExactTransitionAt position time

def RetainedContinuumDiffusionAt (framework : BrownianFramework T) : Prop :=
  ∀ position time, 0 < time ->
    0 <= framework.retainedContinuumExpansion.density position time /\
      framework.retainedContinuumExpansion.SmoothAt position time /\
      framework.numberDensityTimeDerivativeValueAt framework.selectedSystem position time =
        framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient *
          framework.numberDensitySecondSpatialDerivativeValueAt framework.selectedSystem position time

/-- Each density represents the expected laboratory population in its own
history model. Their equality to one another is not assumed. -/
def PopulationDensityIdentificationAt (framework : BrownianFramework T) : Prop :=
  (∀ count : Nat, 0 < count ->
    DensityModelComparison.countMeasure
        (fun position => framework.finiteStepExpansion.density position (count * framework.mesoscopicStepDurationValue)) =
      framework.mesoscopicParticleTrajectories.positionCountMeasure framework.suspendedParticles
        (count * framework.mesoscopicStepDurationValue)) /\
  ∀ time, 0 < time ->
    DensityModelComparison.countMeasure
        (fun position => framework.retainedContinuumExpansion.density position time) =
      framework.particleTrajectories.positionCountMeasure framework.suspendedParticles time

/-- The finite-step transition and the reduced Taylor balance are distinct
inputs. The density meanings are bound to the selected population; no
numerical approximation bound or equality between the two models is supplied. -/
def TransitionExpansionInputAt (framework : BrownianFramework T) : Prop :=
  framework.ActualFiniteStepInputAt /\
    (∀ position time, 0 < time ->
      0 <= framework.retainedContinuumExpansion.density position time /\
        framework.retainedContinuumExpansion.SmoothAt position time /\
        framework.retainedContinuumExpansion.RetainedBalanceAt position time) /\
    framework.PopulationDensityIdentificationAt

def ActualFiniteStepResidualAt (framework : BrownianFramework T) : Prop :=
  ∀ position time, 0 < time ->
    framework.finiteStepExpansion.timeDerivative position time -
        framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient *
          framework.finiteStepExpansion.secondSpatialDerivative position time =
      (framework.finiteStepExpansion.integratedSpatialResidual position time -
        framework.finiteStepExpansion.temporalResidual position time) / framework.mesoscopicStepDurationValue

def OriginalTransitionDiffusionFormulaPackageAt (framework : BrownianFramework T) : Prop :=
  framework.ActualFiniteStepInputAt /\ framework.ActualFiniteStepResidualAt /\
    framework.RetainedContinuumDiffusionAt /\ framework.ActualMesoscopicProcessResultAt /\
    framework.PopulationDensityIdentificationAt

theorem transition_expansion_derives_actual_residual_and_reduced_diffusion
    (framework : BrownianFramework T) (setup : framework.MesoscopicStepSetup)
    (input : framework.TransitionExpansionInputAt) :
    framework.OriginalTransitionDiffusionFormulaPackageAt := by
  refine ⟨input.1, ?_, ?_, framework.mesoscopic_setup_derives_actual_history_convolution setup, input.2.2⟩
  · intro position time timePositive
    rw [input.1.2.1]
    exact framework.finiteStepExpansion.finite_step_balance_retains_actual_residual
      input.1.1 position time (input.1.2.2 position time timePositive).2.2
  · intro position time timePositive
    have retained := input.2.1 position time timePositive
    refine ⟨retained.1, retained.2.1, ?_⟩
    rw [input.1.2.1]
    exact framework.retainedContinuumExpansion.retained_balance_derives_diffusion_equation
      input.1.1 position time retained.2.2

theorem retained_diffusion_uses_actual_density_derivatives
    (framework : BrownianFramework T) (diffusion : framework.RetainedContinuumDiffusionAt)
    (position time : Real) (timePositive : 0 < time) :
    HasDerivAt (framework.numberDensityValueAtTime framework.selectedSystem position)
        (framework.numberDensityTimeDerivativeValueAt framework.selectedSystem position time) time /\
      HasDerivAt (fun location => framework.retainedContinuumExpansion.firstSpatialDerivative location time)
        (framework.numberDensitySecondSpatialDerivativeValueAt framework.selectedSystem position time) position :=
  ⟨(diffusion position time timePositive).2.1.1.hasDerivAt,
    (diffusion position time timePositive).2.1.2.2.hasDerivAt⟩

def TransitionLawExpansionCalculation
    (framework : BrownianFramework T) : Prop :=
  framework.MesoscopicStepSetup →
    framework.transitionLawTaylorExpansionValid
        framework.displacementDistribution framework.mesoscopicStepTime
          framework.mesoscopicRegime ∧
      framework.higherOrderStepTermsNegligible
        framework.displacementDistribution framework.mesoscopicStepTime
          framework.mesoscopicRegime ∧
      framework.equationGovernsNumberDensity
        framework.diffusionEquation framework.selectedSystem
          framework.mesoscopicRegime ∧
      framework.coefficientIsStepVarianceRate
        framework.selectedDiffusionCoefficient
          framework.displacementDistribution framework.mesoscopicStepTime
            framework.mesoscopicRegime ∧
        framework.TransitionExpansionInputAt

theorem symmetric_independent_steps_yield_diffusion_equation
    (framework : BrownianFramework T)
    (setup : framework.MesoscopicStepSetup)
    (calculation : framework.TransitionLawExpansionCalculation) :
    framework.transitionLawTaylorExpansionValid
        framework.displacementDistribution framework.mesoscopicStepTime
          framework.mesoscopicRegime ∧
      framework.higherOrderStepTermsNegligible
        framework.displacementDistribution framework.mesoscopicStepTime
          framework.mesoscopicRegime ∧
      framework.equationGovernsNumberDensity
        framework.diffusionEquation framework.selectedSystem
          framework.mesoscopicRegime ∧
      framework.coefficientIsStepVarianceRate
        framework.selectedDiffusionCoefficient
          framework.displacementDistribution framework.mesoscopicStepTime
            framework.mesoscopicRegime ∧
        framework.OriginalTransitionDiffusionFormulaPackageAt := by
  rcases calculation setup with ⟨taylor, negligible, governing, coefficient, input⟩
  exact ⟨taylor, negligible, governing, coefficient,
    framework.transition_expansion_derives_actual_residual_and_reduced_diffusion setup input⟩

/--
The controlled transition calculation retains Einstein's original p. 557-558
convolution, moment, and diffusion formulas rather than only a named
diffusion-equation predicate.
-/
theorem transition_calculation_retains_original_diffusion_formulas
    (framework : BrownianFramework T)
    (setup : framework.MesoscopicStepSetup)
    (calculation : framework.TransitionLawExpansionCalculation) :
    framework.OriginalTransitionDiffusionFormulaPackageAt :=
  (framework.symmetric_independent_steps_yield_diffusion_equation setup calculation).2.2.2.2

def RelativeContinuumDiffusionAt (framework : BrownianFramework T) : Prop :=
  ∀ position time, 0 < time ->
    0 <= framework.relativeContinuumExpansion.density position time /\
      framework.relativeContinuumExpansion.SmoothAt position time /\
      framework.relativeContinuumExpansion.timeDerivative position time =
        framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient *
          framework.relativeContinuumExpansion.secondSpatialDerivative position time

theorem counted_population_has_positive_particle_count (framework : BrownianFramework T)
    (population : framework.CountedPopulationAt) : 0 < framework.suspendedParticleCountValue := by
  rw [population.2]
  exact_mod_cast Finset.card_pos.mpr ⟨framework.selectedParticle, population.1⟩

/-- Original p. 558 transfers the reduced diffusion model to independent
particles in the same homogeneous medium. The transfer calculation remains
explicit; statistical independence alone is not a PDE theorem. -/
def RelativePointSourceInputAt (framework : BrownianFramework T) : Prop :=
  framework.pointSourceInitialCondition framework.selectedSystem framework.displacementDistribution framework.mesoscopicRegime /\
    framework.particleTrajectories.PhysicalAt /\
    framework.particleTrajectories.IndependentParticleMotionsAt /\
    (framework.particleTrajectories.IndependentParticleMotionsAt ->
      framework.RetainedContinuumDiffusionAt -> framework.RelativeContinuumDiffusionAt) /\
    framework.CountedPopulationAt /\
    framework.particleTrajectories.FixedOriginsAt framework.initialParticlePositionValueAt

def PointSourceSetup (framework : BrownianFramework T) : Prop :=
  framework.equationGovernsNumberDensity
      framework.diffusionEquation framework.selectedSystem
        framework.mesoscopicRegime ∧
    framework.RelativePointSourceInputAt /\ framework.RelativeContinuumDiffusionAt /\
    framework.OriginalTransitionDiffusionFormulaPackageAt

theorem transition_and_relative_coordinates_give_point_source_setup
    (framework : BrownianFramework T)
    (governing : framework.equationGovernsNumberDensity framework.diffusionEquation
      framework.selectedSystem framework.mesoscopicRegime)
    (transition : framework.OriginalTransitionDiffusionFormulaPackageAt)
    (relativeInput : framework.RelativePointSourceInputAt) : framework.PointSourceSetup :=
  ⟨governing, relativeInput, relativeInput.2.2.2.1 relativeInput.2.2.1 transition.2.2.1, transition⟩

/-- The finite and retained models describe the same selected population
and initial positions, but their later probability laws remain distinct. -/
def PopulationModelCorrespondenceAt (framework : BrownianFramework T) : Prop :=
  framework.OriginalTransitionDiffusionFormulaPackageAt /\
    framework.particleTrajectories.PhysicalAt /\
    framework.particleTrajectories.FixedOriginsAt framework.initialParticlePositionValueAt /\
    framework.mesoscopicParticleTrajectories.positionCountMeasure framework.suspendedParticles 0 =
      framework.particleTrajectories.positionCountMeasure framework.suspendedParticles 0 /\
    ∀ time,
      framework.mesoscopicParticleTrajectories.positionCountMeasure framework.suspendedParticles time Set.univ =
          (framework.suspendedParticles.card : ENNReal) /\
        framework.particleTrajectories.positionCountMeasure framework.suspendedParticles time Set.univ =
          (framework.suspendedParticles.card : ENNReal)

theorem point_source_setup_retains_paired_population_models
    (framework : BrownianFramework T) (setup : framework.PointSourceSetup) :
    framework.PopulationModelCorrespondenceAt := by
  have transition := setup.2.2.2
  have mesoscopic := transition.2.2.2.1
  have finitePopulation := mesoscopic.2.1
  have continuumPhysical := setup.2.1.2.1
  have continuumOrigins := setup.2.1.2.2.2.2.2
  refine ⟨transition, continuumPhysical, continuumOrigins, ?_, ?_⟩
  · unfold ParticleRelativeCoordinates.Trajectories.positionCountMeasure
    apply Finset.sum_congr rfl
    intro particle _member
    rw [framework.mesoscopicParticleTrajectories.fixed_origin_initial_position_law_is_dirac
      finitePopulation.1 _ finitePopulation.2.2.1,
      framework.particleTrajectories.fixed_origin_initial_position_law_is_dirac
        continuumPhysical _ continuumOrigins]
  · intro time
    exact ⟨framework.mesoscopicParticleTrajectories.actual_position_count_measure_has_selected_population_mass
      finitePopulation.1 _ finitePopulation.2.2.1 _ time,
      framework.particleTrajectories.actual_position_count_measure_has_selected_population_mass
        continuumPhysical _ continuumOrigins _ time⟩

noncomputable def populationDensityErrorAt (framework : BrownianFramework T) (time : Real) : Real :=
  DensityModelComparison.integratedAbsoluteError
    (fun position => framework.finiteStepExpansion.density position time)
    (fun position => framework.retainedContinuumExpansion.density position time)

theorem a_density_comparison_bounds_the_same_population_observation
    (framework : BrownianFramework T) (correspondence : framework.PopulationModelCorrespondenceAt)
    (finiteIntegrable : MeasureTheory.Integrable
      (fun position => framework.finiteStepExpansion.density position framework.observationDurationValue))
    (continuumIntegrable : MeasureTheory.Integrable
      (fun position => framework.retainedContinuumExpansion.density position framework.observationDurationValue))
    (error : Real) (controlled : framework.populationDensityErrorAt framework.observationDurationValue <= error)
    (bin : Set Real) (measurableBin : MeasurableSet bin) :
    (framework.particleTrajectories.positionCountMeasure framework.suspendedParticles framework.observationDurationValue).real bin - error <=
        (framework.mesoscopicParticleTrajectories.positionCountMeasure framework.suspendedParticles framework.observationDurationValue).real bin /\
      (framework.mesoscopicParticleTrajectories.positionCountMeasure framework.suspendedParticles framework.observationDurationValue).real bin <=
        (framework.particleTrajectories.positionCountMeasure framework.suspendedParticles framework.observationDurationValue).real bin + error := by
  have transition := correspondence.1
  have clock := transition.2.2.2.1.1
  have timePositive : 0 < framework.observationDurationValue := clock.2.2.2.2.1
  have moreThanOne := framework.mesoscopicClock.admissible_clock_has_more_than_one_step clock
  have positiveCount : 0 < framework.observationStepCount := Nat.zero_lt_of_lt moreThanOne
  have sameTime : framework.observationDurationValue =
      (framework.observationStepCount : Real) * framework.mesoscopicStepDurationValue := clock.2.2.2.2.2.2
  have finiteDensity := transition.2.2.2.2.1 _ positiveCount
  rw [← sameTime] at finiteDensity
  have continuumDensity := transition.2.2.2.2.2 _ timePositive
  have interval := DensityModelComparison.bounded_density_error_gives_an_actual_bin_count_interval
    _ _ finiteIntegrable continuumIntegrable
      (fun position => (transition.1.2.2 position _ timePositive).1)
      (fun position => (transition.2.2.1 position _ timePositive).1)
      error controlled bin measurableBin
  rw [finiteDensity, continuumDensity] at interval
  exact interval

/--
Original pp. 558-559 point-source spine. Einstein's relative-displacement count density,
the normalized frequency density obtained by dividing by `n`, the
one-dimensional mean-square displacement, and the root-mean-square
displacement are retained as values for every positive observation time.
The positivity hypotheses are the mathematical domain on which the displayed
Gaussian and square-root expressions are used.
-/
def OriginalGaussianSpreadFormulaPackageAt
    (framework : BrownianFramework T) : Prop :=
  let diffusion :=
    framework.diffusionCoefficientValueAt
      framework.selectedDiffusionCoefficient
  let count := framework.suspendedParticleCountValue
  0 < diffusion ∧
    0 < count ∧
      ∀ time, 0 < time →
        (∀ position,
          framework.relativeDisplacementCountDensityValueAtTime
              framework.selectedSystem position time =
            count /
                (Real.sqrt (4 * Real.pi * diffusion) *
                  Real.sqrt time) *
              Real.exp
                (-(position ^ 2) / (4 * diffusion * time)) ∧
            framework.gaussianFrequencyDensityValueAt
                framework.gaussianDistribution position time =
              1 /
                  (Real.sqrt (4 * Real.pi * diffusion) *
                    Real.sqrt time) *
                Real.exp
                  (-(position ^ 2) / (4 * diffusion * time))) ∧
          framework.meanSquareDisplacementValueAt
              framework.selectedSystem time =
            2 * diffusion * time ∧
            framework.rmsDisplacementValueAt
                framework.rmsDisplacement time =
              Real.sqrt (2 * diffusion * time)

noncomputable def actualGaussianObservation (framework : BrownianFramework T) (time : Real) :
    StochasticDisplacement.Observation Real 1 :=
  GaussianDisplacement.observationFromDensity
    (fun position => framework.gaussianFrequencyDensityValueAt framework.gaussianDistribution position time)

theorem original_gaussian_formulas_identify_actual_probability_law
    (framework : BrownianFramework T) (formulas : framework.OriginalGaussianSpreadFormulaPackageAt)
    (time : Real) (timePositive : 0 < time) :
    framework.actualGaussianObservation time =
      GaussianDisplacement.observation
        (framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient) time := by
  apply GaussianDisplacement.printed_frequency_identifies_the_actual_probability_law
    _ _ _ formulas.1 timePositive
  intro position
  exact ((formulas.2.2 time timePositive).1 position).2

theorem original_gaussian_formulas_realize_nonvacuous_probability_spreading
    (framework : BrownianFramework T) (formulas : framework.OriginalGaussianSpreadFormulaPackageAt)
    (time : Real) (timePositive : 0 < time) :
    (framework.actualGaussianObservation time).NonvacuousSpreadingAt := by
  rw [framework.original_gaussian_formulas_identify_actual_probability_law formulas time timePositive]
  exact GaussianDisplacement.gaussian_observation_realizes_nonvacuous_spreading _ time formulas.1 timePositive

theorem original_gaussian_scalar_readouts_match_actual_probability_moments
    (framework : BrownianFramework T) (formulas : framework.OriginalGaussianSpreadFormulaPackageAt)
    (time : Real) (timePositive : 0 < time) :
    framework.meanSquareDisplacementValueAt framework.selectedSystem time =
        (framework.actualGaussianObservation time).meanSquare /\
      framework.rmsDisplacementValueAt framework.rmsDisplacement time =
        (framework.actualGaussianObservation time).rms := by
  rw [framework.original_gaussian_formulas_identify_actual_probability_law formulas time timePositive,
    GaussianDisplacement.gaussian_observation_has_actual_second_moment _ time formulas.1 timePositive,
    GaussianDisplacement.gaussian_observation_has_actual_rms _ time formulas.1 timePositive]
  exact (formulas.2.2 time timePositive).2

theorem original_gaussian_particle_density_is_normalized_frequency_times_count
    (framework : BrownianFramework T) (formulas : framework.OriginalGaussianSpreadFormulaPackageAt)
    (time : Real) (timePositive : 0 < time) :
    (∀ position, framework.relativeDisplacementCountDensityValueAtTime framework.selectedSystem position time =
      framework.suspendedParticleCountValue *
        framework.gaussianFrequencyDensityValueAt framework.gaussianDistribution position time) /\
      (∫ position, framework.gaussianFrequencyDensityValueAt framework.gaussianDistribution position time) = 1 := by
  refine ⟨?_, ?_⟩
  · intro position
    rw [((formulas.2.2 time timePositive).1 position).1,
      ((formulas.2.2 time timePositive).1 position).2]
    ring
  · have frequencyEquality : (fun position =>
        framework.gaussianFrequencyDensityValueAt framework.gaussianDistribution position time) =
        GaussianDisplacement.density
          (framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient) time :=
      funext fun position => ((formulas.2.2 time timePositive).1 position).2
    rw [frequencyEquality]
    exact (GaussianDisplacement.printed_density_is_integrable_and_normalized _ time formulas.1 timePositive).2

def ActualGaussianMomentResultAt (framework : BrownianFramework T) : Prop :=
  ∀ time : Real, 0 < time ->
    (framework.actualGaussianObservation time).NonvacuousSpreadingAt /\
      (framework.actualGaussianObservation time).PositiveDispersionAt /\
      framework.meanSquareDisplacementValueAt framework.selectedSystem time =
        (framework.actualGaussianObservation time).meanSquare /\
      framework.rmsDisplacementValueAt framework.rmsDisplacement time =
        (framework.actualGaussianObservation time).rms /\
      (∀ position, framework.relativeDisplacementCountDensityValueAtTime framework.selectedSystem position time =
        framework.suspendedParticleCountValue *
          framework.gaussianFrequencyDensityValueAt framework.gaussianDistribution position time) /\
      (∫ position, framework.gaussianFrequencyDensityValueAt framework.gaussianDistribution position time) = 1

theorem original_gaussian_formulas_realize_actual_moment_result
    (framework : BrownianFramework T) (formulas : framework.OriginalGaussianSpreadFormulaPackageAt) :
    framework.ActualGaussianMomentResultAt := by
  intro time timePositive
  have readouts := framework.original_gaussian_scalar_readouts_match_actual_probability_moments formulas time timePositive
  refine ⟨framework.original_gaussian_formulas_realize_nonvacuous_probability_spreading formulas time timePositive,
    ?_, readouts.1, readouts.2,
    framework.original_gaussian_particle_density_is_normalized_frequency_times_count formulas time timePositive⟩
  rw [framework.original_gaussian_formulas_identify_actual_probability_law formulas time timePositive]
  exact GaussianDisplacement.gaussian_observation_has_actual_positive_dispersion _ time formulas.1 timePositive

/-- The probability law of a particle's relative trajectory is represented by
the solved frequency density. This is not an empirical-histogram equality. -/
def RelativeDensityLawIdentificationAt (framework : BrownianFramework T) : Prop :=
  ∀ particle time, 0 < time ->
    framework.particleTrajectories.displacementLaw particle time = (framework.actualGaussianObservation time).law

noncomputable def relativeCountMeasure (framework : BrownianFramework T) (time : Real) : MeasureTheory.Measure Real :=
  MeasureTheory.volume.withDensity
    (fun displacement => ENNReal.ofReal (framework.relativeDisplacementCountDensityValueAtTime
      framework.selectedSystem displacement time))

theorem gaussian_count_density_is_the_scaled_displacement_law
    (framework : BrownianFramework T) (formulas : framework.OriginalGaussianSpreadFormulaPackageAt)
    (time : Real) (timePositive : 0 < time) :
    framework.relativeCountMeasure time =
      ENNReal.ofReal framework.suspendedParticleCountValue • (framework.actualGaussianObservation time).law := by
  have countDensity := (framework.original_gaussian_particle_density_is_normalized_frequency_times_count
    formulas time timePositive).1
  have scaled : (fun displacement => ENNReal.ofReal (framework.relativeDisplacementCountDensityValueAtTime
      framework.selectedSystem displacement time)) =
      ENNReal.ofReal framework.suspendedParticleCountValue •
        (fun displacement => ENNReal.ofReal (framework.gaussianFrequencyDensityValueAt framework.gaussianDistribution displacement time)) := by
    funext displacement
    rw [countDensity displacement, ENNReal.ofReal_mul formulas.2.1.le]
    rfl
  unfold relativeCountMeasure actualGaussianObservation GaussianDisplacement.observationFromDensity
  rw [scaled, MeasureTheory.withDensity_smul' _ _ ENNReal.ofReal_ne_top]

def ActualPopulationCountResultAt (framework : BrownianFramework T) : Prop :=
  framework.CountedPopulationAt /\ 0 < framework.suspendedParticleCountValue /\
    (∀ time, 0 < time -> ∀ bin, MeasurableSet bin ->
      framework.particleTrajectories.expectedBinCount framework.suspendedParticles time bin =
          framework.relativeCountMeasure time bin /\
        framework.particleTrajectories.expectedBinCount framework.suspendedParticles time bin =
          ∫⁻ history, framework.particleTrajectories.realizedBinCount framework.suspendedParticles time bin history
            ∂framework.particleTrajectories.law) /\
    framework.PopulationModelCorrespondenceAt

theorem relative_density_counts_the_selected_population_in_expectation
    (framework : BrownianFramework T) (setup : framework.PointSourceSetup)
    (formulas : framework.OriginalGaussianSpreadFormulaPackageAt)
    (lawIdentification : framework.RelativeDensityLawIdentificationAt) :
    framework.ActualPopulationCountResultAt := by
  have population := setup.2.1.2.2.2.2.1
  have physical := setup.2.1.2.1
  refine ⟨population, framework.counted_population_has_positive_particle_count population, ?_,
    framework.point_source_setup_retains_paired_population_models setup⟩
  intro time timePositive bin measurableBin
  refine ⟨?_, framework.particleTrajectories.expected_bin_count_is_the_integral_of_realized_counts
    physical framework.suspendedParticles time bin measurableBin⟩
  rw [framework.gaussian_count_density_is_the_scaled_displacement_law formulas time timePositive,
    MeasureTheory.Measure.smul_apply, population.2, ENNReal.ofReal_natCast, smul_eq_mul]
  exact framework.particleTrajectories.common_displacement_law_determines_expected_bin_counts
    physical framework.suspendedParticles time _ (fun particle _ => lawIdentification particle time timePositive) bin measurableBin

def ActualRelativeCoordinateResultAt (framework : BrownianFramework T) : Prop :=
  framework.RelativeContinuumDiffusionAt /\
    framework.particleTrajectories.PhysicalAt /\
    framework.particleTrajectories.IndependentParticleMotionsAt /\
    (∀ particle, framework.particleTrajectories.displacementLaw particle 0 = MeasureTheory.Measure.dirac 0) /\
    (∀ offset particle time,
      (framework.particleTrajectories.translated offset).displacementLaw particle time =
        framework.particleTrajectories.displacementLaw particle time) /\
    (∀ particle time, 0 < time ->
      framework.particleTrajectories.displacementLaw particle time =
        (GaussianDisplacement.observation
          (framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient) time).law) /\
    ∀ (particles : Finset T.Particle) time, 0 < time -> ∀ bin, MeasurableSet bin ->
      framework.particleTrajectories.expectedBinCount particles time bin =
        (particles.card : ENNReal) *
          (GaussianDisplacement.observation
            (framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient) time).law bin

theorem relative_coordinates_and_gaussian_solution_determine_particle_statistics
    (framework : BrownianFramework T) (setup : framework.PointSourceSetup)
    (formulas : framework.OriginalGaussianSpreadFormulaPackageAt)
    (lawIdentification : framework.RelativeDensityLawIdentificationAt) :
    framework.ActualRelativeCoordinateResultAt := by
  have physical := setup.2.1.2.1
  have commonLaw (particle : T.Particle) (time : Real) (timePositive : 0 < time) :
      framework.particleTrajectories.displacementLaw particle time =
        (GaussianDisplacement.observation
          (framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient) time).law := by
    rw [lawIdentification particle time timePositive,
      framework.original_gaussian_formulas_identify_actual_probability_law formulas time timePositive]
  refine ⟨setup.2.2.1, physical, setup.2.1.2.2.1,
    framework.particleTrajectories.initial_displacement_law_is_dirac physical,
    framework.particleTrajectories.changing_individual_origins_preserves_displacement_laws,
    commonLaw, ?_⟩
  intro particles time timePositive bin measurableBin
  exact framework.particleTrajectories.common_displacement_law_determines_expected_bin_counts
    physical particles time _ (fun particle _ => commonLaw particle time timePositive) bin measurableBin

def ActualFiniteSampleMomentResultAt (framework : BrownianFramework T) : Prop :=
  framework.CountedPopulationAt /\ framework.particleTrajectories.PhysicalAt /\
    ∀ time, 0 < time ->
      0 < framework.meanSquareDisplacementValueAt framework.selectedSystem time /\
      MeasureTheory.Integrable
        (framework.particleTrajectories.sampleMeanSquare framework.suspendedParticles time)
        framework.particleTrajectories.law /\
      (∫ history, framework.particleTrajectories.sampleMeanSquare framework.suspendedParticles time history
        ∂framework.particleTrajectories.law) =
        framework.meanSquareDisplacementValueAt framework.selectedSystem time /\
      ∀ history,
        framework.particleTrajectories.sampleRMS framework.suspendedParticles time history ^ 2 =
          framework.particleTrajectories.sampleMeanSquare framework.suspendedParticles time history

theorem gaussian_particle_laws_determine_finite_sample_moments
    (framework : BrownianFramework T) (formulas : framework.OriginalGaussianSpreadFormulaPackageAt)
    (coordinates : framework.ActualRelativeCoordinateResultAt) (population : framework.CountedPopulationAt) :
    framework.ActualFiniteSampleMomentResultAt := by
  refine ⟨population, coordinates.2.1, ?_⟩
  intro time timePositive
  have law := coordinates.2.2.2.2.2.1
  have squares (particle : T.Particle) : MeasureTheory.Integrable
      (fun history => framework.particleTrajectories.relativePosition particle time history ^ 2)
        framework.particleTrajectories.law :=
    framework.particleTrajectories.gaussian_displacement_law_gives_integrable_squares
      coordinates.2.1 particle _ time (law particle time timePositive)
  have moment (particle : T.Particle) :
      (∫ history, framework.particleTrajectories.relativePosition particle time history ^ 2
        ∂framework.particleTrajectories.law) =
        framework.meanSquareDisplacementValueAt framework.selectedSystem time := by
    rw [(formulas.2.2 time timePositive).2.1]
    exact framework.particleTrajectories.gaussian_displacement_law_fixes_actual_square_expectation
      coordinates.2.1 particle _ time formulas.1 timePositive (law particle time timePositive)
  refine ⟨?_, ?_, ?_, fun history =>
    framework.particleTrajectories.finite_sample_rms_squares_to_the_observed_arithmetic_mean
      framework.suspendedParticles time history⟩
  · rw [(formulas.2.2 time timePositive).2.1]
    exact mul_pos (mul_pos (by norm_num) formulas.1) timePositive
  · exact (MeasureTheory.integrable_finset_sum framework.suspendedParticles
      (fun particle _ => squares particle)).div_const _
  · exact framework.particleTrajectories.finite_sample_square_expectation_equals_the_common_moment
      framework.suspendedParticles ⟨framework.selectedParticle, population.1⟩ time _
      (fun particle _ => squares particle) (fun particle _ => moment particle)

/-- A finite-step corollary of the centered stationary independent increments
on pp. 556-558. It does not require an exactly Gaussian finite-step law. -/
def MesoscopicObservationMomentResultAt (framework : BrownianFramework T) : Prop :=
  framework.CountedPopulationAt /\ framework.mesoscopicParticleTrajectories.PhysicalAt /\
    0 < framework.observationDurationValue /\
    0 < 2 * framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient *
      framework.observationDurationValue /\
    MeasureTheory.Integrable
      (framework.mesoscopicParticleTrajectories.sampleMeanSquare framework.suspendedParticles
        framework.observationDurationValue) framework.mesoscopicParticleTrajectories.law /\
    (∫ history, framework.mesoscopicParticleTrajectories.sampleMeanSquare framework.suspendedParticles
      framework.observationDurationValue history ∂framework.mesoscopicParticleTrajectories.law) =
      2 * framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient *
        framework.observationDurationValue /\
    ∀ history,
      framework.mesoscopicParticleTrajectories.sampleRMS framework.suspendedParticles
          framework.observationDurationValue history ^ 2 =
        framework.mesoscopicParticleTrajectories.sampleMeanSquare framework.suspendedParticles
          framework.observationDurationValue history

theorem actual_transition_process_determines_finite_observation_moments
    (framework : BrownianFramework T) (transition : framework.OriginalTransitionDiffusionFormulaPackageAt) :
    framework.MesoscopicObservationMomentResultAt := by
  have process := transition.2.2.2.1
  have population := process.2.1
  have timePositive : 0 < framework.observationDurationValue := process.1.2.2.2.2.1
  have observedTime : framework.observationDurationValue =
      (framework.observationStepCount : Real) * framework.finiteStepExpansion.duration :=
    process.1.2.2.2.2.2.2
  have each (particle : T.Particle) :=
    framework.finiteStepExpansion.actual_mesh_history_has_exact_diffusive_square_expectation
      transition.1.1 framework.mesoscopicParticleTrajectories population.1
      process.2.2.1 population.2.2.2.1 particle framework.observationStepCount
  have observed (particle : T.Particle) :
      MeasureTheory.Integrable (fun history => framework.mesoscopicParticleTrajectories.relativePosition
        particle framework.observationDurationValue history ^ 2) framework.mesoscopicParticleTrajectories.law /\
      (∫ history, framework.mesoscopicParticleTrajectories.relativePosition particle
        framework.observationDurationValue history ^ 2 ∂framework.mesoscopicParticleTrajectories.law) =
        2 * framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient *
          framework.observationDurationValue := by
    rw [observedTime, transition.1.2.1]
    exact each particle
  refine ⟨population.2.2.2.2, population.1, timePositive, ?_, ?_, ?_, fun history =>
    framework.mesoscopicParticleTrajectories.finite_sample_rms_squares_to_the_observed_arithmetic_mean
      framework.suspendedParticles framework.observationDurationValue history⟩
  · rw [transition.1.2.1]
    exact mul_pos (mul_pos (by norm_num) transition.1.1.2.2.2.2.2.2.2) timePositive
  · exact (MeasureTheory.integrable_finset_sum framework.suspendedParticles
      (fun particle _ => (observed particle).1)).div_const _
  · exact framework.mesoscopicParticleTrajectories.finite_sample_square_expectation_equals_the_common_moment
      framework.suspendedParticles ⟨framework.selectedParticle, population.2.2.2.2.1⟩
      framework.observationDurationValue _ (fun particle _ => (observed particle).1)
      (fun particle _ => (observed particle).2)

def PointSourceSolutionCalculation
    (framework : BrownianFramework T) : Prop :=
  framework.PointSourceSetup →
    framework.pointSourceSolutionCalculated
        framework.diffusionEquation framework.gaussianDistribution
          framework.mesoscopicRegime ∧
      framework.gaussianDisplacementLaw
        framework.gaussianDistribution
          framework.selectedDiffusionCoefficient framework.observationTime
            framework.mesoscopicRegime ∧
      framework.oneDimensionalMeanSquareDisplacementLinear
        framework.selectedSystem framework.selectedDiffusionCoefficient
          framework.observationTime framework.mesoscopicRegime ∧
      framework.rmsDisplacementIsSquareRootLaw
        framework.rmsDisplacement framework.selectedDiffusionCoefficient
          framework.observationTime framework.mesoscopicRegime ∧
        framework.OriginalGaussianSpreadFormulaPackageAt /\ framework.RelativeDensityLawIdentificationAt

theorem point_source_solution_gives_gaussian_and_square_root_spread
    (framework : BrownianFramework T)
    (setup : framework.PointSourceSetup)
    (calculation : framework.PointSourceSolutionCalculation) :
    framework.pointSourceSolutionCalculated
        framework.diffusionEquation framework.gaussianDistribution
          framework.mesoscopicRegime ∧
      framework.gaussianDisplacementLaw
        framework.gaussianDistribution
          framework.selectedDiffusionCoefficient framework.observationTime
            framework.mesoscopicRegime ∧
      framework.oneDimensionalMeanSquareDisplacementLinear
        framework.selectedSystem framework.selectedDiffusionCoefficient
          framework.observationTime framework.mesoscopicRegime ∧
      framework.rmsDisplacementIsSquareRootLaw
        framework.rmsDisplacement framework.selectedDiffusionCoefficient
          framework.observationTime framework.mesoscopicRegime ∧
        framework.OriginalGaussianSpreadFormulaPackageAt ∧
          framework.ActualGaussianMomentResultAt /\ framework.ActualRelativeCoordinateResultAt /\
          framework.ActualPopulationCountResultAt := by
  rcases calculation setup with ⟨pointSource, gaussian, linear, root, formulas, lawIdentification⟩
  exact ⟨pointSource, gaussian, linear, root, formulas,
    framework.original_gaussian_formulas_realize_actual_moment_result formulas,
    framework.relative_coordinates_and_gaussian_solution_determine_particle_statistics setup formulas lawIdentification,
    framework.relative_density_counts_the_selected_population_in_expectation setup formulas lawIdentification⟩

/--
The controlled point-source calculation retains Einstein's original
pp. 558-559 Gaussian, mean-square, and root-mean-square formulas rather than
only named Gaussian and square-root predicates.
-/
theorem point_source_solution_retains_original_gaussian_spread_formulas
    (framework : BrownianFramework T)
    (setup : framework.PointSourceSetup)
    (calculation : framework.PointSourceSolutionCalculation) :
    framework.OriginalGaussianSpreadFormulaPackageAt :=
  (calculation setup).2.2.2.2.1

/--
Einstein's root-mean-square display is algebraically consistent with the
mean-square display once the positive-time domain of the original Gaussian
solution is supplied.
-/
theorem original_rms_formula_squares_to_mean_square_displacement
    (framework : BrownianFramework T)
    (formulas : framework.OriginalGaussianSpreadFormulaPackageAt)
    (time : Real)
    (timePositive : 0 < time) :
    (framework.rmsDisplacementValueAt framework.rmsDisplacement time) ^ 2 =
      framework.meanSquareDisplacementValueAt
        framework.selectedSystem time := by
  unfold OriginalGaussianSpreadFormulaPackageAt at formulas
  dsimp at formulas
  rcases formulas with
    ⟨diffusionPositive, _countPositive, formulasAtTime⟩
  have timeFormulas := formulasAtTime time timePositive
  rw [timeFormulas.2.2, timeFormulas.2.1]
  exact
    Real.sq_sqrt
      (mul_nonneg
        (mul_nonneg (by norm_num) (le_of_lt diffusionPositive))
        (le_of_lt timePositive))

/-- Einstein's p. 559 assertion that rms displacement scales with the square
root of elapsed time, while mean-square displacement scales linearly. -/
def RootTimeScalingAt (framework : BrownianFramework T) : Prop :=
  ∀ time scale : Real, 0 < time → 0 < scale →
    framework.rmsDisplacementValueAt framework.rmsDisplacement
          (scale ^ 2 * time) =
        scale * framework.rmsDisplacementValueAt
          framework.rmsDisplacement time ∧
      framework.meanSquareDisplacementValueAt framework.selectedSystem
          (scale ^ 2 * time) =
        scale ^ 2 * framework.meanSquareDisplacementValueAt
          framework.selectedSystem time

/-- The actual two-time scaling law follows from the original Gaussian
formulas; it is not supplied by the paper's named square-root predicate. -/
theorem original_gaussian_formulas_derive_root_time_scaling
    (framework : BrownianFramework T)
    (formulas : framework.OriginalGaussianSpreadFormulaPackageAt) :
    framework.RootTimeScalingAt := by
  unfold OriginalGaussianSpreadFormulaPackageAt at formulas
  dsimp at formulas
  rcases formulas with ⟨diffusionPositive, _countPositive, formulasAtTime⟩
  intro time scale timePositive scalePositive
  have scaledTimePositive : 0 < scale ^ 2 * time := by positivity
  have original := formulasAtTime time timePositive
  have scaled := formulasAtTime (scale ^ 2 * time) scaledTimePositive
  constructor
  · rw [scaled.2.2, original.2.2]
    calc
      Real.sqrt
          (2 * framework.diffusionCoefficientValueAt
            framework.selectedDiffusionCoefficient * (scale ^ 2 * time)) =
          Real.sqrt
            (scale ^ 2 *
              (2 * framework.diffusionCoefficientValueAt
                framework.selectedDiffusionCoefficient * time)) := by
            congr 1
            ring
      _ = Real.sqrt (scale ^ 2) *
            Real.sqrt
              (2 * framework.diffusionCoefficientValueAt
                framework.selectedDiffusionCoefficient * time) := by
            rw [Real.sqrt_mul (by positivity : 0 ≤ scale ^ 2)]
      _ = scale *
            Real.sqrt
              (2 * framework.diffusionCoefficientValueAt
                framework.selectedDiffusionCoefficient * time) := by
            rw [Real.sqrt_sq_eq_abs, abs_of_pos scalePositive]
  · rw [scaled.2.1, original.2.1]
    ring

/-- Quadrupling the observation time doubles, rather than quadruples, the
rms displacement in Einstein's positive-diffusion regime. -/
theorem quadrupling_time_doubles_original_rms_displacement
    (framework : BrownianFramework T)
    (formulas : framework.OriginalGaussianSpreadFormulaPackageAt)
    (time : Real)
    (timePositive : 0 < time) :
    framework.rmsDisplacementValueAt framework.rmsDisplacement (4 * time) =
        2 * framework.rmsDisplacementValueAt
          framework.rmsDisplacement time ∧
      framework.rmsDisplacementValueAt framework.rmsDisplacement (4 * time) ≠
        4 * framework.rmsDisplacementValueAt
          framework.rmsDisplacement time := by
  have scaling :=
    framework.original_gaussian_formulas_derive_root_time_scaling
      formulas time 2 timePositive (by norm_num)
  norm_num at scaling
  refine ⟨scaling.1, ?_⟩
  intro ballistic
  have diffusionPositive :
      0 < framework.diffusionCoefficientValueAt
        framework.selectedDiffusionCoefficient := formulas.1
  have originalFormula := formulas.2.2 time timePositive
  have displacementPositive :
      0 < framework.rmsDisplacementValueAt
        framework.rmsDisplacement time := by
    rw [originalFormula.2.2]
    positivity
  linarith

/-- Original pp. 559-560, section 5: eliminating the diffusion coefficient
recovers the molecular count from the ensemble RMS. A finite measurement
needs the separate calibration and sampling conditions below. -/
noncomputable def SectionFiveMolecularCountFormulaAt
    (framework : BrownianFramework T) : Prop :=
  ∀ time : Real, 0 < time →
    0 < framework.rmsDisplacementValueAt framework.rmsDisplacement time ∧
      framework.rmsDisplacementValueAt framework.rmsDisplacement time =
        Real.sqrt
          (framework.gasConstantValue * framework.absoluteTemperatureValue *
            time /
              (3 * Real.pi * framework.fluidFrictionCoefficientValue *
                framework.particleRadiusValue *
                framework.molecularCountValueAt
                  framework.selectedMolecularCount)) ∧
        framework.molecularCountValueAt framework.selectedMolecularCount =
          framework.gasConstantValue * framework.absoluteTemperatureValue *
            time /
              (3 * Real.pi * framework.fluidFrictionCoefficientValue *
                framework.particleRadiusValue *
                (framework.rmsDisplacementValueAt
                  framework.rmsDisplacement time) ^ 2)

/-- The section-5 displacement and molecular-count formulas are algebraic
consequences of Einstein's independently derived coefficient and Gaussian
spread; neither is an additional deferred physical calculation. -/
theorem original_coefficient_and_gaussian_spread_derive_molecular_count_formula
    (framework : BrownianFramework T)
    (coefficient : framework.equationEightDiffusionCoefficientValue)
    (formulas : framework.OriginalGaussianSpreadFormulaPackageAt) :
    framework.SectionFiveMolecularCountFormulaAt := by
  rcases coefficient with
    ⟨gasPositive, temperaturePositive, countPositive, frictionPositive,
      radiusPositive, coefficientValue⟩
  intro time timePositive
  have originalAtTime := formulas.2.2 time timePositive
  have diffusionPositive := formulas.1
  have displacementPositive :
      0 < framework.rmsDisplacementValueAt
        framework.rmsDisplacement time := by
    rw [originalAtTime.2.2]
    positivity
  have displacementSquare :
      (framework.rmsDisplacementValueAt
          framework.rmsDisplacement time) ^ 2 =
        framework.gasConstantValue * framework.absoluteTemperatureValue *
          time /
            (3 * Real.pi * framework.fluidFrictionCoefficientValue *
              framework.particleRadiusValue *
              framework.molecularCountValueAt
                framework.selectedMolecularCount) := by
    calc
      (framework.rmsDisplacementValueAt
          framework.rmsDisplacement time) ^ 2 =
          framework.meanSquareDisplacementValueAt
            framework.selectedSystem time :=
        framework.original_rms_formula_squares_to_mean_square_displacement
          formulas time timePositive
      _ = 2 * framework.diffusionCoefficientValueAt
            framework.selectedDiffusionCoefficient * time :=
        originalAtTime.2.1
      _ = _ := by
        rw [coefficientValue]
        field_simp
        ring
  have radicandNonnegative :
      0 ≤ framework.gasConstantValue * framework.absoluteTemperatureValue *
          time /
            (3 * Real.pi * framework.fluidFrictionCoefficientValue *
              framework.particleRadiusValue *
              framework.molecularCountValueAt
                framework.selectedMolecularCount) := by
    positivity
  refine ⟨displacementPositive, ?_, ?_⟩
  · nlinarith [
      Real.sq_sqrt radicandNonnegative,
      Real.sqrt_nonneg
        (framework.gasConstantValue * framework.absoluteTemperatureValue *
          time /
            (3 * Real.pi * framework.fluidFrictionCoefficientValue *
              framework.particleRadiusValue *
              framework.molecularCountValueAt
                framework.selectedMolecularCount))]
  · have countNonzero := ne_of_gt countPositive
    have frictionNonzero := ne_of_gt frictionPositive
    have radiusNonzero := ne_of_gt radiusPositive
    have displacementNonzero := ne_of_gt displacementPositive
    have piNonzero := ne_of_gt Real.pi_pos
    field_simp [countNonzero, frictionNonzero, radiusNonzero,
      displacementNonzero, piNonzero] at displacementSquare ⊢
    nlinarith

/-!
## Gaussian frequency law as a predictive distribution

Source: p. 558, displacement intervals and Gaussian frequency display. The
selected outcomes are disjoint nonempty intervals of actual relative
coordinates. Their probabilities are integrals of the Gaussian law, not
positive masses assigned to exact displacement points. Predictive use remains
an explicit interpretation; no completeness bridge to ontic possibility is supplied.
-/

def selectedPredictionState
    (framework : BrownianFramework T) : BrownianPredictionState T where
  system := framework.selectedSystem
  time := framework.observationTime
  regime := framework.mesoscopicRegime

def predictionEvent (framework : BrownianFramework T) (displacement : T.Displacement) :
    Set framework.particleTrajectories.History :=
  {history | framework.particleTrajectories.relativePosition framework.selectedParticle
    framework.observationDurationValue history ∈ (framework.predictionBinValueAt displacement).region}

def finiteModelBinEvent (framework : BrownianFramework T) (bin : GaussianDisplacement.DisplacementBin) :
    Set framework.mesoscopicParticleTrajectories.History :=
  {history | framework.mesoscopicParticleTrajectories.relativePosition framework.selectedParticle
    framework.observationDurationValue history ∈ bin.region}

noncomputable def finiteContinuumBinError (framework : BrownianFramework T)
    (bin : GaussianDisplacement.DisplacementBin) : Real :=
  |(framework.mesoscopicParticleTrajectories.displacementLaw framework.selectedParticle
      framework.observationDurationValue).real bin.region -
    (framework.particleTrajectories.displacementLaw framework.selectedParticle
      framework.observationDurationValue).real bin.region|

/-- A positive tolerance is available for each Gaussian bin. Whether the
finite-step model meets it is a separate approximation obligation. -/
theorem positive_gaussian_bins_admit_conditional_finite_model_transfer
    (framework : BrownianFramework T) (correspondence : framework.PopulationModelCorrespondenceAt)
    (formulas : framework.OriginalGaussianSpreadFormulaPackageAt)
    (coordinates : framework.ActualRelativeCoordinateResultAt)
    (bin : GaussianDisplacement.DisplacementBin) (nonemptyBin : bin.NonemptyAt) :
    ∃ error : Real, 0 < error /\
      (framework.finiteContinuumBinError bin <= error ->
        0 < framework.mesoscopicParticleTrajectories.law (framework.finiteModelBinEvent bin)) := by
  have mesoscopic := correspondence.1.2.2.2.1
  have clock := mesoscopic.1
  have physical := mesoscopic.2.1.1
  have timePositive : 0 < framework.observationDurationValue := clock.2.2.2.2.1
  let gaussian := GaussianDisplacement.observation
    (framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient) framework.observationDurationValue
  letI := (GaussianDisplacement.gaussian_observation_is_physical
    (framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient) framework.observationDurationValue).1
  have gaussianPositive : 0 < gaussian.law bin.region :=
    GaussianDisplacement.nonempty_displacement_bin_has_positive_gaussian_probability
      _ _ formulas.1 timePositive bin nonemptyBin
  have realPositive : 0 < gaussian.law.real bin.region :=
    ENNReal.toReal_pos gaussianPositive.ne' (MeasureTheory.measure_ne_top _ _)
  have identification : framework.particleTrajectories.displacementLaw framework.selectedParticle
      framework.observationDurationValue = gaussian.law :=
    coordinates.2.2.2.2.2.1 _ _ timePositive
  refine ⟨gaussian.law.real bin.region / 2, by positivity, ?_⟩
  intro controlled
  have errorBound :
      |(framework.mesoscopicParticleTrajectories.displacementLaw framework.selectedParticle
          framework.observationDurationValue).real bin.region - gaussian.law.real bin.region| <=
        gaussian.law.real bin.region / 2 := by
    simpa only [finiteContinuumBinError, identification] using controlled
  have positive := DensityModelComparison.a_positive_continuum_bin_requires_a_smaller_transfer_error
    (framework.mesoscopicParticleTrajectories.displacementLaw framework.selectedParticle framework.observationDurationValue)
      gaussian.law bin.region _ errorBound (by linarith)
  rw [ParticleRelativeCoordinates.Trajectories.displacementLaw,
    MeasureTheory.Measure.map_apply (physical.2 _ _) (GaussianDisplacement.displacement_bin_is_measurable bin)] at positive
  exact positive

def toProbabilisticDescription
    (framework : BrownianFramework T) :
    ProbabilisticDescription
      T.Distribution (BrownianPredictionState T) T.Displacement where
  assignsPositiveWeight := fun distribution state displacement =>
    distribution = framework.gaussianDistribution ∧
      state = framework.selectedPredictionState ∧
        framework.frequencyLawUsedPredictivelyAt
          distribution state.system state.time state.regime ∧
        0 < framework.particleTrajectories.law (framework.predictionEvent displacement)

def PredictiveFrequencyInterpretation
    (framework : BrownianFramework T) : Prop :=
  framework.frequencyLawUsedPredictivelyAt
    framework.gaussianDistribution framework.selectedSystem
      framework.observationTime framework.mesoscopicRegime

def DistinctDisplacementSelection
    (framework : BrownianFramework T) : Prop :=
  0 < framework.observationDurationValue /\
    (framework.predictionBinValueAt framework.firstPredictedDisplacement).NonemptyAt /\
    (framework.predictionBinValueAt framework.secondPredictedDisplacement).NonemptyAt /\
    Disjoint (framework.predictionBinValueAt framework.firstPredictedDisplacement).region
      (framework.predictionBinValueAt framework.secondPredictedDisplacement).region

def GaussianIntervalProbabilityResultAt
    (framework : BrownianFramework T) : Prop :=
  ∀ displacement, (framework.predictionBinValueAt displacement).NonemptyAt ->
    0 < (GaussianDisplacement.observation
      (framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient)
      framework.observationDurationValue).law (framework.predictionBinValueAt displacement).region

theorem gaussian_law_derives_positive_interval_probabilities
    (framework : BrownianFramework T) (formulas : framework.OriginalGaussianSpreadFormulaPackageAt)
    (timePositive : 0 < framework.observationDurationValue) :
    framework.GaussianIntervalProbabilityResultAt := by
  intro displacement nonemptyBin
  exact GaussianDisplacement.nonempty_displacement_bin_has_positive_gaussian_probability
    _ _ formulas.1 timePositive _ nonemptyBin

theorem separated_prediction_bins_determine_distinct_outcome_labels
    (framework : BrownianFramework T) (selection : framework.DistinctDisplacementSelection) :
    framework.firstPredictedDisplacement ≠ framework.secondPredictedDisplacement := by
  intro same
  exact (GaussianDisplacement.disjoint_nonempty_bins_are_distinct _ _ selection.2.1 selection.2.2.2)
    (congrArg framework.predictionBinValueAt same)

theorem actual_prediction_event_probability_is_gaussian_interval_probability
    (framework : BrownianFramework T) (coordinates : framework.ActualRelativeCoordinateResultAt)
    (timePositive : 0 < framework.observationDurationValue) (displacement : T.Displacement) :
    framework.particleTrajectories.law (framework.predictionEvent displacement) =
      (GaussianDisplacement.observation
        (framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient)
        framework.observationDurationValue).law (framework.predictionBinValueAt displacement).region := by
  calc
    framework.particleTrajectories.law (framework.predictionEvent displacement) =
        framework.particleTrajectories.displacementLaw framework.selectedParticle
          framework.observationDurationValue (framework.predictionBinValueAt displacement).region :=
      (MeasureTheory.Measure.map_apply (coordinates.2.1.2 _ _)
        (GaussianDisplacement.displacement_bin_is_measurable _)).symm
    _ = _ := congrArg (fun law => law (framework.predictionBinValueAt displacement).region)
      (coordinates.2.2.2.2.2.1 _ _ timePositive)

def ActualPredictiveBinResultAt (framework : BrownianFramework T) : Prop :=
  framework.particleTrajectories.PhysicalAt /\ 0 < framework.observationDurationValue /\
    (framework.particleTrajectories.displacementLaw framework.selectedParticle framework.observationDurationValue =
      (GaussianDisplacement.observation
        (framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient)
        framework.observationDurationValue).law) /\
    MeasurableSet (framework.predictionEvent framework.firstPredictedDisplacement) /\
    MeasurableSet (framework.predictionEvent framework.secondPredictedDisplacement) /\
    Disjoint (framework.predictionEvent framework.firstPredictedDisplacement)
      (framework.predictionEvent framework.secondPredictedDisplacement) /\
    0 < framework.particleTrajectories.law (framework.predictionEvent framework.firstPredictedDisplacement) /\
    framework.particleTrajectories.law (framework.predictionEvent framework.firstPredictedDisplacement) < 1 /\
    0 < framework.particleTrajectories.law (framework.predictionEvent framework.secondPredictedDisplacement) /\
    framework.particleTrajectories.law (framework.predictionEvent framework.secondPredictedDisplacement) < 1 /\
    ∃ firstHistory secondHistory,
      firstHistory ∈ framework.predictionEvent framework.firstPredictedDisplacement /\
      secondHistory ∈ framework.predictionEvent framework.secondPredictedDisplacement /\
      framework.particleTrajectories.relativePosition framework.selectedParticle framework.observationDurationValue firstHistory ≠
        framework.particleTrajectories.relativePosition framework.selectedParticle framework.observationDurationValue secondHistory

def PredictiveDisplacementBranchingResult
    (framework : BrownianFramework T) : Prop :=
  framework.toProbabilisticDescription.PredictivelyBranchesAt
    framework.gaussianDistribution framework.selectedPredictionState /\ framework.ActualPredictiveBinResultAt

theorem gaussian_frequency_density_yields_predictive_displacement_branching
    (framework : BrownianFramework T)
    (formulas : framework.OriginalGaussianSpreadFormulaPackageAt)
    (coordinates : framework.ActualRelativeCoordinateResultAt)
    (selection : framework.DistinctDisplacementSelection)
    (interpretation : framework.PredictiveFrequencyInterpretation)
    (calculation : framework.GaussianIntervalProbabilityResultAt) :
    framework.PredictiveDisplacementBranchingResult := by
  have probability := framework.actual_prediction_event_probability_is_gaussian_interval_probability
    coordinates selection.1
  have firstPositive : 0 < framework.particleTrajectories.law
      (framework.predictionEvent framework.firstPredictedDisplacement) := by
    rw [probability]
    exact calculation _ selection.2.1
  have secondPositive : 0 < framework.particleTrajectories.law
      (framework.predictionEvent framework.secondPredictedDisplacement) := by
    rw [probability]
    exact calculation _ selection.2.2.1
  have firstNonempty : (framework.predictionEvent framework.firstPredictedDisplacement).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro empty
    rw [empty, MeasureTheory.measure_empty] at firstPositive
    exact (lt_irrefl 0) firstPositive
  have secondNonempty : (framework.predictionEvent framework.secondPredictedDisplacement).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro empty
    rw [empty, MeasureTheory.measure_empty] at secondPositive
    exact (lt_irrefl 0) secondPositive
  obtain ⟨firstHistory, firstMember⟩ := firstNonempty
  obtain ⟨secondHistory, secondMember⟩ := secondNonempty
  have separated : Disjoint (framework.predictionEvent framework.firstPredictedDisplacement)
      (framework.predictionEvent framework.secondPredictedDisplacement) :=
    Set.disjoint_left.mpr fun _ first second => Set.disjoint_left.mp selection.2.2.2 first second
  refine ⟨⟨framework.firstPredictedDisplacement, framework.secondPredictedDisplacement,
    ⟨rfl, rfl, interpretation, firstPositive⟩, ⟨rfl, rfl, interpretation, secondPositive⟩,
    framework.separated_prediction_bins_determine_distinct_outcome_labels selection⟩,
    coordinates.2.1, selection.1, coordinates.2.2.2.2.2.1 _ _ selection.1,
    coordinates.2.1.2 _ _ (GaussianDisplacement.displacement_bin_is_measurable _),
    coordinates.2.1.2 _ _ (GaussianDisplacement.displacement_bin_is_measurable _),
    separated, firstPositive, ?_, secondPositive, ?_, firstHistory, secondHistory,
    firstMember, secondMember, ?_⟩
  · rw [probability]
    exact GaussianDisplacement.bounded_displacement_bin_has_probability_less_than_one
      _ _ formulas.1 selection.1 _
  · rw [probability]
    exact GaussianDisplacement.bounded_displacement_bin_has_probability_less_than_one
      _ _ formulas.1 selection.1 _
  · intro same
    have secondAtFirst : framework.particleTrajectories.relativePosition framework.selectedParticle
        framework.observationDurationValue firstHistory ∈
          (framework.predictionBinValueAt framework.secondPredictedDisplacement).region := by
      rw [same]
      exact secondMember
    exact Set.disjoint_left.mp selection.2.2.2 firstMember secondAtFirst

theorem gaussian_predictive_branching_entails_ontic_branching_only_through_complete_state_and_soundness
    (framework : BrownianFramework T)
    (possibility : PossibilityContext (BrownianPredictionState T) T.Displacement)
    (complete : possibility.stateComplete framework.selectedPredictionState)
    (sound : framework.toProbabilisticDescription.SoundFor
      possibility framework.gaussianDistribution)
    (branching : framework.PredictiveDisplacementBranchingResult) :
    possibility.OnticallyBranchesAt framework.selectedPredictionState :=
  complete_state_and_sound_prediction_imply_ontic_branching
    framework.toProbabilisticDescription possibility
      framework.gaussianDistribution framework.selectedPredictionState
        complete sound branching.1

/-- The physical prefactor in the p. 560 inverse-moment determination. -/
noncomputable def molecularCountScale (framework : BrownianFramework T) (time : Real) : Real :=
  framework.gasConstantValue * framework.absoluteTemperatureValue * time /
    (3 * Real.pi * framework.fluidFrictionCoefficientValue * framework.particleRadiusValue)

theorem physical_coefficient_gives_positive_molecular_count_scale
    (framework : BrownianFramework T) (coefficient : framework.equationEightDiffusionCoefficientValue)
    (time : Real) (timePositive : 0 < time) : 0 < framework.molecularCountScale time := by
  rcases coefficient with ⟨gasPositive, temperaturePositive, countPositive,
    frictionPositive, radiusPositive, coefficientFormula⟩
  unfold molecularCountScale
  positivity

theorem original_ensemble_moment_determines_molecular_count
    (framework : BrownianFramework T) (coefficient : framework.equationEightDiffusionCoefficientValue)
    (formulas : framework.OriginalGaussianSpreadFormulaPackageAt)
    (time : Real) (timePositive : 0 < time) :
    framework.molecularCountValueAt framework.selectedMolecularCount =
      framework.molecularCountScale time /
        framework.meanSquareDisplacementValueAt framework.selectedSystem time := by
  have result := (framework.original_coefficient_and_gaussian_spread_derive_molecular_count_formula
    coefficient formulas time timePositive).2.2
  rw [framework.original_rms_formula_squares_to_mean_square_displacement formulas time timePositive] at result
  simpa only [molecularCountScale, div_div] using result

theorem physical_coefficient_identifies_the_diffusive_inverse_moment
    (framework : BrownianFramework T) (coefficient : framework.equationEightDiffusionCoefficientValue)
    (time : Real) (timePositive : 0 < time) :
    framework.molecularCountValueAt framework.selectedMolecularCount =
      framework.molecularCountScale time /
        (2 * framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient * time) := by
  rcases coefficient with ⟨gasPositive, temperaturePositive, countPositive,
    frictionPositive, radiusPositive, formula⟩
  rw [formula]
  unfold molecularCountScale
  field_simp [ne_of_gt gasPositive, ne_of_gt temperaturePositive, ne_of_gt countPositive,
    ne_of_gt frictionPositive, ne_of_gt radiusPositive, ne_of_gt timePositive, Real.pi_ne_zero]
  ring

/-- This method uses the selected finite-step history model. Its exact
ensemble second moment requires no Gaussian approximation; the instrument
and finite-sample accuracy conditions still need independent justification. -/
def MesoscopicMolecularCountInferenceAt (framework : BrownianFramework T) : Prop :=
  framework.MesoscopicObservationMomentResultAt /\
    ∀ readout : framework.mesoscopicParticleTrajectories.DisplacementReadout,
      readout.AccuracyAt framework.suspendedParticles framework.observationDurationValue
        (2 * framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient *
          framework.observationDurationValue) ->
      0 < readout.molecularCountEstimate framework.suspendedParticles
        (framework.molecularCountScale framework.observationDurationValue) /\
      readout.molecularCountLowerBound framework.suspendedParticles
          (framework.molecularCountScale framework.observationDurationValue) <=
        framework.molecularCountValueAt framework.selectedMolecularCount /\
      framework.molecularCountValueAt framework.selectedMolecularCount <=
        readout.molecularCountUpperBound framework.suspendedParticles
          (framework.molecularCountScale framework.observationDurationValue) /\
      (readout.molecularCountEstimate framework.suspendedParticles
          (framework.molecularCountScale framework.observationDurationValue) =
          framework.molecularCountValueAt framework.selectedMolecularCount ↔
        readout.meanSquare framework.suspendedParticles =
          2 * framework.diffusionCoefficientValueAt framework.selectedDiffusionCoefficient *
            framework.observationDurationValue)

theorem coefficient_and_finite_observation_moments_give_a_prospective_inference_method
    (framework : BrownianFramework T) (coefficient : framework.equationEightDiffusionCoefficientValue)
    (moments : framework.MesoscopicObservationMomentResultAt) :
    framework.MesoscopicMolecularCountInferenceAt := by
  refine ⟨moments, ?_⟩
  intro readout accuracy
  have scalePositive := framework.physical_coefficient_gives_positive_molecular_count_scale
    coefficient framework.observationDurationValue moments.2.2.1
  have interval := readout.accuracy_gives_a_positive_estimate_and_inverse_moment_interval
    framework.suspendedParticles framework.observationDurationValue _
    (framework.molecularCountScale framework.observationDurationValue) scalePositive accuracy
  have identification := framework.physical_coefficient_identifies_the_diffusive_inverse_moment
    coefficient framework.observationDurationValue moments.2.2.1
  rw [identification]
  exact ⟨interval.1, interval.2.1, interval.2.2,
    readout.exact_inverse_estimate_requires_the_actual_ensemble_moment
      framework.suspendedParticles _ _ (ne_of_gt scalePositive)⟩

/-- This is a prospective inference rule. It neither asserts an observed
record nor obtains a finite-sample accuracy bound from an ensemble identity. -/
def MolecularCountInferenceMethodAt (framework : BrownianFramework T) : Prop :=
  framework.ActualFiniteSampleMomentResultAt /\
    (∀ time, 0 < time -> ∀ readout : framework.particleTrajectories.DisplacementReadout,
      readout.AccuracyAt framework.suspendedParticles time
        (framework.meanSquareDisplacementValueAt framework.selectedSystem time) ->
      0 < readout.molecularCountEstimate framework.suspendedParticles (framework.molecularCountScale time) /\
      readout.molecularCountLowerBound framework.suspendedParticles (framework.molecularCountScale time) <=
        framework.molecularCountValueAt framework.selectedMolecularCount /\
      framework.molecularCountValueAt framework.selectedMolecularCount <=
        readout.molecularCountUpperBound framework.suspendedParticles (framework.molecularCountScale time) /\
      (readout.molecularCountEstimate framework.suspendedParticles (framework.molecularCountScale time) =
          framework.molecularCountValueAt framework.selectedMolecularCount ↔
        readout.meanSquare framework.suspendedParticles =
          framework.meanSquareDisplacementValueAt framework.selectedSystem time)) /\
    framework.MesoscopicMolecularCountInferenceAt

theorem coefficient_and_gaussian_particle_statistics_give_a_prospective_inference_method
    (framework : BrownianFramework T) (coefficient : framework.equationEightDiffusionCoefficientValue)
    (formulas : framework.OriginalGaussianSpreadFormulaPackageAt)
    (coordinates : framework.ActualRelativeCoordinateResultAt) (population : framework.CountedPopulationAt)
    (mesoscopic : framework.MesoscopicObservationMomentResultAt) :
    framework.MolecularCountInferenceMethodAt := by
  refine ⟨framework.gaussian_particle_laws_determine_finite_sample_moments formulas coordinates population, ?_,
    framework.coefficient_and_finite_observation_moments_give_a_prospective_inference_method coefficient mesoscopic⟩
  intro time timePositive readout accuracy
  have scalePositive := framework.physical_coefficient_gives_positive_molecular_count_scale
    coefficient time timePositive
  have interval := readout.accuracy_gives_a_positive_estimate_and_inverse_moment_interval
    framework.suspendedParticles time _ (framework.molecularCountScale time) scalePositive accuracy
  have identification := framework.original_ensemble_moment_determines_molecular_count
    coefficient formulas time timePositive
  rw [identification]
  exact ⟨interval.1, interval.2.1, interval.2.2,
    readout.exact_inverse_estimate_requires_the_actual_ensemble_moment
      framework.suspendedParticles _ _ (ne_of_gt scalePositive)⟩

/-- The source's proposed determination is represented by a conditional
method for the selected experiment, not an assumed recovery endpoint. -/
def molecularCountExperimentallyRecoverable (framework : BrownianFramework T)
    (count : T.MolecularCount) (observation : T.Observation) (regime : T.Regime) : Prop :=
  count = framework.selectedMolecularCount /\ observation = framework.proposedObservation /\
    regime = framework.experimentalRegime /\ framework.MolecularCountInferenceMethodAt

def MolecularCountSetup (framework : BrownianFramework T) : Prop :=
  framework.coefficientSatisfiesEinsteinRelation
      framework.selectedDiffusionCoefficient framework.stokesMobility
        framework.selectedMolecularCount framework.diluteRegime ∧
    framework.equationEightDiffusionCoefficientValue ∧
      framework.rmsDisplacementIsSquareRootLaw
        framework.rmsDisplacement framework.selectedDiffusionCoefficient
          framework.observationTime framework.mesoscopicRegime ∧
        framework.OriginalGaussianSpreadFormulaPackageAt /\
          framework.ActualRelativeCoordinateResultAt /\ framework.CountedPopulationAt /\
            framework.MesoscopicObservationMomentResultAt

def MolecularCountCalculation (framework : BrownianFramework T) : Prop :=
  framework.MolecularCountSetup →
    framework.numericalDisplacementEstimateCalculated
        framework.selectedParticle framework.selectedFluid
          framework.observationTime framework.rmsDisplacement
            framework.experimentalRegime ∧
      framework.observationCanTestPredictedMotion
        framework.proposedObservation framework.rmsDisplacement
          framework.experimentalRegime

theorem coefficient_and_spread_make_molecular_count_observable
    (framework : BrownianFramework T)
    (setup : framework.MolecularCountSetup)
    (calculation : framework.MolecularCountCalculation) :
    framework.SectionFiveMolecularCountFormulaAt ∧
      framework.numericalDisplacementEstimateCalculated
        framework.selectedParticle framework.selectedFluid
          framework.observationTime framework.rmsDisplacement
            framework.experimentalRegime ∧
      framework.molecularCountExperimentallyRecoverable
        framework.selectedMolecularCount framework.proposedObservation
          framework.experimentalRegime ∧
      framework.observationCanTestPredictedMotion
        framework.proposedObservation framework.rmsDisplacement
          framework.experimentalRegime := by
  have experiment := calculation setup
  refine ⟨framework
      |>.original_coefficient_and_gaussian_spread_derive_molecular_count_formula
        setup.2.1 setup.2.2.2.1,
      experiment.1, ?_, experiment.2⟩
  exact ⟨rfl, rfl, rfl,
    framework.coefficient_and_gaussian_particle_statistics_give_a_prospective_inference_method
      setup.2.1 setup.2.2.2.1 setup.2.2.2.2.1 setup.2.2.2.2.2.1 setup.2.2.2.2.2.2⟩

def ScopeAssessment (framework : BrownianFramework T) : Prop :=
  ¬framework.predictedMotionAlreadyObserved framework.proposedObservation ∧
    ¬framework.predictedMotionIdentifiedWithBrownianMotion
      framework.proposedObservation ∧
    framework.confirmationWouldLimitClassicalThermodynamicExactness
      framework.proposedObservation framework.experimentalRegime ∧
    framework.failureWouldCountAgainstMolecularKineticTheory
      framework.proposedObservation framework.molecularKineticDescription
        framework.experimentalRegime ∧
    ¬framework.confirmationProvesUniqueMicroscopicMechanism
      framework.proposedObservation framework.experimentalRegime

theorem paper_scope_retains_conditional_experimental_status
    (framework : BrownianFramework T)
    (scope : framework.ScopeAssessment) :
    ¬framework.predictedMotionAlreadyObserved framework.proposedObservation ∧
      ¬framework.predictedMotionIdentifiedWithBrownianMotion
        framework.proposedObservation ∧
      framework.confirmationWouldLimitClassicalThermodynamicExactness
        framework.proposedObservation framework.experimentalRegime ∧
      framework.failureWouldCountAgainstMolecularKineticTheory
        framework.proposedObservation framework.molecularKineticDescription
          framework.experimentalRegime ∧
      ¬framework.confirmationProvesUniqueMicroscopicMechanism
        framework.proposedObservation framework.experimentalRegime :=
  scope

def toRandomDisplacementDiffusionContext
    (framework : BrownianFramework T) :
    RandomDisplacementDiffusionContext
      T.Description T.System T.Distribution T.Time T.Regime where
  selectedDescription := framework.molecularKineticDescription
  selectedSystem := framework.selectedSystem
  selectedStepModel := framework.displacementDistribution
  selectedTime := framework.observationTime
  selectedRegime := framework.mesoscopicRegime
  validity := framework.validityContext
  coarseStepDescriptionControlled :=
    fun _ _ _ _ _ => framework.SharedMesoscopicStepControl
  directionalBiasControlled :=
    fun _ _ _ =>
      framework.displacementLawSymmetric
        framework.displacementDistribution
  interStepDependenceControlled :=
    fun _ _ _ _ =>
      framework.successiveStepDisplacementsIndependent
        framework.selectedSystem framework.mesoscopicStepTime
          framework.mesoscopicRegime
  meanSquareDisplacementLinear :=
    fun _ _ _ _ =>
      framework.oneDimensionalMeanSquareDisplacementLinear
        framework.selectedSystem framework.selectedDiffusionCoefficient
          framework.observationTime framework.mesoscopicRegime
  rmsDisplacementSquareRoot :=
    fun _ _ _ _ =>
      framework.rmsDisplacementIsSquareRootLaw
        framework.rmsDisplacement framework.selectedDiffusionCoefficient
          framework.observationTime framework.mesoscopicRegime
  diffusiveTransport :=
    fun _ _ _ =>
      framework.equationGovernsNumberDensity
        framework.diffusionEquation framework.selectedSystem
          framework.mesoscopicRegime

def randomDisplacementModel
    (framework : BrownianFramework T) :
    RandomDisplacementModel
      T.Description T.System T.Distribution T.Time T.Regime :=
  framework.toRandomDisplacementDiffusionContext.selectedModel

theorem random_displacement_model_retains_paper_selected_data
    (framework : BrownianFramework T) :
    framework.toRandomDisplacementDiffusionContext
      |>.SelectedRandomDisplacementDataAt
        framework.randomDisplacementModel :=
  rfl

def toRandomDisplacementInterpretation
    (framework : BrownianFramework T) :
    RandomDisplacementInterpretation
      EinsteinBrownianTheory EinsteinBrownianWorld
        T.Description T.System T.Distribution T.Time T.Regime where
  theoryUsesRandomDisplacementModel := fun theory model =>
    theory = .molecularKineticTheory ∧
      model = framework.randomDisplacementModel
  randomDisplacementModelRepresentsWorld := fun model world =>
    world = .selectedSuspendedParticleProcess ∧
      model = framework.randomDisplacementModel
  theoryClaim := fun theory model claim =>
    theory = .molecularKineticTheory ∧
      (framework.toRandomDisplacementDiffusionContext
        |>.ClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .selectedSuspendedParticleProcess ∧
      (framework.toRandomDisplacementDiffusionContext
        |>.ClaimHoldsAt model claim)

theorem mesoscopic_setup_realizes_shared_random_displacement_setup
    (framework : BrownianFramework T)
    (setup : framework.MesoscopicStepSetup) :
    framework.toRandomDisplacementDiffusionContext
      |>.RandomDisplacementSetupAt
        framework.randomDisplacementModel := by
  have control : framework.SharedMesoscopicStepControl :=
    ⟨setup.2.1, setup.2.2.2.1, setup.2.2.2.2.2.1,
      setup.2.2.2.2.2.2⟩
  exact
    ⟨framework.random_displacement_model_retains_paper_selected_data,
      setup.1, control, setup.2.2.2.2.1, setup.2.2.1⟩

theorem transition_and_point_solution_realize_shared_spread_calculation
    (framework : BrownianFramework T)
    (transitionCalculation :
      framework.TransitionLawExpansionCalculation)
    (pointSource : framework.RelativePointSourceInputAt)
    (pointCalculation : framework.PointSourceSolutionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.SpreadCalculationAt
        framework.randomDisplacementModel := by
  intro sharedSetup
  have mesoscopicSetup : framework.MesoscopicStepSetup :=
    ⟨sharedSetup.2.1, sharedSetup.2.2.1.1,
      sharedSetup.2.2.2.2, sharedSetup.2.2.1.2.1,
      sharedSetup.2.2.2.1, sharedSetup.2.2.1.2.2.1,
      sharedSetup.2.2.1.2.2.2⟩
  have transition :=
    framework.symmetric_independent_steps_yield_diffusion_equation
      mesoscopicSetup transitionCalculation
  have pointSetup : framework.PointSourceSetup :=
    framework.transition_and_relative_coordinates_give_point_source_setup
      transition.2.2.1 transition.2.2.2.2 pointSource
  have spread :=
    framework.point_source_solution_gives_gaussian_and_square_root_spread
      pointSetup pointCalculation
  exact ⟨spread.2.2.1, spread.2.2.2.1⟩

theorem transition_law_realizes_shared_diffusive_transport_calculation
    (framework : BrownianFramework T)
    (transitionCalculation :
      framework.TransitionLawExpansionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.DiffusiveTransportCalculationAt
        framework.randomDisplacementModel := by
  intro sharedSetup
  have mesoscopicSetup : framework.MesoscopicStepSetup :=
    ⟨sharedSetup.2.1, sharedSetup.2.2.1.1,
      sharedSetup.2.2.2.2, sharedSetup.2.2.1.2.1,
      sharedSetup.2.2.2.1, sharedSetup.2.2.1.2.2.1,
      sharedSetup.2.2.1.2.2.2⟩
  have transition :=
    framework.symmetric_independent_steps_yield_diffusion_equation
      mesoscopicSetup transitionCalculation
  exact transition.2.2.1

theorem einstein_inputs_make_shared_random_displacement_route_applicable
    (framework : BrownianFramework T)
    (setup : framework.MesoscopicStepSetup)
    (transitionCalculation :
      framework.TransitionLawExpansionCalculation)
    (pointSource : framework.RelativePointSourceInputAt)
    (pointCalculation : framework.PointSourceSolutionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.RandomDisplacementDiffusionRouteApplicableAt
        framework.randomDisplacementModel := by
  let shared := framework.toRandomDisplacementDiffusionContext
  have sharedSetup :=
    framework.mesoscopic_setup_realizes_shared_random_displacement_setup
      setup
  have sharedCalculation :=
    framework.transition_and_point_solution_realize_shared_spread_calculation
      transitionCalculation pointSource pointCalculation
  have sharedTransportCalculation :=
    framework.transition_law_realizes_shared_diffusive_transport_calculation
      transitionCalculation
  exact
    shared.setup_spread_and_transport_calculations_make_route_applicable
      sharedSetup sharedCalculation sharedTransportCalculation

/--
Einstein's controlled mesoscopic transition-law and point-source calculations
structurally explain the selected spread and diffusion outputs. The adapter
does not infer Gaussianity, objective chance, or a shared microscopic
mechanism.
-/
theorem einstein_route_realizes_structural_random_displacement_explanation
    (framework : BrownianFramework T)
    (setup : framework.MesoscopicStepSetup)
    (transitionCalculation :
      framework.TransitionLawExpansionCalculation)
    (pointSource : framework.RelativePointSourceInputAt)
    (pointCalculation : framework.PointSourceSolutionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.RouteStructuralRandomDisplacementExplanationAt
        framework.randomDisplacementModel :=
  framework.toRandomDisplacementDiffusionContext
    |>.applicable_route_realizes_structural_random_displacement_explanation
      (framework
        |>.einstein_inputs_make_shared_random_displacement_route_applicable
          setup transitionCalculation pointSource pointCalculation)

/-!
Einstein's source relation preserves the complete pp. 556-559 argument:
normalized symmetric mesoscopic increments, independence across the selected
time intervals, convolution and Taylor expansion with odd-term cancellation,
second-order truncation to the diffusion equation, and the point-source
solution whose moments give linear mean-square and root-time rms spread.
-/
def einsteinRandomDisplacementDiffusionDerivationObtains
    (framework : BrownianFramework T) :
    EinsteinRandomDisplacementDiffusionDerivation -> Prop
  | .symmetricTransitionExpansionAndPointSourceSolution =>
      framework.MesoscopicStepSetup ∧
        framework.TransitionLawExpansionCalculation ∧
          framework.RelativePointSourceInputAt ∧
            framework.PointSourceSolutionCalculation

/-!
The original transition-law expansion and point-source solution realize
Einstein's source-sensitive diffusion explanation. The theorem consumes
neither the established shared endpoint nor the source-neutral explanation.
-/
theorem
    symmetric_transition_expansion_and_point_source_solution_realize_source_structural_random_displacement_explanation
    (framework : BrownianFramework T)
    (setup : framework.MesoscopicStepSetup)
    (transitionCalculation :
      framework.TransitionLawExpansionCalculation)
    (pointSource : framework.RelativePointSourceInputAt)
    (pointCalculation : framework.PointSourceSolutionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.RouteSourceStructuralRandomDisplacementExplanationAt
        framework.randomDisplacementModel
          .symmetricTransitionExpansionAndPointSourceSolution
            framework.einsteinRandomDisplacementDiffusionDerivationObtains := by
  exact
    framework.toRandomDisplacementDiffusionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_random_displacement_explanation
        .symmetricTransitionExpansionAndPointSourceSolution
          framework.einsteinRandomDisplacementDiffusionDerivationObtains
            ⟨setup, transitionCalculation, pointSource, pointCalculation⟩
            (framework
              |>.einstein_inputs_make_shared_random_displacement_route_applicable
                setup transitionCalculation pointSource pointCalculation)

theorem einstein_route_realizes_shared_random_displacement_diffusion
    (framework : BrownianFramework T)
    (setup : framework.MesoscopicStepSetup)
    (transitionCalculation :
      framework.TransitionLawExpansionCalculation)
    (pointSource : framework.RelativePointSourceInputAt)
    (pointCalculation : framework.PointSourceSolutionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.EstablishedRandomDisplacementDiffusionAt
        framework.randomDisplacementModel := by
  let shared := framework.toRandomDisplacementDiffusionContext
  have applicable :
      shared.RandomDisplacementDiffusionRouteApplicableAt
        framework.randomDisplacementModel :=
    framework
      |>.einstein_inputs_make_shared_random_displacement_route_applicable
        setup transitionCalculation pointSource pointCalculation
  exact
    shared.applicable_route_establishes_random_displacement_diffusion
      applicable

/--
Einstein's controlled mesoscopic-step route on pp. 556-557, the diffusion
equation on pp. 557-558, and the point-source spread on pp. 558-559 jointly
realize every direct relation in the shared random-displacement model.
-/
theorem einstein_route_exhibits_nonvacuous_shared_random_displacement_diffusion
    (framework : BrownianFramework T)
    (setup : framework.MesoscopicStepSetup)
    (transitionCalculation :
      framework.TransitionLawExpansionCalculation)
    (pointSource : framework.RelativePointSourceInputAt)
    (pointCalculation : framework.PointSourceSolutionCalculation) :
    framework.randomDisplacementModel
      |>.NonvacuousRandomDisplacementDiffusionAt :=
  framework.toRandomDisplacementDiffusionContext
    |>.established_diffusion_exhibits_nonvacuous_random_displacement_route
      (framework
        |>.einstein_route_realizes_shared_random_displacement_diffusion
          setup transitionCalculation pointSource pointCalculation)

/--
Einstein's selected displacement model is grounded from the exact inhabited
symmetric mesoscopic-step setup on pp. 556-557 and explicit theory/world
interpretation bridges. Neither the Taylor-expansion calculation nor the
point-source spread calculation is used to ground the pre-output model.
-/
theorem einstein_diffusion_model_inputs_establish_theory_model_grounding
    (framework : BrownianFramework T)
    (setup : framework.MesoscopicStepSetup) :
    framework.toRandomDisplacementDiffusionContext
      |>.TheoryModelGroundingAt
        framework.toRandomDisplacementInterpretation
          .molecularKineticTheory .selectedSuspendedParticleProcess
            framework.randomDisplacementModel := by
  let model := framework.randomDisplacementModel
  have theoryUse :
      framework.toRandomDisplacementInterpretation
        |>.theoryUsesRandomDisplacementModel
          .molecularKineticTheory model :=
    ⟨rfl, rfl⟩
  have representation :
      framework.toRandomDisplacementInterpretation
        |>.randomDisplacementModelRepresentsWorld
      model .selectedSuspendedParticleProcess :=
    ⟨rfl, rfl⟩
  have sharedSetup :=
    framework.mesoscopic_setup_realizes_shared_random_displacement_setup
      setup
  exact
    framework.toRandomDisplacementDiffusionContext
      |>.theory_model_inputs_establish_grounding
        framework.toRandomDisplacementInterpretation
          .molecularKineticTheory .selectedSuspendedParticleProcess
            model
              sharedSetup
              theoryUse representation
              (fun _claim modelConclusion => ⟨rfl, modelConclusion⟩)
              (fun _claim modelConclusion => ⟨rfl, modelConclusion⟩)

theorem einstein_route_establishes_theory_model_grounded_diffusion
    (framework : BrownianFramework T)
    (setup : framework.MesoscopicStepSetup)
    (transitionCalculation :
      framework.TransitionLawExpansionCalculation)
    (pointSource : framework.RelativePointSourceInputAt)
    (pointCalculation : framework.PointSourceSolutionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.TheoryModelGroundedRandomDisplacementDiffusionAt
        framework.toRandomDisplacementInterpretation
          .molecularKineticTheory .selectedSuspendedParticleProcess
            framework.randomDisplacementModel := by
  let shared := framework.toRandomDisplacementDiffusionContext
  have established :=
    framework.einstein_route_realizes_shared_random_displacement_diffusion
      setup transitionCalculation pointSource pointCalculation
  exact
    shared
      |>.established_diffusion_and_grounding_establish_theory_model_grounded_diffusion
        framework.toRandomDisplacementInterpretation
        established
        (framework
          |>.einstein_diffusion_model_inputs_establish_theory_model_grounding
            setup)

theorem grounded_einstein_diffusion_transfers_every_shared_claim
    (framework : BrownianFramework T)
    (grounded :
      framework.toRandomDisplacementDiffusionContext
        |>.TheoryModelGroundedRandomDisplacementDiffusionAt
          framework.toRandomDisplacementInterpretation
            .molecularKineticTheory .selectedSuspendedParticleProcess
              framework.randomDisplacementModel) :
    ∀ claim : RandomDisplacementClaim,
      (framework.toRandomDisplacementDiffusionContext
        |>.toTheoryModelContext framework.toRandomDisplacementInterpretation
        |>.theoryEntails
          (randomDisplacementTheoryAt
            EinsteinBrownianTheory.molecularKineticTheory
              framework.randomDisplacementModel)
          claim ()) ∧
        (framework.toRandomDisplacementDiffusionContext
          |>.toTheoryModelContext framework.toRandomDisplacementInterpretation
          |>.trueIn
            (randomDisplacementWorldAt
              EinsteinBrownianWorld.selectedSuspendedParticleProcess
                framework.randomDisplacementModel)
            claim ()) :=
  framework.toRandomDisplacementDiffusionContext
    |>.grounded_diffusion_transfers_all_selected_claims_to_theory_and_world
      grounded

/-!
## Shared thermal-drag transport

Source: pp. 553-559. Einstein combines osmotic equilibrium and Stokes
mobility to obtain the diffusion coefficient on pp. 554-555, then derives the
point-source displacement law on pp. 558-559. The shared layer keeps those
as setup-dependent sibling calculations because Smoluchowski has the opposite
paper-local order. Einstein's exact coefficient, molecular-count elimination,
and numerical estimate remain paper-local.
-/

def toThermalDragBrownianTransportContext
    (framework : BrownianFramework T) :
    ThermalDragBrownianTransportContext
      T.Description T.System T.Distribution T.Particle T.Fluid T.Time
        T.Regime T.Mobility T.Coefficient T.Displacement where
  diffusion := framework.toRandomDisplacementDiffusionContext
  selectedCarrier := framework.selectedParticle
  selectedMedium := framework.selectedFluid
  selectedDrag := framework.stokesMobility
  selectedCoefficient := framework.selectedDiffusionCoefficient
  selectedSpread := framework.rmsDisplacement
  selectedDragRegime := framework.diluteRegime
  thermalDriveControlledAt :=
    fun description system carrier medium regime =>
      description = framework.molecularKineticDescription ∧
        system = framework.selectedSystem ∧
          carrier = framework.selectedParticle ∧
            medium = framework.selectedFluid ∧
              regime = framework.diluteRegime ∧
                framework.DynamicEquilibriumSetup
  hydrodynamicDragCalculatedAt :=
    fun carrier medium drag regime =>
      carrier = framework.selectedParticle ∧
        medium = framework.selectedFluid ∧
          drag = framework.stokesMobility ∧
            regime = framework.diluteRegime ∧
              framework.stokesMobilityCalculated
                carrier medium drag regime
  coefficientRelatedToThermalDriveAndDragAt :=
    fun description system carrier medium drag coefficient
        stochasticRegime dragRegime =>
      description = framework.molecularKineticDescription ∧
        system = framework.selectedSystem ∧
          carrier = framework.selectedParticle ∧
            medium = framework.selectedFluid ∧
              drag = framework.stokesMobility ∧
                coefficient = framework.selectedDiffusionCoefficient ∧
                  stochasticRegime = framework.mesoscopicRegime ∧
                    dragRegime = framework.diluteRegime ∧
                      framework.coefficientSatisfiesEinsteinRelation
                        coefficient drag framework.selectedMolecularCount
                          dragRegime
  rmsSpreadRelatedToTransportAt :=
    fun system coefficient time spread stochasticRegime dragRegime =>
      system = framework.selectedSystem ∧
        coefficient = framework.selectedDiffusionCoefficient ∧
          time = framework.observationTime ∧
            spread = framework.rmsDisplacement ∧
              stochasticRegime = framework.mesoscopicRegime ∧
                dragRegime = framework.diluteRegime ∧
                  framework.rmsDisplacementIsSquareRootLaw
                    spread coefficient time stochasticRegime

def thermalDragBrownianTransportModel
    (framework : BrownianFramework T) :
    ThermalDragBrownianTransportModel
      T.Description T.System T.Distribution T.Particle T.Fluid T.Time
        T.Regime T.Mobility T.Coefficient T.Displacement :=
  framework.toThermalDragBrownianTransportContext.selectedModel

theorem thermal_drag_model_retains_exact_paper_semantics
    (framework : BrownianFramework T) :
    framework.toThermalDragBrownianTransportContext
      |>.SelectedThermalDragBrownianTransportSemanticsAt
        framework.thermalDragBrownianTransportModel :=
  rfl

def toThermalDragBrownianTransportInterpretation
    (framework : BrownianFramework T) :
    ThermalDragBrownianTransportInterpretation
      EinsteinBrownianTheory EinsteinBrownianWorld
        T.Description T.System T.Distribution T.Particle T.Fluid T.Time
          T.Regime T.Mobility T.Coefficient T.Displacement where
  theoryUsesThermalDragModel := fun theory model =>
    theory = .molecularKineticTheory ∧
      model = framework.thermalDragBrownianTransportModel
  thermalDragModelRepresentsWorld := fun model world =>
    world = .selectedSuspendedParticleProcess ∧
      model = framework.thermalDragBrownianTransportModel
  theoryClaim := fun theory model claim =>
    theory = .molecularKineticTheory ∧
      (framework.toThermalDragBrownianTransportContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .selectedSuspendedParticleProcess ∧
      (framework.toThermalDragBrownianTransportContext
        |>.SharedClaimHoldsAt model claim)

theorem einstein_thermal_drag_setup_realizes_shared_setup
    (framework : BrownianFramework T)
    (establishedDiffusion :
      framework.toRandomDisplacementDiffusionContext
        |>.EstablishedRandomDisplacementDiffusionAt
          framework.randomDisplacementModel)
    (validDilute :
      framework.validAt
        framework.molecularKineticDescription framework.diluteRegime)
    (dynamicSetup : framework.DynamicEquilibriumSetup) :
    framework.toThermalDragBrownianTransportContext
      |>.ThermalDragSetupAt
        framework.thermalDragBrownianTransportModel :=
  ⟨establishedDiffusion, validDilute,
    rfl, rfl, rfl, rfl, rfl, dynamicSetup⟩

theorem einstein_drift_calculation_realizes_shared_drag_transport
    (framework : BrownianFramework T)
    (driftCalculation : framework.DriftDiffusionCalculation) :
    framework.toThermalDragBrownianTransportContext
      |>.DragTransportCalculationAt
        framework.thermalDragBrownianTransportModel := by
  intro sharedSetup
  rcases sharedSetup with
    ⟨_diffusion, _validDilute, thermalDrive⟩
  rcases thermalDrive with
    ⟨_description, _system, _carrier, _medium, _regime,
      dynamicSetup⟩
  have result :=
    framework.osmotic_balance_stokes_drag_and_flux_cancellation_fix_diffusion
      dynamicSetup driftCalculation
  exact
    ⟨⟨rfl, rfl, rfl, rfl, result.2.1⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        result.2.2.2.2.2.1⟩⟩

theorem einstein_point_solution_realizes_shared_drag_spread
    (framework : BrownianFramework T) :
    framework.toThermalDragBrownianTransportContext
      |>.SpreadCalculationAt
        framework.thermalDragBrownianTransportModel := by
  intro sharedSetup
  have diffusionOutputs :=
    framework.toRandomDisplacementDiffusionContext
      |>.established_route_exposes_spread_and_diffusion sharedSetup.1
  exact
    ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      diffusionOutputs.2.1⟩

theorem einstein_inputs_make_shared_thermal_drag_route_applicable
    (framework : BrownianFramework T)
    (establishedDiffusion :
      framework.toRandomDisplacementDiffusionContext
        |>.EstablishedRandomDisplacementDiffusionAt
          framework.randomDisplacementModel)
    (validDilute :
      framework.validAt
        framework.molecularKineticDescription framework.diluteRegime)
    (dynamicSetup : framework.DynamicEquilibriumSetup)
    (driftCalculation : framework.DriftDiffusionCalculation) :
    framework.toThermalDragBrownianTransportContext
      |>.ThermalDragBrownianTransportRouteApplicableAt
        framework.thermalDragBrownianTransportModel := by
  let shared := framework.toThermalDragBrownianTransportContext
  exact
    shared.setup_and_calculations_make_route_applicable
      framework.thermal_drag_model_retains_exact_paper_semantics
      (framework.einstein_thermal_drag_setup_realizes_shared_setup
        establishedDiffusion validDilute dynamicSetup)
      (framework.einstein_drift_calculation_realizes_shared_drag_transport
        driftCalculation)
      framework.einstein_point_solution_realizes_shared_drag_spread

/-!
Build the shared thermal-drag route from Einstein's source-ordered raw
premises. The osmotic calculation supplies the missing predecessor of the
dynamic equilibrium setup; the stochastic diffusion result is independently
constructed from the mesoscopic transition law and point-source solution.
-/
theorem einstein_source_inputs_make_shared_thermal_drag_route_applicable
    (framework : BrownianFramework T)
    (diluteSetup : framework.DiluteSuspensionSetup)
    (osmoticCalculation : framework.OsmoticPressureCalculation)
    (equilibriumConditions : framework.DynamicEquilibriumConditions)
    (driftCalculation : framework.DriftDiffusionCalculation)
    (mesoscopicSetup : framework.MesoscopicStepSetup)
    (transitionCalculation : framework.TransitionLawExpansionCalculation)
    (pointSource : framework.RelativePointSourceInputAt)
    (pointCalculation : framework.PointSourceSolutionCalculation) :
    framework.toThermalDragBrownianTransportContext
      |>.ThermalDragBrownianTransportRouteApplicableAt
        framework.thermalDragBrownianTransportModel := by
  have osmotic :=
    framework.classical_and_molecular_descriptions_yield_osmotic_contrast
      diluteSetup osmoticCalculation
  have dynamicSetup : framework.DynamicEquilibriumSetup :=
    ⟨osmotic.2.2.2, equilibriumConditions.1,
      equilibriumConditions.2⟩
  have establishedDiffusion :=
    framework.einstein_route_realizes_shared_random_displacement_diffusion
      mesoscopicSetup transitionCalculation pointSource pointCalculation
  exact framework.einstein_inputs_make_shared_thermal_drag_route_applicable
    establishedDiffusion diluteSetup.1 dynamicSetup driftCalculation

/-- Einstein's raw source route retained by the mechanistic explanation. -/
def einsteinThermalDragDerivationObtains
    (framework : BrownianFramework T) :
    EinsteinThermalDragDerivation -> Prop
  | .osmoticPressureStokesFluxBalanceAndGaussianSpread =>
      framework.DiluteSuspensionSetup ∧
        framework.OsmoticPressureCalculation ∧
          framework.DynamicEquilibriumConditions ∧
            framework.DriftDiffusionCalculation ∧
              framework.MesoscopicStepSetup ∧
                framework.TransitionLawExpansionCalculation ∧
                  framework.RelativePointSourceInputAt ∧
                    framework.PointSourceSolutionCalculation

/-!
Einstein's source mechanism starts with molecular-statistical osmosis,
constructs the stationary force balance, applies Stokes mobility and flux
cancellation, and separately derives the Gaussian square-root spread. No
established diffusion or thermal-drag endpoint is accepted as input.
-/
theorem
    osmotic_stokes_balance_realizes_source_mechanistic_thermal_drag_explanation
    (framework : BrownianFramework T)
    (diluteSetup : framework.DiluteSuspensionSetup)
    (osmoticCalculation : framework.OsmoticPressureCalculation)
    (equilibriumConditions : framework.DynamicEquilibriumConditions)
    (driftCalculation : framework.DriftDiffusionCalculation)
    (mesoscopicSetup : framework.MesoscopicStepSetup)
    (transitionCalculation : framework.TransitionLawExpansionCalculation)
    (pointSource : framework.RelativePointSourceInputAt)
    (pointCalculation : framework.PointSourceSolutionCalculation) :
    framework.thermalDragBrownianTransportModel
      |>.DirectSourceMechanisticThermalDragExplanationAt
        .osmoticPressureStokesFluxBalanceAndGaussianSpread
          framework.einsteinThermalDragDerivationObtains := by
  have applicable :=
    framework.einstein_source_inputs_make_shared_thermal_drag_route_applicable
      diluteSetup osmoticCalculation equilibriumConditions driftCalculation
        mesoscopicSetup transitionCalculation pointSource pointCalculation
  have sourceRealized :
      framework.einsteinThermalDragDerivationObtains
        .osmoticPressureStokesFluxBalanceAndGaussianSpread :=
    ⟨diluteSetup, osmoticCalculation, equilibriumConditions,
      driftCalculation, mesoscopicSetup, transitionCalculation,
        pointSource, pointCalculation⟩
  exact
    framework.toThermalDragBrownianTransportContext
      |>.source_derivation_and_applicable_route_realize_source_mechanistic_thermal_drag_explanation
        .osmoticPressureStokesFluxBalanceAndGaussianSpread
          framework.einsteinThermalDragDerivationObtains sourceRealized
            applicable

/--
Einstein's complete source route retains both source-sensitive stages: the
transition-law/point-source argument explains diffusion and square-root
spreading, while the osmotic/Stokes balance explains thermal drag. The
conjunction preserves the stochastic provenance consumed by the thermal route
without identifying diffusion alone with the drag mechanism.
-/
theorem
    einstein_source_inputs_realize_source_diffusion_and_thermal_drag_explanations
    (framework : BrownianFramework T)
    (diluteSetup : framework.DiluteSuspensionSetup)
    (osmoticCalculation : framework.OsmoticPressureCalculation)
    (equilibriumConditions : framework.DynamicEquilibriumConditions)
    (driftCalculation : framework.DriftDiffusionCalculation)
    (mesoscopicSetup : framework.MesoscopicStepSetup)
    (transitionCalculation : framework.TransitionLawExpansionCalculation)
    (pointSource : framework.RelativePointSourceInputAt)
    (pointCalculation : framework.PointSourceSolutionCalculation) :
    (framework.toRandomDisplacementDiffusionContext
      |>.RouteSourceStructuralRandomDisplacementExplanationAt
        framework.randomDisplacementModel
          .symmetricTransitionExpansionAndPointSourceSolution
          framework.einsteinRandomDisplacementDiffusionDerivationObtains) ∧
      (framework.thermalDragBrownianTransportModel
        |>.DirectSourceMechanisticThermalDragExplanationAt
          .osmoticPressureStokesFluxBalanceAndGaussianSpread
          framework.einsteinThermalDragDerivationObtains) :=
  ⟨framework
      |>.symmetric_transition_expansion_and_point_source_solution_realize_source_structural_random_displacement_explanation
        mesoscopicSetup transitionCalculation pointSource pointCalculation,
    framework
      |>.osmotic_stokes_balance_realizes_source_mechanistic_thermal_drag_explanation
        diluteSetup osmoticCalculation equilibriumConditions driftCalculation
          mesoscopicSetup transitionCalculation pointSource pointCalculation⟩

/--
The joined source preserves both independently realized historical routes,
the displayed transition and Gaussian formulas, and Einstein's original
thermodynamic balance, drift-flux balance, and exact diffusion coefficient.
-/
def einsteinDiffusionThermalDragHandoffDerivationObtains
    (framework : BrownianFramework T) :
    EinsteinDiffusionThermalDragHandoffDerivation -> Prop
  | .symmetricGaussianDiffusionOsmoticStokesFluxBalanceAndExactCoefficient =>
      framework.einsteinRandomDisplacementDiffusionDerivationObtains
          .symmetricTransitionExpansionAndPointSourceSolution ∧
        framework.einsteinThermalDragDerivationObtains
            .osmoticPressureStokesFluxBalanceAndGaussianSpread ∧
          framework.OriginalTransitionDiffusionFormulaPackageAt ∧
            framework.OriginalGaussianSpreadFormulaPackageAt ∧
              framework.equationOneThermodynamicBalanceValueAt ∧
                framework.equationTwoDriftDiffusionBalanceValueAt ∧
                  framework.equationEightDiffusionCoefficientValue

/--
Einstein's two distinct source calculations compose only after their actual
join retains the original transition law, Gaussian spread, osmotic/Stokes
flux balances, and exact molecular-count-dependent coefficient.
-/
theorem
    symmetric_diffusion_and_osmotic_stokes_balance_realize_source_sensitive_brownian_transport
    (framework : BrownianFramework T)
    (diluteSetup : framework.DiluteSuspensionSetup)
    (osmoticCalculation : framework.OsmoticPressureCalculation)
    (equilibriumConditions : framework.DynamicEquilibriumConditions)
    (driftCalculation : framework.DriftDiffusionCalculation)
    (mesoscopicSetup : framework.MesoscopicStepSetup)
    (transitionCalculation : framework.TransitionLawExpansionCalculation)
    (pointSource : framework.RelativePointSourceInputAt)
    (pointCalculation : framework.PointSourceSolutionCalculation) :
    framework.toThermalDragBrownianTransportContext
      |>.SourceSensitiveDiffusionGroundedThermalDragBrownianTransportAt
        framework.thermalDragBrownianTransportModel
          .symmetricTransitionExpansionAndPointSourceSolution
          framework.einsteinRandomDisplacementDiffusionDerivationObtains
          .osmoticPressureStokesFluxBalanceAndGaussianSpread
          framework.einsteinThermalDragDerivationObtains
          .symmetricGaussianDiffusionOsmoticStokesFluxBalanceAndExactCoefficient
          framework.einsteinDiffusionThermalDragHandoffDerivationObtains := by
  let context := framework.toThermalDragBrownianTransportContext
  have applicable :=
    framework.einstein_source_inputs_make_shared_thermal_drag_route_applicable
      diluteSetup osmoticCalculation equilibriumConditions driftCalculation
        mesoscopicSetup transitionCalculation pointSource pointCalculation
  have transport :=
    context
      |>.applicable_route_exhibits_nonvacuous_thermal_drag_brownian_transport
        applicable
  have sources :=
    framework
      |>.einstein_source_inputs_realize_source_diffusion_and_thermal_drag_explanations
        diluteSetup osmoticCalculation equilibriumConditions driftCalculation
          mesoscopicSetup transitionCalculation pointSource pointCalculation
  have osmotic :=
    framework.classical_and_molecular_descriptions_yield_osmotic_contrast
      diluteSetup osmoticCalculation
  have dynamicSetup : framework.DynamicEquilibriumSetup :=
    ⟨osmotic.2.2.2, equilibriumConditions.1, equilibriumConditions.2⟩
  rcases driftCalculation dynamicSetup with
    ⟨_osmoticBalance, _mobility, _drift, _opposingFlux, _fluxCancellation,
      _coefficientRelation, thermodynamicBalance, fluxBalance,
        nontrivialGradient⟩
  have exactCoefficient :=
    framework
      |>.equilibrium_balances_and_nonzero_gradient_determine_diffusion_coefficient
        thermodynamicBalance fluxBalance nontrivialGradient
  have pointSetup : framework.PointSourceSetup :=
    framework.transition_and_relative_coordinates_give_point_source_setup
      (transitionCalculation mesoscopicSetup).2.2.1
      (framework.transition_calculation_retains_original_diffusion_formulas mesoscopicSetup transitionCalculation)
      pointSource
  have handoffRealized :
      framework.einsteinDiffusionThermalDragHandoffDerivationObtains
        .symmetricGaussianDiffusionOsmoticStokesFluxBalanceAndExactCoefficient :=
    ⟨⟨mesoscopicSetup, transitionCalculation, pointSource, pointCalculation⟩,
      ⟨diluteSetup, osmoticCalculation, equilibriumConditions,
        driftCalculation, mesoscopicSetup, transitionCalculation,
          pointSource, pointCalculation⟩,
      framework.transition_calculation_retains_original_diffusion_formulas
        mesoscopicSetup transitionCalculation,
      framework.point_source_solution_retains_original_gaussian_spread_formulas
        pointSetup pointCalculation,
      thermodynamicBalance, fluxBalance, exactCoefficient⟩
  have diffusionExplanation :
      context.diffusion.RouteSourceStructuralRandomDisplacementExplanationAt
        framework.thermalDragBrownianTransportModel.stochasticModel
          .symmetricTransitionExpansionAndPointSourceSolution
          framework.einsteinRandomDisplacementDiffusionDerivationObtains := by
    change
      framework.toRandomDisplacementDiffusionContext
        |>.RouteSourceStructuralRandomDisplacementExplanationAt
          framework.randomDisplacementModel
            .symmetricTransitionExpansionAndPointSourceSolution
            framework.einsteinRandomDisplacementDiffusionDerivationObtains
    exact sources.1
  exact
    context
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_brownian_composition
        .symmetricTransitionExpansionAndPointSourceSolution
        framework.einsteinRandomDisplacementDiffusionDerivationObtains
        .osmoticPressureStokesFluxBalanceAndGaussianSpread
        framework.einsteinThermalDragDerivationObtains
        .symmetricGaussianDiffusionOsmoticStokesFluxBalanceAndExactCoefficient
        framework.einsteinDiffusionThermalDragHandoffDerivationObtains
        framework.thermal_drag_model_retains_exact_paper_semantics transport
          diffusionExplanation sources.2 handoffRealized

theorem einstein_routes_establish_shared_thermal_drag_transport
    (framework : BrownianFramework T)
    (establishedDiffusion :
      framework.toRandomDisplacementDiffusionContext
        |>.EstablishedRandomDisplacementDiffusionAt
          framework.randomDisplacementModel)
    (validDilute :
      framework.validAt
        framework.molecularKineticDescription framework.diluteRegime)
    (dynamicSetup : framework.DynamicEquilibriumSetup)
    (driftCalculation : framework.DriftDiffusionCalculation) :
    framework.toThermalDragBrownianTransportContext
      |>.EstablishedThermalDragBrownianTransportAt
        framework.thermalDragBrownianTransportModel := by
  let shared := framework.toThermalDragBrownianTransportContext
  exact
    shared.applicable_route_establishes_thermal_drag_brownian_transport
      (framework.einstein_inputs_make_shared_thermal_drag_route_applicable
        establishedDiffusion validDilute dynamicSetup driftCalculation)

/--
Einstein 1905, pp. 553-555, eqs. (1)-(8), and pp. 558-559,
eqs. (14)-(17): the equilibrium, Stokes-drag, coefficient, and Gaussian
spread steps together realize one inhabited shared thermal-drag route.
-/
theorem einstein_routes_exhibit_nonvacuous_shared_thermal_drag_transport
    (framework : BrownianFramework T)
    (establishedDiffusion :
      framework.toRandomDisplacementDiffusionContext
        |>.EstablishedRandomDisplacementDiffusionAt
          framework.randomDisplacementModel)
    (validDilute :
      framework.validAt
        framework.molecularKineticDescription framework.diluteRegime)
    (dynamicSetup : framework.DynamicEquilibriumSetup)
    (driftCalculation : framework.DriftDiffusionCalculation) :
    framework.thermalDragBrownianTransportModel
      |>.NonvacuousThermalDragBrownianTransportAt := by
  let shared := framework.toThermalDragBrownianTransportContext
  exact
    shared
      |>.established_transport_exhibits_nonvacuous_thermal_drag_brownian_transport
        (framework.einstein_routes_establish_shared_thermal_drag_transport
          establishedDiffusion validDilute dynamicSetup driftCalculation)

/--
Einstein's osmotic-equilibrium, Stokes-drag, and spreading route realizes the
shared mechanistic explanation while retaining its paper-local derivation.
-/
theorem einstein_thermal_drag_route_realizes_shared_mechanistic_explanation
    (framework : BrownianFramework T)
    (establishedDiffusion :
      framework.toRandomDisplacementDiffusionContext
        |>.EstablishedRandomDisplacementDiffusionAt
          framework.randomDisplacementModel)
    (validDilute :
      framework.validAt
        framework.molecularKineticDescription framework.diluteRegime)
    (dynamicSetup : framework.DynamicEquilibriumSetup)
    (driftCalculation : framework.DriftDiffusionCalculation) :
    framework.thermalDragBrownianTransportModel
      |>.DirectMechanisticThermalDragExplanationAt :=
  framework.toThermalDragBrownianTransportContext
    |>.established_transport_realizes_mechanistic_explanation
      (framework.einstein_routes_establish_shared_thermal_drag_transport
        establishedDiffusion validDilute dynamicSetup driftCalculation)

theorem established_einstein_thermal_drag_transport_realizes_every_shared_claim
    (framework : BrownianFramework T)
    (established :
      framework.toThermalDragBrownianTransportContext
        |>.EstablishedThermalDragBrownianTransportAt
          framework.thermalDragBrownianTransportModel) :
    ∀ claim,
      framework.toThermalDragBrownianTransportContext
        |>.SharedClaimHoldsAt
          framework.thermalDragBrownianTransportModel claim :=
  framework.toThermalDragBrownianTransportContext
    |>.established_transport_realizes_every_shared_claim established

theorem einstein_thermal_drag_model_inputs_establish_grounding
    (framework : BrownianFramework T)
    (establishedDiffusion :
      framework.toRandomDisplacementDiffusionContext
        |>.EstablishedRandomDisplacementDiffusionAt
          framework.randomDisplacementModel)
    (validDilute :
      framework.validAt
        framework.molecularKineticDescription framework.diluteRegime)
    (dynamicSetup : framework.DynamicEquilibriumSetup) :
    framework.toThermalDragBrownianTransportContext
      |>.TheoryModelGroundingAt
        framework.toThermalDragBrownianTransportInterpretation
          .molecularKineticTheory .selectedSuspendedParticleProcess
            framework.thermalDragBrownianTransportModel := by
  apply
    framework.toThermalDragBrownianTransportContext
      |>.theory_model_inputs_establish_grounding
        framework.toThermalDragBrownianTransportInterpretation
  · exact
      ⟨framework.thermal_drag_model_retains_exact_paper_semantics,
        framework.einstein_thermal_drag_setup_realizes_shared_setup
          establishedDiffusion validDilute dynamicSetup⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelConclusion
    exact ⟨rfl, modelConclusion⟩
  · intro _claim modelConclusion
    exact ⟨rfl, modelConclusion⟩

theorem einstein_routes_establish_grounded_shared_thermal_drag_transport
    (framework : BrownianFramework T)
    (establishedDiffusion :
      framework.toRandomDisplacementDiffusionContext
        |>.EstablishedRandomDisplacementDiffusionAt
          framework.randomDisplacementModel)
    (validDilute :
      framework.validAt
        framework.molecularKineticDescription framework.diluteRegime)
    (dynamicSetup : framework.DynamicEquilibriumSetup)
    (driftCalculation : framework.DriftDiffusionCalculation) :
    framework.toThermalDragBrownianTransportContext
      |>.TheoryModelGroundedThermalDragBrownianTransportAt
        framework.toThermalDragBrownianTransportInterpretation
          .molecularKineticTheory .selectedSuspendedParticleProcess
            framework.thermalDragBrownianTransportModel := by
  let shared := framework.toThermalDragBrownianTransportContext
  have established :=
    framework.einstein_routes_establish_shared_thermal_drag_transport
      establishedDiffusion validDilute dynamicSetup driftCalculation
  exact
    shared.established_transport_and_grounding_establish_grounded_result
      framework.toThermalDragBrownianTransportInterpretation
      established
      (framework.einstein_thermal_drag_model_inputs_establish_grounding
        establishedDiffusion validDilute dynamicSetup)

theorem grounded_einstein_thermal_drag_transport_transfers_every_shared_claim
    (framework : BrownianFramework T)
    (grounded :
      framework.toThermalDragBrownianTransportContext
        |>.TheoryModelGroundedThermalDragBrownianTransportAt
          framework.toThermalDragBrownianTransportInterpretation
          .molecularKineticTheory .selectedSuspendedParticleProcess
            framework.thermalDragBrownianTransportModel) :
    ∀ claim,
      (framework.toThermalDragBrownianTransportContext
        |>.toTheoryModelContext
          framework.toThermalDragBrownianTransportInterpretation
        |>.theoryEntails
          (ThermalDragBrownianTransportContext.transportTheoryAt
            EinsteinBrownianTheory.molecularKineticTheory
            framework.thermalDragBrownianTransportModel)
          claim ()) ∧
        (framework.toThermalDragBrownianTransportContext
          |>.toTheoryModelContext
            framework.toThermalDragBrownianTransportInterpretation
          |>.trueIn
            (ThermalDragBrownianTransportContext.transportWorldAt
              EinsteinBrownianWorld.selectedSuspendedParticleProcess
              framework.thermalDragBrownianTransportModel)
            claim ()) :=
  framework.toThermalDragBrownianTransportContext
    |>.grounded_transport_transfers_all_claims_to_theory_and_world
      framework.toThermalDragBrownianTransportInterpretation grounded

namespace Countermodels

theorem positive_gaussian_density_is_not_atomic_probability :
    ((GaussianDisplacement.observation 1 1).NonvacuousSpreadingAt /\
      0 < GaussianDisplacement.density 1 1 0) /\
      ¬0 < (GaussianDisplacement.observation 1 1).law {0} := by
  have point := GaussianDisplacement.positive_density_does_not_give_positive_singleton_probability
    1 1 (by norm_num) (by norm_num) 0
  refine ⟨⟨GaussianDisplacement.gaussian_observation_realizes_nonvacuous_spreading
    1 1 (by norm_num) (by norm_num), point.1⟩, ?_⟩
  rw [point.2]
  exact lt_irrefl _

theorem zero_time_point_source_does_not_normalize_displayed_density :
    (MeasureTheory.IsProbabilityMeasure (GaussianDisplacement.observation 1 0).law /\
      (GaussianDisplacement.observation 1 0).law {0} = 1) /\
      ¬(GaussianDisplacement.observationFromDensity (GaussianDisplacement.density 1 0)).law Set.univ = 1 := by
  have initial := GaussianDisplacement.zero_time_point_source_is_not_the_positive_time_density 1
  refine ⟨⟨(GaussianDisplacement.gaussian_observation_is_physical 1 0).1, ?_⟩, ?_⟩
  · rw [initial.1]
    simp
  · rw [initial.2]
    norm_num

/-- Positive physical inputs for Einstein's unnumbered diffusion coefficient. -/
structure ReducedEquationEightCoefficientModel where
  gasConstant : Real
  absoluteTemperature : Real
  molecularCount : Real
  fluidFrictionCoefficient : Real
  particleRadius : Real
  selectedDiffusionCoefficient : Real

def hasNamedEinsteinCoefficientRelation
    (model : ReducedEquationEightCoefficientModel) : Prop :=
  0 < model.gasConstant ∧
    0 < model.absoluteTemperature ∧
      0 < model.molecularCount ∧
        0 < model.fluidFrictionCoefficient ∧
          0 < model.particleRadius

noncomputable def retainsEquationEightCoefficientValue
    (model : ReducedEquationEightCoefficientModel) : Prop :=
  model.selectedDiffusionCoefficient =
    (model.gasConstant * model.absoluteTemperature / model.molecularCount) *
      (1 /
        (6 * Real.pi * model.fluidFrictionCoefficient *
          model.particleRadius))

def wrongEquationEightCoefficientModel :
    ReducedEquationEightCoefficientModel where
  gasConstant := 1
  absoluteTemperature := 1
  molecularCount := 1
  fluidFrictionCoefficient := 1
  particleRadius := 1
  selectedDiffusionCoefficient := 0

theorem named_einstein_relation_does_not_supply_equation_eight_value :
    hasNamedEinsteinCoefficientRelation wrongEquationEightCoefficientModel ∧
      ¬retainsEquationEightCoefficientValue
        wrongEquationEightCoefficientModel := by
  constructor
  · norm_num [hasNamedEinsteinCoefficientRelation,
      wrongEquationEightCoefficientModel]
  · intro coefficient
    have positiveCoefficient : 0 < (1 : Real) / (6 * Real.pi) := by
      positivity
    norm_num [retainsEquationEightCoefficientValue,
      wrongEquationEightCoefficientModel] at coefficient

/-- A uniform stationary suspension has both original balance equations but
contains no information that can determine its diffusion coefficient. -/
structure ReducedEquilibriumBalanceReadout where
  gasConstant : Real
  absoluteTemperature : Real
  molecularCount : Real
  fluidFrictionCoefficient : Real
  particleRadius : Real
  numberDensity : Real
  appliedForce : Real
  densityGradient : Real
  selectedDiffusionCoefficient : Real

noncomputable def originalEquilibriumBalancesAt
    (readout : ReducedEquilibriumBalanceReadout) : Prop :=
  0 < readout.gasConstant ∧
    0 < readout.absoluteTemperature ∧
      0 < readout.molecularCount ∧
        0 < readout.fluidFrictionCoefficient ∧
          0 < readout.particleRadius ∧
            0 < readout.numberDensity ∧
              -readout.appliedForce * readout.numberDensity +
                  (readout.gasConstant * readout.absoluteTemperature /
                    readout.molecularCount) * readout.densityGradient = 0 ∧
                readout.numberDensity * readout.appliedForce /
                      (6 * Real.pi * readout.fluidFrictionCoefficient *
                        readout.particleRadius) -
                    readout.selectedDiffusionCoefficient *
                      readout.densityGradient = 0

def nontrivialEquilibriumGradientAt
    (readout : ReducedEquilibriumBalanceReadout) : Prop :=
  readout.densityGradient ≠ 0

noncomputable def originalEquilibriumCoefficientDeterminedAt
    (readout : ReducedEquilibriumBalanceReadout) : Prop :=
  readout.selectedDiffusionCoefficient =
    (readout.gasConstant * readout.absoluteTemperature /
      readout.molecularCount) *
      (1 / (6 * Real.pi * readout.fluidFrictionCoefficient *
        readout.particleRadius))

def uniformEquilibriumWithUnderdeterminedDiffusion :
    ReducedEquilibriumBalanceReadout where
  gasConstant := 1
  absoluteTemperature := 1
  molecularCount := 1
  fluidFrictionCoefficient := 1
  particleRadius := 1
  numberDensity := 1
  appliedForce := 0
  densityGradient := 0
  selectedDiffusionCoefficient := 0

theorem uniform_equilibrium_balances_do_not_determine_diffusion_coefficient :
    originalEquilibriumBalancesAt
        uniformEquilibriumWithUnderdeterminedDiffusion ∧
      ¬originalEquilibriumCoefficientDeterminedAt
          uniformEquilibriumWithUnderdeterminedDiffusion ∧
        ¬nontrivialEquilibriumGradientAt
          uniformEquilibriumWithUnderdeterminedDiffusion := by
  constructor
  · norm_num [originalEquilibriumBalancesAt,
      uniformEquilibriumWithUnderdeterminedDiffusion]
  constructor
  · intro coefficient
    have positive : 0 < (1 : Real) / (6 * Real.pi) := by positivity
    norm_num [originalEquilibriumCoefficientDeterminedAt,
      uniformEquilibriumWithUnderdeterminedDiffusion] at coefficient
  · norm_num [nontrivialEquilibriumGradientAt,
      uniformEquilibriumWithUnderdeterminedDiffusion]

/-- Einstein's transition convolution, second moment, and diffusion equation. -/
structure ReducedTransitionDiffusionReadout where
  stepDuration : Real
  diffusionCoefficient : Real
  displacementNormalization : Real
  firstDisplacementMoment : Real
  secondMomentIntegral : Real
  convolutionDensityValue : Real
  nextDensityValue : Real
  densityTimeDerivative : Real
  densitySecondSpatialDerivative : Real

def namedTransitionResultAvailable
    (readout : ReducedTransitionDiffusionReadout) : Prop :=
  0 < readout.stepDuration ∧
    0 < readout.diffusionCoefficient ∧
      0 < readout.nextDensityValue

def originalTransitionDiffusionFormulas
    (readout : ReducedTransitionDiffusionReadout) : Prop :=
  readout.displacementNormalization = 1 ∧
    readout.firstDisplacementMoment = 0 ∧
      readout.nextDensityValue = readout.convolutionDensityValue ∧
        readout.diffusionCoefficient =
          (1 / readout.stepDuration) * readout.secondMomentIntegral ∧
          readout.densityTimeDerivative =
            readout.diffusionCoefficient *
              readout.densitySecondSpatialDerivative

noncomputable def transitionWithoutDiffusionEquation :
    ReducedTransitionDiffusionReadout where
  stepDuration := 1
  diffusionCoefficient := 1
  displacementNormalization := 1
  firstDisplacementMoment := 0
  secondMomentIntegral := 1
  convolutionDensityValue := 1
  nextDensityValue := 1
  densityTimeDerivative := 0
  densitySecondSpatialDerivative := 1

theorem named_transition_result_does_not_supply_original_diffusion_formulas :
    namedTransitionResultAvailable transitionWithoutDiffusionEquation ∧
      ¬originalTransitionDiffusionFormulas
        transitionWithoutDiffusionEquation := by
  norm_num [namedTransitionResultAvailable,
    originalTransitionDiffusionFormulas, transitionWithoutDiffusionEquation]

/-- Einstein's point-source density, normalized frequency law, and spread. -/
structure ReducedGaussianSpreadReadout where
  diffusionCoefficient : Real
  particleCount : Real
  observationTime : Real
  position : Real
  numberDensityValue : Real
  frequencyDensityValue : Real
  meanSquareDisplacement : Real
  rmsDisplacement : Real

def namedGaussianSpreadAvailable
    (readout : ReducedGaussianSpreadReadout) : Prop :=
  0 < readout.diffusionCoefficient ∧
    0 < readout.particleCount ∧
      0 < readout.observationTime ∧
        0 < readout.rmsDisplacement ∧
          readout.meanSquareDisplacement =
            2 * readout.diffusionCoefficient * readout.observationTime ∧
            readout.rmsDisplacement ^ 2 = readout.meanSquareDisplacement

noncomputable def originalGaussianSpreadFormulas
    (readout : ReducedGaussianSpreadReadout) : Prop :=
  readout.numberDensityValue =
      readout.particleCount /
          (Real.sqrt (4 * Real.pi * readout.diffusionCoefficient) *
            Real.sqrt readout.observationTime) *
        Real.exp
          (-(readout.position ^ 2) /
            (4 * readout.diffusionCoefficient * readout.observationTime)) ∧
    readout.frequencyDensityValue =
      1 /
          (Real.sqrt (4 * Real.pi * readout.diffusionCoefficient) *
            Real.sqrt readout.observationTime) *
        Real.exp
          (-(readout.position ^ 2) /
            (4 * readout.diffusionCoefficient * readout.observationTime))

noncomputable def spreadWithoutGaussianDensity :
    ReducedGaussianSpreadReadout where
  diffusionCoefficient := 2
  particleCount := 1
  observationTime := 1 / 4
  position := 0
  numberDensityValue := 0
  frequencyDensityValue := 0
  meanSquareDisplacement := 1
  rmsDisplacement := 1

theorem named_gaussian_spread_does_not_supply_original_spread_formulas :
    namedGaussianSpreadAvailable spreadWithoutGaussianDensity ∧
      ¬originalGaussianSpreadFormulas spreadWithoutGaussianDensity := by
  constructor
  · norm_num [namedGaussianSpreadAvailable, spreadWithoutGaussianDensity]
    rfl
  · intro formulas
    have density := formulas.1
    norm_num [originalGaussianSpreadFormulas,
      spreadWithoutGaussianDensity] at density
    have positiveRoot : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    linarith

/-- A single positive displacement can agree with Einstein's variance at one
time while its later displacement follows ballistic, rather than diffusive,
scaling. -/
structure ReducedTwoTimeDisplacementReadout where
  diffusionCoefficient : Real
  firstObservationTime : Real
  secondObservationTime : Real
  firstRmsDisplacement : Real
  secondRmsDisplacement : Real

def positiveOneTimeDiffusiveObservation
    (readout : ReducedTwoTimeDisplacementReadout) : Prop :=
  0 < readout.diffusionCoefficient ∧
    0 < readout.firstObservationTime ∧
      readout.secondObservationTime = 4 * readout.firstObservationTime ∧
        0 < readout.firstRmsDisplacement ∧
          0 < readout.secondRmsDisplacement ∧
            readout.firstRmsDisplacement ^ 2 =
              2 * readout.diffusionCoefficient * readout.firstObservationTime

def twoTimeDiffusiveRootScaling
    (readout : ReducedTwoTimeDisplacementReadout) : Prop :=
  readout.secondRmsDisplacement = 2 * readout.firstRmsDisplacement

noncomputable def ballisticDisplacementAfterDiffusiveOneTimeFit :
    ReducedTwoTimeDisplacementReadout where
  diffusionCoefficient := 1 / 2
  firstObservationTime := 1
  secondObservationTime := 4
  firstRmsDisplacement := 1
  secondRmsDisplacement := 4

theorem one_time_diffusive_fit_does_not_exclude_ballistic_scaling :
    positiveOneTimeDiffusiveObservation
        ballisticDisplacementAfterDiffusiveOneTimeFit ∧
      ¬twoTimeDiffusiveRootScaling
        ballisticDisplacementAfterDiffusiveOneTimeFit := by
  norm_num [positiveOneTimeDiffusiveObservation,
    twoTimeDiffusiveRootScaling,
    ballisticDisplacementAfterDiffusiveOneTimeFit]
  rfl

/-- At zero elapsed time, the printed coefficient and displacement equations
hold but the molecular count cannot be inverted from a zero displacement. -/
structure ReducedMolecularCountObservationReadout where
  gasConstant : Real
  absoluteTemperature : Real
  molecularCount : Real
  fluidFrictionCoefficient : Real
  particleRadius : Real
  diffusionCoefficient : Real
  observationTime : Real
  rmsDisplacement : Real

noncomputable def coefficientAndDisplacementEquationsAt
    (readout : ReducedMolecularCountObservationReadout) : Prop :=
  0 < readout.gasConstant ∧
    0 < readout.absoluteTemperature ∧
      0 < readout.molecularCount ∧
        0 < readout.fluidFrictionCoefficient ∧
          0 < readout.particleRadius ∧
            0 ≤ readout.observationTime ∧
              readout.diffusionCoefficient =
                (readout.gasConstant * readout.absoluteTemperature /
                  readout.molecularCount) *
                  (1 / (6 * Real.pi * readout.fluidFrictionCoefficient *
                    readout.particleRadius)) ∧
                readout.rmsDisplacement ^ 2 =
                  2 * readout.diffusionCoefficient * readout.observationTime

noncomputable def molecularCountRecoveredFromDisplacementAt
    (readout : ReducedMolecularCountObservationReadout) : Prop :=
  readout.molecularCount =
    readout.gasConstant * readout.absoluteTemperature *
      readout.observationTime /
        (3 * Real.pi * readout.fluidFrictionCoefficient *
          readout.particleRadius * readout.rmsDisplacement ^ 2)

noncomputable def zeroDurationMolecularCountObservation :
    ReducedMolecularCountObservationReadout where
  gasConstant := 1
  absoluteTemperature := 1
  molecularCount := 1
  fluidFrictionCoefficient := 1
  particleRadius := 1
  diffusionCoefficient := 1 / (6 * Real.pi)
  observationTime := 0
  rmsDisplacement := 0

theorem zero_duration_displacement_does_not_determine_molecular_count :
    coefficientAndDisplacementEquationsAt
        zeroDurationMolecularCountObservation ∧
      ¬molecularCountRecoveredFromDisplacementAt
        zeroDurationMolecularCountObservation := by
  norm_num [coefficientAndDisplacementEquationsAt,
    molecularCountRecoveredFromDisplacementAt,
    zeroDurationMolecularCountObservation]

/-- Classical absence of wall force and the molecular osmotic-pressure law. -/
structure ReducedOsmoticPressureReadout where
  classicalWallForce : Real
  numberDensity : Real
  gasConstant : Real
  absoluteTemperature : Real
  molecularCount : Real
  molecularOsmoticPressure : Real

def classicalNoWallForceAvailable
    (readout : ReducedOsmoticPressureReadout) : Prop :=
  readout.classicalWallForce = 0 ∧
    0 < readout.numberDensity ∧
      0 < readout.gasConstant ∧
        0 < readout.absoluteTemperature ∧
          0 < readout.molecularCount

def molecularIdealOsmoticPressure
    (readout : ReducedOsmoticPressureReadout) : Prop :=
  readout.molecularOsmoticPressure =
    (readout.gasConstant * readout.absoluteTemperature /
      readout.molecularCount) * readout.numberDensity

noncomputable def classicalNoWallForceWithoutMolecularOsmosis :
    ReducedOsmoticPressureReadout where
  classicalWallForce := 0
  numberDensity := 1
  gasConstant := 1
  absoluteTemperature := 1
  molecularCount := 1
  molecularOsmoticPressure := 0

theorem classical_no_wall_force_does_not_supply_molecular_osmotic_pressure :
    classicalNoWallForceAvailable
        classicalNoWallForceWithoutMolecularOsmosis ∧
      ¬molecularIdealOsmoticPressure
        classicalNoWallForceWithoutMolecularOsmosis := by
  norm_num [classicalNoWallForceAvailable, molecularIdealOsmoticPressure,
    classicalNoWallForceWithoutMolecularOsmosis]

/-- Independent two-step sampling can be normalized and still be biased. -/
structure ReducedIndependentStepReadout where
  positiveStepProbability : Real
  negativeStepProbability : Real
  positivePositiveProbability : Real
  positiveNegativeProbability : Real
  negativePositiveProbability : Real
  negativeNegativeProbability : Real

def normalizedIndependentSteps
    (readout : ReducedIndependentStepReadout) : Prop :=
  0 < readout.positiveStepProbability ∧
    0 < readout.negativeStepProbability ∧
      readout.positiveStepProbability + readout.negativeStepProbability = 1 ∧
        readout.positivePositiveProbability =
          readout.positiveStepProbability ^ 2 ∧
          readout.positiveNegativeProbability =
            readout.positiveStepProbability *
              readout.negativeStepProbability ∧
            readout.negativePositiveProbability =
              readout.negativeStepProbability *
                readout.positiveStepProbability ∧
              readout.negativeNegativeProbability =
                readout.negativeStepProbability ^ 2

def zeroDriftStepSymmetry
    (readout : ReducedIndependentStepReadout) : Prop :=
  readout.positiveStepProbability = readout.negativeStepProbability

noncomputable def independentButBiasedSteps :
    ReducedIndependentStepReadout where
  positiveStepProbability := 3 / 4
  negativeStepProbability := 1 / 4
  positivePositiveProbability := 9 / 16
  positiveNegativeProbability := 3 / 16
  negativePositiveProbability := 3 / 16
  negativeNegativeProbability := 1 / 16

theorem independent_steps_do_not_supply_zero_drift_symmetry :
    normalizedIndependentSteps independentButBiasedSteps ∧
      ¬zeroDriftStepSymmetry independentButBiasedSteps := by
  norm_num [normalizedIndependentSteps, zeroDriftStepSymmetry,
    independentButBiasedSteps]
  rfl

/-- Square-root spread and the local diffusion equation are distinct facts. -/
structure ReducedSpreadDiffusionReadout where
  diffusionCoefficient : Real
  observationTime : Real
  rmsDisplacement : Real
  densityTimeDerivative : Real
  densitySecondSpatialDerivative : Real

def squareRootSpreadAvailable
    (readout : ReducedSpreadDiffusionReadout) : Prop :=
  0 < readout.diffusionCoefficient ∧
    0 < readout.observationTime ∧
      0 < readout.rmsDisplacement ∧
        readout.rmsDisplacement ^ 2 =
          2 * readout.diffusionCoefficient * readout.observationTime

def localDiffusionEquationAvailable
    (readout : ReducedSpreadDiffusionReadout) : Prop :=
  readout.densityTimeDerivative =
    readout.diffusionCoefficient * readout.densitySecondSpatialDerivative

noncomputable def scalingWithoutDiffusionIdentification :
    ReducedSpreadDiffusionReadout where
  diffusionCoefficient := 2
  observationTime := 1 / 4
  rmsDisplacement := 1
  densityTimeDerivative := 0
  densitySecondSpatialDerivative := 1

theorem square_root_spread_does_not_identify_diffusion_equation :
    squareRootSpreadAvailable scalingWithoutDiffusionIdentification ∧
      ¬localDiffusionEquationAvailable
        scalingWithoutDiffusionIdentification := by
  norm_num [squareRootSpreadAvailable, localDiffusionEquationAvailable,
    scalingWithoutDiffusionIdentification]
  rfl

/-- Positive frequency density does not itself license predictive use. -/
structure ReducedFrequencyPredictionReadout where
  frequencyDensityAtOutcome : Real
  assignedPredictiveWeight : Real
  normalizationValue : Real
  predictionUseCount : Nat

def positiveFrequencyDensityAvailable
    (readout : ReducedFrequencyPredictionReadout) : Prop :=
  0 < readout.frequencyDensityAtOutcome ∧
    readout.normalizationValue = 1

def predictiveFrequencyUse
    (readout : ReducedFrequencyPredictionReadout) : Prop :=
  0 < readout.predictionUseCount ∧
    readout.assignedPredictiveWeight =
      readout.frequencyDensityAtOutcome

def positiveFrequencyDensityWithoutPredictiveUse :
    ReducedFrequencyPredictionReadout where
  frequencyDensityAtOutcome := 1
  assignedPredictiveWeight := 0
  normalizationValue := 1
  predictionUseCount := 0

theorem positive_frequency_density_does_not_supply_predictive_use :
    positiveFrequencyDensityAvailable
        positiveFrequencyDensityWithoutPredictiveUse ∧
      ¬predictiveFrequencyUse
        positiveFrequencyDensityWithoutPredictiveUse := by
  norm_num [positiveFrequencyDensityAvailable, predictiveFrequencyUse,
    positiveFrequencyDensityWithoutPredictiveUse]

/-- Positive Gaussian weights do not create two distinct predicted outcomes. -/
structure ReducedGaussianBranchingReadout where
  firstOutcome : Nat
  secondOutcome : Nat
  firstFrequencyDensity : Real
  secondFrequencyDensity : Real

def positiveGaussianOutcomeWeights
    (readout : ReducedGaussianBranchingReadout) : Prop :=
  0 < readout.firstFrequencyDensity ∧
    0 < readout.secondFrequencyDensity

def distinctGaussianOutcomes
    (readout : ReducedGaussianBranchingReadout) : Prop :=
  readout.firstOutcome ≠ readout.secondOutcome

def onePositiveGaussianOutcome : ReducedGaussianBranchingReadout where
  firstOutcome := 0
  secondOutcome := 0
  firstFrequencyDensity := 1
  secondFrequencyDensity := 1

theorem gaussian_label_and_positive_density_do_not_branch_without_distinct_outcomes :
    positiveGaussianOutcomeWeights onePositiveGaussianOutcome ∧
      ¬distinctGaussianOutcomes onePositiveGaussianOutcome := by
  norm_num [positiveGaussianOutcomeWeights, distinctGaussianOutcomes,
    onePositiveGaussianOutcome]

theorem predictive_branching_does_not_by_itself_imply_ontic_branching :
    _root_.PhysicsLogic.Philosophy.Probability.Countermodels.unsoundBranchingDescription.PredictivelyBranchesAt
        .overinclusive .selected ∧
      ¬_root_.PhysicsLogic.Philosophy.Probability.Countermodels.deterministicPossibility.OnticallyBranchesAt
        .selected :=
  _root_.PhysicsLogic.Philosophy.Probability.Countermodels.stochastic_prediction_does_not_imply_ontic_indeterminism

/-- Experimental resolution of a predicted displacement need not select one cause. -/
structure ReducedExperimentalMechanismReadout where
  predictedDisplacement : Real
  detectionResolution : Real
  compatibleMechanismCount : Nat

def predictedMotionExperimentallyTestable
    (readout : ReducedExperimentalMechanismReadout) : Prop :=
  0 ≤ readout.detectionResolution ∧
    readout.detectionResolution < readout.predictedDisplacement

def uniqueMicroscopicMechanismSelected
    (readout : ReducedExperimentalMechanismReadout) : Prop :=
  readout.compatibleMechanismCount = 1

noncomputable def testableMotionWithMultipleMechanisms :
    ReducedExperimentalMechanismReadout where
  predictedDisplacement := 1
  detectionResolution := 1 / 2
  compatibleMechanismCount := 2

theorem experimental_testability_does_not_prove_unique_mechanism :
    predictedMotionExperimentallyTestable
        testableMotionWithMultipleMechanisms ∧
      ¬uniqueMicroscopicMechanismSelected
        testableMotionWithMultipleMechanisms := by
  norm_num [predictedMotionExperimentallyTestable,
    uniqueMicroscopicMechanismSelected,
    testableMotionWithMultipleMechanisms]

end Countermodels

end BrownianFramework

end PhysicsLogic.Papers.EinsteinBrownian1905
