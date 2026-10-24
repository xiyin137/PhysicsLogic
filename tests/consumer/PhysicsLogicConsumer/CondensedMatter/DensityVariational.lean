import PhysicsLogic.Framework.DensityFunctional
import PhysicsLogic.Philosophy.Determination
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic

set_option autoImplicit false

namespace PhysicsLogicConsumer.CondensedMatter

/-!
An independent three-site kinetic Hamiltonian tests the exact density-minimum
API imported by Kohn-Sham. The density functional is computed by constrained
search over normalized complex waves, not assigned as a presumed minimum.
This is a finite noninteracting model, not a Coulomb or local-density
approximation calculation.
-/
namespace DensityVariational
noncomputable section

set_option backward.isDefEq.respectTransparency false

open PhysicsLogic.Framework Matrix
open scoped BigOperators

abbrev Wave := Fin 3 -> Complex
abbrev Density := Fin 3 -> Real

def kineticMatrix : Matrix (Fin 3) (Fin 3) Complex := fun first second => if first = second then 2 else -1
def density (wave : Wave) : Density := fun site => Complex.normSq (wave site)
def mass (wave : Wave) : Real := ∑ site, density wave site
def NormalizedAt (wave : Wave) : Prop := mass wave = 1
def kineticEnergy (wave : Wave) : Real := (∑ site, star (wave site) * kineticMatrix.mulVec wave site).re

def AdmissibleAt (charge : Density) : Prop := (∀ site, 0 ≤ charge site) ∧ (∑ site, charge site) = 1

def positiveWave (charge : Density) : Wave := fun site => (Real.sqrt (charge site) : Complex)
def constrainedKinetic (charge : Density) : Real := 3 - (∑ site, Real.sqrt (charge site)) ^ 2
def uniformDensity : Density := fun _ => 1 / 3
def uniformWave : Wave := positiveWave uniformDensity
def phaseChangedWave : Wave := fun site =>
  if site = 1 then -(Real.sqrt (1 / 3) : Complex) else (Real.sqrt (1 / 3) : Complex)

/-- One scalar phase for the entire wave, not independently chosen site phases. -/
def GlobalPhaseEquivalent (left right : Wave) : Prop :=
  ∃ phase : Complex, Complex.normSq phase = 1 ∧ ∀ site, right site = phase * left site

def globallyNegatedWave : Wave := fun site => -uniformWave site

theorem the_kinetic_matrix_is_hermitian : kineticMatrix.IsHermitian := by
  ext first second
  fin_cases first <;> fin_cases second <;> norm_num [kineticMatrix, conjTranspose, map_ofNat, Complex.ext_iff]

theorem kinetic_energy_is_computed_from_the_state (wave : Wave) :
    kineticEnergy wave = 3 * mass wave - Complex.normSq (∑ site, wave site) := by
  simp [kineticEnergy, kineticMatrix, mass, density, mulVec, dotProduct, Fin.sum_univ_succ,
    Complex.mul_re, Complex.normSq_apply]
  ring

theorem kinetic_energy_is_a_sum_of_positive_differences (wave : Wave) :
    kineticEnergy wave = Complex.normSq (wave 0 - wave 1) + Complex.normSq (wave 0 - wave 2) +
      Complex.normSq (wave 1 - wave 2) := by
  rw [kinetic_energy_is_computed_from_the_state]
  simp [mass, density, Fin.sum_univ_succ, Complex.normSq_apply]
  ring

theorem a_normalized_state_has_an_actual_admissible_density (wave : Wave) (normalized : NormalizedAt wave) :
    AdmissibleAt (density wave) := ⟨fun site => Complex.normSq_nonneg (wave site), normalized⟩

theorem the_positive_wave_realizes_every_admissible_density (charge : Density) (admissible : AdmissibleAt charge) :
    density (positiveWave charge) = charge ∧ NormalizedAt (positiveWave charge) := by
  have realizes : density (positiveWave charge) = charge := by
    funext site
    simpa [density, positiveWave, Complex.normSq_apply, pow_two] using Real.mul_self_sqrt (admissible.1 site)
  refine ⟨realizes, ?_⟩
  change (∑ site, density (positiveWave charge) site) = 1
  rw [realizes]
  exact admissible.2

theorem the_constrained_kinetic_value_is_attained_by_an_actual_wave
    (charge : Density) (admissible : AdmissibleAt charge) :
    kineticEnergy (positiveWave charge) = constrainedKinetic charge := by
  rw [kinetic_energy_is_computed_from_the_state, (the_positive_wave_realizes_every_admissible_density charge admissible).2]
  simp [constrainedKinetic, positiveWave, Fin.sum_univ_succ, Complex.normSq_apply]
  ring

theorem no_other_phase_can_lower_the_selected_density_kinetic_value
    (wave : Wave) (normalized : NormalizedAt wave) : constrainedKinetic (density wave) ≤ kineticEnergy wave := by
  have triangle : ‖wave 0 + wave 1 + wave 2‖ ≤ ‖wave 0‖ + ‖wave 1‖ + ‖wave 2‖ := by
    linarith [norm_add_le (wave 0) (wave 1), norm_add_le (wave 0 + wave 1) (wave 2)]
  have sumNonnegative : 0 ≤ ‖wave 0‖ + ‖wave 1‖ + ‖wave 2‖ := by positivity
  have squared := (sq_le_sq₀ (norm_nonneg _) sumNonnegative).2 triangle
  rw [kinetic_energy_is_computed_from_the_state, normalized]
  simpa [constrainedKinetic, density, ← Complex.norm_def, Complex.normSq_eq_norm_sq,
    Fin.sum_univ_succ, add_assoc] using sub_le_sub_left squared (3 : Real)

theorem the_kinetic_functional_is_an_actual_constrained_search
    (charge : Density) (admissible : AdmissibleAt charge) :
    ∃ selected : Wave, NormalizedAt selected ∧ density selected = charge ∧
      kineticEnergy selected = constrainedKinetic charge ∧
      ∀ candidate, NormalizedAt candidate -> density candidate = charge -> constrainedKinetic charge ≤ kineticEnergy candidate := by
  refine ⟨positiveWave charge, (the_positive_wave_realizes_every_admissible_density charge admissible).2,
    (the_positive_wave_realizes_every_admissible_density charge admissible).1,
    the_constrained_kinetic_value_is_attained_by_an_actual_wave charge admissible, ?_⟩
  intro candidate normalized sameDensity
  rw [← sameDensity]
  exact no_other_phase_can_lower_the_selected_density_kinetic_value candidate normalized

theorem every_admissible_kinetic_value_is_nonnegative (charge : Density) (admissible : AdmissibleAt charge) :
    0 ≤ constrainedKinetic charge := by
  rw [← the_constrained_kinetic_value_is_attained_by_an_actual_wave charge admissible,
    kinetic_energy_is_a_sum_of_positive_differences]
  exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)

theorem the_uniform_density_is_admissible : AdmissibleAt uniformDensity := by
  constructor
  · intro site
    norm_num [uniformDensity]
  · norm_num [uniformDensity, Fin.sum_univ_succ]

theorem the_uniform_state_has_its_actual_density_and_norm :
    density uniformWave = uniformDensity ∧ NormalizedAt uniformWave :=
  the_positive_wave_realizes_every_admissible_density uniformDensity the_uniform_density_is_admissible

theorem the_uniform_state_is_an_actual_zero_energy_eigenvector :
    kineticMatrix.mulVec uniformWave = 0 := by
  funext site
  fin_cases site <;> simp [kineticMatrix, uniformWave, positiveWave, uniformDensity, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem the_uniform_energy_and_density_functional_value_are_zero :
    kineticEnergy uniformWave = 0 ∧ constrainedKinetic uniformDensity = 0 := by
  have zeroEnergy : kineticEnergy uniformWave = 0 := by
    rw [kinetic_energy_is_a_sum_of_positive_differences]
    simp [uniformWave, positiveWave, uniformDensity]
  refine ⟨zeroEnergy, ?_⟩
  rw [← the_constrained_kinetic_value_is_attained_by_an_actual_wave uniformDensity the_uniform_density_is_admissible]
  exact zeroEnergy

/-- The zero eigenspace is one complex line. Its normalized vectors need not
be literally equal; this tests the nondegeneracy convention in HK, B865. -/
theorem zero_energy_eigenvectors_are_exactly_constant_waves (wave : Wave) :
    kineticMatrix.mulVec wave = 0 ↔ ∀ site, wave site = wave 0 := by
  constructor
  · intro zero
    have first := congrFun zero 0
    have second := congrFun zero 1
    have third := congrFun zero 2
    simp only [mulVec, dotProduct, Fin.sum_univ_succ] at first second third
    change 2 * wave 0 + (-1 * wave 1 + (-1 * wave 2 + 0)) = 0 at first
    change -1 * wave 0 + (2 * wave 1 + (-1 * wave 2 + 0)) = 0 at second
    change -1 * wave 0 + (-1 * wave 1 + (2 * wave 2 + 0)) = 0 at third
    intro site
    fin_cases site
    · rfl
    · change wave 1 = wave 0
      linear_combination (1 / 3 : Complex) * second - (1 / 3 : Complex) * first
    · change wave 2 = wave 0
      linear_combination (1 / 3 : Complex) * third - (1 / 3 : Complex) * first
  · intro constant
    funext site
    simp only [mulVec, dotProduct]
    simp_rw [constant]
    simp only [Fin.sum_univ_succ]
    fin_cases site
    · change 2 * wave 0 + (-1 * wave 0 + (-1 * wave 0 + 0)) = 0
      ring
    · change -1 * wave 0 + (2 * wave 0 + (-1 * wave 0 + 0)) = 0
      ring
    · change -1 * wave 0 + (-1 * wave 0 + (2 * wave 0 + 0)) = 0
      ring

theorem a_global_phase_preserves_density_and_energy (left right : Wave)
    (sameRay : GlobalPhaseEquivalent left right) :
    density right = density left ∧ kineticEnergy right = kineticEnergy left := by
  rcases sameRay with ⟨phase, unit, phaseAt⟩
  constructor
  · funext site
    simp [density, phaseAt, Complex.normSq_mul, unit]
  · simp only [kinetic_energy_is_a_sum_of_positive_differences]
    simp_rw [phaseAt, ← mul_sub, Complex.normSq_mul, unit, one_mul]

theorem normalized_ground_vectors_are_exactly_one_global_phase_orbit
    (wave : Wave) (normalized : NormalizedAt wave) :
    kineticMatrix.mulVec wave = 0 ↔ GlobalPhaseEquivalent uniformWave wave := by
  constructor
  · intro ground
    have constant := (zero_energy_eigenvectors_are_exactly_constant_waves wave).mp ground
    have amplitudeNorm : Complex.normSq (wave 0) = (1 / 3 : Real) := by
      change (∑ site, Complex.normSq (wave site)) = 1 at normalized
      simp_rw [constant] at normalized
      norm_num at normalized
      linarith
    have referenceNorm := congrFun the_uniform_state_has_its_actual_density_and_norm.1 0
    change Complex.normSq (uniformWave 0) = (1 / 3 : Real) at referenceNorm
    have referenceNonzero : uniformWave 0 ≠ 0 := by
      intro zero
      rw [zero] at referenceNorm
      norm_num at referenceNorm
    refine ⟨wave 0 / uniformWave 0, ?_, ?_⟩
    · rw [Complex.normSq_div, amplitudeNorm, referenceNorm]
      norm_num
    · intro site
      rw [constant site]
      change wave 0 = (wave 0 / uniformWave 0) * uniformWave 0
      exact (div_mul_cancel₀ _ referenceNonzero).symm
  · rintro ⟨phase, _unit, phaseAt⟩
    apply (zero_energy_eigenvectors_are_exactly_constant_waves wave).mpr
    intro site
    rw [phaseAt site, phaseAt 0]
    rfl

theorem global_phase_freedom_refutes_literal_ground_wave_uniqueness :
    NormalizedAt uniformWave ∧ NormalizedAt globallyNegatedWave ∧
      kineticMatrix.mulVec uniformWave = 0 ∧ kineticMatrix.mulVec globallyNegatedWave = 0 ∧
        uniformWave ≠ globallyNegatedWave ∧ density globallyNegatedWave = density uniformWave ∧
          GlobalPhaseEquivalent uniformWave globallyNegatedWave ∧
            kineticEnergy globallyNegatedWave = kineticEnergy uniformWave ∧
              ¬kineticEnergy uniformWave < kineticEnergy globallyNegatedWave := by
  have sameRay : GlobalPhaseEquivalent uniformWave globallyNegatedWave := by
    refine ⟨-1, by norm_num, ?_⟩
    intro site
    simp [globallyNegatedWave]
  have invariant := a_global_phase_preserves_density_and_energy _ _ sameRay
  have normalized : NormalizedAt globallyNegatedWave := by
    change (∑ site, density globallyNegatedWave site) = 1
    rw [invariant.1]
    exact the_uniform_state_has_its_actual_density_and_norm.2
  have ground : kineticMatrix.mulVec globallyNegatedWave = 0 := by
    apply (zero_energy_eigenvectors_are_exactly_constant_waves _).mpr
    intro site
    rfl
  refine ⟨the_uniform_state_has_its_actual_density_and_norm.2, normalized,
    the_uniform_state_is_an_actual_zero_energy_eigenvector, ground, ?_,
    invariant.1, sameRay, invariant.2, ?_⟩
  · intro sameWave
    have atZero := congrArg (fun wave : Wave => (wave 0).re) sameWave
    change Real.sqrt (1 / 3 : Real) = -Real.sqrt (1 / 3 : Real) at atZero
    have positive : 0 < Real.sqrt (1 / 3 : Real) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · rw [invariant.2]
    exact lt_irrefl _

theorem the_selected_ground_state_really_minimizes_the_hamiltonian :
    NormalizedAt uniformWave ∧ ∀ candidate, NormalizedAt candidate -> kineticEnergy uniformWave ≤ kineticEnergy candidate := by
  refine ⟨the_uniform_state_has_its_actual_density_and_norm.2, ?_⟩
  intro candidate _normalized
  rw [the_uniform_energy_and_density_functional_value_are_zero.1, kinetic_energy_is_a_sum_of_positive_differences]
  exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)

def context : DensityFunctionalContext Unit Wave Density where
  selectedState := uniformWave
  selectedPotential := ()
  selectedParticleNumber := 1
  densityOf := density
  particleNumber := fun _ => 1
  groundStateAt := fun wave _ number => number = 1 ∧ NormalizedAt wave ∧ kineticMatrix.mulVec wave = 0
  admissibleDensityAt := fun charge number => number = 1 ∧ AdmissibleAt charge
  externalPotentialEnergy := fun _ _ => 0
  universalInternalEnergy := constrainedKinetic
  physicalGroundEnergy := fun _ => kineticEnergy uniformWave

theorem the_actual_state_realizes_the_public_selected_setup :
    context.SelectedGroundDensitySetupAt context.selectedModel := by
  refine ⟨rfl, ?_⟩
  change (1 = 1 ∧ NormalizedAt uniformWave ∧ kineticMatrix.mulVec uniformWave = 0) ∧
    density uniformWave = density uniformWave ∧ 1 = 1 ∧ (1 = 1 ∧ AdmissibleAt (density uniformWave))
  exact ⟨⟨rfl, the_uniform_state_has_its_actual_density_and_norm.2,
    the_uniform_state_is_an_actual_zero_energy_eigenvector⟩, rfl, rfl, rfl,
    a_normalized_state_has_an_actual_admissible_density uniformWave the_uniform_state_has_its_actual_density_and_norm.2⟩

theorem the_public_variational_calculation_is_supplied_by_the_computed_kinetic_functional :
    context.VariationalCalculationAt context.selectedModel := by
  intro _setup
  constructor
  · change 0 + constrainedKinetic (density uniformWave) = kineticEnergy uniformWave
    rw [the_uniform_state_has_its_actual_density_and_norm.1,
      the_uniform_energy_and_density_functional_value_are_zero.1,
      the_uniform_energy_and_density_functional_value_are_zero.2]
    norm_num
  · intro candidate admissible
    change 0 + constrainedKinetic (density uniformWave) ≤ 0 + constrainedKinetic candidate
    rw [the_uniform_state_has_its_actual_density_and_norm.1,
      the_uniform_energy_and_density_functional_value_are_zero.2]
    simpa using every_admissible_kinetic_value_is_nonnegative candidate admissible.2

theorem the_library_makes_the_actual_density_route_applicable :
    context.GroundDensityVariationalRouteApplicableAt context.selectedModel :=
  context.setup_and_calculation_make_ground_density_route_applicable
    the_actual_state_realizes_the_public_selected_setup.1 the_actual_state_realizes_the_public_selected_setup.2
    the_public_variational_calculation_is_supplied_by_the_computed_kinetic_functional

theorem the_library_establishes_the_actual_density_minimum :
    context.EstablishedGroundDensityVariationalAt context.selectedModel :=
  context.applicable_route_establishes_ground_density_variational_principle
    the_library_makes_the_actual_density_route_applicable

theorem the_library_retains_a_nonvacuous_density_minimum :
    context.selectedModel.NonvacuousGroundDensityVariationalAt :=
  context.established_variational_principle_exhibits_nonvacuous_ground_density_variational
    the_library_establishes_the_actual_density_minimum

theorem the_library_bounds_every_actual_fixed_number_candidate
    (candidate : Density) (admissible : AdmissibleAt candidate) :
    constrainedKinetic uniformDensity ≤ constrainedKinetic candidate := by
  have bound := context.admissible_candidate_is_bounded_by_established_ground_density
    the_library_establishes_the_actual_density_minimum (candidateDensity := candidate) ⟨rfl, admissible⟩
  simpa [GroundDensityModel.TotalEnergy, context, DensityFunctionalContext.selectedModel,
    DensityFunctionalContext.modelAt, the_uniform_state_has_its_actual_density_and_norm.1] using bound

theorem the_same_density_does_not_assign_the_constrained_value_to_every_wave :
    NormalizedAt phaseChangedWave ∧ density phaseChangedWave = uniformDensity ∧
      constrainedKinetic uniformDensity = 0 ∧ kineticEnergy phaseChangedWave = 8 / 3 := by
  have actualDensity : density phaseChangedWave = uniformDensity := by
    rw [← the_uniform_state_has_its_actual_density_and_norm.1]
    funext site
    fin_cases site <;> simp [density, phaseChangedWave, uniformWave, positiveWave, uniformDensity]
  have normalized : NormalizedAt phaseChangedWave := by
    change (∑ site, density phaseChangedWave site) = 1
    rw [actualDensity]
    exact the_uniform_density_is_admissible.2
  refine ⟨normalized, actualDensity, the_uniform_energy_and_density_functional_value_are_zero.2, ?_⟩
  rw [kinetic_energy_is_computed_from_the_state, normalized]
  have sum : (∑ site, phaseChangedWave site) = (Real.sqrt (1 / 3) : Complex) := by
    norm_num [phaseChangedWave, Fin.sum_univ_succ, show (2 : Fin 3) ≠ 1 by decide]
  have root := congrFun the_uniform_state_has_its_actual_density_and_norm.1 0
  change Complex.normSq (Real.sqrt (1 / 3) : Complex) = (1 / 3 : Real) at root
  rw [sum, root]
  norm_num

theorem a_lower_value_outside_the_particle_number_domain_does_not_refute_the_minimum :
    constrainedKinetic ![4, 0, 0] < constrainedKinetic uniformDensity ∧ ¬AdmissibleAt ![4, 0, 0] := by
  rw [the_uniform_energy_and_density_functional_value_are_zero.2]
  constructor
  · norm_num [constrainedKinetic, Fin.sum_univ_succ]
  · intro admissible
    norm_num [AdmissibleAt, Fin.sum_univ_succ] at admissible

/-- This equivalence holds for arbitrary selected waves and number sectors,
not only for the already-established uniform ground state. -/
theorem the_density_minimum_has_an_explicit_fixed_number_readback
    (wave : Wave) (number : Nat) :
    (context.modelAt wave () number).NonvacuousGroundDensityVariationalAt ↔
      number = 1 ∧ mass wave = 1 ∧ kineticMatrix.mulVec wave = 0 ∧
        ((∀ site, 0 ≤ density wave site) ∧ (∑ site, density wave site) = 1) ∧
          constrainedKinetic (density wave) = kineticEnergy uniformWave ∧
            ∀ candidate : Density,
              ((∀ site, 0 ≤ candidate site) ∧ (∑ site, candidate site) = 1) →
                constrainedKinetic (density wave) ≤ constrainedKinetic candidate := by
  rw [GroundDensityModel.nonvacuous_ground_density_iff_primitive_specification]
  by_cases sector : number = 1
  · subst number
    simp [context, DensityFunctionalContext.modelAt, NormalizedAt, AdmissibleAt, and_assoc]
  · simp [context, DensityFunctionalContext.modelAt, sector]

/- Hohenberg-Kohn 1964, B865 footnote 12, distinguishes state-density
representation from potential representation. This finite connected hopping
example tests that distinction; it does not settle the continuum question. -/
def localizedDensity : Density := ![1, 0, 0]
def localizedWave : Wave := ![1, 0, 0]

def LocalPotentialEigenstateAt (potential : Fin 3 → Real) (energy : Real) (wave : Wave) : Prop :=
  ∀ site, kineticMatrix.mulVec wave site + (potential site : Complex) * wave site =
    (energy : Complex) * wave site

theorem the_uniform_density_has_an_actual_local_potential_eigenstate :
    AdmissibleAt uniformDensity ∧ NormalizedAt uniformWave ∧ density uniformWave = uniformDensity ∧
      LocalPotentialEigenstateAt (fun _ => 0) 0 uniformWave := by
  refine ⟨the_uniform_density_is_admissible, the_uniform_state_has_its_actual_density_and_norm.2,
    the_uniform_state_has_its_actual_density_and_norm.1, ?_⟩
  intro site
  simpa using congrFun the_uniform_state_is_an_actual_zero_energy_eigenvector site

theorem an_actual_normalized_density_has_no_local_potential_eigenstate :
    AdmissibleAt localizedDensity ∧ NormalizedAt localizedWave ∧ density localizedWave = localizedDensity ∧
      ¬∃ (potential : Fin 3 → Real) (energy : Real) (wave : Wave),
        density wave = localizedDensity ∧ LocalPotentialEigenstateAt potential energy wave := by
  refine ⟨by
    constructor
    · intro site
      fin_cases site <;> norm_num [localizedDensity]
    · norm_num [localizedDensity, Fin.sum_univ_succ],
    by norm_num [NormalizedAt, mass, density, localizedWave, Fin.sum_univ_succ], ?_, ?_⟩
  · funext site
    fin_cases site <;> norm_num [density, localizedWave, localizedDensity]
  · rintro ⟨potential, energy, wave, sameDensity, equations⟩
    have first := congrFun sameDensity 0
    have second := congrFun sameDensity 1
    have third := congrFun sameDensity 2
    change Complex.normSq (wave 0) = 1 at first
    change Complex.normSq (wave 1) = 0 at second
    change Complex.normSq (wave 2) = 0 at third
    have secondZero : wave 1 = 0 := Complex.normSq_eq_zero.mp second
    have thirdZero : wave 2 = 0 := Complex.normSq_eq_zero.mp third
    have obstruction := equations 1
    simp [kineticMatrix, mulVec, dotProduct, Fin.sum_univ_succ,
      secondZero, thirdZero] at obstruction
    rw [obstruction] at first
    norm_num at first

/- Change only the internal functional, leaving the actual Hamiltonian,
selected state, physical ground energy and density domain fixed. This is an
independent candidate-functional diagnostic, not a Kohn-Sham approximation. -/
def penalizedDensityModel (coupling : Real) : GroundDensityModel Unit Wave Density :=
  { context.selectedModel with
    universalInternalEnergy := fun charge =>
      constrainedKinetic charge + coupling * (charge 0 - 1 / 3) ^ 2 }

theorem a_nonnegative_penalty_preserves_the_actual_ground_density_minimum
    (coupling : Real) (nonnegative : 0 ≤ coupling) :
    (penalizedDensityModel coupling).NonvacuousGroundDensityVariationalAt := by
  rw [GroundDensityModel.nonvacuous_ground_density_iff_primitive_specification]
  have setup := the_actual_state_realizes_the_public_selected_setup.2
  refine ⟨setup.1, setup.2.1, setup.2.2.1, setup.2.2.2, ?_, ?_⟩
  · change 0 + (constrainedKinetic (density uniformWave) +
      coupling * (density uniformWave 0 - 1 / 3) ^ 2) = kineticEnergy uniformWave
    rw [the_uniform_state_has_its_actual_density_and_norm.1,
      the_uniform_energy_and_density_functional_value_are_zero.1,
      the_uniform_energy_and_density_functional_value_are_zero.2]
    norm_num [uniformDensity]
  · intro charge admitted
    change 0 + (constrainedKinetic (density uniformWave) +
        coupling * (density uniformWave 0 - 1 / 3) ^ 2) ≤
      0 + (constrainedKinetic charge + coupling * (charge 0 - 1 / 3) ^ 2)
    rw [the_uniform_state_has_its_actual_density_and_norm.1,
      the_uniform_energy_and_density_functional_value_are_zero.2]
    norm_num [uniformDensity]
    exact add_nonneg (every_admissible_kinetic_value_is_nonnegative charge admitted.2)
      (mul_nonneg nonnegative (sq_nonneg _))

/-- The discrepancy occurs at a normalized, strictly positive density with
an actual complex-wave representative, not outside the comparison domain. -/
theorem a_strictly_positive_density_realizes_the_functional_error (coupling : Real) :
    AdmissibleAt ![1 / 2, 1 / 4, 1 / 4] ∧
      (∀ site : Fin 3, 0 < (![1 / 2, 1 / 4, 1 / 4] : Density) site) ∧
      NormalizedAt (positiveWave ![1 / 2, 1 / 4, 1 / 4]) ∧
      density (positiveWave ![1 / 2, 1 / 4, 1 / 4]) = ![1 / 2, 1 / 4, 1 / 4] ∧
      (penalizedDensityModel coupling).TotalEnergy () ![1 / 2, 1 / 4, 1 / 4] =
        context.selectedModel.TotalEnergy () ![1 / 2, 1 / 4, 1 / 4] + coupling / 36 := by
  have admitted : AdmissibleAt ![1 / 2, 1 / 4, 1 / 4] := by
    constructor
    · intro site
      fin_cases site <;> norm_num
    · norm_num [Fin.sum_univ_succ]
  have represented := the_positive_wave_realizes_every_admissible_density _ admitted
  refine ⟨admitted, ?_, represented.2, represented.1, ?_⟩
  · intro site
    fin_cases site <;> norm_num
  · change 0 + (constrainedKinetic ![1 / 2, 1 / 4, 1 / 4] + coupling * (1 / 2 - 1 / 3) ^ 2) =
      0 + constrainedKinetic ![1 / 2, 1 / 4, 1 / 4] + coupling / 36
    ring

theorem candidate_functional_completeness_iff_zero_penalty (coupling : Real) :
    context.selectedModel.toAdmissibleDensityCompletenessContext.CompleteAt
        (penalizedDensityModel coupling) 1 ↔ coupling = 0 := by
  rw [GroundDensityModel.density_completeness_iff_domain_coverage_and_energy_agreement]
  constructor
  · rintro ⟨_, _, _, agrees⟩
    have actual := a_strictly_positive_density_realizes_the_functional_error coupling
    have equality := (agrees ![1 / 2, 1 / 4, 1 / 4] ⟨rfl, actual.1⟩).2
    change (penalizedDensityModel coupling).TotalEnergy () ![1 / 2, 1 / 4, 1 / 4] =
      context.selectedModel.TotalEnergy () ![1 / 2, 1 / 4, 1 / 4] at equality
    rw [actual.2.2.2.2] at equality
    linarith
  · rintro rfl
    refine ⟨⟨uniformDensity, rfl, the_uniform_density_is_admissible⟩, rfl, rfl, ?_⟩
    intro charge admitted
    refine ⟨admitted, ?_⟩
    simp [penalizedDensityModel, context, DensityFunctionalContext.selectedModel,
      DensityFunctionalContext.modelAt]

theorem self_completeness_holds_for_every_functional_penalty (coupling : Real) :
    (penalizedDensityModel coupling).toAdmissibleDensityCompletenessContext.CompleteAt
      (penalizedDensityModel coupling) 1 := by
  apply (GroundDensityModel.self_density_completeness_iff_inhabited_selected_domain _ _).mpr
  exact ⟨⟨uniformDensity, rfl, the_uniform_density_is_admissible⟩, rfl⟩

theorem the_selected_route_rejects_a_nonzero_functional_penalty
    (coupling : Real) (nonzero : coupling ≠ 0) :
    ¬context.EstablishedGroundDensityVariationalAt (penalizedDensityModel coupling) := by
  intro established
  have same := context.established_variational_principle_exposes_selected_semantics established
  have equality := congrArg
    (fun model : GroundDensityModel Unit Wave Density => model.TotalEnergy () ![1 / 2, 1 / 4, 1 / 4]) same
  change (penalizedDensityModel coupling).TotalEnergy () ![1 / 2, 1 / 4, 1 / 4] =
    context.selectedModel.TotalEnergy () ![1 / 2, 1 / 4, 1 / 4] at equality
  rw [(a_strictly_positive_density_realizes_the_functional_error coupling).2.2.2.2] at equality
  apply nonzero
  linarith

/-- Matching the selected physical ground state, energy and minimum does
not fix the full functional. Self-coverage also holds for this candidate,
but comparison with the exact reference exhibits an omitted density. -/
theorem an_exact_ground_minimum_and_self_coverage_do_not_certify_the_functional
    (coupling : Real) (positive : 0 < coupling) :
    context.selectedModel.NonvacuousGroundDensityVariationalAt ∧
      (penalizedDensityModel coupling).NonvacuousGroundDensityVariationalAt ∧
      (penalizedDensityModel coupling).density = context.selectedModel.density ∧
      (penalizedDensityModel coupling).toAdmissibleDensityCompletenessContext.CompleteAt
        (penalizedDensityModel coupling) 1 ∧
      context.selectedModel.toAdmissibleDensityCompletenessContext.IncompleteAt
        (penalizedDensityModel coupling) 1 := by
  refine ⟨the_library_retains_a_nonvacuous_density_minimum,
    a_nonnegative_penalty_preserves_the_actual_ground_density_minimum coupling (le_of_lt positive),
    rfl, self_completeness_holds_for_every_functional_penalty coupling, ?_⟩
  have actual := a_strictly_positive_density_realizes_the_functional_error coupling
  refine ⟨![1 / 2, 1 / 4, 1 / 4], ⟨rfl, actual.1⟩, ?_⟩
  intro represented
  have equality := represented.2.2.2
  change (penalizedDensityModel coupling).TotalEnergy () ![1 / 2, 1 / 4, 1 / 4] =
    context.selectedModel.TotalEnergy () ![1 / 2, 1 / 4, 1 / 4] at equality
  rw [actual.2.2.2.2] at equality
  linarith

/- Hohenberg-Kohn, B865 equations (6)-(8): equal densities cancel the
potential contributions in the two variational comparisons. Full support
is derived for this finite Hamiltonian, not by continuum unique continuation. -/
def totalEnergy (potential : Fin 3 -> Real) (wave : Wave) : Real :=
  kineticEnergy wave + ∑ site, potential site * density wave site

def ConstantShiftEquivalent (left right : Fin 3 -> Real) : Prop :=
  ∃ shift : Real, ∀ site, right site = left site + shift

def NondegenerateGroundAt (potential : Fin 3 -> Real) (energy : Real) (wave : Wave) : Prop :=
  NormalizedAt wave ∧ LocalPotentialEigenstateAt potential energy wave ∧
    ∀ candidate, NormalizedAt candidate ->
      totalEnergy potential wave ≤ totalEnergy potential candidate ∧
        (totalEnergy potential wave = totalEnergy potential candidate -> GlobalPhaseEquivalent wave candidate)

structure PotentialState where
  potential : Fin 3 -> Real
  energy : Real
  wave : Wave

def potentialDetermination :
    PhysicsLogic.Philosophy.Determination.EquivalenceQualifiedDeterminationContext PotentialState Density Unit where
  reduce := fun state => density state.wave
  admissible := fun state _ => NondegenerateGroundAt state.potential state.energy state.wave
  equivalent := fun left right _ => ConstantShiftEquivalent left.potential right.potential

def excitedPotential : Fin 3 -> Real := ![-2, -4, -2]

theorem constant_potential_shifts_change_normalized_energies_by_the_same_constant
    (potential : Fin 3 -> Real) (shift : Real) (wave : Wave) (normalized : NormalizedAt wave) :
    totalEnergy (fun site => potential site + shift) wave = totalEnergy potential wave + shift := by
  simp only [totalEnergy, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  change kineticEnergy wave + ((∑ site, potential site * density wave site) + shift * mass wave) = _
  rw [normalized]
  ring

theorem the_variational_comparisons_force_equal_density_ground_states_into_one_ray
    (leftPotential rightPotential : Fin 3 -> Real) (leftEnergy rightEnergy : Real) (left right : Wave)
    (leftGround : NondegenerateGroundAt leftPotential leftEnergy left)
    (rightGround : NondegenerateGroundAt rightPotential rightEnergy right)
    (sameDensity : density left = density right) : GlobalPhaseEquivalent left right := by
  have leftBound := (leftGround.2.2 right rightGround.1).1
  have rightBound := (rightGround.2.2 left leftGround.1).1
  simp only [totalEnergy, sameDensity] at leftBound rightBound
  apply (leftGround.2.2 right rightGround.1).2
  simp only [totalEnergy, sameDensity]
  linarith

theorem a_nondegenerate_ground_state_has_full_site_support
    (potential : Fin 3 -> Real) (energy : Real) (wave : Wave)
    (ground : NondegenerateGroundAt potential energy wave) : ∀ site, wave site ≠ 0 := by
  have admissible := a_normalized_state_has_an_actual_admissible_density wave ground.1
  have positiveFacts := the_positive_wave_realizes_every_admissible_density (density wave) admissible
  have positiveKinetic := the_constrained_kinetic_value_is_attained_by_an_actual_wave (density wave) admissible
  have kineticBound := no_other_phase_can_lower_the_selected_density_kinetic_value wave ground.1
  have energyBound : totalEnergy potential (positiveWave (density wave)) ≤ totalEnergy potential wave := by
    simp only [totalEnergy, positiveFacts.1, positiveKinetic]
    linarith
  have comparison := ground.2.2 (positiveWave (density wave)) positiveFacts.2
  rcases comparison.2 (le_antisymm comparison.1 energyBound) with ⟨phase, _unit, phaseAt⟩
  intro site zero
  have row : kineticMatrix.mulVec wave site = 3 * wave site - ∑ other, wave other := by
    simp only [mulVec, dotProduct, Fin.sum_univ_succ]
    fin_cases site
    · change 2 * wave 0 + (-1 * wave 1 + (-1 * wave 2 + 0)) =
        3 * wave 0 - (wave 0 + (wave 1 + (wave 2 + 0)))
      ring
    · change -1 * wave 0 + (2 * wave 1 + (-1 * wave 2 + 0)) =
        3 * wave 1 - (wave 0 + (wave 1 + (wave 2 + 0)))
      ring
    · change -1 * wave 0 + (-1 * wave 1 + (2 * wave 2 + 0)) =
        3 * wave 2 - (wave 0 + (wave 1 + (wave 2 + 0)))
      ring
  have equation := ground.2.1 site
  rw [row, zero] at equation
  have sumZero : (∑ other, wave other) = 0 := by simpa using equation
  have positiveSumZero : (∑ other, positiveWave (density wave) other) = 0 := by
    simp_rw [phaseAt]
    rw [← Finset.mul_sum, sumZero, mul_zero]
  have rootsZero := congrArg Complex.re positiveSumZero
  simp [positiveWave, Fin.sum_univ_succ] at rootsZero
  have first : Real.sqrt (density wave 0) = 0 := by
    linarith [Real.sqrt_nonneg (density wave 0), Real.sqrt_nonneg (density wave 1),
      Real.sqrt_nonneg (density wave 2)]
  have second : Real.sqrt (density wave 1) = 0 := by
    linarith [Real.sqrt_nonneg (density wave 0), Real.sqrt_nonneg (density wave 1),
      Real.sqrt_nonneg (density wave 2)]
  have third : Real.sqrt (density wave 2) = 0 := by
    linarith [Real.sqrt_nonneg (density wave 0), Real.sqrt_nonneg (density wave 1),
      Real.sqrt_nonneg (density wave 2)]
  have allZero : ∀ other, density wave other = 0 := by
    intro other
    have square := Real.sq_sqrt (Complex.normSq_nonneg (wave other))
    change (Real.sqrt (density wave other)) ^ 2 = density wave other at square
    fin_cases other <;> simp_all
  have normalized := ground.1
  simp [NormalizedAt, mass, allZero] at normalized

theorem the_ground_domain_is_equivalent_to_the_explicitly_supported_domain (state : PotentialState) :
    potentialDetermination.admissible state () ↔
      NondegenerateGroundAt state.potential state.energy state.wave ∧ ∀ site, state.wave site ≠ 0 := by
  exact ⟨fun ground => ⟨ground,
    a_nondegenerate_ground_state_has_full_site_support _ _ _ ground⟩, fun supported => supported.1⟩

theorem one_fully_supported_eigenstate_ray_fixes_the_potential_difference
    (leftPotential rightPotential : Fin 3 -> Real) (leftEnergy rightEnergy : Real) (left right : Wave)
    (leftEquation : LocalPotentialEigenstateAt leftPotential leftEnergy left)
    (rightEquation : LocalPotentialEigenstateAt rightPotential rightEnergy right)
    (support : ∀ site, left site ≠ 0) (sameRay : GlobalPhaseEquivalent left right) :
    ∀ site, rightPotential site = leftPotential site + (rightEnergy - leftEnergy) := by
  rcases sameRay with ⟨phase, unit, phaseAt⟩
  have phaseNonzero : phase ≠ 0 := by
    intro zero
    simp [zero] at unit
  intro site
  have scaled : kineticMatrix.mulVec right site = phase * kineticMatrix.mulVec left site := by
    simp only [mulVec, dotProduct, Fin.sum_univ_succ, phaseAt]
    ring
  have leftEq := leftEquation site
  have rightEq := rightEquation site
  rw [scaled, phaseAt site] at rightEq
  have product : ((rightPotential site : Complex) - (leftPotential site : Complex) -
      ((rightEnergy : Complex) - (leftEnergy : Complex))) * (phase * left site) = 0 := by
    linear_combination rightEq - phase * leftEq
  have coefficient := (mul_eq_zero.mp product).resolve_right (mul_ne_zero phaseNonzero (support site))
  have realCoefficient := congrArg Complex.re coefficient
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at realCoefficient
  linarith

theorem constant_shift_equivalent_ground_potentials_have_the_same_density
    (leftPotential rightPotential : Fin 3 -> Real) (leftEnergy rightEnergy : Real) (left right : Wave)
    (leftGround : NondegenerateGroundAt leftPotential leftEnergy left)
    (rightGround : NondegenerateGroundAt rightPotential rightEnergy right)
    (samePotential : ConstantShiftEquivalent leftPotential rightPotential) : density left = density right := by
  rcases samePotential with ⟨shift, shifted⟩
  have potentialEq : rightPotential = fun site => leftPotential site + shift := funext shifted
  have leftBound := (leftGround.2.2 right rightGround.1).1
  have rightBound := (rightGround.2.2 left leftGround.1).1
  rw [potentialEq,
    constant_potential_shifts_change_normalized_energies_by_the_same_constant _ _ right rightGround.1,
    constant_potential_shifts_change_normalized_energies_by_the_same_constant _ _ left leftGround.1] at rightBound
  have sameRay := (leftGround.2.2 right rightGround.1).2 (by linarith)
  exact (a_global_phase_preserves_density_and_energy left right sameRay).1.symm

theorem ground_density_equality_iff_constant_potential_shift
    (leftPotential rightPotential : Fin 3 -> Real) (leftEnergy rightEnergy : Real) (left right : Wave)
    (leftGround : NondegenerateGroundAt leftPotential leftEnergy left)
    (rightGround : NondegenerateGroundAt rightPotential rightEnergy right) :
    density left = density right ↔ ConstantShiftEquivalent leftPotential rightPotential := by
  constructor
  · intro sameDensity
    exact ⟨rightEnergy - leftEnergy,
      one_fully_supported_eigenstate_ray_fixes_the_potential_difference _ _ _ _ _ _
        leftGround.2.1 rightGround.2.1
        (a_nondegenerate_ground_state_has_full_site_support _ _ _ leftGround)
        (the_variational_comparisons_force_equal_density_ground_states_into_one_ray
          _ _ _ _ _ _ leftGround rightGround sameDensity)⟩
  · exact constant_shift_equivalent_ground_potentials_have_the_same_density
      _ _ _ _ _ _ leftGround rightGround

theorem the_uniform_state_is_a_fully_supported_nondegenerate_ground_state :
    NondegenerateGroundAt (fun _ => 0) 0 uniformWave ∧ ∀ site, uniformWave site ≠ 0 := by
  refine ⟨⟨the_uniform_state_has_its_actual_density_and_norm.2,
    the_uniform_density_has_an_actual_local_potential_eigenstate.2.2.2, ?_⟩, ?_⟩
  · intro candidate normalized
    have bound := the_selected_ground_state_really_minimizes_the_hamiltonian.2 candidate normalized
    refine ⟨by simpa [totalEnergy] using bound, ?_⟩
    intro equalEnergy
    have zeroEnergy : kineticEnergy candidate = 0 := by
      simpa [totalEnergy, the_uniform_energy_and_density_functional_value_are_zero.1] using equalEnergy.symm
    have differences := kinetic_energy_is_a_sum_of_positive_differences candidate
    have first : Complex.normSq (candidate 0 - candidate 1) = 0 := by
      nlinarith [Complex.normSq_nonneg (candidate 0 - candidate 1),
        Complex.normSq_nonneg (candidate 0 - candidate 2), Complex.normSq_nonneg (candidate 1 - candidate 2)]
    have second : Complex.normSq (candidate 0 - candidate 2) = 0 := by
      nlinarith [Complex.normSq_nonneg (candidate 0 - candidate 1),
        Complex.normSq_nonneg (candidate 0 - candidate 2), Complex.normSq_nonneg (candidate 1 - candidate 2)]
    have firstEqual := sub_eq_zero.mp (Complex.normSq_eq_zero.mp first)
    have secondEqual := sub_eq_zero.mp (Complex.normSq_eq_zero.mp second)
    apply (normalized_ground_vectors_are_exactly_one_global_phase_orbit candidate normalized).mp
    apply (zero_energy_eigenvectors_are_exactly_constant_waves candidate).mpr
    intro site
    fin_cases site
    · rfl
    · exact firstEqual.symm
    · exact secondEqual.symm
  · intro site zero
    have nonzero := congrFun the_uniform_state_has_its_actual_density_and_norm.1 site
    change Complex.normSq (uniformWave site) = (1 / 3 : Real) at nonzero
    rw [zero] at nonzero
    norm_num at nonzero

theorem the_philosophy_library_classifies_actual_ground_potentials_up_to_gauge :
    potentialDetermination.ReducedClassifiesFullUpToAt () := by
  refine ⟨⟨⟨fun _ => 0, 0, uniformWave⟩,
    the_uniform_state_is_a_fully_supported_nondegenerate_ground_state.1⟩, ?_⟩
  intro left right leftAdmissible rightAdmissible
  exact ground_density_equality_iff_constant_potential_shift _ _ _ _ _ _
    leftAdmissible rightAdmissible

theorem gauge_equivalence_laws_follow_from_the_actual_density_classification :
    potentialDetermination.EquivalenceLawsAt () :=
  potentialDetermination.classification_law_implies_equivalence_laws ()
    the_philosophy_library_classifies_actual_ground_potentials_up_to_gauge.2

theorem arbitrary_eigenstates_with_equal_density_need_not_have_gauge_equivalent_potentials :
    NormalizedAt uniformWave ∧ NormalizedAt phaseChangedWave ∧
      LocalPotentialEigenstateAt (fun _ => 0) 0 uniformWave ∧
        LocalPotentialEigenstateAt excitedPotential 0 phaseChangedWave ∧
          density uniformWave = density phaseChangedWave ∧
            ¬ConstantShiftEquivalent (fun _ => 0) excitedPotential ∧
              totalEnergy excitedPotential phaseChangedWave = 0 ∧
                totalEnergy excitedPotential uniformWave = -8 / 3 ∧
                  ¬NondegenerateGroundAt excitedPotential 0 phaseChangedWave := by
  have phaseFacts := the_same_density_does_not_assign_the_constrained_value_to_every_wave
  have uniformFacts := the_uniform_state_has_its_actual_density_and_norm
  have phaseEnergy : totalEnergy excitedPotential phaseChangedWave = 0 := by
    simp [totalEnergy, phaseFacts.2.2.2, phaseFacts.2.1, excitedPotential, uniformDensity, Fin.sum_univ_succ]
    <;> norm_num
  have lowerTrial : totalEnergy excitedPotential uniformWave = -8 / 3 := by
    simp [totalEnergy, the_uniform_energy_and_density_functional_value_are_zero.1,
      uniformFacts.1, excitedPotential, uniformDensity, Fin.sum_univ_succ]
    <;> norm_num
  refine ⟨uniformFacts.2, phaseFacts.1,
    the_uniform_density_has_an_actual_local_potential_eigenstate.2.2.2, ?_,
    uniformFacts.1.trans phaseFacts.2.1.symm, ?_, phaseEnergy, lowerTrial, ?_⟩
  · intro site
    let a : Complex := (Real.sqrt (1 / 3) : Complex)
    simp only [mulVec, dotProduct, Fin.sum_univ_succ]
    fin_cases site
    · change 2 * a + (-1 * -a + (-1 * a + 0)) + ((-2 : Real) : Complex) * a = (0 : Real) * a
      push_cast
      ring
    · change -1 * a + (2 * -a + (-1 * a + 0)) + ((-4 : Real) : Complex) * -a = (0 : Real) * -a
      push_cast
      ring
    · change -1 * a + (-1 * -a + (2 * a + 0)) + ((-2 : Real) : Complex) * a = (0 : Real) * a
      push_cast
      ring
  · rintro ⟨shift, shifted⟩
    have first := shifted 0
    have second := shifted 1
    norm_num [excitedPotential] at first second
    linarith
  · intro ground
    have bound := (ground.2.2 uniformWave uniformFacts.2).1
    rw [phaseEnergy, lowerTrial] at bound
    norm_num at bound

theorem nondegenerate_ground_state_iff_explicit_normalization_eigenstate_and_variation
    (potential : Fin 3 -> Real) (energy : Real) (wave : Wave) :
    NondegenerateGroundAt potential energy wave ↔
      (∑ site, Complex.normSq (wave site)) = 1 ∧
        (∀ site, (∑ other, kineticMatrix site other * wave other) +
          (potential site : Complex) * wave site = (energy : Complex) * wave site) ∧
        ∀ candidate : Wave, (∑ site, Complex.normSq (candidate site)) = 1 ->
          kineticEnergy wave + (∑ site, potential site * Complex.normSq (wave site)) ≤
            kineticEnergy candidate + (∑ site, potential site * Complex.normSq (candidate site)) ∧
          (kineticEnergy wave + (∑ site, potential site * Complex.normSq (wave site)) =
              kineticEnergy candidate + (∑ site, potential site * Complex.normSq (candidate site)) ->
            ∃ phase : Complex, Complex.normSq phase = 1 ∧ ∀ site, candidate site = phase * wave site) := Iff.rfl

theorem constant_shift_preserves_the_actual_ground_state
    (potential : Fin 3 -> Real) (energy shift : Real) (wave : Wave)
    (ground : NondegenerateGroundAt potential energy wave) :
    NondegenerateGroundAt (fun site => potential site + shift) (energy + shift) wave := by
  refine ⟨ground.1, ?_, ?_⟩
  · intro site
    have equation := ground.2.1 site
    push_cast
    linear_combination equation
  · intro candidate normalized
    rw [constant_potential_shifts_change_normalized_energies_by_the_same_constant _ _ wave ground.1,
      constant_potential_shifts_change_normalized_energies_by_the_same_constant _ _ candidate normalized]
    exact ⟨by linarith [(ground.2.2 candidate normalized).1],
      fun equal => (ground.2.2 candidate normalized).2 (add_right_cancel equal)⟩

theorem unequal_constant_potentials_share_the_actual_ground_density
    (shift : Real) (nonzero : shift ≠ 0) :
    NondegenerateGroundAt (fun _ => 0) 0 uniformWave ∧
      NondegenerateGroundAt (fun _ => shift) shift uniformWave ∧
        (fun _ : Fin 3 => (0 : Real)) ≠ (fun _ => shift) ∧
          ConstantShiftEquivalent (fun _ => 0) (fun _ => shift) ∧
            density uniformWave = uniformDensity := by
  have ground := the_uniform_state_is_a_fully_supported_nondegenerate_ground_state.1
  refine ⟨ground, ?_, ?_, ⟨shift, fun _ => (zero_add shift).symm⟩,
    the_uniform_state_has_its_actual_density_and_norm.1⟩
  · simpa using constant_shift_preserves_the_actual_ground_state (fun _ => 0) 0 shift uniformWave ground
  · intro equal
    exact nonzero (congrFun equal 0).symm

theorem a_nodal_eigenstate_ray_does_not_determine_unoccupied_site_potentials :
    let wave : Wave := ![(Real.sqrt (1 / 2) : Complex), -(Real.sqrt (1 / 2) : Complex), 0]
    let potential : Fin 3 -> Real := ![0, 0, 1]
    NormalizedAt wave ∧ LocalPotentialEigenstateAt (fun _ => 0) 3 wave ∧
      LocalPotentialEigenstateAt potential 3 wave ∧ wave 2 = 0 ∧
        GlobalPhaseEquivalent wave wave ∧ ¬ConstantShiftEquivalent (fun _ => 0) potential ∧
          ¬NondegenerateGroundAt (fun _ => 0) 3 wave := by
  dsimp only
  let a : Complex := (Real.sqrt (1 / 2) : Complex)
  let wave : Wave := ![a, -a, 0]
  let potential : Fin 3 -> Real := ![0, 0, 1]
  have normalized : NormalizedAt wave := by
    norm_num [NormalizedAt, mass, density, wave, a, Complex.normSq_apply, Fin.sum_univ_succ]
    nlinarith [Real.sq_sqrt (show (0 : Real) ≤ 2 by norm_num)]
  have eigen : ∀ site, kineticMatrix.mulVec wave site = 3 * wave site := by
    intro site
    simp only [mulVec, dotProduct, Fin.sum_univ_succ]
    fin_cases site
    · change 2 * a + (-1 * -a + (-1 * 0 + 0)) = 3 * a
      ring
    · change -1 * a + (2 * -a + (-1 * 0 + 0)) = 3 * -a
      ring
    · change -1 * a + (-1 * -a + (2 * 0 + 0)) = 3 * 0
      ring
  refine ⟨normalized, ?_, ?_, rfl, ⟨1, by norm_num, fun _ => by simp⟩, ?_, ?_⟩
  · change LocalPotentialEigenstateAt (fun _ => 0) 3 wave
    intro site
    simpa using eigen site
  · intro site
    have killed : (potential site : Complex) * wave site = 0 := by
      fin_cases site <;> simp [potential, wave]
    change kineticMatrix.mulVec wave site + (potential site : Complex) * wave site = (3 : Real) * wave site
    rw [eigen, killed, add_zero]
    norm_num
  · rintro ⟨shift, shifted⟩
    have first := shifted 0
    have third := shifted 2
    change 0 = 0 + shift at first
    change 1 = 0 + shift at third
    linarith
  · intro ground
    exact (a_nondegenerate_ground_state_has_full_site_support _ _ _ ground 2) rfl

end
end DensityVariational

end PhysicsLogicConsumer.CondensedMatter
