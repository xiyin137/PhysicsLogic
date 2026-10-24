import PhysicsLogic.Framework.MomentumResolvedVariationalBound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Girvin-MacDonald-Platzman 1986

This module parses S. M. Girvin, A. H. MacDonald, and P. M. Platzman,
*Magneto-roton theory of collective excitations in the fractional quantum
Hall effect*, Physical Review B 33 (1986), 2481-2494.

The projection route retains actual complex density matrices, the original
exponential commutator coefficient, and the Gaussian cyclotron subtraction.
Its oscillator-strength route evaluates a nonnegative finite spectral
measure, the zeroth and first density moments, their variational quotient,
and the numerically unsaturated 98% mode. A source-qualified countermodel
has quartic visible moments but an arbitrarily soft density-dark excitation.
Infinite-dimensional projection, Monte Carlo and modified-HNC inputs,
large-wave-vector estimates, and response calculations remain explicit
paper-local assumptions. Calculation contracts occur only as theorem
premises; established stages retain the direct physical outputs:

* the projected density-wave trial state gives a rigorous upper bound on the
  lowest intra-Landau-level excitation at fixed momentum;
* identifying that bound with a collective-mode energy additionally assumes
  single-mode saturation;
* the small-momentum structure-factor condition is necessary for a gap in
  general and sufficient only within the single-mode approximation;
* the computed magneto-roton dispersion is assessed against finite-system
  diagonalization and has a stated accuracy regime;
* the Wigner-crystal precursor, large-wave-vector exciton crossover, disorder
  scenario, and two-roton possibilities retain their stated speculative or
  approximate status;
* finite-thickness and linear-response predictions are separate downstream
  routes rather than ingredients of the variational bound.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GirvinMacDonaldPlatzman1986

open PhysicsLogic.Framework
open PhysicsLogic.Framework.MomentumResolvedVariationalBoundContext.Countermodels

universe u

/-- A finite selected projected-density operator with actual complex entries. -/
abbrev FiniteProjectedDensityOperator := Matrix (Fin 2) (Fin 2) Complex

def finiteProjectedDensityOperator
    (zeroZero zeroOne oneZero oneOne : Complex) :
    FiniteProjectedDensityOperator :=
  fun row column =>
    if row = 0 then
      if column = 0 then zeroZero else zeroOne
    else if column = 0 then oneZero else oneOne

noncomputable def projectedDensityMatrixCommutator
    (first second : FiniteProjectedDensityOperator) :
    FiniteProjectedDensityOperator :=
  first * second - second * first

/-- Journal p. 2485, equation (4.13), at magnetic length one. -/
noncomputable def projectedDensitySourceCoefficient
    (firstMomentum secondMomentum : Complex) : Complex :=
  Complex.exp (star firstMomentum * secondMomentum / 2) -
    Complex.exp (firstMomentum * star secondMomentum / 2)

/-- A selected finite shadow of the source's noncommuting density algebra. -/
structure FiniteProjectedDensityAlgebraReadout where
  firstMomentum : Complex
  secondMomentum : Complex
  firstDensity : FiniteProjectedDensityOperator
  secondDensity : FiniteProjectedDensityOperator
  summedDensity : FiniteProjectedDensityOperator

namespace FiniteProjectedDensityAlgebraReadout

noncomputable def SourceProjectedDensityAlgebraAt
    (readout : FiniteProjectedDensityAlgebraReadout) : Prop :=
  readout.firstMomentum ≠ 0 ∧
    readout.secondMomentum ≠ 0 ∧
      projectedDensitySourceCoefficient
          readout.firstMomentum readout.secondMomentum ≠ 0 ∧
        projectedDensityMatrixCommutator
            readout.firstDensity readout.secondDensity =
          fun row column =>
            projectedDensitySourceCoefficient
                readout.firstMomentum readout.secondMomentum *
              readout.summedDensity row column

noncomputable def physicalProjectedDensityAlgebraReadout :
    FiniteProjectedDensityAlgebraReadout where
  firstMomentum := 1
  secondMomentum := (Real.pi : Complex) * Complex.I
  firstDensity := finiteProjectedDensityOperator 0 1 1 0
  secondDensity := finiteProjectedDensityOperator 1 0 0 (-1)
  summedDensity :=
    finiteProjectedDensityOperator 0 Complex.I (-Complex.I) 0

theorem perpendicular_momenta_have_nonzero_source_commutator_coefficient :
    projectedDensitySourceCoefficient
        1 ((Real.pi : Complex) * Complex.I) = 2 * Complex.I := by
  have first :
      star (1 : Complex) * ((Real.pi : Complex) * Complex.I) / 2 =
        ((Real.pi : Complex) / 2) * Complex.I := by
    simp
    ring
  have second :
      (1 : Complex) * star ((Real.pi : Complex) * Complex.I) / 2 =
        (-(Real.pi : Complex) / 2) * Complex.I := by
    simp
    ring
  rw [projectedDensitySourceCoefficient, first, second,
    Complex.exp_pi_div_two_mul_I, Complex.exp_neg_pi_div_two_mul_I]
  ring

theorem physical_projected_density_matrices_realize_noncommuting_source_algebra :
    physicalProjectedDensityAlgebraReadout.SourceProjectedDensityAlgebraAt := by
  refine ⟨by norm_num [physicalProjectedDensityAlgebraReadout], ?_, ?_, ?_⟩
  · simp [physicalProjectedDensityAlgebraReadout, Real.pi_ne_zero]
  · rw [physicalProjectedDensityAlgebraReadout,
      perpendicular_momenta_have_nonzero_source_commutator_coefficient]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  · rw [physicalProjectedDensityAlgebraReadout,
      perpendicular_momenta_have_nonzero_source_commutator_coefficient]
    ext row column
    fin_cases row <;> fin_cases column <;>
      norm_num [finiteProjectedDensityOperator,
        projectedDensityMatrixCommutator, Matrix.mul_apply,
        Fin.sum_univ_succ, Complex.I_mul_I] <;>
      simp [mul_assoc, Complex.I_mul_I]

noncomputable def commutingProjectedDensityReadout :
    FiniteProjectedDensityAlgebraReadout :=
  { physicalProjectedDensityAlgebraReadout with
    secondDensity := finiteProjectedDensityOperator 1 0 0 1 }

theorem commuting_density_operators_do_not_realize_projected_source_algebra :
    projectedDensityMatrixCommutator
        commutingProjectedDensityReadout.firstDensity
          commutingProjectedDensityReadout.secondDensity = 0 ∧
      ¬commutingProjectedDensityReadout.SourceProjectedDensityAlgebraAt := by
  constructor
  · ext row column
    fin_cases row <;> fin_cases column <;>
      norm_num [commutingProjectedDensityReadout,
        physicalProjectedDensityAlgebraReadout,
        finiteProjectedDensityOperator,
        projectedDensityMatrixCommutator, Matrix.mul_apply,
        Fin.sum_univ_succ]
  · intro algebra
    have entry := congrFun (congrFun algebra.2.2.2 0) 1
    rw [commutingProjectedDensityReadout,
      physicalProjectedDensityAlgebraReadout,
      perpendicular_momenta_have_nonzero_source_commutator_coefficient] at entry
    norm_num [finiteProjectedDensityOperator,
      projectedDensityMatrixCommutator, Matrix.mul_apply,
      Fin.sum_univ_succ, Complex.I_mul_I] at entry

theorem collinear_momenta_have_zero_projected_density_commutator_coefficient :
    projectedDensitySourceCoefficient 1 2 = 0 := by
  simp [projectedDensitySourceCoefficient]

noncomputable def reversedProjectedDensityReadout :
    FiniteProjectedDensityAlgebraReadout :=
  { physicalProjectedDensityAlgebraReadout with
    firstDensity := physicalProjectedDensityAlgebraReadout.secondDensity
    secondDensity := physicalProjectedDensityAlgebraReadout.firstDensity }

theorem reversing_projected_density_order_changes_the_source_commutator_sign :
    ¬reversedProjectedDensityReadout.SourceProjectedDensityAlgebraAt := by
  intro algebra
  have entry := congrFun (congrFun algebra.2.2.2 0) 1
  rw [reversedProjectedDensityReadout,
    physicalProjectedDensityAlgebraReadout,
    perpendicular_momenta_have_nonzero_source_commutator_coefficient] at entry
  norm_num [finiteProjectedDensityOperator,
    projectedDensityMatrixCommutator, Matrix.mul_apply,
    Fin.sum_univ_succ, mul_assoc, Complex.I_mul_I] at entry

end FiniteProjectedDensityAlgebraReadout

/--
Equations (2.14)-(2.16) retain a finite density-response spectral measure,
including a possibly density-dark excitation in the same momentum sector.
-/
structure FiniteProjectedSpectralReadout where
  spectralWeight : Fin 3 -> Rat
  excitationEnergy : Fin 3 -> Rat
  lowestExcitationIndex : Fin 3
  selectedCollectiveIndex : Fin 3
  reportedStructureFactor : Rat
  reportedOscillatorStrength : Rat
  reportedFirstMoment : Rat
  reportedOscillatorStrengthFraction : Rat

namespace FiniteProjectedSpectralReadout

def spectralStaticStructureFactor
    (readout : FiniteProjectedSpectralReadout) : Rat :=
  Finset.univ.sum fun mode => readout.spectralWeight mode

def spectralOscillatorStrength
    (readout : FiniteProjectedSpectralReadout) : Rat :=
  Finset.univ.sum fun mode =>
    readout.spectralWeight mode * readout.excitationEnergy mode

def SourcePositiveSpectralDomainAt
    (readout : FiniteProjectedSpectralReadout) : Prop :=
  0 < readout.reportedStructureFactor ∧
    0 < readout.reportedOscillatorStrength ∧
      0 < readout.spectralWeight readout.selectedCollectiveIndex ∧
        ∀ mode,
          0 ≤ readout.spectralWeight mode ∧
            0 < readout.excitationEnergy mode ∧
              readout.excitationEnergy readout.lowestExcitationIndex ≤
                readout.excitationEnergy mode

def SourceZerothAndFirstMomentsAt
    (readout : FiniteProjectedSpectralReadout) : Prop :=
  readout.reportedStructureFactor =
      readout.spectralStaticStructureFactor ∧
    readout.reportedOscillatorStrength =
      readout.spectralOscillatorStrength

def SourceProjectedVariationalQuotientAt
    (readout : FiniteProjectedSpectralReadout) : Prop :=
  0 < readout.reportedStructureFactor ∧
    readout.reportedFirstMoment =
      readout.reportedOscillatorStrength /
        readout.reportedStructureFactor

def SourceSelectedOscillatorStrengthFractionAt
    (readout : FiniteProjectedSpectralReadout) : Prop :=
  readout.reportedOscillatorStrengthFraction =
      readout.spectralWeight readout.selectedCollectiveIndex *
        readout.excitationEnergy readout.selectedCollectiveIndex /
          readout.reportedOscillatorStrength ∧
    0 ≤ readout.reportedOscillatorStrengthFraction ∧
      readout.reportedOscillatorStrengthFraction ≤ 1

def SourceSpectralMomentRepresentationAt
    (readout : FiniteProjectedSpectralReadout) : Prop :=
  readout.SourcePositiveSpectralDomainAt ∧
    readout.SourceZerothAndFirstMomentsAt ∧
      readout.SourceProjectedVariationalQuotientAt ∧
        readout.SourceSelectedOscillatorStrengthFractionAt

def SingleModeOscillatorStrengthSaturationAt
    (readout : FiniteProjectedSpectralReadout) : Prop :=
  ∀ mode,
    mode ≠ readout.selectedCollectiveIndex ->
      readout.spectralWeight mode * readout.excitationEnergy mode = 0

def DensityCouplesToLowestExcitationAt
    (readout : FiniteProjectedSpectralReadout) : Prop :=
  0 < readout.spectralWeight readout.lowestExcitationIndex

def SourceQuarticVisibleResponseAt
    (readout : FiniteProjectedSpectralReadout)
    (momentumMagnitude : Rat) : Prop :=
  readout.reportedStructureFactor = momentumMagnitude ^ 4 / 4 ∧
    readout.reportedOscillatorStrength = momentumMagnitude ^ 4 / 2

theorem spectral_first_moment_upper_bounds_lowest_sector_energy
    (readout : FiniteProjectedSpectralReadout)
    (source : readout.SourceSpectralMomentRepresentationAt) :
    readout.excitationEnergy readout.lowestExcitationIndex ≤
      readout.reportedFirstMoment := by
  rw [source.2.2.1.2]
  apply (le_div_iff₀ source.2.2.1.1).2
  rw [source.2.1.1, source.2.1.2]
  unfold spectralStaticStructureFactor spectralOscillatorStrength
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro mode _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    ((source.1.2.2.2 mode).2.2)
    ((source.1.2.2.2 mode).1)

theorem single_mode_saturation_makes_the_density_first_moment_exact
    (readout : FiniteProjectedSpectralReadout)
    (source : readout.SourceSpectralMomentRepresentationAt)
    (saturated : readout.SingleModeOscillatorStrengthSaturationAt) :
    readout.reportedFirstMoment =
      readout.excitationEnergy readout.selectedCollectiveIndex := by
  have unsupportedWeight :
      ∀ mode,
        mode ≠ readout.selectedCollectiveIndex ->
          readout.spectralWeight mode = 0 := by
    intro mode different
    exact (mul_eq_zero.mp (saturated mode different)).resolve_right
      (ne_of_gt (source.1.2.2.2 mode).2.1)
  have staticWeight :
      readout.spectralStaticStructureFactor =
        readout.spectralWeight readout.selectedCollectiveIndex := by
    apply Finset.sum_eq_single_of_mem _
      (Finset.mem_univ readout.selectedCollectiveIndex)
    intro mode _ different
    exact unsupportedWeight mode different
  have oscillatorWeight :
      readout.spectralOscillatorStrength =
        readout.spectralWeight readout.selectedCollectiveIndex *
          readout.excitationEnergy readout.selectedCollectiveIndex := by
    apply Finset.sum_eq_single_of_mem _
      (Finset.mem_univ readout.selectedCollectiveIndex)
    intro mode _ different
    rw [unsupportedWeight mode different, zero_mul]
  calc
    readout.reportedFirstMoment =
        readout.reportedOscillatorStrength /
          readout.reportedStructureFactor := source.2.2.1.2
    _ = (readout.spectralWeight readout.selectedCollectiveIndex *
          readout.excitationEnergy readout.selectedCollectiveIndex) /
            readout.spectralWeight readout.selectedCollectiveIndex := by
      rw [source.2.1.1, source.2.1.2, staticWeight, oscillatorWeight]
    _ = readout.excitationEnergy readout.selectedCollectiveIndex := by
      field_simp [ne_of_gt source.1.2.2.1]

/--
The first state is density-dark. Two visible states carry 98% and 2% of the
oscillator strength, respectively; the visible response starts quartically.
-/
def gaplessDarkProjectedSpectrum
    (momentumMagnitude : Rat) : FiniteProjectedSpectralReadout where
  spectralWeight := fun mode =>
    if mode = 0 then 0
    else if mode = 1 then 49 / 200 * momentumMagnitude ^ 4
    else 1 / 200 * momentumMagnitude ^ 4
  excitationEnergy := fun mode =>
    if mode = 0 then momentumMagnitude else 2
  lowestExcitationIndex := 0
  selectedCollectiveIndex := 1
  reportedStructureFactor := momentumMagnitude ^ 4 / 4
  reportedOscillatorStrength := momentumMagnitude ^ 4 / 2
  reportedFirstMoment := 2
  reportedOscillatorStrengthFraction := 49 / 50

theorem gapless_dark_spectrum_has_exact_zeroth_and_first_moments
    (momentumMagnitude : Rat) :
    (gaplessDarkProjectedSpectrum momentumMagnitude).SourceZerothAndFirstMomentsAt := by
  constructor <;>
    simp [gaplessDarkProjectedSpectrum, spectralStaticStructureFactor,
      spectralOscillatorStrength, Fin.sum_univ_succ] <;>
    ring

theorem gapless_dark_spectrum_realizes_source_spectral_representation
    {momentumMagnitude : Rat}
    (positive : 0 < momentumMagnitude)
    (small : momentumMagnitude ≤ 1) :
    (gaplessDarkProjectedSpectrum momentumMagnitude).SourceSpectralMomentRepresentationAt := by
  have nonzero : momentumMagnitude ^ 4 ≠ 0 :=
    pow_ne_zero 4 (ne_of_gt positive)
  refine ⟨?_, gapless_dark_spectrum_has_exact_zeroth_and_first_moments
      momentumMagnitude, ?_, ?_⟩
  · refine ⟨by
        dsimp [gaplessDarkProjectedSpectrum]
        positivity, by
        dsimp [gaplessDarkProjectedSpectrum]
        positivity, by
        simp [gaplessDarkProjectedSpectrum]
        positivity, ?_⟩
    intro mode
    fin_cases mode
    · simpa [gaplessDarkProjectedSpectrum] using positive
    · simp [gaplessDarkProjectedSpectrum]
      constructor
      · positivity
      · exact ⟨by norm_num, by linarith⟩
    · simp [gaplessDarkProjectedSpectrum]
      constructor
      · positivity
      · exact ⟨by norm_num, by linarith⟩
  · constructor
    · dsimp [gaplessDarkProjectedSpectrum]
      positivity
    · dsimp [gaplessDarkProjectedSpectrum]
      field_simp [nonzero]
      norm_num
  · constructor
    · dsimp [gaplessDarkProjectedSpectrum]
      field_simp
      ring
    · norm_num [gaplessDarkProjectedSpectrum]

def physicalProjectedDensitySpectrum : FiniteProjectedSpectralReadout :=
  gaplessDarkProjectedSpectrum 1

theorem physical_projected_spectral_measure_realizes_source_moments :
    physicalProjectedDensitySpectrum.SourceSpectralMomentRepresentationAt ∧
      physicalProjectedDensitySpectrum.reportedStructureFactor = 1 / 4 ∧
        physicalProjectedDensitySpectrum.reportedOscillatorStrength = 1 / 2 ∧
          physicalProjectedDensitySpectrum.reportedFirstMoment = 2 ∧
            physicalProjectedDensitySpectrum.reportedOscillatorStrengthFraction =
              98 / 100 := by
  refine ⟨gapless_dark_spectrum_realizes_source_spectral_representation
      (by norm_num) (by norm_num), ?_⟩
  norm_num [physicalProjectedDensitySpectrum, gaplessDarkProjectedSpectrum]

theorem exact_first_moment_need_not_equal_lowest_sector_excitation :
    physicalProjectedDensitySpectrum.SourceSpectralMomentRepresentationAt ∧
      physicalProjectedDensitySpectrum.reportedFirstMoment = 2 ∧
        physicalProjectedDensitySpectrum.excitationEnergy
            physicalProjectedDensitySpectrum.lowestExcitationIndex = 1 ∧
          physicalProjectedDensitySpectrum.reportedFirstMoment ≠
            physicalProjectedDensitySpectrum.excitationEnergy
              physicalProjectedDensitySpectrum.lowestExcitationIndex := by
  refine ⟨physical_projected_spectral_measure_realizes_source_moments.1, ?_⟩
  norm_num [physicalProjectedDensitySpectrum, gaplessDarkProjectedSpectrum]

theorem density_dark_lowest_excitation_evades_projected_response :
    physicalProjectedDensitySpectrum.SourceSpectralMomentRepresentationAt ∧
      physicalProjectedDensitySpectrum.spectralWeight
          physicalProjectedDensitySpectrum.lowestExcitationIndex = 0 ∧
        physicalProjectedDensitySpectrum.excitationEnergy
            physicalProjectedDensitySpectrum.lowestExcitationIndex <
          physicalProjectedDensitySpectrum.reportedFirstMoment ∧
            ¬physicalProjectedDensitySpectrum.DensityCouplesToLowestExcitationAt := by
  refine ⟨physical_projected_spectral_measure_realizes_source_moments.1, ?_⟩
  norm_num [physicalProjectedDensitySpectrum, gaplessDarkProjectedSpectrum,
    DensityCouplesToLowestExcitationAt]

theorem ninety_eight_percent_strength_does_not_saturate_single_mode :
    physicalProjectedDensitySpectrum.SourceSpectralMomentRepresentationAt ∧
      physicalProjectedDensitySpectrum.reportedOscillatorStrengthFraction =
          98 / 100 ∧
        ¬physicalProjectedDensitySpectrum.SingleModeOscillatorStrengthSaturationAt := by
  refine ⟨physical_projected_spectral_measure_realizes_source_moments.1, ?_, ?_⟩
  · norm_num [physicalProjectedDensitySpectrum, gaplessDarkProjectedSpectrum]
  · intro saturated
    have residual :
        0 < physicalProjectedDensitySpectrum.spectralWeight 2 *
          physicalProjectedDensitySpectrum.excitationEnergy 2 := by
      decide +kernel
    exact (ne_of_gt residual) (saturated 2 (by decide))

theorem exact_collective_energy_does_not_imply_single_mode_saturation :
    physicalProjectedDensitySpectrum.reportedFirstMoment =
        physicalProjectedDensitySpectrum.excitationEnergy
          physicalProjectedDensitySpectrum.selectedCollectiveIndex ∧
      ¬physicalProjectedDensitySpectrum.SingleModeOscillatorStrengthSaturationAt := by
  constructor
  · norm_num [physicalProjectedDensitySpectrum, gaplessDarkProjectedSpectrum]
  · exact ninety_eight_percent_strength_does_not_saturate_single_mode.2.2

def negativeSpectralWeightReadout : FiniteProjectedSpectralReadout :=
  { physicalProjectedDensitySpectrum with
    spectralWeight := fun mode =>
      if mode = 0 then -1
      else physicalProjectedDensitySpectrum.spectralWeight mode }

theorem positive_reported_moments_do_not_supply_nonnegative_spectral_weights :
    0 < negativeSpectralWeightReadout.reportedStructureFactor ∧
      0 < negativeSpectralWeightReadout.reportedOscillatorStrength ∧
        ¬negativeSpectralWeightReadout.SourcePositiveSpectralDomainAt := by
  refine ⟨by
      norm_num [negativeSpectralWeightReadout,
        physicalProjectedDensitySpectrum, gaplessDarkProjectedSpectrum], by
      norm_num [negativeSpectralWeightReadout,
        physicalProjectedDensitySpectrum, gaplessDarkProjectedSpectrum], ?_⟩
  intro domain
  have negative := (domain.2.2.2 0).1
  norm_num [negativeSpectralWeightReadout,
    physicalProjectedDensitySpectrum, gaplessDarkProjectedSpectrum] at negative

def zeroStructureFactorReadout : FiniteProjectedSpectralReadout :=
  gaplessDarkProjectedSpectrum 0

theorem zero_density_response_does_not_define_a_projected_energy_quotient :
    zeroStructureFactorReadout.reportedStructureFactor = 0 ∧
      zeroStructureFactorReadout.reportedOscillatorStrength = 0 ∧
        ¬zeroStructureFactorReadout.SourceProjectedVariationalQuotientAt := by
  norm_num [zeroStructureFactorReadout, gaplessDarkProjectedSpectrum,
    SourceProjectedVariationalQuotientAt]

def unequalEnergyProjectedSpectrum : FiniteProjectedSpectralReadout :=
  { physicalProjectedDensitySpectrum with
    excitationEnergy := fun mode =>
      if mode = 0 then 1 else if mode = 1 then 2 else 4
    reportedOscillatorStrength := 51 / 100
    reportedFirstMoment := 51 / 25
    reportedOscillatorStrengthFraction := 49 / 51 }

theorem static_spectral_weight_is_not_oscillator_strength_fraction :
    unequalEnergyProjectedSpectrum.SourceSpectralMomentRepresentationAt ∧
      unequalEnergyProjectedSpectrum.spectralWeight
          unequalEnergyProjectedSpectrum.selectedCollectiveIndex /
            unequalEnergyProjectedSpectrum.reportedStructureFactor = 49 / 50 ∧
        unequalEnergyProjectedSpectrum.reportedOscillatorStrengthFraction =
          49 / 51 ∧
          unequalEnergyProjectedSpectrum.spectralWeight
                unequalEnergyProjectedSpectrum.selectedCollectiveIndex /
              unequalEnergyProjectedSpectrum.reportedStructureFactor ≠
            unequalEnergyProjectedSpectrum.reportedOscillatorStrengthFraction := by
  have twoNeOne : (2 : Fin 3) ≠ 1 := by decide
  norm_num [SourceSpectralMomentRepresentationAt,
    SourcePositiveSpectralDomainAt, SourceZerothAndFirstMomentsAt,
    SourceProjectedVariationalQuotientAt,
    SourceSelectedOscillatorStrengthFractionAt,
    spectralStaticStructureFactor, spectralOscillatorStrength,
    unequalEnergyProjectedSpectrum, physicalProjectedDensitySpectrum,
    gaplessDarkProjectedSpectrum, Fin.sum_univ_succ,
    Fin.forall_fin_succ, twoNeOne]

theorem quartic_visible_response_does_not_imply_a_uniform_sector_gap :
    ∀ proposedGap : Rat,
      0 < proposedGap ->
        ∃ momentumMagnitude : Rat,
          0 < momentumMagnitude ∧
            momentumMagnitude ≤ 1 ∧
              (gaplessDarkProjectedSpectrum momentumMagnitude).SourceSpectralMomentRepresentationAt ∧
                (gaplessDarkProjectedSpectrum momentumMagnitude).SourceQuarticVisibleResponseAt momentumMagnitude ∧
                  (gaplessDarkProjectedSpectrum momentumMagnitude).reportedFirstMoment = 2 ∧
                    (gaplessDarkProjectedSpectrum momentumMagnitude).excitationEnergy
                        (gaplessDarkProjectedSpectrum momentumMagnitude).lowestExcitationIndex <
                      proposedGap := by
  intro proposedGap positiveGap
  by_cases bounded : proposedGap ≤ 2
  · refine ⟨proposedGap / 2, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
    · exact gapless_dark_spectrum_realizes_source_spectral_representation
        (by linarith) (by linarith)
    · exact ⟨rfl, rfl⟩
    · rfl
    · dsimp [gaplessDarkProjectedSpectrum]
      linarith
  · have large : 2 < proposedGap := lt_of_not_ge bounded
    refine ⟨1, by norm_num, by norm_num,
      gapless_dark_spectrum_realizes_source_spectral_representation
        (by norm_num) (by norm_num), ⟨rfl, rfl⟩, rfl, ?_⟩
    dsimp [gaplessDarkProjectedSpectrum]
    linarith

theorem actual_density_spectral_moments_match_shared_hall_readout :
    (physicalProjectedDensitySpectrum.reportedStructureFactor : Real) =
        physicalGMP1986ProjectedHallReadout.projectedStructureFactor ∧
      (physicalProjectedDensitySpectrum.reportedOscillatorStrength : Real) =
          physicalGMP1986ProjectedHallReadout.projectedOscillatorStrength ∧
        (physicalProjectedDensitySpectrum.reportedFirstMoment : Real) =
            physicalGMP1986ProjectedHallReadout.trialEnergy ∧
          (physicalProjectedDensitySpectrum.excitationEnergy
              physicalProjectedDensitySpectrum.lowestExcitationIndex : Real) =
                physicalGMP1986ProjectedHallReadout.lowestSectorEnergy ∧
            (physicalProjectedDensitySpectrum.reportedOscillatorStrengthFraction : Real) =
                  physicalGMP1986ProjectedHallReadout.oscillatorStrengthFraction := by
  norm_num [physicalProjectedDensitySpectrum, gaplessDarkProjectedSpectrum,
    physicalGMP1986ProjectedHallReadout]

end FiniteProjectedSpectralReadout

/-- Journal p. 2485, equation (4.18), before the projected SMA quotient. -/
structure LowestLandauStructureProjectionReadout where
  momentumMagnitudeSquared : Real
  ordinaryStructureFactor : Real
  projectedStructureFactor : Real

namespace LowestLandauStructureProjectionReadout

noncomputable def SourceCyclotronSubtractionAt
    (readout : LowestLandauStructureProjectionReadout) : Prop :=
  0 < readout.momentumMagnitudeSquared ∧
    readout.projectedStructureFactor =
      readout.ordinaryStructureFactor -
        (1 - Real.exp (-(readout.momentumMagnitudeSquared / 2)))

noncomputable def PositiveProjectedDensityResponseAt
    (readout : LowestLandauStructureProjectionReadout) : Prop :=
  readout.SourceCyclotronSubtractionAt ∧
    0 < readout.projectedStructureFactor

noncomputable def physicalLowestLandauProjectionReadout :
    LowestLandauStructureProjectionReadout where
  momentumMagnitudeSquared := 2 * Real.log 2
  ordinaryStructureFactor := 3 / 4
  projectedStructureFactor := 1 / 4

theorem physical_projection_subtracts_the_exact_cyclotron_structure_factor :
    physicalLowestLandauProjectionReadout.PositiveProjectedDensityResponseAt ∧
      physicalLowestLandauProjectionReadout.ordinaryStructureFactor = 3 / 4 ∧
        physicalLowestLandauProjectionReadout.projectedStructureFactor =
          1 / 4 := by
  have logPositive : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  have sourceExponential : Real.exp (-(Real.log (2 : Real))) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨⟨?_, ?_⟩, by norm_num [physicalLowestLandauProjectionReadout], by
    norm_num [physicalLowestLandauProjectionReadout]⟩
  · dsimp [physicalLowestLandauProjectionReadout]
    constructor
    · linarith
    · have exponent : -(2 * Real.log (2 : Real) / 2) =
          -(Real.log 2) := by ring
      rw [exponent, sourceExponential]
      norm_num
  · norm_num [physicalLowestLandauProjectionReadout]

noncomputable def unprojectedStructureMistakenForProjectedReadout :
    LowestLandauStructureProjectionReadout :=
  { physicalLowestLandauProjectionReadout with
    projectedStructureFactor := 3 / 4 }

theorem unprojected_structure_factor_is_not_the_projected_structure_factor :
    0 < unprojectedStructureMistakenForProjectedReadout.ordinaryStructureFactor ∧
      unprojectedStructureMistakenForProjectedReadout.projectedStructureFactor =
        unprojectedStructureMistakenForProjectedReadout.ordinaryStructureFactor ∧
        ¬unprojectedStructureMistakenForProjectedReadout.SourceCyclotronSubtractionAt := by
  refine ⟨by norm_num [unprojectedStructureMistakenForProjectedReadout,
      physicalLowestLandauProjectionReadout], by
      norm_num [unprojectedStructureMistakenForProjectedReadout,
        physicalLowestLandauProjectionReadout], ?_⟩
  intro subtraction
  have source :=
    physical_projection_subtracts_the_exact_cyclotron_structure_factor.1.1.2
  have mistaken := subtraction.2
  dsimp [unprojectedStructureMistakenForProjectedReadout,
    physicalLowestLandauProjectionReadout] at source mistaken
  linarith

noncomputable def filledLandauLevelProjectionReadout :
    LowestLandauStructureProjectionReadout :=
  { physicalLowestLandauProjectionReadout with
    ordinaryStructureFactor := 1 / 2
    projectedStructureFactor := 0 }

theorem filled_landau_level_has_no_positive_projected_density_response :
    filledLandauLevelProjectionReadout.SourceCyclotronSubtractionAt ∧
      filledLandauLevelProjectionReadout.projectedStructureFactor = 0 ∧
        ¬filledLandauLevelProjectionReadout.PositiveProjectedDensityResponseAt := by
  have source :=
    physical_projection_subtracts_the_exact_cyclotron_structure_factor.1.1
  constructor
  · constructor
    · exact source.1
    · have ordinary := source.2
      dsimp [physicalLowestLandauProjectionReadout] at ordinary
      dsimp [filledLandauLevelProjectionReadout,
        physicalLowestLandauProjectionReadout]
      linarith
  · norm_num [filledLandauLevelProjectionReadout,
      physicalLowestLandauProjectionReadout,
      PositiveProjectedDensityResponseAt]

theorem actual_landau_projection_matches_shared_hall_readout :
    physicalLowestLandauProjectionReadout.ordinaryStructureFactor =
        physicalGMP1986ProjectedHallReadout.unprojectedStructureFactor ∧
      physicalLowestLandauProjectionReadout.projectedStructureFactor =
        physicalGMP1986ProjectedHallReadout.projectedStructureFactor := by
  norm_num [physicalLowestLandauProjectionReadout,
    physicalGMP1986ProjectedHallReadout]

end LowestLandauStructureProjectionReadout

structure GMPTypes where
  Description : Type u
  ElectronSystem : Type u
  State : Type u
  Momentum : Type u
  Mode : Type u
  Operator : Type u
  Hamiltonian : Type u
  Algebra : Type u
  StructureFactor : Type u
  OscillatorStrength : Type u
  Energy : Type u
  FillingFactor : Type u
  Interaction : Type u
  Thickness : Type u
  DisorderModel : Type u
  Response : Type u
  Regime : Type u

inductive GMPTheory where
  | projectedSingleModeTheory
deriving DecidableEq, Repr

inductive GMPWorld where
  | fractionalQuantumHallLiquid
deriving DecidableEq, Repr

/-- The projected source route used to obtain the intra-level upper bound. -/
inductive GMPMomentumResolvedVariationalDerivation where
  | lowestLandauLevelProjectedDensityModeOscillatorStrength
deriving DecidableEq, Repr

structure MagnetoRotonFramework (T : GMPTypes) where
  description : T.Description
  electronSystem : T.ElectronSystem
  groundState : T.State
  unprojectedTrial : T.State
  projectedTrial : T.State
  twoRotonState : T.State
  quasiparticleExciton : T.State
  selectedMomentum : T.Momentum
  densityMode : T.Mode
  projectedDensityMode : T.Mode
  densityOperator : T.Operator
  projectedDensityOperator : T.Operator
  hamiltonian : T.Hamiltonian
  projectedHamiltonian : T.Hamiltonian
  projectedDensityAlgebra : T.Algebra
  staticStructureFactor : T.StructureFactor
  projectedStructureFactor : T.StructureFactor
  oscillatorStrength : T.OscillatorStrength
  projectedOscillatorStrength : T.OscillatorStrength
  trialEnergy : T.Energy
  lowestSectorEnergy : T.Energy
  directGap : T.Energy
  magnetoRotonMinimum : T.Energy
  largeWaveVectorFirstMoment : T.Energy
  quasiparticleExcitonEnergy : T.Energy
  fillingFactor : T.FillingFactor
  coulombInteraction : T.Interaction
  finiteThickness : T.Thickness
  disorderModel : T.DisorderModel
  susceptibility : T.Response
  impurityChargeResponse : T.Response
  collectiveRegime : T.Regime
  longWavelengthRegime : T.Regime
  rotonRegime : T.Regime
  largeWaveVectorRegime : T.Regime
  finiteThicknessRegime : T.Regime
  disorderRegime : T.Regime
  responseRegime : T.Regime

  magneticLengthValue : Real
  complexMomentumValueAt : T.Momentum -> Complex
  momentumSumAt : T.Momentum -> T.Momentum -> T.Momentum
  momentumAdmissibleForProjectedAlgebraAt :
    T.Momentum -> T.ElectronSystem -> T.Regime -> Prop
  projectedDensityAt : T.Operator -> T.Momentum -> T.Operator
  operatorCommutatorAt : T.Operator -> T.Operator -> T.Operator
  complexScalarMultipleAt : Complex -> T.Operator -> T.Operator
  structureFactorValueAt : T.StructureFactor -> T.Momentum -> Real
  oscillatorStrengthValueAt : T.OscillatorStrength -> T.Momentum -> Real
  energyValueAt : T.Energy -> T.Momentum -> Real
  sourceDensityAlgebraReadout : FiniteProjectedDensityAlgebraReadout
  sourceLandauProjectionReadout : LowestLandauStructureProjectionReadout
  sourceSpectralReadout : FiniteProjectedSpectralReadout

  descriptionValidAt : T.Description → T.Regime → Prop
  descriptionModelsElectronSystemAt :
    T.Description → T.ElectronSystem → T.Regime → Prop
  fractionalFillingSelectedAt :
    T.FillingFactor → T.ElectronSystem → T.Regime → Prop
  highMagneticFieldLowestLandauLevelRegimeAt :
    T.ElectronSystem → T.Regime → Prop
  manyBodyCorrelationsControlLowEnergySectorAt :
    T.ElectronSystem → T.Regime → Prop
  groundStateSelectedAt :
    T.State → T.ElectronSystem → T.Regime → Prop
  groundStateHomogeneousAndIsotropicLiquidAt :
    T.State → T.ElectronSystem → T.Regime → Prop
  nonzeroMomentumSelectedAt :
    T.Momentum → T.ElectronSystem → T.Regime → Prop
  densityModeSelectedAt :
    T.Mode → T.Momentum → T.ElectronSystem → T.Regime → Prop

  unprojectedDensityTrialConstructedAt :
    T.State → T.Mode → T.State → T.Momentum →
      T.ElectronSystem → T.Regime → Prop
  unprojectedTrialMostlyLeavesLowestLandauLevelAt :
    T.State → T.ElectronSystem → T.Regime → Prop
  unprojectedSMATargetsCyclotronModeAtLongWavelengthAt :
    T.State → T.ElectronSystem → T.Regime → Prop
  unprojectedTrialRejectedForLowEnergyIntraLevelSectorAt :
    T.State → T.ElectronSystem → T.Regime → Prop

  lowestLandauLevelProjectionDefinedAt :
    T.Operator → T.Operator → T.ElectronSystem → T.Regime → Prop
  projectedDensityModeSelectedAt :
    T.Mode → T.Operator → T.Momentum →
      T.ElectronSystem → T.Regime → Prop
  projectedTrialConstructedAt :
    T.State → T.Mode → T.State → T.Momentum →
      T.ElectronSystem → T.Regime → Prop
  projectedTrialNonzeroAt :
    T.State → T.ElectronSystem → T.Regime → Prop
  projectedTrialNormalizedAt :
    T.State → T.ElectronSystem → T.Regime → Prop
  projectedTrialOrthogonalToGroundStateAt :
    T.State → T.State → T.ElectronSystem → T.Regime → Prop
  projectedTrialCarriesMomentumAt :
    T.State → T.Momentum → T.ElectronSystem → T.Regime → Prop
  projectedTrialAdmissibleInIntraLevelMomentumSectorAt :
    T.State → T.Momentum → T.ElectronSystem → T.Regime → Prop
  kineticEnergyQuenchedToConstantAt :
    T.Hamiltonian → T.ElectronSystem → T.Regime → Prop
  projectedHamiltonianCalculatedAt :
    T.Hamiltonian → T.Hamiltonian → T.Interaction →
      T.ElectronSystem → T.Regime → Prop
  projectedDensityOperatorsObeyClosedAlgebraAt :
    T.Algebra → T.Operator → T.ElectronSystem → T.Regime → Prop

  projectedTrialNormCalculatedFromStructureFactorAt :
    T.StructureFactor → T.State → T.ElectronSystem → T.Regime → Prop
  projectedTrialNormWeightNonzeroAt :
    T.StructureFactor → T.State → T.ElectronSystem → T.Regime → Prop
  projectedOscillatorStrengthDoubleCommutatorCalculatedAt :
    T.OscillatorStrength → T.Operator → T.Hamiltonian →
      T.State → T.ElectronSystem → T.Regime → Prop
  projectedEnergyRatioCalculatedAt :
    T.Energy → T.OscillatorStrength → T.StructureFactor →
      T.State → T.State → T.ElectronSystem → T.Regime → Prop
  lowestIntraLevelExcitationEnergySelectedAt :
    T.Energy → T.Momentum → T.ElectronSystem → T.Regime → Prop
  trialEnergyUpperBoundsLowestIntraLevelExcitationAt :
    T.Energy → T.Energy → T.Momentum →
      T.ElectronSystem → T.Regime → Prop
  trialEnergyEqualsLowestIntraLevelExcitationAt :
    T.Energy → T.Energy → T.Momentum →
      T.ElectronSystem → T.Regime → Prop
  singleModeSaturatesIntraLevelOscillatorStrengthAt :
    T.Mode → T.Momentum → T.ElectronSystem → T.Regime → Prop

  kohnTheoremRemovesLeadingIntraLevelOscillatorStrengthAt :
    T.OscillatorStrength → T.ElectronSystem → T.Regime → Prop
  projectedOscillatorStrengthVanishesQuarticallyAt :
    T.OscillatorStrength → T.Momentum →
      T.ElectronSystem → T.Regime → Prop
  liquidProjectedStructureFactorVanishesQuarticallyAt :
    T.StructureFactor → T.Momentum →
      T.ElectronSystem → T.Regime → Prop
  finiteFirstMomentAtZeroMomentumAt :
    T.Energy → T.ElectronSystem → T.Regime → Prop
  quarticStructureFactorNecessaryForFiniteGapAt :
    T.StructureFactor → T.ElectronSystem → T.Regime → Prop
  quarticStructureFactorSufficientForGapWithoutSMAAt :
    T.StructureFactor → T.ElectronSystem → T.Regime → Prop
  quarticStructureFactorSufficientForGapWithinSMAAt :
    T.StructureFactor → T.ElectronSystem → T.Regime → Prop
  smallMomentumArgumentProvesExactGapExistsAt :
    T.Energy → T.ElectronSystem → T.Regime → Prop
  plasmaSumRulesFixLeadingLaughlinStructureFactorAt :
    T.StructureFactor → T.FillingFactor →
      T.ElectronSystem → T.Regime → Prop

  laughlinGroundStateModelAdoptedAt :
    T.State → T.FillingFactor → T.ElectronSystem → T.Regime → Prop
  monteCarloAndMHNCStructureFactorsCalculatedAt :
    T.StructureFactor → T.State → T.ElectronSystem → T.Regime → Prop
  projectedStructureFactorDerivedAt :
    T.StructureFactor → T.StructureFactor →
      T.ElectronSystem → T.Regime → Prop
  coulombProjectedOscillatorStrengthEvaluatedAt :
    T.OscillatorStrength → T.Interaction → T.StructureFactor →
      T.ElectronSystem → T.Regime → Prop
  finiteDirectGapCalculatedWithinSMAAt :
    T.Energy → T.ElectronSystem → T.Regime → Prop
  deepFiniteMomentumMagnetoRotonMinimumCalculatedAt :
    T.Energy → T.Momentum → T.ElectronSystem → T.Regime → Prop
  rotonMinimumTracksStructureFactorPeakAt :
    T.Energy → T.StructureFactor → T.ElectronSystem → T.Regime → Prop
  finiteSystemDiagonalizationComparedAt :
    T.Energy → T.ElectronSystem → T.Regime → Prop
  rotonModeAbsorbsAboutNinetyEightPercentStrengthAt :
    T.Mode → T.ElectronSystem → T.Regime → Prop
  directGapDiscrepancyAboutTwentyPercentAt :
    T.Energy → T.ElectronSystem → T.Regime → Prop

  lowestLandauLevelCurrentAutomaticallyDivergenceFreeAt :
    T.State → T.ElectronSystem → T.Regime → Prop
  projectedSlowDriftCurrentRecoveredAt :
    T.State → T.ElectronSystem → T.Regime → Prop
  automaticContinuityExplainsSMAAccuracyAt :
    T.State → T.ElectronSystem → T.Regime → Prop

  smaVariationalBoundAccurateAtLargeWaveVectorAt :
    T.Energy → T.ElectronSystem → T.Regime → Prop
  densityRatioRemainsExactFirstMomentAtLargeWaveVectorAt :
    T.Energy → T.ElectronSystem → T.Regime → Prop
  largeWaveVectorFirstMomentCalculatedFromCohesiveEnergyAt :
    T.Energy → T.ElectronSystem → T.Regime → Prop
  densityWaveCrossesToQuasiparticleExcitonAt :
    T.State → T.State → T.ElectronSystem → T.Regime → Prop
  crossoverWaveVectorAssumedAtRotonMinimumAt :
    T.Momentum → T.ElectronSystem → T.Regime → Prop
  quasiparticleExcitonEnergyEstimatedAt :
    T.Energy → T.State → T.ElectronSystem → T.Regime → Prop

  magnetoRotonMinimumInterpretedAsCrystalPrecursorAt :
    T.Energy → T.FillingFactor → T.ElectronSystem → T.Regime → Prop
  wignerTransitionWeaklyFirstOrderInMeanFieldAt :
    T.ElectronSystem → T.Regime → Prop
  rotonSofteningAloneProvesTransitionPointAt :
    T.Energy → T.ElectronSystem → T.Regime → Prop
  twoRotonStateMayLieBelowZeroMomentumSingleModeAt :
    T.State → T.Energy → T.ElectronSystem → T.Regime → Prop

  finiteThicknessInteractionCalculatedAt :
    T.Thickness → T.Interaction → T.ElectronSystem → T.Regime → Prop
  finiteThicknessReducesCollectiveGapAt :
    T.Thickness → T.Energy → T.ElectronSystem → T.Regime → Prop
  disorderGapDiscrepancyExplainedCompletelyAt :
    T.DisorderModel → T.Energy → T.ElectronSystem → T.Regime → Prop
  wignerGlassPreemptionProposedAt :
    T.DisorderModel → T.ElectronSystem → T.Regime → Prop

  smaDynamicStructureFactorCalculatedAt :
    T.StructureFactor → T.Energy → T.ElectronSystem → T.Regime → Prop
  staticSusceptibilityCalculatedAt :
    T.Response → T.StructureFactor → T.Energy →
      T.ElectronSystem → T.Regime → Prop
  susceptibilityPeaksAtMagnetoRotonWaveVectorAt :
    T.Response → T.Momentum → T.ElectronSystem → T.Regime → Prop
  impurityChargeOscillationCalculatedAt :
    T.Response → T.Response → T.ElectronSystem → T.Regime → Prop
  impurityRelaxationEnergyAgreesWithNumericsAt :
    T.Response → T.ElectronSystem → T.Regime → Prop
  acConductivityCalculationCompletedInPaperAt :
    T.Response → T.ElectronSystem → T.Regime → Prop

  theoryUsesSharedVariationalModelAt :
    GMPTheory →
      MomentumResolvedVariationalModel
        T.Description T.ElectronSystem T.State T.Momentum T.Mode
          T.StructureFactor T.OscillatorStrength T.Energy T.Regime →
      Prop
  sharedVariationalModelRepresentsWorldAt :
    MomentumResolvedVariationalModel
        T.Description T.ElectronSystem T.State T.Momentum T.Mode
          T.StructureFactor T.OscillatorStrength T.Energy T.Regime →
      GMPWorld → Prop
  theoryAcceptsSharedClaimAt :
    GMPTheory →
      MomentumResolvedVariationalModel
        T.Description T.ElectronSystem T.State T.Momentum T.Mode
          T.StructureFactor T.OscillatorStrength T.Energy T.Regime →
      MomentumResolvedVariationalClaim → Prop
  worldRealizesSharedClaimAt :
    GMPWorld →
      MomentumResolvedVariationalModel
        T.Description T.ElectronSystem T.State T.Momentum T.Mode
          T.StructureFactor T.OscillatorStrength T.Energy T.Regime →
      MomentumResolvedVariationalClaim → Prop

namespace MagnetoRotonFramework

variable {T : GMPTypes}

def FractionalHallSetup
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.collectiveRegime ∧
    framework.descriptionModelsElectronSystemAt
        framework.description framework.electronSystem
          framework.collectiveRegime ∧
      framework.fractionalFillingSelectedAt
          framework.fillingFactor framework.electronSystem
            framework.collectiveRegime ∧
        framework.highMagneticFieldLowestLandauLevelRegimeAt
            framework.electronSystem framework.collectiveRegime ∧
          framework.manyBodyCorrelationsControlLowEnergySectorAt
              framework.electronSystem framework.collectiveRegime ∧
            framework.groundStateSelectedAt
                framework.groundState framework.electronSystem
                  framework.collectiveRegime ∧
              framework.groundStateHomogeneousAndIsotropicLiquidAt
                  framework.groundState framework.electronSystem
                    framework.collectiveRegime ∧
                framework.nonzeroMomentumSelectedAt
                    framework.selectedMomentum framework.electronSystem
                      framework.collectiveRegime ∧
                  framework.densityModeSelectedAt
                    framework.densityMode framework.selectedMomentum
                      framework.electronSystem framework.collectiveRegime

def UnprojectedSMAResult
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.unprojectedDensityTrialConstructedAt
      framework.unprojectedTrial framework.densityMode
        framework.groundState framework.selectedMomentum
          framework.electronSystem framework.longWavelengthRegime ∧
    framework.unprojectedTrialMostlyLeavesLowestLandauLevelAt
        framework.unprojectedTrial framework.electronSystem
          framework.longWavelengthRegime ∧
      framework.unprojectedSMATargetsCyclotronModeAtLongWavelengthAt
          framework.unprojectedTrial framework.electronSystem
            framework.longWavelengthRegime ∧
        framework.unprojectedTrialRejectedForLowEnergyIntraLevelSectorAt
          framework.unprojectedTrial framework.electronSystem
            framework.collectiveRegime

def UnprojectedSMADiagnosis
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.FractionalHallSetup → framework.UnprojectedSMAResult

def EstablishedUnprojectedSMADiagnosis
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.FractionalHallSetup ∧ framework.UnprojectedSMAResult

/-- The finite source shadow must exhibit actual noncommuting density matrices. -/
noncomputable def SourceFiniteProjectedDensityAlgebraAt
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.sourceDensityAlgebraReadout.SourceProjectedDensityAlgebraAt

/-- Equation (4.18) removes the cyclotron contribution before forming the ratio. -/
noncomputable def SourceLowestLandauStructureProjectionAt
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.sourceLandauProjectionReadout.PositiveProjectedDensityResponseAt ∧
    framework.sourceLandauProjectionReadout.ordinaryStructureFactor =
        framework.structureFactorValueAt
          framework.staticStructureFactor framework.selectedMomentum ∧
      framework.sourceLandauProjectionReadout.projectedStructureFactor =
        framework.structureFactorValueAt
          framework.projectedStructureFactor framework.selectedMomentum

/-- Equations (2.14)-(2.16) and (4.19) retain actual spectral moments. -/
def SourceProjectedSpectralFirstMomentAt
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.sourceSpectralReadout.SourceSpectralMomentRepresentationAt ∧
    (framework.sourceSpectralReadout.reportedStructureFactor : Real) =
        framework.structureFactorValueAt
          framework.projectedStructureFactor framework.selectedMomentum ∧
      (framework.sourceSpectralReadout.reportedOscillatorStrength : Real) =
          framework.oscillatorStrengthValueAt
            framework.projectedOscillatorStrength framework.selectedMomentum ∧
        (framework.sourceSpectralReadout.reportedFirstMoment : Real) =
            framework.energyValueAt framework.trialEnergy
              framework.selectedMomentum ∧
          (framework.sourceSpectralReadout.excitationEnergy
              framework.sourceSpectralReadout.lowestExcitationIndex : Real) =
            framework.energyValueAt framework.lowestSectorEnergy
              framework.selectedMomentum

/-- Journal p. 2489 reports concentration near 98%, never exact saturation. -/
def SourceNumericalOscillatorStrengthConcentrationAt
    (framework : MagnetoRotonFramework T) : Prop :=
  98 / 100 ≤ framework.sourceSpectralReadout.reportedOscillatorStrengthFraction ∧
    framework.sourceSpectralReadout.reportedOscillatorStrengthFraction < 1 ∧
      ¬framework.sourceSpectralReadout.SingleModeOscillatorStrengthSaturationAt

/--
Journal p. 2485, equation (4.13). The operator commutator, scalar action, and
momentum addition are imported paper-local operations. Lean retains the
printed lowest-Landau-level density algebra at magnetic length one without
claiming to derive the projection or operator calculus.
-/
noncomputable def PrintedEquationFourThirteenProjectedDensityAlgebra
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.magneticLengthValue = 1 ∧
    framework.momentumAdmissibleForProjectedAlgebraAt
        framework.selectedMomentum framework.electronSystem
          framework.collectiveRegime ∧
      framework.SourceFiniteProjectedDensityAlgebraAt ∧
        framework.SourceLowestLandauStructureProjectionAt ∧
      ∀ k q : T.Momentum,
        framework.momentumAdmissibleForProjectedAlgebraAt
            k framework.electronSystem framework.collectiveRegime ->
          framework.momentumAdmissibleForProjectedAlgebraAt
              q framework.electronSystem framework.collectiveRegime ->
            framework.complexMomentumValueAt (framework.momentumSumAt k q) =
                framework.complexMomentumValueAt k +
                  framework.complexMomentumValueAt q ∧
              framework.operatorCommutatorAt
                  (framework.projectedDensityAt
                    framework.projectedDensityOperator k)
                  (framework.projectedDensityAt
                    framework.projectedDensityOperator q) =
                framework.complexScalarMultipleAt
                  (Complex.exp
                      (star (framework.complexMomentumValueAt k) *
                        framework.complexMomentumValueAt q / 2) -
                    Complex.exp
                      (framework.complexMomentumValueAt k *
                        star (framework.complexMomentumValueAt q) /
                          2))
                  (framework.projectedDensityAt
                    framework.projectedDensityOperator
                      (framework.momentumSumAt k q))

def ProjectedSingleModeResult
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.lowestLandauLevelProjectionDefinedAt
      framework.densityOperator framework.projectedDensityOperator
        framework.electronSystem framework.collectiveRegime ∧
    framework.projectedDensityModeSelectedAt
        framework.projectedDensityMode
          framework.projectedDensityOperator framework.selectedMomentum
            framework.electronSystem framework.collectiveRegime ∧
      framework.projectedTrialConstructedAt
          framework.projectedTrial framework.projectedDensityMode
            framework.groundState framework.selectedMomentum
              framework.electronSystem framework.collectiveRegime ∧
        framework.projectedTrialNonzeroAt
            framework.projectedTrial framework.electronSystem
              framework.collectiveRegime ∧
          framework.projectedTrialNormalizedAt
              framework.projectedTrial framework.electronSystem
                framework.collectiveRegime ∧
            framework.projectedTrialOrthogonalToGroundStateAt
                framework.projectedTrial framework.groundState
                  framework.electronSystem framework.collectiveRegime ∧
              framework.projectedTrialCarriesMomentumAt
                  framework.projectedTrial framework.selectedMomentum
                    framework.electronSystem framework.collectiveRegime ∧
                framework.projectedTrialAdmissibleInIntraLevelMomentumSectorAt
                    framework.projectedTrial framework.selectedMomentum
                      framework.electronSystem framework.collectiveRegime ∧
                  framework.kineticEnergyQuenchedToConstantAt
                      framework.hamiltonian framework.electronSystem
                        framework.collectiveRegime ∧
                    framework.projectedHamiltonianCalculatedAt
                        framework.projectedHamiltonian
                          framework.hamiltonian
                            framework.coulombInteraction
                              framework.electronSystem
                                framework.collectiveRegime ∧
                      framework.projectedDensityOperatorsObeyClosedAlgebraAt
                        framework.projectedDensityAlgebra
                          framework.projectedDensityOperator
                            framework.electronSystem framework.collectiveRegime ∧
                      framework.PrintedEquationFourThirteenProjectedDensityAlgebra

def ProjectedSingleModeConstruction
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedUnprojectedSMADiagnosis →
    framework.ProjectedSingleModeResult

theorem projected_single_mode_construction_retains_equation_four_thirteen
    (framework : MagnetoRotonFramework T)
    (unprojected : framework.EstablishedUnprojectedSMADiagnosis)
    (construction : framework.ProjectedSingleModeConstruction) :
    framework.PrintedEquationFourThirteenProjectedDensityAlgebra := by
  rcases construction unprojected with
    ⟨_, _, _, _, _, _, _, _, _, _, _, printedAlgebra⟩
  exact printedAlgebra

def EstablishedProjectedSingleModeConstruction
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedUnprojectedSMADiagnosis ∧
    framework.ProjectedSingleModeResult

theorem established_projected_construction_retains_noncommuting_density_matrices
    (framework : MagnetoRotonFramework T)
    (construction : framework.EstablishedProjectedSingleModeConstruction) :
    framework.sourceDensityAlgebraReadout.SourceProjectedDensityAlgebraAt := by
  rcases construction.2 with
    ⟨_, _, _, _, _, _, _, _, _, _, _, printedAlgebra⟩
  exact printedAlgebra.2.2.1

theorem established_projected_construction_retains_cyclotron_subtraction
    (framework : MagnetoRotonFramework T)
    (construction : framework.EstablishedProjectedSingleModeConstruction) :
    framework.SourceLowestLandauStructureProjectionAt := by
  rcases construction.2 with
    ⟨_, _, _, _, _, _, _, _, _, _, _, printedAlgebra⟩
  exact printedAlgebra.2.2.2.1

/--
Journal p. 2485, equation (4.19), with the same quotient already announced
in equation (3.6). The structure-factor, oscillator-strength, and energy
values are imported paper-local data; positivity keeps the selected quotient
physical and prevents a name-only energy-ratio predicate from replacing it.
-/
def PrintedEquationFourNineteenProjectedEnergyRatio
    (framework : MagnetoRotonFramework T) : Prop :=
  0 < framework.structureFactorValueAt
      framework.projectedStructureFactor framework.selectedMomentum ∧
    framework.energyValueAt framework.trialEnergy framework.selectedMomentum =
      framework.oscillatorStrengthValueAt
          framework.projectedOscillatorStrength framework.selectedMomentum /
        framework.structureFactorValueAt
          framework.projectedStructureFactor framework.selectedMomentum ∧
      framework.SourceProjectedSpectralFirstMomentAt

def ProjectedEnergyResult
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.projectedTrialNormCalculatedFromStructureFactorAt
      framework.projectedStructureFactor framework.projectedTrial
        framework.electronSystem framework.collectiveRegime ∧
    framework.projectedTrialNormWeightNonzeroAt
        framework.projectedStructureFactor framework.projectedTrial
          framework.electronSystem framework.collectiveRegime ∧
      framework.projectedOscillatorStrengthDoubleCommutatorCalculatedAt
        framework.projectedOscillatorStrength
          framework.projectedDensityOperator
            framework.projectedHamiltonian framework.groundState
              framework.electronSystem framework.collectiveRegime ∧
        framework.projectedEnergyRatioCalculatedAt
            framework.trialEnergy framework.projectedOscillatorStrength
              framework.projectedStructureFactor framework.projectedTrial
                framework.groundState framework.electronSystem
                  framework.collectiveRegime ∧
          framework.PrintedEquationFourNineteenProjectedEnergyRatio ∧
            framework.lowestIntraLevelExcitationEnergySelectedAt
                framework.lowestSectorEnergy framework.selectedMomentum
                  framework.electronSystem framework.collectiveRegime ∧
              framework.trialEnergyUpperBoundsLowestIntraLevelExcitationAt
                framework.trialEnergy framework.lowestSectorEnergy
                  framework.selectedMomentum framework.electronSystem
                    framework.collectiveRegime

def ProjectedEnergyCalculation
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedProjectedSingleModeConstruction →
    framework.ProjectedEnergyResult

theorem projected_energy_calculation_retains_equation_four_nineteen
    (framework : MagnetoRotonFramework T)
    (projected : framework.EstablishedProjectedSingleModeConstruction)
    (energy : framework.ProjectedEnergyCalculation) :
    framework.PrintedEquationFourNineteenProjectedEnergyRatio := by
  exact (energy projected).2.2.2.2.1

def EstablishedProjectedVariationalBound
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedProjectedSingleModeConstruction ∧
    framework.ProjectedEnergyResult

theorem established_variational_bound_retains_actual_density_spectral_moments
    (framework : MagnetoRotonFramework T)
    (bound : framework.EstablishedProjectedVariationalBound) :
    framework.SourceProjectedSpectralFirstMomentAt := by
  rcases bound.2 with
    ⟨_, _, _, _, printedRatio, _, _⟩
  exact printedRatio.2.2

theorem established_variational_bound_controls_lowest_spectral_excitation
    (framework : MagnetoRotonFramework T)
    (bound : framework.EstablishedProjectedVariationalBound) :
    framework.sourceSpectralReadout.excitationEnergy
        framework.sourceSpectralReadout.lowestExcitationIndex ≤
      framework.sourceSpectralReadout.reportedFirstMoment :=
  FiniteProjectedSpectralReadout.spectral_first_moment_upper_bounds_lowest_sector_energy
      framework.sourceSpectralReadout
      (framework.established_variational_bound_retains_actual_density_spectral_moments
        bound).1

def QualifiedGapConditionResult
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.kohnTheoremRemovesLeadingIntraLevelOscillatorStrengthAt
      framework.projectedOscillatorStrength framework.electronSystem
        framework.longWavelengthRegime ∧
    framework.projectedOscillatorStrengthVanishesQuarticallyAt
        framework.projectedOscillatorStrength framework.selectedMomentum
          framework.electronSystem framework.longWavelengthRegime ∧
      framework.liquidProjectedStructureFactorVanishesQuarticallyAt
          framework.projectedStructureFactor framework.selectedMomentum
            framework.electronSystem framework.longWavelengthRegime ∧
        framework.finiteFirstMomentAtZeroMomentumAt
            framework.directGap framework.electronSystem
              framework.longWavelengthRegime ∧
          framework.quarticStructureFactorNecessaryForFiniteGapAt
              framework.projectedStructureFactor framework.electronSystem
                framework.longWavelengthRegime ∧
            ¬framework.quarticStructureFactorSufficientForGapWithoutSMAAt
                framework.projectedStructureFactor framework.electronSystem
                  framework.longWavelengthRegime ∧
              framework.quarticStructureFactorSufficientForGapWithinSMAAt
                  framework.projectedStructureFactor framework.electronSystem
                    framework.longWavelengthRegime ∧
                ¬framework.smallMomentumArgumentProvesExactGapExistsAt
                    framework.directGap framework.electronSystem
                      framework.longWavelengthRegime ∧
                  framework.plasmaSumRulesFixLeadingLaughlinStructureFactorAt
                    framework.projectedStructureFactor
                      framework.fillingFactor framework.electronSystem
                        framework.longWavelengthRegime

def LongWavelengthGapCalculation
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedProjectedVariationalBound →
    framework.QualifiedGapConditionResult

def EstablishedQualifiedGapCondition
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedProjectedVariationalBound ∧
    framework.QualifiedGapConditionResult

def MagnetoRotonDispersionResult
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.laughlinGroundStateModelAdoptedAt
      framework.groundState framework.fillingFactor
        framework.electronSystem framework.rotonRegime ∧
    framework.monteCarloAndMHNCStructureFactorsCalculatedAt
        framework.staticStructureFactor framework.groundState
          framework.electronSystem framework.rotonRegime ∧
      framework.projectedStructureFactorDerivedAt
          framework.projectedStructureFactor framework.staticStructureFactor
            framework.electronSystem framework.rotonRegime ∧
        framework.coulombProjectedOscillatorStrengthEvaluatedAt
            framework.projectedOscillatorStrength
              framework.coulombInteraction
                framework.projectedStructureFactor framework.electronSystem
                  framework.rotonRegime ∧
          framework.finiteDirectGapCalculatedWithinSMAAt
              framework.directGap framework.electronSystem
                framework.rotonRegime ∧
            framework.deepFiniteMomentumMagnetoRotonMinimumCalculatedAt
                framework.magnetoRotonMinimum framework.selectedMomentum
                  framework.electronSystem framework.rotonRegime ∧
              framework.rotonMinimumTracksStructureFactorPeakAt
                  framework.magnetoRotonMinimum
                    framework.projectedStructureFactor
                      framework.electronSystem framework.rotonRegime ∧
                framework.finiteSystemDiagonalizationComparedAt
                    framework.magnetoRotonMinimum framework.electronSystem
                      framework.rotonRegime ∧
                  framework.rotonModeAbsorbsAboutNinetyEightPercentStrengthAt
                      framework.projectedDensityMode
                        framework.electronSystem framework.rotonRegime ∧
                    framework.directGapDiscrepancyAboutTwentyPercentAt
                      framework.directGap framework.electronSystem
                        framework.rotonRegime ∧
                      framework.SourceNumericalOscillatorStrengthConcentrationAt

def StructureFactorNumericalCalculation
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedQualifiedGapCondition →
    framework.MagnetoRotonDispersionResult

def EstablishedMagnetoRotonDispersion
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedQualifiedGapCondition ∧
    framework.MagnetoRotonDispersionResult

theorem established_dispersion_retains_source_oscillator_strength_concentration
    (framework : MagnetoRotonFramework T)
    (dispersion : framework.EstablishedMagnetoRotonDispersion) :
    framework.SourceNumericalOscillatorStrengthConcentrationAt := by
  rcases dispersion.2 with
    ⟨_, _, _, _, _, _, _, _, _, _, concentration⟩
  exact concentration

theorem established_dispersion_does_not_claim_single_mode_saturation
    (framework : MagnetoRotonFramework T)
    (dispersion : framework.EstablishedMagnetoRotonDispersion) :
    ¬framework.sourceSpectralReadout.SingleModeOscillatorStrengthSaturationAt :=
  (framework.established_dispersion_retains_source_oscillator_strength_concentration
    dispersion).2.2

def AccuracyAndCrystalInterpretationResult
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.lowestLandauLevelCurrentAutomaticallyDivergenceFreeAt
      framework.projectedTrial framework.electronSystem
        framework.rotonRegime ∧
    framework.projectedSlowDriftCurrentRecoveredAt
        framework.projectedTrial framework.electronSystem
          framework.rotonRegime ∧
      framework.automaticContinuityExplainsSMAAccuracyAt
          framework.projectedTrial framework.electronSystem
            framework.rotonRegime ∧
        framework.magnetoRotonMinimumInterpretedAsCrystalPrecursorAt
            framework.magnetoRotonMinimum framework.fillingFactor
              framework.electronSystem framework.rotonRegime ∧
          framework.wignerTransitionWeaklyFirstOrderInMeanFieldAt
              framework.electronSystem framework.rotonRegime ∧
            ¬framework.rotonSofteningAloneProvesTransitionPointAt
                framework.magnetoRotonMinimum framework.electronSystem
                  framework.rotonRegime ∧
              framework.twoRotonStateMayLieBelowZeroMomentumSingleModeAt
                framework.twoRotonState framework.directGap
                  framework.electronSystem framework.rotonRegime

def BackflowAndInterpretationCalculation
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedMagnetoRotonDispersion →
    framework.AccuracyAndCrystalInterpretationResult

def EstablishedAccuracyAndCrystalInterpretation
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedMagnetoRotonDispersion ∧
    framework.AccuracyAndCrystalInterpretationResult

def LargeWaveVectorScopeResult
    (framework : MagnetoRotonFramework T) : Prop :=
  ¬framework.smaVariationalBoundAccurateAtLargeWaveVectorAt
      framework.trialEnergy framework.electronSystem
        framework.largeWaveVectorRegime ∧
    framework.densityRatioRemainsExactFirstMomentAtLargeWaveVectorAt
        framework.largeWaveVectorFirstMoment framework.electronSystem
          framework.largeWaveVectorRegime ∧
      framework.largeWaveVectorFirstMomentCalculatedFromCohesiveEnergyAt
          framework.largeWaveVectorFirstMoment framework.electronSystem
            framework.largeWaveVectorRegime ∧
        framework.densityWaveCrossesToQuasiparticleExcitonAt
            framework.projectedTrial framework.quasiparticleExciton
              framework.electronSystem framework.largeWaveVectorRegime ∧
          framework.crossoverWaveVectorAssumedAtRotonMinimumAt
              framework.selectedMomentum framework.electronSystem
                framework.largeWaveVectorRegime ∧
            framework.quasiparticleExcitonEnergyEstimatedAt
              framework.quasiparticleExcitonEnergy
                framework.quasiparticleExciton framework.electronSystem
                  framework.largeWaveVectorRegime

def LargeWaveVectorCalculation
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedAccuracyAndCrystalInterpretation →
    framework.LargeWaveVectorScopeResult

def EstablishedLargeWaveVectorScope
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedAccuracyAndCrystalInterpretation ∧
    framework.LargeWaveVectorScopeResult

def ExperimentalScopeResult
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.finiteThicknessInteractionCalculatedAt
      framework.finiteThickness framework.coulombInteraction
        framework.electronSystem framework.finiteThicknessRegime ∧
    framework.finiteThicknessReducesCollectiveGapAt
        framework.finiteThickness framework.directGap
          framework.electronSystem framework.finiteThicknessRegime ∧
      ¬framework.disorderGapDiscrepancyExplainedCompletelyAt
          framework.disorderModel framework.directGap
            framework.electronSystem framework.disorderRegime ∧
        framework.wignerGlassPreemptionProposedAt
          framework.disorderModel framework.electronSystem
            framework.disorderRegime

def FiniteThicknessAndDisorderCalculation
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedLargeWaveVectorScope →
    framework.ExperimentalScopeResult

def EstablishedExperimentalScope
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedLargeWaveVectorScope ∧
    framework.ExperimentalScopeResult

def ResponsePredictionsResult
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.smaDynamicStructureFactorCalculatedAt
      framework.projectedStructureFactor framework.trialEnergy
        framework.electronSystem framework.responseRegime ∧
    framework.staticSusceptibilityCalculatedAt
        framework.susceptibility framework.projectedStructureFactor
          framework.trialEnergy framework.electronSystem
            framework.responseRegime ∧
      framework.susceptibilityPeaksAtMagnetoRotonWaveVectorAt
          framework.susceptibility framework.selectedMomentum
            framework.electronSystem framework.responseRegime ∧
        framework.impurityChargeOscillationCalculatedAt
            framework.impurityChargeResponse framework.susceptibility
              framework.electronSystem framework.responseRegime ∧
          framework.impurityRelaxationEnergyAgreesWithNumericsAt
              framework.impurityChargeResponse framework.electronSystem
                framework.responseRegime ∧
            ¬framework.acConductivityCalculationCompletedInPaperAt
              framework.susceptibility framework.electronSystem
                framework.responseRegime

def LinearResponseCalculation
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedMagnetoRotonDispersion →
    framework.ResponsePredictionsResult

def EstablishedResponsePredictions
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedMagnetoRotonDispersion ∧
    framework.ResponsePredictionsResult

def CompleteScopedResult
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.EstablishedProjectedVariationalBound ∧
    framework.EstablishedQualifiedGapCondition ∧
      framework.EstablishedMagnetoRotonDispersion ∧
        framework.EstablishedAccuracyAndCrystalInterpretation ∧
          framework.EstablishedLargeWaveVectorScope ∧
            framework.EstablishedExperimentalScope ∧
              framework.EstablishedResponsePredictions

def toMomentumResolvedVariationalBoundContext
    (framework : MagnetoRotonFramework T) :
    MomentumResolvedVariationalBoundContext
      T.Description T.ElectronSystem T.State T.Momentum T.Mode
        T.StructureFactor T.OscillatorStrength T.Energy T.Regime where
  selectedDescription := framework.description
  selectedSystem := framework.electronSystem
  selectedGroundState := framework.groundState
  selectedMomentum := framework.selectedMomentum
  selectedDensityMode := framework.projectedDensityMode
  selectedTrialState := framework.projectedTrial
  selectedNormWeight := framework.projectedStructureFactor
  selectedEnergyNumerator := framework.projectedOscillatorStrength
  selectedTrialEnergy := framework.trialEnergy
  selectedLowestSectorEnergy := framework.lowestSectorEnergy
  selectedRegime := framework.collectiveRegime
  descriptionValidAt := framework.descriptionValidAt
  descriptionModelsSystemAt := framework.descriptionModelsElectronSystemAt
  groundStateSelectedAt := framework.groundStateSelectedAt
  nonzeroMomentumSelectedAt := framework.nonzeroMomentumSelectedAt
  densityModeSelectedAt :=
    fun mode momentum system regime =>
      framework.projectedDensityModeSelectedAt
        mode framework.projectedDensityOperator momentum system regime
  trialStateConstructedByDensityModeAt :=
    framework.projectedTrialConstructedAt
  trialStateNonzeroAt := framework.projectedTrialNonzeroAt
  trialStateNormalizedAt := framework.projectedTrialNormalizedAt
  trialStateOrthogonalToGroundStateAt :=
    framework.projectedTrialOrthogonalToGroundStateAt
  trialStateCarriesMomentumAt := framework.projectedTrialCarriesMomentumAt
  trialStateAdmissibleInMomentumSectorAt :=
    framework.projectedTrialAdmissibleInIntraLevelMomentumSectorAt
  trialNormWeightCalculatedAt :=
    framework.projectedTrialNormCalculatedFromStructureFactorAt
  trialNormWeightNonzeroAt := framework.projectedTrialNormWeightNonzeroAt
  energyNumeratorCalculatedAt :=
    fun numerator _trial ground system regime =>
      framework.projectedOscillatorStrengthDoubleCommutatorCalculatedAt
        numerator framework.projectedDensityOperator
          framework.projectedHamiltonian ground system regime
  trialEnergyExpectationIsNumeratorOverNormAt :=
    fun energy numerator normWeight trial ground system regime =>
      framework.projectedEnergyRatioCalculatedAt
        energy numerator normWeight trial ground system regime
  lowestExcitationEnergySelectedAt :=
    framework.lowestIntraLevelExcitationEnergySelectedAt
  trialEnergyUpperBoundsLowestExcitationAt :=
    framework.trialEnergyUpperBoundsLowestIntraLevelExcitationAt
  trialEnergyEqualsLowestExcitationAt :=
    framework.trialEnergyEqualsLowestIntraLevelExcitationAt
  singleModeSaturatesSelectedResponseAt :=
    framework.singleModeSaturatesIntraLevelOscillatorStrengthAt

def ProjectedVariationalGroundStateMomentumSetup
    (framework : MagnetoRotonFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.collectiveRegime ∧
    framework.descriptionModelsElectronSystemAt
        framework.description framework.electronSystem
          framework.collectiveRegime ∧
      framework.groundStateSelectedAt
          framework.groundState framework.electronSystem
            framework.collectiveRegime ∧
        framework.nonzeroMomentumSelectedAt
            framework.selectedMomentum framework.electronSystem
              framework.collectiveRegime ∧
          framework.projectedDensityModeSelectedAt
            framework.projectedDensityMode framework.projectedDensityOperator
              framework.selectedMomentum framework.electronSystem
                framework.collectiveRegime

def sharedVariationalModel
    (framework : MagnetoRotonFramework T) :
    MomentumResolvedVariationalModel
      T.Description T.ElectronSystem T.State T.Momentum T.Mode
        T.StructureFactor T.OscillatorStrength T.Energy T.Regime :=
  framework.toMomentumResolvedVariationalBoundContext.selectedModel

theorem momentum_resolved_variational_model_retains_paper_semantics
    (framework : MagnetoRotonFramework T) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.SelectedMomentumResolvedVariationalSemanticsAt
        framework.sharedVariationalModel :=
  rfl

theorem paper_inputs_make_shared_ground_state_momentum_setup
    (framework : MagnetoRotonFramework T)
    (setup : framework.ProjectedVariationalGroundStateMomentumSetup) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.GroundStateMomentumSetupAt framework.sharedVariationalModel :=
  ⟨rfl, setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
    setup.2.2.2.2⟩

def toMomentumResolvedVariationalInterpretation
    (framework : MagnetoRotonFramework T) :
    MomentumResolvedVariationalInterpretation
      GMPTheory GMPWorld T.Description T.ElectronSystem T.State
        T.Momentum T.Mode T.StructureFactor T.OscillatorStrength
          T.Energy T.Regime where
  theoryUsesMomentumResolvedVariationalModel :=
    framework.theoryUsesSharedVariationalModelAt
  momentumResolvedVariationalModelRepresentsWorld :=
    framework.sharedVariationalModelRepresentsWorldAt
  theoryClaim := framework.theoryAcceptsSharedClaimAt
  physicalClaim := framework.worldRealizesSharedClaimAt

theorem unprojected_density_mode_establishes_projection_diagnosis
    (framework : MagnetoRotonFramework T)
    (setup : framework.FractionalHallSetup)
    (diagnosis : framework.UnprojectedSMADiagnosis) :
    framework.EstablishedUnprojectedSMADiagnosis :=
  ⟨setup, diagnosis setup⟩

theorem lowest_landau_level_projection_establishes_projected_trial
    (framework : MagnetoRotonFramework T)
    (unprojected : framework.EstablishedUnprojectedSMADiagnosis)
    (construction : framework.ProjectedSingleModeConstruction)
    (printedAlgebra :
      framework.PrintedEquationFourThirteenProjectedDensityAlgebra) :
    framework.EstablishedProjectedSingleModeConstruction := by
  rcases construction unprojected with
    ⟨projection, modeSelected, trialConstructed, trialNonzero,
      trialNormalized, trialOrthogonal, carriesMomentum, admissible,
      kineticQuenched, projectedHamiltonian, closedAlgebra,
      _calculatedAlgebra⟩
  exact
    ⟨unprojected, projection, modeSelected, trialConstructed, trialNonzero,
      trialNormalized, trialOrthogonal, carriesMomentum, admissible,
      kineticQuenched, projectedHamiltonian, closedAlgebra, printedAlgebra⟩

theorem projection_and_energy_calculation_establish_variational_bound
    (framework : MagnetoRotonFramework T)
    (projected : framework.EstablishedProjectedSingleModeConstruction)
    (energy : framework.ProjectedEnergyCalculation)
    (printedRatio :
      framework.PrintedEquationFourNineteenProjectedEnergyRatio) :
    framework.EstablishedProjectedVariationalBound := by
  rcases energy projected with
    ⟨normCalculated, normNonzero, numeratorCalculated, energyRatio,
      _calculatedRatio, lowestSelected, upperBound⟩
  exact
    ⟨projected, normCalculated, normNonzero, numeratorCalculated,
      energyRatio, printedRatio, lowestSelected, upperBound⟩

/-- The ordered source inputs make the projected shared route applicable. -/
theorem gmp_source_inputs_make_shared_variational_route_applicable
    (framework : MagnetoRotonFramework T)
    (setup : framework.FractionalHallSetup)
    (diagnosis : framework.UnprojectedSMADiagnosis)
    (construction : framework.ProjectedSingleModeConstruction)
    (energy : framework.ProjectedEnergyCalculation) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.MomentumResolvedVariationalRouteApplicableAt
        framework.sharedVariationalModel := by
  have unprojectedResult : framework.UnprojectedSMAResult := diagnosis setup
  have unprojected : framework.EstablishedUnprojectedSMADiagnosis :=
    ⟨setup, unprojectedResult⟩
  have constructionResult : framework.ProjectedSingleModeResult :=
    construction unprojected
  have projected : framework.EstablishedProjectedSingleModeConstruction :=
    ⟨unprojected, constructionResult⟩
  have energyResult : framework.ProjectedEnergyResult := energy projected
  rcases setup with
    ⟨valid, models, _filling, _highField, _correlations, ground,
      _homogeneous, nonzeroMomentum, _unprojectedMode⟩
  rcases constructionResult with
    ⟨_projection, modeSelected, constructed, nonzero, normalized,
      orthogonal, carriesMomentum, admissible, _quenched,
        _projectedHamiltonian, _closedAlgebra, _printedAlgebra⟩
  have setupShared :
      framework.toMomentumResolvedVariationalBoundContext
        |>.GroundStateMomentumSetupAt framework.sharedVariationalModel := by
    exact
      framework.paper_inputs_make_shared_ground_state_momentum_setup
        ⟨valid, models, ground, nonzeroMomentum, modeSelected⟩
  have constructionShared :
      framework.toMomentumResolvedVariationalBoundContext
        |>.DensityModeTrialCalculationAt framework.sharedVariationalModel := by
    intro _
    exact
      ⟨constructed, nonzero, normalized, orthogonal, carriesMomentum,
        admissible⟩
  rcases energyResult with
    ⟨normCalculated, normNonzero, numeratorCalculated, energyRatio,
      _printedRatio, lowestSelected, upperBound⟩
  have normShared :
      framework.toMomentumResolvedVariationalBoundContext
        |>.TrialNormWeightCalculationAt
          framework.sharedVariationalModel := by
    intro _ _
    exact ⟨normCalculated, normNonzero⟩
  have numeratorShared :
      framework.toMomentumResolvedVariationalBoundContext
        |>.EnergyNumeratorCalculationAt
          framework.sharedVariationalModel := by
    intro _ _
    exact numeratorCalculated
  have quotientShared :
      framework.toMomentumResolvedVariationalBoundContext
        |>.TrialEnergyQuotientCalculationAt
          framework.sharedVariationalModel := by
    intro _ _ _ _ _
    exact energyRatio
  have comparisonShared :
      framework.toMomentumResolvedVariationalBoundContext
        |>.VariationalComparisonAt framework.sharedVariationalModel := by
    intro _ _ _ _
    exact upperBound
  let shared := framework.toMomentumResolvedVariationalBoundContext
  have applicable :
      shared.MomentumResolvedVariationalRouteApplicableAt
        framework.sharedVariationalModel :=
    shared.setup_and_calculations_make_variational_route_applicable
      framework.momentum_resolved_variational_model_retains_paper_semantics
        setupShared constructionShared normShared numeratorShared
          quotientShared lowestSelected comparisonShared
  exact applicable

/-!
The source relation preserves the reason for projection as well as the
projected calculation: diagnose the unprojected cyclotron-dominated state,
construct the lowest-Landau-level density mode, calculate its projected
structure-factor norm and oscillator-strength numerator, and compare the
quotient with the lowest intra-level energy at the same momentum.
-/
def gmpMomentumResolvedVariationalDerivationObtains
    (framework : MagnetoRotonFramework T) :
    GMPMomentumResolvedVariationalDerivation -> Prop
  | .lowestLandauLevelProjectedDensityModeOscillatorStrength =>
      framework.FractionalHallSetup ∧
        framework.UnprojectedSMADiagnosis ∧
          framework.ProjectedSingleModeConstruction ∧
            framework.ProjectedEnergyCalculation

/--
Girvin-MacDonald-Platzman 1986, pp. 2482, 2484-2485, Eqs. (2.13), (3.5),
and (4.19): the source route first diagnoses the unprojected density state,
then constructs the lowest-Landau-level projected trial, and only then
calculates the projected quotient and variational bound. This theorem executes
that order directly and reaches structural explanation without accepting a
terminal projected-bound bundle or a shared established endpoint.
-/
theorem gmp_source_inputs_realize_structural_sector_bound_explanation
    (framework : MagnetoRotonFramework T)
    (setup : framework.FractionalHallSetup)
    (diagnosis : framework.UnprojectedSMADiagnosis)
    (construction : framework.ProjectedSingleModeConstruction)
    (energy : framework.ProjectedEnergyCalculation) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.DirectStructuralMomentumSectorEnergyUpperBoundExplanationAt
        framework.sharedVariationalModel :=
  framework.toMomentumResolvedVariationalBoundContext
    |>.applicable_route_realizes_structural_momentum_sector_energy_upper_bound
      (framework.gmp_source_inputs_make_shared_variational_route_applicable
        setup diagnosis construction energy)

/--
The ordered raw inputs realize the source-sensitive explanation carrying
GMP's lowest-Landau-level projected density-mode derivation identity.
-/
theorem
    lowest_landau_level_projected_density_mode_realizes_source_structural_sector_bound_explanation
    (framework : MagnetoRotonFramework T)
    (setup : framework.FractionalHallSetup)
    (diagnosis : framework.UnprojectedSMADiagnosis)
    (construction : framework.ProjectedSingleModeConstruction)
    (energy : framework.ProjectedEnergyCalculation) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.DirectSourceStructuralMomentumSectorEnergyUpperBoundExplanationAt
        framework.sharedVariationalModel
          .lowestLandauLevelProjectedDensityModeOscillatorStrength
            framework.gmpMomentumResolvedVariationalDerivationObtains :=
  framework.toMomentumResolvedVariationalBoundContext
    |>.source_derivation_and_applicable_route_realize_source_structural_momentum_sector_energy_upper_bound_explanation
      .lowestLandauLevelProjectedDensityModeOscillatorStrength
        framework.gmpMomentumResolvedVariationalDerivationObtains
          ⟨setup, diagnosis, construction, energy⟩
          (framework.gmp_source_inputs_make_shared_variational_route_applicable
            setup diagnosis construction energy)

/-
The shared adapter consumes the terminal projected variational result. It
recovers the complete setup, projected trial, norm, numerator, quotient, and
upper bound without accepting or replaying any paper-local calculation
contract.
-/

theorem projected_sma_realizes_shared_momentum_bound
    (framework : MagnetoRotonFramework T)
    (bound : framework.EstablishedProjectedVariationalBound) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.EstablishedMomentumResolvedVariationalBoundAt
        framework.sharedVariationalModel := by
  rcases bound with ⟨projected, energyResult⟩
  rcases projected with ⟨unprojected, constructionResult⟩
  rcases unprojected with ⟨setup, _unprojectedResult⟩
  rcases setup with
    ⟨valid, models, _, _, _, ground, _, nonzeroMomentum, _⟩
  rcases constructionResult with
    ⟨_, modeSelected, constructed, nonzero, normalized, orthogonal,
      carriesMomentum, admissible, _⟩
  have setupShared :
      framework.toMomentumResolvedVariationalBoundContext
        |>.GroundStateMomentumSetupAt framework.sharedVariationalModel := by
    exact
      framework.paper_inputs_make_shared_ground_state_momentum_setup
        ⟨valid, models, ground, nonzeroMomentum, modeSelected⟩
  have constructionShared :
      framework.toMomentumResolvedVariationalBoundContext
        |>.DensityModeTrialCalculationAt framework.sharedVariationalModel := by
    intro _
    exact
      ⟨constructed, nonzero, normalized, orthogonal, carriesMomentum,
        admissible⟩
  rcases energyResult with
    ⟨normCalculated, normNonzero, numeratorCalculated, energyRatio,
      _printedRatio, lowestSelected, upperBound⟩
  have normShared :
      framework.toMomentumResolvedVariationalBoundContext
        |>.TrialNormWeightCalculationAt
          framework.sharedVariationalModel := by
    intro _ _
    exact ⟨normCalculated, normNonzero⟩
  have numeratorShared :
      framework.toMomentumResolvedVariationalBoundContext
        |>.EnergyNumeratorCalculationAt
          framework.sharedVariationalModel := by
    intro _ _
    exact numeratorCalculated
  have quotientShared :
      framework.toMomentumResolvedVariationalBoundContext
        |>.TrialEnergyQuotientCalculationAt
          framework.sharedVariationalModel := by
    intro _ _ _ _ _
    exact energyRatio
  have comparisonShared :
      framework.toMomentumResolvedVariationalBoundContext
        |>.VariationalComparisonAt framework.sharedVariationalModel := by
    intro _ _ _ _
    exact upperBound
  let shared := framework.toMomentumResolvedVariationalBoundContext
  have applicable :
      shared.MomentumResolvedVariationalRouteApplicableAt
        framework.sharedVariationalModel :=
    shared.setup_and_calculations_make_variational_route_applicable
      framework.momentum_resolved_variational_model_retains_paper_semantics
        setupShared constructionShared normShared numeratorShared
          quotientShared lowestSelected comparisonShared
  exact
    shared.applicable_route_establishes_momentum_resolved_variational_bound
      applicable

/--
Girvin-MacDonald-Platzman 1986, pp. 2482, 2484-2485: Eq. (2.13) states the
momentum-resolved variational upper bound, Eq. (3.5) constructs the projected
density-mode trial state, and Eq. (4.19) gives its projected quotient. Gap
saturation and exact lowest-state identification are not inferred.
-/
theorem projected_sma_exhibits_nonvacuous_shared_momentum_bound
    (framework : MagnetoRotonFramework T)
    (bound : framework.EstablishedProjectedVariationalBound) :
    framework.sharedVariationalModel
      |>.NonvacuousMomentumResolvedVariationalBoundAt :=
  framework.toMomentumResolvedVariationalBoundContext
    |>.established_bound_exhibits_nonvacuous_momentum_resolved_route
      (framework.projected_sma_realizes_shared_momentum_bound
        bound)

/--
GMP's projected density-mode construction and energy quotient realize the
structural explanation of the selected momentum-sector upper bound. The
result still supplies neither single-mode saturation nor exact spectral
identification.
-/
theorem projected_sma_realizes_structural_sector_bound_explanation
    (framework : MagnetoRotonFramework T)
    (bound : framework.EstablishedProjectedVariationalBound) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.DirectStructuralMomentumSectorEnergyUpperBoundExplanationAt
        framework.sharedVariationalModel :=
  framework.toMomentumResolvedVariationalBoundContext
    |>.established_bound_realizes_structural_momentum_sector_energy_upper_bound
      (framework.projected_sma_realizes_shared_momentum_bound bound)

theorem projected_bound_and_small_momentum_calculation_establish_gap_condition
    (framework : MagnetoRotonFramework T)
    (bound : framework.EstablishedProjectedVariationalBound)
    (calculation : framework.LongWavelengthGapCalculation) :
    framework.EstablishedQualifiedGapCondition :=
  ⟨bound, calculation bound⟩

theorem structure_factor_calculation_establishes_magneto_roton_dispersion
    (framework : MagnetoRotonFramework T)
    (gap : framework.EstablishedQualifiedGapCondition)
    (calculation : framework.StructureFactorNumericalCalculation) :
    framework.EstablishedMagnetoRotonDispersion :=
  ⟨gap, calculation gap⟩

theorem continuity_and_comparison_establish_accuracy_and_crystal_interpretation
    (framework : MagnetoRotonFramework T)
    (dispersion : framework.EstablishedMagnetoRotonDispersion)
    (calculation : framework.BackflowAndInterpretationCalculation) :
    framework.EstablishedAccuracyAndCrystalInterpretation :=
  ⟨dispersion, calculation dispersion⟩

theorem large_wave_vector_calculation_establishes_scope
    (framework : MagnetoRotonFramework T)
    (accuracy : framework.EstablishedAccuracyAndCrystalInterpretation)
    (calculation : framework.LargeWaveVectorCalculation) :
    framework.EstablishedLargeWaveVectorScope :=
  ⟨accuracy, calculation accuracy⟩

theorem thickness_and_disorder_establish_experimental_scope
    (framework : MagnetoRotonFramework T)
    (largeMomentum : framework.EstablishedLargeWaveVectorScope)
    (calculation : framework.FiniteThicknessAndDisorderCalculation) :
    framework.EstablishedExperimentalScope :=
  ⟨largeMomentum, calculation largeMomentum⟩

theorem sma_response_calculation_establishes_response_predictions
    (framework : MagnetoRotonFramework T)
    (dispersion : framework.EstablishedMagnetoRotonDispersion)
    (calculation : framework.LinearResponseCalculation) :
    framework.EstablishedResponsePredictions :=
  ⟨dispersion, calculation dispersion⟩

namespace Countermodels

/-!
Each source-facing calculation can hold vacuously when its selected setup or
certified predecessor is absent. The direct projected bound and all later
physics therefore require the calculated outputs, not implication truth.
-/

structure ReducedMagnetoRotonRouteModel where
  fillingNumeratorValue : Nat
  fillingDenominatorValue : Nat
  magneticLengthValue : Real
  momentumMagnitudeValue : Real
  cyclotronEnergyValue : Real
  intraLandauTargetEnergyValue : Real
  projectedStructureFactorValue : Real
  projectedOscillatorStrengthValue : Real
  projectedTrialEnergyValue : Real
  lowestIntraLandauEnergyValue : Real
  structureFactorPowerValue : Nat
  oscillatorStrengthPowerValue : Nat
  longWavelengthGapValue : Real
  rotonWaveNumberValue : Real
  rotonGapValue : Real
  absorbedOscillatorStrengthFractionValue : Real
  directGapRelativeErrorValue : Real
  projectedCurrentDivergenceValue : Real
  crystalWaveNumberValue : Real
  largeWaveVectorValue : Real
  largeWaveVectorErrorValue : Real
  finiteThicknessValue : Real
  disorderGapResidualValue : Real
  susceptibilityPeakValue : Real

def HasFractionalHallSetupAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  0 < model.fillingNumeratorValue ∧
    model.fillingNumeratorValue < model.fillingDenominatorValue ∧
      1 < model.fillingDenominatorValue ∧
        0 < model.magneticLengthValue ∧
          0 < model.momentumMagnitudeValue

def HasUnprojectedSMAResultAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  0 < model.cyclotronEnergyValue ∧
    model.intraLandauTargetEnergyValue < model.cyclotronEnergyValue

def UnprojectedSMADiagnosisAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasFractionalHallSetupAt model → HasUnprojectedSMAResultAt model

def HasEstablishedUnprojectedSMADiagnosisAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasFractionalHallSetupAt model ∧ HasUnprojectedSMAResultAt model

def HasProjectedSingleModeResultAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  0 < model.projectedStructureFactorValue

def ProjectedSingleModeConstructionAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedUnprojectedSMADiagnosisAt model →
    HasProjectedSingleModeResultAt model

def HasEstablishedProjectedSingleModeConstructionAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedUnprojectedSMADiagnosisAt model ∧
    HasProjectedSingleModeResultAt model

def HasProjectedEnergyResultAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  0 < model.projectedStructureFactorValue ∧
    model.projectedTrialEnergyValue =
      model.projectedOscillatorStrengthValue /
        model.projectedStructureFactorValue ∧
      model.lowestIntraLandauEnergyValue ≤ model.projectedTrialEnergyValue

def ProjectedEnergyCalculationAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedProjectedSingleModeConstructionAt model →
    HasProjectedEnergyResultAt model

def HasEstablishedProjectedVariationalBoundAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedProjectedSingleModeConstructionAt model ∧
    HasProjectedEnergyResultAt model

def HasQualifiedGapConditionResultAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  model.structureFactorPowerValue = 4 ∧
    model.oscillatorStrengthPowerValue = 4 ∧
      0 < model.longWavelengthGapValue

def LongWavelengthGapCalculationAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedProjectedVariationalBoundAt model →
    HasQualifiedGapConditionResultAt model

def HasEstablishedQualifiedGapConditionAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedProjectedVariationalBoundAt model ∧
    HasQualifiedGapConditionResultAt model

def HasMagnetoRotonDispersionResultAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  0 < model.rotonWaveNumberValue ∧
    0 < model.rotonGapValue ∧
      0 < model.absorbedOscillatorStrengthFractionValue ∧
        98 / 100 ≤ model.absorbedOscillatorStrengthFractionValue ∧
          model.absorbedOscillatorStrengthFractionValue ≤ 1 ∧
            0 < model.directGapRelativeErrorValue

def StructureFactorNumericalCalculationAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedQualifiedGapConditionAt model →
    HasMagnetoRotonDispersionResultAt model

def HasEstablishedMagnetoRotonDispersionAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedQualifiedGapConditionAt model ∧
    HasMagnetoRotonDispersionResultAt model

def HasAccuracyAndCrystalInterpretationResultAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  model.projectedCurrentDivergenceValue = 0 ∧
    0 < model.crystalWaveNumberValue

def BackflowAndInterpretationCalculationAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedMagnetoRotonDispersionAt model →
    HasAccuracyAndCrystalInterpretationResultAt model

def HasEstablishedAccuracyAndCrystalInterpretationAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedMagnetoRotonDispersionAt model ∧
    HasAccuracyAndCrystalInterpretationResultAt model

def HasLargeWaveVectorScopeResultAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  0 < model.largeWaveVectorValue ∧
    0 < model.largeWaveVectorErrorValue

def LargeWaveVectorCalculationAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedAccuracyAndCrystalInterpretationAt model →
    HasLargeWaveVectorScopeResultAt model

def HasEstablishedLargeWaveVectorScopeAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedAccuracyAndCrystalInterpretationAt model ∧
    HasLargeWaveVectorScopeResultAt model

def HasExperimentalScopeResultAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  0 < model.finiteThicknessValue ∧
    0 < model.disorderGapResidualValue

def FiniteThicknessAndDisorderCalculationAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedLargeWaveVectorScopeAt model →
    HasExperimentalScopeResultAt model

def HasEstablishedExperimentalScopeAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedLargeWaveVectorScopeAt model ∧
    HasExperimentalScopeResultAt model

def HasResponsePredictionsResultAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  0 < model.susceptibilityPeakValue

def LinearResponseCalculationAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedMagnetoRotonDispersionAt model →
    HasResponsePredictionsResultAt model

def HasEstablishedResponsePredictionsAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedMagnetoRotonDispersionAt model ∧
    HasResponsePredictionsResultAt model

def HasCompleteScopedResultAt
    (model : ReducedMagnetoRotonRouteModel) : Prop :=
  HasEstablishedProjectedVariationalBoundAt model ∧
    HasEstablishedQualifiedGapConditionAt model ∧
      HasEstablishedMagnetoRotonDispersionAt model ∧
        HasEstablishedAccuracyAndCrystalInterpretationAt model ∧
          HasEstablishedLargeWaveVectorScopeAt model ∧
            HasEstablishedExperimentalScopeAt model ∧
              HasEstablishedResponsePredictionsAt model

def missingMagnetoRotonRoute : ReducedMagnetoRotonRouteModel where
  fillingNumeratorValue := 0
  fillingDenominatorValue := 1
  magneticLengthValue := 0
  momentumMagnitudeValue := 0
  cyclotronEnergyValue := 0
  intraLandauTargetEnergyValue := 1
  projectedStructureFactorValue := 0
  projectedOscillatorStrengthValue := 0
  projectedTrialEnergyValue := 1
  lowestIntraLandauEnergyValue := 0
  structureFactorPowerValue := 2
  oscillatorStrengthPowerValue := 2
  longWavelengthGapValue := 0
  rotonWaveNumberValue := 0
  rotonGapValue := 0
  absorbedOscillatorStrengthFractionValue := 0
  directGapRelativeErrorValue := 0
  projectedCurrentDivergenceValue := 1
  crystalWaveNumberValue := 0
  largeWaveVectorValue := 0
  largeWaveVectorErrorValue := 0
  finiteThicknessValue := 0
  disorderGapResidualValue := 0
  susceptibilityPeakValue := 0

theorem vacuous_gmp_calculations_do_not_establish_the_physics :
    UnprojectedSMADiagnosisAt missingMagnetoRotonRoute ∧
      ProjectedSingleModeConstructionAt missingMagnetoRotonRoute ∧
        ProjectedEnergyCalculationAt missingMagnetoRotonRoute ∧
          LongWavelengthGapCalculationAt missingMagnetoRotonRoute ∧
            StructureFactorNumericalCalculationAt missingMagnetoRotonRoute ∧
              BackflowAndInterpretationCalculationAt
                  missingMagnetoRotonRoute ∧
                LargeWaveVectorCalculationAt missingMagnetoRotonRoute ∧
                  FiniteThicknessAndDisorderCalculationAt
                      missingMagnetoRotonRoute ∧
                    LinearResponseCalculationAt missingMagnetoRotonRoute ∧
                      ¬HasFractionalHallSetupAt missingMagnetoRotonRoute ∧
                        ¬HasUnprojectedSMAResultAt
                            missingMagnetoRotonRoute ∧
                          ¬HasProjectedSingleModeResultAt
                              missingMagnetoRotonRoute ∧
                            ¬HasProjectedEnergyResultAt
                                missingMagnetoRotonRoute ∧
                              ¬HasQualifiedGapConditionResultAt
                                  missingMagnetoRotonRoute ∧
                                ¬HasMagnetoRotonDispersionResultAt
                                    missingMagnetoRotonRoute ∧
                                  ¬HasAccuracyAndCrystalInterpretationResultAt
                                      missingMagnetoRotonRoute ∧
                                    ¬HasLargeWaveVectorScopeResultAt
                                        missingMagnetoRotonRoute ∧
                                      ¬HasExperimentalScopeResultAt
                                          missingMagnetoRotonRoute ∧
                                        ¬HasResponsePredictionsResultAt
                                            missingMagnetoRotonRoute ∧
                                          ¬HasEstablishedProjectedVariationalBoundAt
                                              missingMagnetoRotonRoute ∧
                                            ¬HasEstablishedMagnetoRotonDispersionAt
                                                missingMagnetoRotonRoute ∧
                                              ¬HasEstablishedExperimentalScopeAt
                                                  missingMagnetoRotonRoute ∧
                                                ¬HasEstablishedResponsePredictionsAt
                                                    missingMagnetoRotonRoute ∧
                                                  ¬HasCompleteScopedResultAt
                                                      missingMagnetoRotonRoute := by
  norm_num [UnprojectedSMADiagnosisAt,
    ProjectedSingleModeConstructionAt, ProjectedEnergyCalculationAt,
    LongWavelengthGapCalculationAt,
    StructureFactorNumericalCalculationAt,
    BackflowAndInterpretationCalculationAt, LargeWaveVectorCalculationAt,
    FiniteThicknessAndDisorderCalculationAt, LinearResponseCalculationAt,
    HasFractionalHallSetupAt, HasUnprojectedSMAResultAt,
    HasEstablishedUnprojectedSMADiagnosisAt,
    HasProjectedSingleModeResultAt,
    HasEstablishedProjectedSingleModeConstructionAt,
    HasProjectedEnergyResultAt,
    HasEstablishedProjectedVariationalBoundAt,
    HasQualifiedGapConditionResultAt,
    HasEstablishedQualifiedGapConditionAt,
    HasMagnetoRotonDispersionResultAt,
    HasEstablishedMagnetoRotonDispersionAt,
    HasAccuracyAndCrystalInterpretationResultAt,
    HasEstablishedAccuracyAndCrystalInterpretationAt,
    HasLargeWaveVectorScopeResultAt,
    HasEstablishedLargeWaveVectorScopeAt,
    HasExperimentalScopeResultAt, HasEstablishedExperimentalScopeAt,
    HasResponsePredictionsResultAt,
    HasEstablishedResponsePredictionsAt, HasCompleteScopedResultAt,
    missingMagnetoRotonRoute]

structure ReducedEquationFourThirteenModel where
  k : Complex
  q : Complex
  commutator : Complex
  summedDensity : Complex

def hasNamedClosedProjectedDensityAlgebra
    (model : ReducedEquationFourThirteenModel) : Prop :=
  model.k ≠ 0 ∧ model.q ≠ 0 ∧ model.k ≠ model.q

def realizesEquationFourThirteen
    (model : ReducedEquationFourThirteenModel) : Prop :=
  model.commutator =
    (Complex.exp (star model.k * model.q / 2) -
        Complex.exp (model.k * star model.q / 2)) *
      model.summedDensity

def wrongEquationFourThirteenModel : ReducedEquationFourThirteenModel where
  k := 1
  q := 2
  commutator := 1
  summedDensity := 0

theorem
    named_projected_density_algebra_does_not_supply_equation_four_thirteen :
    hasNamedClosedProjectedDensityAlgebra wrongEquationFourThirteenModel ∧
      ¬realizesEquationFourThirteen wrongEquationFourThirteenModel := by
  norm_num [hasNamedClosedProjectedDensityAlgebra,
    realizesEquationFourThirteen, wrongEquationFourThirteenModel]

structure ReducedEquationFourNineteenModel where
  structureFactor : Real
  oscillatorStrength : Real
  trialEnergy : Real

def hasNamedProjectedEnergyRatio
    (model : ReducedEquationFourNineteenModel) : Prop :=
  0 < model.structureFactor ∧ 0 ≤ model.oscillatorStrength

def realizesEquationFourNineteen
    (model : ReducedEquationFourNineteenModel) : Prop :=
  0 < model.structureFactor ∧
    model.trialEnergy = model.oscillatorStrength / model.structureFactor

def wrongEquationFourNineteenModel : ReducedEquationFourNineteenModel where
  structureFactor := 1
  oscillatorStrength := 0
  trialEnergy := 1

theorem named_projected_energy_ratio_does_not_supply_equation_four_nineteen :
    hasNamedProjectedEnergyRatio wrongEquationFourNineteenModel ∧
      ¬realizesEquationFourNineteen wrongEquationFourNineteenModel := by
  norm_num [hasNamedProjectedEnergyRatio, realizesEquationFourNineteen,
    wrongEquationFourNineteenModel]

end Countermodels

/--
Construct grounding for the exactly selected GMP variational model from
the inhabited projected-mode setup and paper-local theory/world bridges,
independently of projected-trial and energy calculations.
-/
theorem variational_model_inputs_establish_shared_grounding
    (framework : MagnetoRotonFramework T)
    (setup : framework.ProjectedVariationalGroundStateMomentumSetup)
    (theoryUse :
      framework.theoryUsesSharedVariationalModelAt
        .projectedSingleModeTheory framework.sharedVariationalModel)
    (worldRepresentation :
      framework.sharedVariationalModelRepresentsWorldAt
        framework.sharedVariationalModel .fractionalQuantumHallLiquid)
    (theoryTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .projectedSingleModeTheory framework.sharedVariationalModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.worldRealizesSharedClaimAt
            .fractionalQuantumHallLiquid framework.sharedVariationalModel
              claim) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.TheoryModelGroundingAt
        framework.toMomentumResolvedVariationalInterpretation
          .projectedSingleModeTheory .fractionalQuantumHallLiquid
            framework.sharedVariationalModel := by
  apply
    framework.toMomentumResolvedVariationalBoundContext
      |>.theory_model_inputs_establish_grounding
        framework.toMomentumResolvedVariationalInterpretation
  · exact framework.momentum_resolved_variational_model_retains_paper_semantics
  · exact framework.paper_inputs_make_shared_ground_state_momentum_setup setup
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact worldTransfer

theorem established_bound_and_model_inputs_establish_grounded_shared_bound
    (framework : MagnetoRotonFramework T)
    (established :
      framework.toMomentumResolvedVariationalBoundContext
        |>.EstablishedMomentumResolvedVariationalBoundAt
          framework.sharedVariationalModel)
    (theoryUse :
      framework.theoryUsesSharedVariationalModelAt
        .projectedSingleModeTheory framework.sharedVariationalModel)
    (worldRepresentation :
      framework.sharedVariationalModelRepresentsWorldAt
        framework.sharedVariationalModel .fractionalQuantumHallLiquid)
    (theoryTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .projectedSingleModeTheory framework.sharedVariationalModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.worldRealizesSharedClaimAt
            .fractionalQuantumHallLiquid framework.sharedVariationalModel
              claim) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.TheoryModelGroundedMomentumResolvedVariationalBoundAt
        framework.toMomentumResolvedVariationalInterpretation
          .projectedSingleModeTheory .fractionalQuantumHallLiquid
            framework.sharedVariationalModel :=
  let shared := framework.toMomentumResolvedVariationalBoundContext
  let sharedSetup :=
    shared.established_bound_exposes_ground_state_momentum_setup established
  have paperSetup : framework.ProjectedVariationalGroundStateMomentumSetup :=
    ⟨sharedSetup.2.1, sharedSetup.2.2.1, sharedSetup.2.2.2.1,
      sharedSetup.2.2.2.2.1, sharedSetup.2.2.2.2.2⟩
  shared.established_bound_and_grounding_establish_grounded_result
    framework.toMomentumResolvedVariationalInterpretation established
      (framework.variational_model_inputs_establish_shared_grounding
        paperSetup theoryUse worldRepresentation theoryTransfer worldTransfer)

theorem local_projected_sma_establishes_grounded_shared_bound
    (framework : MagnetoRotonFramework T)
    (bound : framework.EstablishedProjectedVariationalBound)
    (theoryUse :
      framework.theoryUsesSharedVariationalModelAt
        .projectedSingleModeTheory framework.sharedVariationalModel)
    (worldRepresentation :
      framework.sharedVariationalModelRepresentsWorldAt
        framework.sharedVariationalModel .fractionalQuantumHallLiquid)
    (theoryTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .projectedSingleModeTheory framework.sharedVariationalModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.worldRealizesSharedClaimAt
            .fractionalQuantumHallLiquid framework.sharedVariationalModel
              claim) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.TheoryModelGroundedMomentumResolvedVariationalBoundAt
        framework.toMomentumResolvedVariationalInterpretation
          .projectedSingleModeTheory .fractionalQuantumHallLiquid
            framework.sharedVariationalModel :=
  framework.established_bound_and_model_inputs_establish_grounded_shared_bound
    (framework.projected_sma_realizes_shared_momentum_bound
      bound)
    theoryUse worldRepresentation theoryTransfer worldTransfer

theorem grounded_gmp_bound_transfers_every_shared_claim
    (framework : MagnetoRotonFramework T)
    (bound : framework.EstablishedProjectedVariationalBound)
    (theoryUse :
      framework.theoryUsesSharedVariationalModelAt
        .projectedSingleModeTheory framework.sharedVariationalModel)
    (worldRepresentation :
      framework.sharedVariationalModelRepresentsWorldAt
        framework.sharedVariationalModel .fractionalQuantumHallLiquid)
    (theoryTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .projectedSingleModeTheory framework.sharedVariationalModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.worldRealizesSharedClaimAt
            .fractionalQuantumHallLiquid framework.sharedVariationalModel
              claim) :
    ∀ claim,
      (framework.toMomentumResolvedVariationalBoundContext
        |>.toTheoryModelContext
          framework.toMomentumResolvedVariationalInterpretation).theoryEntails
            (MomentumResolvedVariationalBoundContext.theoryAt
              GMPTheory.projectedSingleModeTheory
                framework.sharedVariationalModel)
            claim () ∧
        (framework.toMomentumResolvedVariationalBoundContext
          |>.toTheoryModelContext
            framework.toMomentumResolvedVariationalInterpretation).trueIn
              (MomentumResolvedVariationalBoundContext.worldAt
                GMPWorld.fractionalQuantumHallLiquid
                  framework.sharedVariationalModel)
              claim () :=
  framework.toMomentumResolvedVariationalBoundContext
    |>.grounded_bound_transfers_every_claim_to_theory_and_world
      (framework.local_projected_sma_establishes_grounded_shared_bound
        bound theoryUse worldRepresentation theoryTransfer worldTransfer)

theorem all_routes_establish_complete_scoped_result
    (framework : MagnetoRotonFramework T)
    (bound : framework.EstablishedProjectedVariationalBound)
    (gap : framework.EstablishedQualifiedGapCondition)
    (dispersion : framework.EstablishedMagnetoRotonDispersion)
    (accuracy : framework.EstablishedAccuracyAndCrystalInterpretation)
    (largeMomentum : framework.EstablishedLargeWaveVectorScope)
    (experimental : framework.EstablishedExperimentalScope)
    (response : framework.EstablishedResponsePredictions) :
    framework.CompleteScopedResult :=
  ⟨bound, gap, dispersion, accuracy, largeMomentum, experimental, response⟩

theorem complete_result_retains_upper_bound_without_exactness
    (framework : MagnetoRotonFramework T)
    (complete : framework.CompleteScopedResult)
    (notExact :
      ¬framework.trialEnergyEqualsLowestIntraLevelExcitationAt
        framework.trialEnergy framework.lowestSectorEnergy
          framework.selectedMomentum framework.electronSystem
            framework.collectiveRegime) :
    framework.trialEnergyUpperBoundsLowestIntraLevelExcitationAt
          framework.trialEnergy framework.lowestSectorEnergy
            framework.selectedMomentum framework.electronSystem
              framework.collectiveRegime ∧
      ¬framework.trialEnergyEqualsLowestIntraLevelExcitationAt
        framework.trialEnergy framework.lowestSectorEnergy
          framework.selectedMomentum framework.electronSystem
            framework.collectiveRegime := by
    rcases complete.1 with
      ⟨_, _, _, _, _, _, _, upperBound⟩
    exact ⟨upperBound, notExact⟩

theorem complete_result_retains_gap_and_large_momentum_qualifications
    (framework : MagnetoRotonFramework T)
    (complete : framework.CompleteScopedResult) :
    ¬framework.smallMomentumArgumentProvesExactGapExistsAt
          framework.directGap framework.electronSystem
            framework.longWavelengthRegime ∧
      ¬framework.smaVariationalBoundAccurateAtLargeWaveVectorAt
          framework.trialEnergy framework.electronSystem
            framework.largeWaveVectorRegime ∧
        ¬framework.disorderGapDiscrepancyExplainedCompletelyAt
          framework.disorderModel framework.directGap
            framework.electronSystem framework.disorderRegime := by
  rcases complete with
    ⟨_, gap, _, _, largeMomentum, experimental, _⟩
  rcases gap with
    ⟨_, _, _, _, _, _, _, _, notExactGap, _⟩
  rcases largeMomentum with
    ⟨_, notAccurate, _, _, _, _, _⟩
  rcases experimental with
    ⟨_, _, _, unresolvedDisorder, _⟩
  exact
    ⟨notExactGap, notAccurate, unresolvedDisorder⟩

end MagnetoRotonFramework

end PhysicsLogic.Papers.GirvinMacDonaldPlatzman1986
