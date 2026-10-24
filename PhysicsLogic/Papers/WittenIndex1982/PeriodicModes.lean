import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The periodic mode scales used in Witten's section 8

The objects below distinguish spatial Fourier momentum from momentum conjugate
to a constant Cartan gauge coordinate. They expose the printed approximate
Hamiltonian (70), not a quantization or proper-measure theorem for Yang-Mills.
The chosen perturbative tolerance is not a numerical constant supplied by
the source, and small scale ratio alone does not establish the approximation.
-/

set_option autoImplicit false
noncomputable section

namespace PhysicsLogic.Papers.WittenIndex1982.PeriodicModes

abbrev SpatialWave := Fin 3 → Int
abbrev CartanWave (rank : Nat) := Fin 3 × Fin rank → Int

/-- A spatial momentum label and its excitation energy. Identification with
the entire physical discarded sector is part of the imported reduction. -/
structure MomentumExcitation where
  wave : SpatialWave
  energy : Real

def spatialMomentum (length : Real) (wave : SpatialWave) : Fin 3 → Real :=
  fun axis => (2 * Real.pi / length) * (wave axis : Real)

/-- Reference threshold printed on p. 291, not an independently stored gap. -/
def nonzeroMomentumThreshold (length : Real) : Real := 2 * Real.pi / length

/-- Period vectors in an orthonormal Cartan frame are (2 pi/L) B.
Fourier momenta are L B^(-T) n, not spatial momenta 2 pi n/L. The period
basis need not be orthogonal or the identity. -/
def cartanMomentum {rank : Nat} (basis : Matrix (Fin rank) (Fin rank) Real)
    (length : Real) (wave : CartanWave rank) :
    Fin 3 × Fin rank → Real :=
  fun mode => length * (basis.transpose⁻¹).mulVec
    (fun direction => (wave (mode.1, direction) : Real)) mode.2

def cartanProfile {rank : Nat} (basis : Matrix (Fin rank) (Fin rank) Real)
    (length : Real) (wave : CartanWave rank)
    (coordinates : Fin 3 × Fin rank → Real) : Complex :=
  Complex.exp (Complex.I * ((∑ mode, cartanMomentum basis length wave mode * coordinates mode : Real) : Complex))

def cartanLevel {rank : Nat} (basis : Matrix (Fin rank) (Fin rank) Real)
    (wave : CartanWave rank) : Real :=
  ∑ mode : Fin 3 × Fin rank, ((basis.transpose⁻¹).mulVec
    (fun direction => (wave (mode.1, direction) : Real)) mode.2) ^ 2

/-- Literal normalization of the printed Hamiltonian g^2/V sum pi_i^2,
with V=L^3. Its relation to the full theory and measure is not proved here. -/
def printedCartanEnergy {rank : Nat} (basis : Matrix (Fin rank) (Fin rank) Real)
    (length squaredCoupling : Real)
    (wave : CartanWave rank) : Real :=
  squaredCoupling / length ^ 3 * ∑ mode, (cartanMomentum basis length wave mode) ^ 2

/-- In a traceless SU(N) frame, periodic gauge transformations have integer
diagonal generators. The basis must generate the entire cocharacter lattice,
not a proper sublattice or a rectangular guess. This does not refer to a
center-quotient gauge group or identify all topological sectors. -/
def IsSUCartanPeriodBasis {colors : Nat}
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) : Prop :=
  ∀ coordinates : Fin (colors - 1) → Real,
    (∀ entry : Fin colors, ∃ integer : Int,
      frame.mulVec (fun direction => (coordinates direction : Complex)) entry = (integer : Complex)) ↔
      ∃ integers : Fin (colors - 1) → Int,
        basis.mulVec (fun direction => (integers direction : Real)) = coordinates

/-- Data only. The selected discarded spectrum may not be empty. Its
completeness and the physical reading of cartanEnergy are external to this
interface and remain in the low-energy quantization/trace identification. -/
structure Spectrum (rank : Nat) where
  periodBasis : Matrix (Fin rank) (Fin rank) Real
  squaredCoupling : Real
  relativeTolerance : Real
  discarded : Set MomentumExcitation
  cartanEnergy : CartanWave rank → Real

namespace Spectrum

/-- A chosen quantitative perturbative budget. A tolerance below one is
not by itself a theorem that Born-Oppenheimer errors are controlled. -/
def WeakAt {rank : Nat} (spectrum : Spectrum rank) : Prop :=
  0 < spectrum.squaredCoupling ∧
    0 < spectrum.relativeTolerance ∧ spectrum.relativeTolerance < 1 ∧
      spectrum.squaredCoupling ≤ spectrum.relativeTolerance

def HasDiscardedMomentumGap {rank : Nat} (spectrum : Spectrum rank) (length : Real) : Prop :=
  0 < length ∧ spectrum.discarded.Nonempty ∧
    ∀ state ∈ spectrum.discarded,
      state.wave ≠ 0 ∧ nonzeroMomentumThreshold length ≤ state.energy

def RealizesPrintedCartanHamiltonian {rank : Nat} (spectrum : Spectrum rank)
    (length : Real) : Prop :=
  0 < length ∧ spectrum.periodBasis.det ≠ 0 ∧ ∀ wave, spectrum.cartanEnergy wave =
    printedCartanEnergy spectrum.periodBasis length spectrum.squaredCoupling wave

/-- Fourier-mode multiplicity in the selected approximate bosonic Hamiltonian.
It is not the cardinality of all scalar multiples of a wavefunction, nor an
exact physical SYM ground-state count. Completeness and the measure remain
part of the physical quantization/trace identification. -/
def bosonicZeroModeCount {rank : Nat} (spectrum : Spectrum rank) : Nat :=
  Nat.card {wave : CartanWave rank // spectrum.cartanEnergy wave = 0}

end Spectrum

theorem printed_cartan_energy_has_the_source_scale {rank : Nat}
    (basis : Matrix (Fin rank) (Fin rank) Real)
    (length squaredCoupling : Real) (positiveLength : 0 < length) (wave : CartanWave rank) :
    printedCartanEnergy basis length squaredCoupling wave =
      squaredCoupling / length * cartanLevel basis wave := by
  have lengthNonzero : length ≠ 0 := ne_of_gt positiveLength
  simp only [printedCartanEnergy, cartanMomentum, mul_pow, cartanLevel, ← Finset.mul_sum]
  field_simp

theorem the_zero_fourier_label_has_zero_cartan_energy (rank : Nat)
    (basis : Matrix (Fin rank) (Fin rank) Real)
    (length squaredCoupling : Real) :
    printedCartanEnergy basis length squaredCoupling (0 : CartanWave rank) = 0 := by
  simp [printedCartanEnergy, cartanMomentum, Matrix.mulVec]

/-- An invertible period lattice has no nonzero zero-momentum Fourier label. -/
theorem cartan_level_vanishes_iff_zero_wave {rank : Nat}
    (basis : Matrix (Fin rank) (Fin rank) Real) (invertible : basis.det ≠ 0)
    (wave : CartanWave rank) :
    cartanLevel basis wave = 0 ↔ wave = 0 := by
  constructor
  · intro zeroLevel
    have eachZero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun mode (_ : mode ∈ Finset.univ) => sq_nonneg
        ((basis.transpose⁻¹).mulVec (fun direction => (wave (mode.1, direction) : Real)) mode.2))).mp zeroLevel
    have zeroMomentum (axis : Fin 3) :
        (basis.transpose⁻¹).mulVec (fun direction => (wave (axis, direction) : Real)) = 0 := by
      funext direction
      exact (sq_eq_zero_iff).mp (eachZero (axis, direction) (Finset.mem_univ _))
    have determinant : IsUnit basis.transpose.det := by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr invertible
    funext mode
    have restored := congrArg (basis.transpose.mulVec) (zeroMomentum mode.1)
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ determinant,
      Matrix.one_mulVec, Matrix.mulVec_zero] at restored
    change wave mode = 0
    have entry : (wave mode : Real) = 0 := by simpa using congrFun restored mode.2
    exact_mod_cast entry
  · rintro rfl
    simp [cartanLevel, Matrix.mulVec]

theorem printed_cartan_energy_vanishes_iff_zero_wave {rank : Nat}
    (basis : Matrix (Fin rank) (Fin rank) Real) (length squaredCoupling : Real)
    (positiveLength : 0 < length) (positiveCoupling : 0 < squaredCoupling)
    (invertible : basis.det ≠ 0) (wave : CartanWave rank) :
    printedCartanEnergy basis length squaredCoupling wave = 0 ↔ wave = 0 := by
  rw [printed_cartan_energy_has_the_source_scale basis length squaredCoupling positiveLength]
  have coefficient : squaredCoupling / length ≠ 0 := ne_of_gt (div_pos positiveCoupling positiveLength)
  rw [mul_eq_zero]
  simp only [coefficient, false_or]
  exact cartan_level_vanishes_iff_zero_wave basis invertible wave

namespace Spectrum

theorem the_printed_hamiltonian_has_exactly_one_bosonic_zero_mode {rank : Nat}
    (spectrum : Spectrum rank) (length : Real)
    (positiveCoupling : 0 < spectrum.squaredCoupling)
    (hamiltonian : spectrum.RealizesPrintedCartanHamiltonian length) :
    spectrum.bosonicZeroModeCount = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨0, ?_⟩, ?_⟩
  · rw [hamiltonian.2.2]
    exact the_zero_fourier_label_has_zero_cartan_energy _ _ _ _
  · intro wave
    apply Subtype.ext
    exact (printed_cartan_energy_vanishes_iff_zero_wave spectrum.periodBasis length
      spectrum.squaredCoupling hamiltonian.1 positiveCoupling hamiltonian.2.1 wave.1).mp
        ((hamiltonian.2.2 wave.1).symm.trans wave.2)

theorem the_unique_zero_fourier_mode_has_constant_profile {rank : Nat}
    (spectrum : Spectrum rank) (length : Real)
    (positiveCoupling : 0 < spectrum.squaredCoupling)
    (hamiltonian : spectrum.RealizesPrintedCartanHamiltonian length)
    (wave : CartanWave rank) (zeroEnergy : spectrum.cartanEnergy wave = 0) :
    ∀ coordinates, cartanProfile spectrum.periodBasis length wave coordinates = 1 := by
  have zeroWave := (printed_cartan_energy_vanishes_iff_zero_wave spectrum.periodBasis length
    spectrum.squaredCoupling hamiltonian.1 positiveCoupling hamiltonian.2.1 wave).mp
      ((hamiltonian.2.2 wave).symm.trans zeroEnergy)
  subst wave
  intro coordinates
  simp [cartanProfile, cartanMomentum, Matrix.mulVec]

end Spectrum

/-- Actual energies below a finite Cartan Fourier cutoff obey the chosen
scale budget. This is not a bound on all Cartan labels or an EFT remainder. -/
theorem a_fixed_cartan_cutoff_has_a_quantitative_scale_bound {rank : Nat}
    (spectrum : Spectrum rank) (length cutoff : Real)
    (weak : spectrum.WeakAt) (hamiltonian : spectrum.RealizesPrintedCartanHamiltonian length)
    (cutoffNonnegative : 0 ≤ cutoff) (wave : CartanWave rank)
    (belowCutoff : cartanLevel spectrum.periodBasis wave ≤ cutoff) :
    spectrum.cartanEnergy wave ≤ spectrum.relativeTolerance * cutoff / length := by
  rw [hamiltonian.2.2 wave, printed_cartan_energy_has_the_source_scale spectrum.periodBasis length
    spectrum.squaredCoupling hamiltonian.1]
  have levelNonnegative : 0 ≤ cartanLevel spectrum.periodBasis wave := by
    unfold cartanLevel
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (le_div_iff₀ hamiltonian.1).mpr
  have bounded : spectrum.squaredCoupling * cartanLevel spectrum.periodBasis wave ≤
      spectrum.relativeTolerance * cutoff :=
    (mul_le_mul_of_nonneg_left belowCutoff (le_of_lt weak.1)).trans
      (mul_le_mul_of_nonneg_right weak.2.2.2 cutoffNonnegative)
  simpa [div_mul_eq_mul_div, mul_div_cancel_right₀ _ (ne_of_gt hamiltonian.1)] using bounded

namespace Diagnostic

/-- One retained physical nonzero-momentum excitation, not a complete SYM
spectrum. It suffices to test the scale distinction without empty domains. -/
def hardState : MomentumExcitation :=
  ⟨fun axis => if axis = 0 then 1 else 0, 2 * Real.pi⟩

def spectrum : Spectrum 1 where
  periodBasis := 1
  squaredCoupling := 1 / 100
  relativeTolerance := 1 / 50
  discarded := {hardState}
  cartanEnergy := printedCartanEnergy 1 1 (1 / 100)

def highCartanWave : CartanWave 1 :=
  fun mode => if mode = (0, 0) then 1000 else 0

/-- The zero-coupling limit is a singular Fourier model, not a SYM theory. -/
def zeroCouplingSpectrum : Spectrum 1 :=
  { spectrum with squaredCoupling := 0, cartanEnergy := printedCartanEnergy 1 1 0 }

def firstCartanWave : CartanWave 1 :=
  fun mode => if mode = (0, 0) then 1 else 0

def halfPeriodCoordinates : Fin 3 × Fin 1 → Real :=
  fun mode => if mode = (0, 0) then Real.pi else 0

/-- A retained hard gap and positive box do not make the zero-coupling
bosonic kernel unique. Two distinct actual Fourier profiles have zero
energy. Nat.card's totalization on an infinite sector is not a physical
finite multiplicity, so no count is inferred in this diagnostic. -/
theorem positive_box_and_hard_gap_do_not_make_zero_coupling_zero_mode_unique :
    zeroCouplingSpectrum.HasDiscardedMomentumGap 1 ∧
      zeroCouplingSpectrum.RealizesPrintedCartanHamiltonian 1 ∧
      firstCartanWave ≠ 0 ∧
      zeroCouplingSpectrum.cartanEnergy 0 = 0 ∧
      zeroCouplingSpectrum.cartanEnergy firstCartanWave = 0 ∧
      cartanProfile 1 1 0 halfPeriodCoordinates = 1 ∧
      cartanProfile 1 1 firstCartanWave halfPeriodCoordinates = -1 ∧
      ¬zeroCouplingSpectrum.WeakAt := by
  refine ⟨?_, ⟨by norm_num, by simp [zeroCouplingSpectrum, Diagnostic.spectrum], fun _ => rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, ⟨hardState, by simp [zeroCouplingSpectrum, Diagnostic.spectrum]⟩, ?_⟩
    intro state member
    have same : state = hardState := by simpa [zeroCouplingSpectrum, Diagnostic.spectrum] using member
    subst state
    refine ⟨?_, by simp [hardState, nonzeroMomentumThreshold]⟩
    intro zero
    have first := congrFun zero 0
    norm_num [hardState] at first
  · intro zero
    have first := congrFun zero (0, 0)
    norm_num [firstCartanWave] at first
  · simp [zeroCouplingSpectrum, printedCartanEnergy]
  · simp [zeroCouplingSpectrum, printedCartanEnergy]
  · simp [cartanProfile, cartanMomentum, Matrix.mulVec]
  · simp [cartanProfile, cartanMomentum, firstCartanWave, halfPeriodCoordinates]
    rw [mul_comm, Complex.exp_mul_I]
    simp
  · intro weak
    norm_num [Spectrum.WeakAt, zeroCouplingSpectrum] at weak

/-- Small coupling and the actual retained hard gap do not put every
spatially constant Cartan excitation below that gap. Cartan Fourier labels
are unbounded. This is a mode-interface diagnostic, not a full SYM model. -/
theorem small_coupling_does_not_put_every_cartan_level_below_the_hard_threshold :
    spectrum.WeakAt ∧ spectrum.HasDiscardedMomentumGap 1 ∧
      spectrum.RealizesPrintedCartanHamiltonian 1 ∧
        nonzeroMomentumThreshold 1 < spectrum.cartanEnergy highCartanWave := by
  refine ⟨by norm_num [Spectrum.WeakAt, Diagnostic.spectrum], ?_,
    ⟨by norm_num, by simp [Diagnostic.spectrum], fun _ => rfl⟩, ?_⟩
  · refine ⟨by norm_num, ⟨hardState, by simp [Diagnostic.spectrum]⟩, ?_⟩
    intro state member
    have same : state = hardState := by simpa [Diagnostic.spectrum] using member
    subst state
    refine ⟨?_, by simp [hardState, nonzeroMomentumThreshold]⟩
    intro zero
    have component := congrFun zero 0
    norm_num [hardState] at component
  · norm_num [Diagnostic.spectrum, printedCartanEnergy, cartanMomentum, highCartanWave,
      nonzeroMomentumThreshold, Fintype.sum_prod_type, Fin.sum_univ_succ]
    calc
      2 * Real.pi ≤ 2 * (4 : Real) :=
        mul_le_mul_of_nonneg_left Real.pi_le_four (by norm_num)
      _ < 10000 := by norm_num

end Diagnostic
end PhysicsLogic.Papers.WittenIndex1982.PeriodicModes
