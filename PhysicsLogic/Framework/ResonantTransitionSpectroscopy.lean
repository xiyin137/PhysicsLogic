import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Philosophy.Observability
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Resonant Transition Spectroscopy

Rabi et al. 1939 and Ramsey 1950 independently use the same narrow
spectroscopic inference. A controlled drive acts on two distinguishable
states. A paper-local calculation identifies a characteristic frequency,
calculates a driven response, and gives that response a transition meaning.
A separate apparatus-specific calculation turns the transition into a
physical readout that locates resonance. A final paper-local bridge extracts
the selected spectroscopic quantity from that resonance readout.

An explicit composition theorem connects this technical endpoint to
operational accessibility only when a paper supplies its actual access
context and a bridge from quantity extraction to an implemented accessible
procedure. The extracted value type and the physically accessed quantity type
remain independent; Rabi's magnetic-moment value and moment quantity need not
be identified merely because Ramsey uses one quantity type for both roles.

The shared route deliberately does not identify Rabi's single interaction
region, gradient-field refocusing, or cross-molecule isotope assignment with
Ramsey's pulse/free/pulse evolution, velocity averaging, or subsidiary
fringes. Those mechanisms remain paper-local calculation inputs. A separate
source-valued countermodel audit checks their printed physical consequences
without adding either apparatus to the common route.

A source-sensitive structural explanation retains that distinction with
typed paper-local derivations. A finite countermodel completes the selected
spectroscopy route and ordinary explanation while making an independent
source relation false, so resonance and quantity extraction do not identify
which apparatus argument produced them.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uSystem uState uDrive uFrequency uProbability uReadout uQuantity uRegime
  uTheory uWorld uAccessQuantity uProcedure uApparatus uAgent uDerivation

/-!
Concrete coherent dynamics shared by the single-region and separated-region
calculations. The source-specific relation between these matrices and a
laboratory Hamiltonian remains a separate paper obligation.
-/
namespace CoherentTwoState

set_option backward.isDefEq.respectTransparency false

open Matrix
noncomputable section

abbrev StateVector := Fin 2 -> Complex
abbrev Operator := Matrix (Fin 2) (Fin 2) Complex

def lowerState : StateVector := ![1, 0]

def normSquared (state : StateVector) : Real :=
  Complex.normSq (state 0) + Complex.normSq (state 1)

def NormalizedAt (state : StateVector) : Prop := normSquared state = 1

def transitionProbability (state : StateVector) : Real :=
  Complex.normSq (state 1)

/-- A two-state unitary when the two complex coefficients have total norm one. -/
def su2Matrix (a b : Complex) : Operator :=
  !![a, b; -star b, star a]

def phase (angle : Real) : Complex :=
  (Real.cos angle : Complex) + Complex.I * (Real.sin angle : Complex)

/-- Evolution after removing the common energy and laboratory drive phases. -/
def pulseMatrix (sineMixing cosineMixing pulsePhase : Real) : Operator :=
  su2Matrix
    ((Real.cos pulsePhase : Complex) +
      Complex.I * (cosineMixing * Real.sin pulsePhase : Real))
    (-Complex.I * (sineMixing * Real.sin pulsePhase : Real))

/-- Opposite phases accumulated by the two states with no transverse drive. -/
def freeMatrix (freePhase : Real) : Operator := su2Matrix (phase freePhase) 0

def pulseFreePulseMatrix (sineMixing cosineMixing pulsePhase freePhase : Real) :
    Operator :=
  pulseMatrix sineMixing cosineMixing pulsePhase * freeMatrix freePhase *
    pulseMatrix sineMixing cosineMixing pulsePhase

def IsUnitaryAt (operator : Operator) : Prop :=
  operator.conjTranspose * operator = 1

/-- An actual normalized preparation, unitary evolution, and selected Born outcome. -/
def NonvacuousCoherentTransitionAt
    (operator : Operator) (initial final : StateVector) (probability : Real) : Prop :=
  IsUnitaryAt operator /\ NormalizedAt initial /\
    final = operator.mulVec initial /\ probability = transitionProbability final

theorem su2_norm_squared (a b : Complex) (state : StateVector) :
    normSquared ((su2Matrix a b).mulVec state) =
      (Complex.normSq a + Complex.normSq b) * normSquared state := by
  simp [normSquared, su2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem normalized_su2_is_unitary (a b : Complex)
    (normalized : Complex.normSq a + Complex.normSq b = 1) :
    IsUnitaryAt (su2Matrix a b) := by
  unfold IsUnitaryAt
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [su2Matrix, Matrix.conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, Complex.normSq_apply] at * <;>
    nlinarith

theorem phase_norm_squared (angle : Real) : Complex.normSq (phase angle) = 1 := by
  simpa [phase, Complex.normSq_apply, pow_two] using
    (Real.cos_sq_add_sin_sq angle)

theorem pulse_coefficients_normalized (s c x : Real)
    (normalized : s ^ 2 + c ^ 2 = 1) :
    Complex.normSq ((Real.cos x : Complex) + Complex.I * (c * Real.sin x : Real)) +
      Complex.normSq (-Complex.I * (s * Real.sin x : Real)) = 1 := by
  have weighted := congrArg (fun z : Real => z * Real.sin x ^ 2) normalized
  simp [Complex.normSq_apply, Complex.sin_ofReal_re, Complex.cos_ofReal_re,
    pow_two] at *
  nlinarith [Real.sin_sq_add_cos_sq x]

theorem pulse_is_unitary (s c x : Real) (normalized : s ^ 2 + c ^ 2 = 1) :
    IsUnitaryAt (pulseMatrix s c x) :=
  normalized_su2_is_unitary _ _ (pulse_coefficients_normalized s c x normalized)

theorem free_is_unitary (y : Real) : IsUnitaryAt (freeMatrix y) := by
  apply normalized_su2_is_unitary
  simpa using phase_norm_squared y

theorem unitary_compose (first second : Operator)
    (firstUnitary : IsUnitaryAt first) (secondUnitary : IsUnitaryAt second) :
    IsUnitaryAt (second * first) := by
  unfold IsUnitaryAt at *
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc second.conjTranspose, secondUnitary]
  simpa using firstUnitary

theorem pulse_free_pulse_is_unitary (s c x y : Real)
    (normalized : s ^ 2 + c ^ 2 = 1) :
    IsUnitaryAt (pulseFreePulseMatrix s c x y) := by
  exact unitary_compose _ _ (pulse_is_unitary s c x normalized)
    (unitary_compose _ _ (free_is_unitary y) (pulse_is_unitary s c x normalized))

theorem pulse_preserves_norm (s c x : Real) (normalized : s ^ 2 + c ^ 2 = 1)
    (state : StateVector) :
    normSquared ((pulseMatrix s c x).mulVec state) = normSquared state := by
  rw [pulseMatrix, su2_norm_squared, pulse_coefficients_normalized s c x normalized,
    one_mul]

theorem free_preserves_norm (y : Real) (state : StateVector) :
    normSquared ((freeMatrix y).mulVec state) = normSquared state := by
  rw [freeMatrix, su2_norm_squared, phase_norm_squared]
  simp

theorem lower_state_is_normalized : NormalizedAt lowerState := by
  norm_num [NormalizedAt, normSquared, lowerState]

theorem single_pulse_transition_probability (s c x : Real) :
    transitionProbability ((pulseMatrix s c x).mulVec lowerState) =
      s ^ 2 * Real.sin x ^ 2 := by
  simp [transitionProbability, pulseMatrix, su2Matrix, lowerState,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_apply,
    Complex.sin_ofReal_re]
  ring

theorem pulse_free_pulse_amplitude (s c x y : Real) :
    ((pulseFreePulseMatrix s c x y).mulVec lowerState) 1 =
      -2 * Complex.I *
        (s * Real.sin x *
          (Real.cos y * Real.cos x - c * Real.sin y * Real.sin x) : Real) := by
  apply Complex.ext <;>
    simp [pulseFreePulseMatrix, pulseMatrix, freeMatrix, su2Matrix, phase,
      lowerState, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem pulse_free_pulse_transition_probability (s c x y : Real) :
    transitionProbability ((pulseFreePulseMatrix s c x y).mulVec lowerState) =
      4 * s ^ 2 * Real.sin x ^ 2 *
        (Real.cos y * Real.cos x - c * Real.sin y * Real.sin x) ^ 2 := by
  unfold transitionProbability
  rw [pulse_free_pulse_amplitude]
  simp [Complex.normSq_apply, Complex.sin_ofReal_re, Complex.cos_ofReal_re]
  ring

/-- Hamiltonian divided by hbar; `frequency*c` is detuning and
`frequency*s/2` is the off-diagonal coupling. -/
def rotatingGenerator (s c frequency : Real) : Operator :=
  !![((-frequency * c / 2 : Real) : Complex),
      ((frequency * s / 2 : Real) : Complex);
    ((frequency * s / 2 : Real) : Complex),
      ((frequency * c / 2 : Real) : Complex)]

def SolvesSchrodingerAt (generator : Operator) (history : Real -> StateVector) : Prop :=
  ∀ t i, HasDerivAt (fun time => history time i)
    (-Complex.I * (generator.mulVec (history t)) i) t

theorem rotating_generator_is_hermitian (s c frequency : Real) :
    (rotatingGenerator s c frequency).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotatingGenerator, Matrix.conjTranspose, map_ofNat]

theorem pulse_entry_satisfies_schrodinger (s c frequency : Real)
    (normalized : s ^ 2 + c ^ 2 = 1) (t : Real) (i j : Fin 2) :
    HasDerivAt (fun time => pulseMatrix s c (frequency * time / 2) i j)
      (-Complex.I *
        (rotatingGenerator s c frequency * pulseMatrix s c (frequency * t / 2)) i j)
      t := by
  have phaseDerivative :
      HasDerivAt (fun time : Real => frequency * time / 2) (frequency / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul frequency).div_const 2
  have cosineDerivative :=
    ((Real.hasDerivAt_cos (frequency * t / 2)).comp t phaseDerivative).ofReal_comp
  have sineDerivative :=
    ((Real.hasDerivAt_sin (frequency * t / 2)).comp t phaseDerivative).ofReal_comp
  have diagonalPlus := cosineDerivative.add
    (sineDerivative.const_mul (Complex.I * (c : Complex)))
  have diagonalMinus := cosineDerivative.sub
    (sineDerivative.const_mul (Complex.I * (c : Complex)))
  have offDiagonal := sineDerivative.const_mul (-Complex.I * (s : Complex))
  have weighted := congrArg
    (fun z : Real => frequency * z * Real.sin (frequency * t / 2) / 2)
    normalized
  fin_cases i <;> fin_cases j
  · convert diagonalPlus using 1
    all_goals first | (funext time; apply Complex.ext) | apply Complex.ext
    all_goals simp [pulseMatrix, su2Matrix, rotatingGenerator, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
        -Complex.ofReal_sin, -Complex.ofReal_cos] <;> nlinarith
  · convert offDiagonal using 1
    all_goals first | (funext time; apply Complex.ext) | apply Complex.ext
    all_goals simp [pulseMatrix, su2Matrix, rotatingGenerator, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
        -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring
  · convert offDiagonal using 1
    all_goals first | (funext time; apply Complex.ext) | apply Complex.ext
    all_goals simp [pulseMatrix, su2Matrix, rotatingGenerator, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
        -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring
  · convert diagonalMinus using 1
    all_goals first | (funext time; apply Complex.ext) | apply Complex.ext
    all_goals simp [pulseMatrix, su2Matrix, rotatingGenerator, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
        -Complex.ofReal_sin, -Complex.ofReal_cos] <;> nlinarith

theorem pulse_solves_schrodinger (s c frequency : Real)
    (normalized : s ^ 2 + c ^ 2 = 1) (initial : StateVector) :
    SolvesSchrodingerAt (rotatingGenerator s c frequency)
      (fun time => (pulseMatrix s c (frequency * time / 2)).mulVec initial) := by
  intro t i
  have first := (pulse_entry_satisfies_schrodinger s c frequency normalized t i 0)
    |>.mul_const (initial 0)
  have second := (pulse_entry_satisfies_schrodinger s c frequency normalized t i 1)
    |>.mul_const (initial 1)
  convert first.add second using 1
  · ext time
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
    ring

end

noncomputable section

theorem norm_squared_eq_dot_product (state : StateVector) :
    (normSquared state : Complex) = dotProduct (star state) state := by
  simp [normSquared, dotProduct, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.ext_iff]
  ring

theorem unitary_preserves_norm (operator : Operator)
    (unitary : IsUnitaryAt operator) (state : StateVector) :
    normSquared (operator.mulVec state) = normSquared state := by
  apply Complex.ofReal_injective
  rw [norm_squared_eq_dot_product, norm_squared_eq_dot_product,
    Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  change dotProduct (Matrix.vecMul (star state) (operator.conjTranspose * operator)) state = _
  rw [unitary, Matrix.vecMul_one]

theorem nonvacuous_transition_has_normalized_final_state
    (operator : Operator) (initial final : StateVector) (probability : Real)
    (transition : NonvacuousCoherentTransitionAt operator initial final probability) :
    NormalizedAt final := by
  rcases transition with ⟨unitary, initialNormalized, finalEq, _⟩
  rw [finalEq]
  exact (unitary_preserves_norm operator unitary initial).trans initialNormalized

theorem nonvacuous_transition_probability_is_admissible
    (operator : Operator) (initial final : StateVector) (probability : Real)
    (transition : NonvacuousCoherentTransitionAt operator initial final probability) :
    0 ≤ probability /\ probability ≤ 1 := by
  have normalized :=
    nonvacuous_transition_has_normalized_final_state operator initial final probability transition
  rw [transition.2.2.2]
  have lower := Complex.normSq_nonneg (final 0)
  have upper := Complex.normSq_nonneg (final 1)
  change Complex.normSq (final 0) + Complex.normSq (final 1) = 1 at normalized
  exact ⟨upper, by dsimp [transitionProbability]; linarith⟩

theorem phase_add (x y : Real) : phase (x + y) = phase x * phase y := by
  apply Complex.ext
  · simp [phase, Real.cos_add, -Complex.ofReal_sin, -Complex.ofReal_cos]
  · simp [phase, Real.sin_add, add_comm,
      -Complex.ofReal_sin, -Complex.ofReal_cos]

theorem free_matrix_add (x y : Real) : freeMatrix (x + y) = freeMatrix x * freeMatrix y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [freeMatrix, su2Matrix, Matrix.mul_apply, Fin.sum_univ_two, phase_add]

theorem free_matrix_is_zero_coupling_pulse (x : Real) :
    freeMatrix x = pulseMatrix 0 1 x := by
  simp [freeMatrix, pulseMatrix, phase]

theorem free_solves_schrodinger (frequency : Real) (initial : StateVector) :
    SolvesSchrodingerAt (rotatingGenerator 0 1 frequency)
      (fun time => (freeMatrix (frequency * time / 2)).mulVec initial) := by
  simpa only [free_matrix_is_zero_coupling_pulse] using
    pulse_solves_schrodinger 0 1 frequency (by norm_num) initial

theorem pulse_free_pulse_realizes_coherent_transition (s c x y : Real)
    (normalized : s ^ 2 + c ^ 2 = 1) :
    NonvacuousCoherentTransitionAt (pulseFreePulseMatrix s c x y) lowerState
      ((pulseFreePulseMatrix s c x y).mulVec lowerState)
      (4 * s ^ 2 * Real.sin x ^ 2 *
        (Real.cos y * Real.cos x - c * Real.sin y * Real.sin x) ^ 2) := by
  exact ⟨pulse_free_pulse_is_unitary s c x y normalized, lower_state_is_normalized,
    rfl, (pulse_free_pulse_transition_probability s c x y).symm⟩

theorem single_pulse_realizes_coherent_transition (s c x : Real)
    (normalized : s ^ 2 + c ^ 2 = 1) :
    NonvacuousCoherentTransitionAt (pulseMatrix s c x) lowerState
      ((pulseMatrix s c x).mulVec lowerState) (s ^ 2 * Real.sin x ^ 2) := by
  exact ⟨pulse_is_unitary s c x normalized, lower_state_is_normalized,
    rfl, (single_pulse_transition_probability s c x).symm⟩

namespace Countermodels

def incoherentDoublePulseProbability (singleProbability : Real) : Real :=
  2 * singleProbability * (1 - singleProbability)

theorem balanced_pulses_retain_phase_sensitive_interference :
    transitionProbability
        ((pulseFreePulseMatrix 1 0 (Real.pi / 4) 0).mulVec lowerState) = 1 /\
      transitionProbability
        ((pulseFreePulseMatrix 1 0 (Real.pi / 4) (Real.pi / 2)).mulVec lowerState) = 0 /\
      incoherentDoublePulseProbability (1 / 2) = 1 / 2 := by
  rw [pulse_free_pulse_transition_probability, pulse_free_pulse_transition_probability]
  norm_num [incoherentDoublePulseProbability, div_pow, Real.sq_sqrt]

end Countermodels

end

noncomputable section

def SolvesTimeDependentSchrodingerAt (generator : Real -> Operator)
    (history : Real -> StateVector) : Prop :=
  ∀ time index, HasDerivAt (fun t => history t index)
    (-Complex.I * ((generator time).mulVec (history time)) index) time

/-- The phase rates are angular frequencies, after dividing energy by hbar.
No evolution equation or physical identification is stored as a proof. -/
structure LinearPhaseFrame where
  angularRate : Fin 2 -> Real

namespace LinearPhaseFrame

def phaseAt (frame : LinearPhaseFrame) (time : Real) (index : Fin 2) : Complex :=
  phase (-frame.angularRate index * time)

def matrixAt (frame : LinearPhaseFrame) (time : Real) : Operator :=
  Matrix.diagonal (frame.phaseAt time)

def transformState (frame : LinearPhaseFrame) (time : Real)
    (state : StateVector) : StateVector :=
  fun index => frame.phaseAt time index * state index

def transformHistory (frame : LinearPhaseFrame) (history : Real -> StateVector) :
    Real -> StateVector := fun time => frame.transformState time (history time)

def correction (frame : LinearPhaseFrame) : Operator :=
  Matrix.diagonal (fun index => (frame.angularRate index : Complex))

def conjugatedGeneratorAt (frame : LinearPhaseFrame)
    (generator : Real -> Operator) (time : Real) : Operator :=
  frame.matrixAt time * generator time * (frame.matrixAt time).conjTranspose

def generatorAt (frame : LinearPhaseFrame)
    (generator : Real -> Operator) (time : Real) : Operator :=
  frame.conjugatedGeneratorAt generator time + frame.correction

theorem phase_has_derivative (frequency time : Real) :
    HasDerivAt (fun t : Real => phase (frequency * t))
      (Complex.I * (frequency : Complex) * phase (frequency * time)) time := by
  have angle : HasDerivAt (fun t : Real => frequency * t) frequency time :=
    by simpa using (hasDerivAt_id time).const_mul frequency
  have cosine := ((Real.hasDerivAt_cos (frequency * time)).comp time angle).ofReal_comp
  have sine := ((Real.hasDerivAt_sin (frequency * time)).comp time angle).ofReal_comp
  convert cosine.add (sine.const_mul Complex.I) using 1
  apply Complex.ext <;>
    simp [phase, Complex.mul_re, Complex.mul_im,
      -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring

theorem component_phase_has_actual_derivative
    (frame : LinearPhaseFrame) (time : Real) (index : Fin 2) :
    HasDerivAt (fun t => frame.phaseAt t index)
      (-Complex.I * (frame.angularRate index : Complex) * frame.phaseAt time index) time := by
  simpa [phaseAt] using phase_has_derivative (-frame.angularRate index) time

theorem component_phase_has_unit_norm
    (frame : LinearPhaseFrame) (time : Real) (index : Fin 2) :
    Complex.normSq (frame.phaseAt time index) = 1 :=
  phase_norm_squared _

theorem component_phase_conjugate_cancels
    (frame : LinearPhaseFrame) (time : Real) (index : Fin 2) :
    star (frame.phaseAt time index) * frame.phaseAt time index = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj,
    frame.component_phase_has_unit_norm]
  norm_num

theorem transformed_state_is_matrix_action
    (frame : LinearPhaseFrame) (time : Real) (state : StateVector) :
    frame.transformState time state = (frame.matrixAt time).mulVec state := by
  funext index
  simp [transformState, matrixAt, Matrix.mulVec_diagonal]

theorem phase_frame_is_unitary (frame : LinearPhaseFrame) (time : Real) :
    IsUnitaryAt (frame.matrixAt time) := by
  unfold IsUnitaryAt matrixAt
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases same : i = j
  · subst j
    simpa using frame.component_phase_conjugate_cancels time i
  · simp [same]

theorem conjugate_phase (angle : Real) : star (phase angle) = phase (-angle) := by
  apply Complex.ext <;> simp [phase,
    -Complex.ofReal_sin, -Complex.ofReal_cos]

theorem conjugated_generator_entry
    (frame : LinearPhaseFrame) (generator : Real -> Operator)
    (time : Real) (i j : Fin 2) :
    frame.conjugatedGeneratorAt generator time i j =
      generator time i j * phase ((frame.angularRate j - frame.angularRate i) * time) := by
  simp only [conjugatedGeneratorAt, matrixAt, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]
  calc
    _ = generator time i j * (frame.phaseAt time i * star (frame.phaseAt time j)) := by ring
    _ = _ := by
      simp only [phaseAt, conjugate_phase, ← phase_add]
      congr 2
      ring

theorem transformed_generator_entry
    (frame : LinearPhaseFrame) (generator : Real -> Operator)
    (time : Real) (i j : Fin 2) :
    frame.generatorAt generator time i j =
      generator time i j * phase ((frame.angularRate j - frame.angularRate i) * time) +
        if i = j then (frame.angularRate i : Complex) else 0 := by
  rw [generatorAt, Matrix.add_apply, frame.conjugated_generator_entry]
  simp [correction, Matrix.diagonal_apply]

theorem generator_action_retains_the_frame_correction
    (frame : LinearPhaseFrame) (generator : Real -> Operator)
    (time : Real) (state : StateVector) (index : Fin 2) :
    ((frame.generatorAt generator time).mulVec (frame.transformState time state)) index =
      frame.phaseAt time index * ((generator time).mulVec state) index +
        (frame.angularRate index : Complex) * (frame.transformState time state index) := by
  have cancel := frame.phase_frame_is_unitary time
  unfold IsUnitaryAt at cancel
  rw [generatorAt, Matrix.add_mulVec]
  change ((frame.conjugatedGeneratorAt generator time).mulVec
    (frame.transformState time state)) index +
    (frame.correction.mulVec (frame.transformState time state)) index = _
  rw [frame.transformed_state_is_matrix_action]
  unfold conjugatedGeneratorAt
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, cancel, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]
  simp [matrixAt, correction, Matrix.mulVec_diagonal]

theorem actual_phase_transformation_transports_schrodinger_dynamics
    (frame : LinearPhaseFrame) (generator : Real -> Operator)
    (history : Real -> StateVector)
    (solves : SolvesTimeDependentSchrodingerAt generator history) :
    SolvesTimeDependentSchrodingerAt (frame.generatorAt generator)
      (frame.transformHistory history) := by
  intro time index
  have derivative := (frame.component_phase_has_actual_derivative time index).mul
    (solves time index)
  convert derivative using 1
  change -Complex.I * ((frame.generatorAt generator time).mulVec
    (frame.transformState time (history time))) index = _
  rw [frame.generator_action_retains_the_frame_correction]
  unfold transformState
  ring

theorem phase_transformation_preserves_each_energy_basis_probability
    (frame : LinearPhaseFrame) (time : Real) (state : StateVector) (index : Fin 2) :
    Complex.normSq (frame.transformState time state index) = Complex.normSq (state index) := by
  rw [transformState, Complex.normSq_mul, frame.component_phase_has_unit_norm, one_mul]

theorem phase_transformation_preserves_state_normalization
    (frame : LinearPhaseFrame) (time : Real) (state : StateVector) :
    normSquared (frame.transformState time state) = normSquared state := by
  unfold normSquared
  rw [frame.phase_transformation_preserves_each_energy_basis_probability,
    frame.phase_transformation_preserves_each_energy_basis_probability]

/-- Exact frame transport for a populated, normalized state history.
Only the specified energy-basis probabilities are asserted unchanged. -/
def NonvacuousFrameDynamicsAt (frame : LinearPhaseFrame)
    (generator : Real -> Operator) (history : Real -> StateVector) : Prop :=
  (∀ time, NormalizedAt (history time)) ∧
    SolvesTimeDependentSchrodingerAt generator history ∧
    SolvesTimeDependentSchrodingerAt (frame.generatorAt generator) (frame.transformHistory history) ∧
    (∀ time, NormalizedAt (frame.transformHistory history time)) ∧
    ∀ time index, Complex.normSq (frame.transformHistory history time index) =
      Complex.normSq (history time index)

theorem normalized_dynamics_realize_nonvacuous_frame_transport
    (frame : LinearPhaseFrame) (generator : Real -> Operator)
    (history : Real -> StateVector)
    (normalized : ∀ time, NormalizedAt (history time))
    (solves : SolvesTimeDependentSchrodingerAt generator history) :
    frame.NonvacuousFrameDynamicsAt generator history := by
  refine ⟨normalized, solves,
    frame.actual_phase_transformation_transports_schrodinger_dynamics generator history solves, ?_, ?_⟩
  · intro time
    exact (frame.phase_transformation_preserves_state_normalization time (history time)).trans
      (normalized time)
  · intro time index
    exact frame.phase_transformation_preserves_each_energy_basis_probability time (history time) index

theorem physical_pulse_has_nonvacuous_laboratory_frame_dynamics
    (frame : LinearPhaseFrame) (s c frequency : Real)
    (mixing : s ^ 2 + c ^ 2 = 1) (initial : StateVector)
    (normalized : NormalizedAt initial) :
    frame.NonvacuousFrameDynamicsAt (fun _ => rotatingGenerator s c frequency)
      (fun time => (pulseMatrix s c (frequency * time / 2)).mulVec initial) := by
  apply frame.normalized_dynamics_realize_nonvacuous_frame_transport
  · intro time
    exact (pulse_preserves_norm s c (frequency * time / 2) mixing initial).trans normalized
  · exact pulse_solves_schrodinger s c frequency mixing initial

def inverse (frame : LinearPhaseFrame) : LinearPhaseFrame where
  angularRate index := -frame.angularRate index

theorem inverse_phase_is_conjugate
    (frame : LinearPhaseFrame) (time : Real) (index : Fin 2) :
    frame.inverse.phaseAt time index = star (frame.phaseAt time index) := by
  simp [inverse, phaseAt, conjugate_phase]

theorem inverse_phase_transformation_recovers_the_state
    (frame : LinearPhaseFrame) (time : Real) (state : StateVector) :
    frame.transformState time (frame.inverse.transformState time state) = state := by
  funext index
  change frame.phaseAt time index * (frame.inverse.phaseAt time index * state index) = state index
  rw [frame.inverse_phase_is_conjugate, ← mul_assoc,
    mul_comm (frame.phaseAt time index) (star (frame.phaseAt time index)),
    frame.component_phase_conjugate_cancels, one_mul]

theorem pulse_at_zero_is_identity (s c : Real) : pulseMatrix s c 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pulseMatrix, su2Matrix]

/-- A physical initial vector at an arbitrary entrance time must first be
expressed in the rotating frame at that same time. -/
def rotatingPulseHistoryFrom (frame : LinearPhaseFrame) (s c frequency start : Real)
    (initial : StateVector) : Real -> StateVector :=
  fun time => (pulseMatrix s c (frequency * (time - start) / 2)).mulVec
    (frame.inverse.transformState start initial)

def pulseHistoryFrom (frame : LinearPhaseFrame) (s c frequency start : Real)
    (initial : StateVector) : Real -> StateVector :=
  frame.transformHistory (frame.rotatingPulseHistoryFrom s c frequency start initial)

theorem physical_pulse_attains_the_actual_entrance_state
    (frame : LinearPhaseFrame) (s c frequency start : Real) (initial : StateVector) :
    frame.pulseHistoryFrom s c frequency start initial start = initial := by
  unfold pulseHistoryFrom transformHistory rotatingPulseHistoryFrom
  rw [sub_self, mul_zero, zero_div, pulse_at_zero_is_identity, Matrix.one_mulVec]
  exact frame.inverse_phase_transformation_recovers_the_state start initial

theorem rotating_pulse_from_entrance_solves_schrodinger
    (frame : LinearPhaseFrame) (s c frequency start : Real)
    (mixing : s ^ 2 + c ^ 2 = 1) (initial : StateVector) :
    SolvesTimeDependentSchrodingerAt (fun _ => rotatingGenerator s c frequency)
      (frame.rotatingPulseHistoryFrom s c frequency start initial) := by
  intro time index
  have translation : HasDerivAt (fun t : Real => t - start) 1 time := by
    simpa using (hasDerivAt_id time).sub_const start
  have shifted := (pulse_solves_schrodinger s c frequency mixing
    (frame.inverse.transformState start initial) (time - start) index).scomp time translation
  simpa [rotatingPulseHistoryFrom, Function.comp_def] using shifted

theorem physical_pulse_from_entrance_has_nonvacuous_frame_dynamics
    (frame : LinearPhaseFrame) (s c frequency start : Real)
    (mixing : s ^ 2 + c ^ 2 = 1) (initial : StateVector)
    (normalized : NormalizedAt initial) :
    frame.NonvacuousFrameDynamicsAt (fun _ => rotatingGenerator s c frequency)
      (frame.rotatingPulseHistoryFrom s c frequency start initial) := by
  apply frame.normalized_dynamics_realize_nonvacuous_frame_transport
  · intro time
    exact (pulse_preserves_norm s c (frequency * (time - start) / 2) mixing
      (frame.inverse.transformState start initial)).trans
        ((frame.inverse.phase_transformation_preserves_state_normalization start initial).trans normalized)
  · exact frame.rotating_pulse_from_entrance_solves_schrodinger s c frequency start mixing initial

end LinearPhaseFrame
end

end CoherentTwoState

/-- The distinct outcomes of a normalized selected two-state experiment. -/
structure TwoStateTransitionOutcomeReadout where
  transitionProbabilityValue : Real
  remainingProbabilityValue : Real

namespace TwoStateTransitionOutcomeReadout

/-- Both selected outcomes are physically admissible and exhaust the sector. -/
def NormalizedOutcomeProbabilitiesAt
    (readout : TwoStateTransitionOutcomeReadout) : Prop :=
  0 ≤ readout.transitionProbabilityValue ∧
    0 ≤ readout.remainingProbabilityValue ∧
      readout.transitionProbabilityValue + readout.remainingProbabilityValue = 1

/-- The nontransition outcome must complement the selected transition. -/
def ofTransitionProbability
    (transitionProbability : Real) : TwoStateTransitionOutcomeReadout where
  transitionProbabilityValue := transitionProbability
  remainingProbabilityValue := 1 - transitionProbability

theorem of_transition_probability_is_normalized_iff
    (transitionProbability : Real) :
    NormalizedOutcomeProbabilitiesAt
        (ofTransitionProbability transitionProbability) ↔
      0 ≤ transitionProbability ∧ transitionProbability ≤ 1 := by
  constructor
  · intro normalized
    change 0 ≤ transitionProbability ∧
      0 ≤ 1 - transitionProbability ∧
        transitionProbability + (1 - transitionProbability) = 1 at normalized
    exact ⟨normalized.1, by linarith [normalized.2.1]⟩
  · rintro ⟨nonnegative, atMostOne⟩
    change 0 ≤ transitionProbability ∧
      0 ≤ 1 - transitionProbability ∧
        transitionProbability + (1 - transitionProbability) = 1
    constructor
    · exact nonnegative
    · constructor
      · linarith
      · ring

theorem normalized_outcomes_have_admissible_transition_probability
    (readout : TwoStateTransitionOutcomeReadout)
    (normalized : readout.NormalizedOutcomeProbabilitiesAt) :
    0 ≤ readout.transitionProbabilityValue ∧
      readout.transitionProbabilityValue ≤ 1 := by
  exact ⟨normalized.1, by linarith [normalized.2.1, normalized.2.2]⟩

namespace Countermodels

def complementaryButNegativeTransition : TwoStateTransitionOutcomeReadout :=
  ⟨-1, 2⟩

theorem complementary_outcomes_need_not_be_physical_probabilities :
    complementaryButNegativeTransition.transitionProbabilityValue +
        complementaryButNegativeTransition.remainingProbabilityValue = 1 ∧
      ¬complementaryButNegativeTransition.NormalizedOutcomeProbabilitiesAt := by
  constructor
  · norm_num [complementaryButNegativeTransition]
    rfl
  · intro normalized
    have nonnegative := normalized.1
    norm_num [complementaryButNegativeTransition] at nonnegative

def boundedTransitionWithoutCorrectComplement :
    TwoStateTransitionOutcomeReadout :=
  ⟨1, 1⟩

theorem bounded_transition_does_not_supply_exhaustive_outcome_normalization :
    (0 ≤ boundedTransitionWithoutCorrectComplement.transitionProbabilityValue ∧
      boundedTransitionWithoutCorrectComplement.transitionProbabilityValue ≤ 1) ∧
        ¬boundedTransitionWithoutCorrectComplement.NormalizedOutcomeProbabilitiesAt := by
  norm_num [boundedTransitionWithoutCorrectComplement,
    NormalizedOutcomeProbabilitiesAt]

end Countermodels

end TwoStateTransitionOutcomeReadout

/--
The selected spectroscopy data constrained by the complete transition,
readout, and quantity-extraction route. This structure stores no route proof
and no spectroscopy output.
-/
structure ResonantTransitionSpectroscopyConstraint
    (System : Type uSystem)
    (State : Type uState)
    (Drive : Type uDrive)
    (Frequency : Type uFrequency)
    (Probability : Type uProbability)
    (Readout : Type uReadout)
    (Quantity : Type uQuantity)
    (Regime : Type uRegime) where
  system : System
  initialState : State
  finalState : State
  drive : Drive
  driveFrequency : Frequency
  characteristicFrequency : Frequency
  responseProbability : Probability
  resonanceReadout : Readout
  spectroscopicQuantity : Quantity
  regime : Regime

/-!
The source-sensitive constraint pairs the same selected spectroscopy data
with one typed paper-local derivation and its proposition-valued realization
relation. It stores neither a technical route nor an extracted quantity.
-/
structure ResonantTransitionSpectroscopyDerivationSourceConstraint
    (System : Type uSystem)
    (State : Type uState)
    (Drive : Type uDrive)
    (Frequency : Type uFrequency)
    (Probability : Type uProbability)
    (Readout : Type uReadout)
    (Quantity : Type uQuantity)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  spectroscopyConstraint :
    ResonantTransitionSpectroscopyConstraint
      System State Drive Frequency Probability Readout Quantity Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected resonance-based quantity-extraction phenomenon. Its fields name
the physical objects that occur in the result but carry no proof that the
drive produced a transition, the readout located resonance, or the quantity
was extracted.
-/
structure ResonanceBasedQuantityExtractionPhenomenon
    (System : Type uSystem)
    (State : Type uState)
    (Drive : Type uDrive)
    (Frequency : Type uFrequency)
    (Probability : Type uProbability)
    (Readout : Type uReadout)
    (Quantity : Type uQuantity)
    (Regime : Type uRegime) where
  system : System
  initialState : State
  finalState : State
  drive : Drive
  driveFrequency : Frequency
  characteristicFrequency : Frequency
  responseProbability : Probability
  resonanceReadout : Readout
  spectroscopicQuantity : Quantity
  regime : Regime

/-- Scope of the selected spectroscopy explanation. -/
structure ResonantTransitionSpectroscopyExplanationScope
    (System : Type uSystem) (Regime : Type uRegime) where
  system : System
  regime : Regime

/-- Proof-free selected data and relation families for the repeated route. -/
structure ResonantTransitionSpectroscopyModel
    (System : Type uSystem)
    (State : Type uState)
    (Drive : Type uDrive)
    (Frequency : Type uFrequency)
    (Probability : Type uProbability)
    (Readout : Type uReadout)
    (Quantity : Type uQuantity)
    (Regime : Type uRegime) where
  system : System
  initialState : State
  finalState : State
  drive : Drive
  driveFrequency : Frequency
  characteristicFrequency : Frequency
  responseProbability : Probability
  resonanceReadout : Readout
  spectroscopicQuantity : Quantity
  regime : Regime
  statesDistinctAt : State -> State -> System -> Regime -> Prop
  controlledDriveAppliedAt : Drive -> System -> Regime -> Prop
  characteristicFrequencyCalculatedAt :
    Frequency -> State -> State -> System -> Regime -> Prop
  drivenResponseCalculatedAt :
    Probability -> State -> State -> Drive -> Frequency -> System -> Regime ->
      Prop
  responseRepresentsTransitionAt :
    Probability -> State -> State -> System -> Regime -> Prop
  driveResonantWithCharacteristicAt :
    Frequency -> Frequency -> System -> Regime -> Prop
  transitionReadoutEstablishedAt :
    Probability -> Readout -> System -> Regime -> Prop
  readoutLocatesResonanceAt :
    Readout -> Frequency -> Frequency -> System -> Regime -> Prop
  spectroscopicQuantityExtractedAt :
    Readout -> Frequency -> Quantity -> System -> Regime -> Prop

namespace ResonantTransitionSpectroscopyModel

variable
  {System : Type uSystem}
  {State : Type uState}
  {Drive : Type uDrive}
  {Frequency : Type uFrequency}
  {Probability : Type uProbability}
  {Readout : Type uReadout}
  {Quantity : Type uQuantity}
  {Regime : Type uRegime}

def ControlledTransitionSetup
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  model.statesDistinctAt
      model.initialState model.finalState model.system model.regime ∧
    model.controlledDriveAppliedAt model.drive model.system model.regime

/-- The paper-local dynamics calculation remains an explicit input. -/
def TransitionCalculation
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  model.ControlledTransitionSetup ->
    model.characteristicFrequencyCalculatedAt
        model.characteristicFrequency model.initialState model.finalState
          model.system model.regime ∧
      model.drivenResponseCalculatedAt
          model.responseProbability model.initialState model.finalState
            model.drive model.driveFrequency model.system model.regime ∧
        model.responseRepresentsTransitionAt
          model.responseProbability model.initialState model.finalState
            model.system model.regime

def DrivenTransitionResult
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  model.ControlledTransitionSetup ∧
    model.characteristicFrequencyCalculatedAt
        model.characteristicFrequency model.initialState model.finalState
          model.system model.regime ∧
      model.drivenResponseCalculatedAt
          model.responseProbability model.initialState model.finalState
            model.drive model.driveFrequency model.system model.regime ∧
        model.responseRepresentsTransitionAt
          model.responseProbability model.initialState model.finalState
            model.system model.regime

/-- The apparatus-specific readout calculation is separate from dynamics. -/
def ResonanceReadoutCalculation
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  model.DrivenTransitionResult ->
    model.driveResonantWithCharacteristicAt
        model.driveFrequency model.characteristicFrequency model.system
          model.regime ∧
      model.transitionReadoutEstablishedAt
          model.responseProbability model.resonanceReadout model.system
            model.regime ∧
        model.readoutLocatesResonanceAt
          model.resonanceReadout model.driveFrequency
            model.characteristicFrequency model.system model.regime

def ResonanceReadoutResult
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  model.DrivenTransitionResult ∧
    model.driveResonantWithCharacteristicAt
        model.driveFrequency model.characteristicFrequency model.system
          model.regime ∧
      model.transitionReadoutEstablishedAt
          model.responseProbability model.resonanceReadout model.system
            model.regime ∧
        model.readoutLocatesResonanceAt
          model.resonanceReadout model.driveFrequency
            model.characteristicFrequency model.system model.regime

/-- The quantity bridge may be a value extraction or operational access. -/
def QuantityExtractionCalculation
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  model.ResonanceReadoutResult ->
    model.spectroscopicQuantityExtractedAt
      model.resonanceReadout model.characteristicFrequency
        model.spectroscopicQuantity model.system model.regime

def TechnicalRouteApplicable
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  model.ControlledTransitionSetup ∧
    model.TransitionCalculation ∧
      model.ResonanceReadoutCalculation ∧
        model.QuantityExtractionCalculation

/--
The realized stopping point of the shared spectroscopy route, stated directly
on one model. It retains the controlled transition, all calculated response
facts, the resonance readout, and the extracted quantity without allowing
implication-valued calculations to pass merely because setup is absent.
-/
def NonvacuousResonantTransitionSpectroscopyAt
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) :
    Prop :=
  model.ControlledTransitionSetup ∧
    model.characteristicFrequencyCalculatedAt
        model.characteristicFrequency model.initialState model.finalState
          model.system model.regime ∧
      model.drivenResponseCalculatedAt
          model.responseProbability model.initialState model.finalState
            model.drive model.driveFrequency model.system model.regime ∧
        model.responseRepresentsTransitionAt
            model.responseProbability model.initialState model.finalState
              model.system model.regime ∧
          model.driveResonantWithCharacteristicAt
              model.driveFrequency model.characteristicFrequency model.system
                model.regime ∧
            model.transitionReadoutEstablishedAt
                model.responseProbability model.resonanceReadout model.system
                  model.regime ∧
              model.readoutLocatesResonanceAt
                  model.resonanceReadout model.driveFrequency
                    model.characteristicFrequency model.system model.regime ∧
                model.spectroscopicQuantityExtractedAt
                  model.resonanceReadout model.characteristicFrequency
                    model.spectroscopicQuantity model.system model.regime

/-- The complete spectroscopy route with an actual normalized outcome pair. -/
def NonvacuousNormalizedResonantTransitionSpectroscopyAt
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime)
    (outcomes : TwoStateTransitionOutcomeReadout) : Prop :=
  model.NonvacuousResonantTransitionSpectroscopyAt ∧
    outcomes.NormalizedOutcomeProbabilitiesAt

/-- The proof-free selected data constrained by this spectroscopy model. -/
def selectedResonantTransitionSpectroscopyConstraint
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) :
    ResonantTransitionSpectroscopyConstraint
      System State Drive Frequency Probability Readout Quantity Regime where
  system := model.system
  initialState := model.initialState
  finalState := model.finalState
  drive := model.drive
  driveFrequency := model.driveFrequency
  characteristicFrequency := model.characteristicFrequency
  responseProbability := model.responseProbability
  resonanceReadout := model.resonanceReadout
  spectroscopicQuantity := model.spectroscopicQuantity
  regime := model.regime

/-- The exact paper-local derivation selected for this spectroscopy route. -/
def selectedResonantTransitionSpectroscopyDerivationSourceConstraint
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ResonantTransitionSpectroscopyDerivationSourceConstraint
      System State Drive Frequency Probability Readout Quantity Regime
        Derivation where
  spectroscopyConstraint :=
    model.selectedResonantTransitionSpectroscopyConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free resonance-based quantity extraction selected by the model. -/
def selectedResonanceBasedQuantityExtractionPhenomenon
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) :
    ResonanceBasedQuantityExtractionPhenomenon
      System State Drive Frequency Probability Readout Quantity Regime where
  system := model.system
  initialState := model.initialState
  finalState := model.finalState
  drive := model.drive
  driveFrequency := model.driveFrequency
  characteristicFrequency := model.characteristicFrequency
  responseProbability := model.responseProbability
  resonanceReadout := model.resonanceReadout
  spectroscopicQuantity := model.spectroscopicQuantity
  regime := model.regime

/-- The exact system and regime in which the spectroscopy route is used. -/
def selectedResonantTransitionSpectroscopyExplanationScope
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) :
    ResonantTransitionSpectroscopyExplanationScope System Regime where
  system := model.system
  regime := model.regime

/--
Compose completed spectroscopy with explicit paper-local operational-access
semantics. Quantity extraction remains distinct from accessibility: the
bridge must identify an implemented procedure and accessible apparatus for
the paper's physical quantity.
-/
theorem nonvacuous_spectroscopy_with_operational_access_semantics_realizes_access
    {AccessQuantity : Type uAccessQuantity}
    {Procedure : Type uProcedure} {Apparatus : Type uApparatus}
    {Agent : Type uAgent}
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime)
    (accessContext :
      PhysicsLogic.Philosophy.Observability.OperationalAccessContext
        System AccessQuantity Procedure Apparatus Agent Regime)
    (agent : Agent) (accessQuantity : AccessQuantity)
    (spectroscopy : model.NonvacuousResonantTransitionSpectroscopyAt)
    (accessBridge :
      model.spectroscopicQuantityExtractedAt
          model.resonanceReadout model.characteristicFrequency
            model.spectroscopicQuantity model.system model.regime →
        accessContext.OperationallyAccessible
          agent accessQuantity model.system model.regime) :
    accessContext.OperationallyAccessible
      agent accessQuantity model.system model.regime :=
  accessBridge spectroscopy.2.2.2.2.2.2.2

end ResonantTransitionSpectroscopyModel

structure ResonantTransitionSpectroscopyTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (State : Type uState)
    (Drive : Type uDrive)
    (Frequency : Type uFrequency)
    (Probability : Type uProbability)
    (Readout : Type uReadout)
    (Quantity : Type uQuantity)
    (Regime : Type uRegime) where
  theory : Theory
  model : ResonantTransitionSpectroscopyModel
    System State Drive Frequency Probability Readout Quantity Regime

structure ResonantTransitionSpectroscopyWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (State : Type uState)
    (Drive : Type uDrive)
    (Frequency : Type uFrequency)
    (Probability : Type uProbability)
    (Readout : Type uReadout)
    (Quantity : Type uQuantity)
    (Regime : Type uRegime) where
  world : World
  model : ResonantTransitionSpectroscopyModel
    System State Drive Frequency Probability Readout Quantity Regime

inductive ResonantTransitionSpectroscopyClaim where
  | selectedResonantTransitionSemantics
  | distinctStates
  | controlledDrive
  | transitionSetup
  | transitionCalculation
  | characteristicFrequency
  | calculatedResponse
  | transitionRepresentation
  | establishedDrivenTransition
  | resonanceReadoutCalculation
  | resonantDrive
  | transitionReadout
  | resonanceLocated
  | establishedResonanceReadout
  | quantityExtractionCalculation
  | spectroscopicQuantityExtracted
  | routeApplicable
  | nonvacuousResonantTransitionSpectroscopy
  | establishedResonantTransitionSpectroscopy
deriving DecidableEq, Repr

structure ResonantTransitionSpectroscopyInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (State : Type uState)
    (Drive : Type uDrive)
    (Frequency : Type uFrequency)
    (Probability : Type uProbability)
    (Readout : Type uReadout)
    (Quantity : Type uQuantity)
    (Regime : Type uRegime) where
  theoryUsesSpectroscopyModel :
    Theory ->
      ResonantTransitionSpectroscopyModel
        System State Drive Frequency Probability Readout Quantity Regime ->
      Prop
  spectroscopyModelRepresentsWorld :
    ResonantTransitionSpectroscopyModel
        System State Drive Frequency Probability Readout Quantity Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      ResonantTransitionSpectroscopyModel
        System State Drive Frequency Probability Readout Quantity Regime ->
      ResonantTransitionSpectroscopyClaim -> Prop
  physicalClaim :
    World ->
      ResonantTransitionSpectroscopyModel
        System State Drive Frequency Probability Readout Quantity Regime ->
      ResonantTransitionSpectroscopyClaim -> Prop

/-- Context-owned semantics from which the exact selected model is built. -/
structure ResonantTransitionSpectroscopyContext
    (System : Type uSystem)
    (State : Type uState)
    (Drive : Type uDrive)
    (Frequency : Type uFrequency)
    (Probability : Type uProbability)
    (Readout : Type uReadout)
    (Quantity : Type uQuantity)
    (Regime : Type uRegime) where
  selectedSystem : System
  selectedInitialState : State
  selectedFinalState : State
  selectedDrive : Drive
  selectedDriveFrequency : Frequency
  selectedCharacteristicFrequency : Frequency
  selectedResponseProbability : Probability
  selectedResonanceReadout : Readout
  selectedSpectroscopicQuantity : Quantity
  selectedRegime : Regime
  statesDistinctAt : State -> State -> System -> Regime -> Prop
  controlledDriveAppliedAt : Drive -> System -> Regime -> Prop
  characteristicFrequencyCalculatedAt :
    Frequency -> State -> State -> System -> Regime -> Prop
  drivenResponseCalculatedAt :
    Probability -> State -> State -> Drive -> Frequency -> System -> Regime ->
      Prop
  responseRepresentsTransitionAt :
    Probability -> State -> State -> System -> Regime -> Prop
  driveResonantWithCharacteristicAt :
    Frequency -> Frequency -> System -> Regime -> Prop
  transitionReadoutEstablishedAt :
    Probability -> Readout -> System -> Regime -> Prop
  readoutLocatesResonanceAt :
    Readout -> Frequency -> Frequency -> System -> Regime -> Prop
  spectroscopicQuantityExtractedAt :
    Readout -> Frequency -> Quantity -> System -> Regime -> Prop

namespace ResonantTransitionSpectroscopyContext

variable
  {System : Type uSystem}
  {State : Type uState}
  {Drive : Type uDrive}
  {Frequency : Type uFrequency}
  {Probability : Type uProbability}
  {Readout : Type uReadout}
  {Quantity : Type uQuantity}
  {Regime : Type uRegime}
  (context : ResonantTransitionSpectroscopyContext
    System State Drive Frequency Probability Readout Quantity Regime)

def modelAt
    (system : System)
    (initialState finalState : State)
    (drive : Drive)
    (driveFrequency characteristicFrequency : Frequency)
    (responseProbability : Probability)
    (resonanceReadout : Readout)
    (spectroscopicQuantity : Quantity)
    (regime : Regime) :
    ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime where
  system := system
  initialState := initialState
  finalState := finalState
  drive := drive
  driveFrequency := driveFrequency
  characteristicFrequency := characteristicFrequency
  responseProbability := responseProbability
  resonanceReadout := resonanceReadout
  spectroscopicQuantity := spectroscopicQuantity
  regime := regime
  statesDistinctAt := context.statesDistinctAt
  controlledDriveAppliedAt := context.controlledDriveAppliedAt
  characteristicFrequencyCalculatedAt :=
    context.characteristicFrequencyCalculatedAt
  drivenResponseCalculatedAt := context.drivenResponseCalculatedAt
  responseRepresentsTransitionAt := context.responseRepresentsTransitionAt
  driveResonantWithCharacteristicAt :=
    context.driveResonantWithCharacteristicAt
  transitionReadoutEstablishedAt := context.transitionReadoutEstablishedAt
  readoutLocatesResonanceAt := context.readoutLocatesResonanceAt
  spectroscopicQuantityExtractedAt :=
    context.spectroscopicQuantityExtractedAt

def selectedModel :
    ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime :=
  context.modelAt context.selectedSystem context.selectedInitialState
    context.selectedFinalState context.selectedDrive
      context.selectedDriveFrequency context.selectedCharacteristicFrequency
        context.selectedResponseProbability context.selectedResonanceReadout
          context.selectedSpectroscopicQuantity context.selectedRegime

/-- Exact retention of all selected objects and all nine relation families. -/
def SelectedResonantTransitionSpectroscopySemanticsAt
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  model = context.selectedModel

def ControlledTransitionSetupAt
    (_context : ResonantTransitionSpectroscopyContext
      System State Drive Frequency Probability Readout Quantity Regime)
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  model.ControlledTransitionSetup

/--
The exact pre-calculation setup shared by the two source adapters. Grounding a
spectroscopy model requires the selected model, two distinct states, and an
actually applied controlled drive, but no calculated frequency or readout.
-/
def SelectedControlledTransitionSetupAt
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  context.SelectedResonantTransitionSpectroscopySemanticsAt model ∧
    context.ControlledTransitionSetupAt model

def TransitionCalculationAt
    (_context : ResonantTransitionSpectroscopyContext
      System State Drive Frequency Probability Readout Quantity Regime)
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  model.TransitionCalculation

def ResonanceReadoutCalculationAt
    (_context : ResonantTransitionSpectroscopyContext
      System State Drive Frequency Probability Readout Quantity Regime)
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  model.ResonanceReadoutCalculation

def QuantityExtractionCalculationAt
    (_context : ResonantTransitionSpectroscopyContext
      System State Drive Frequency Probability Readout Quantity Regime)
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  model.QuantityExtractionCalculation

def ResonantTransitionSpectroscopyRouteApplicableAt
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  context.SelectedResonantTransitionSpectroscopySemanticsAt model ∧
    model.TechnicalRouteApplicable

def EstablishedResonantTransitionSpectroscopyAt
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  context.SelectedResonantTransitionSpectroscopySemanticsAt model ∧
    model.NonvacuousResonantTransitionSpectroscopyAt

/-- The exact selected resonance-based extraction phenomenon. -/
def ResonanceBasedQuantityExtractionPhenomenonAt
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) :
    Prop :=
  context.SelectedResonantTransitionSpectroscopySemanticsAt model ∧
    model.NonvacuousResonantTransitionSpectroscopyAt

/--
The complete transition, readout, and quantity route structurally explains
the selected resonance-based extraction. The constraint and phenomenon remain
distinct proof-free types.
-/
def toStructuralExplanationContext
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) :
    StructuralExplanationContext
      (ResonantTransitionSpectroscopyModel
        System State Drive Frequency Probability Readout Quantity Regime)
      (ResonantTransitionSpectroscopyConstraint
        System State Drive Frequency Probability Readout Quantity Regime)
      (ResonanceBasedQuantityExtractionPhenomenon
        System State Drive Frequency Probability Readout Quantity Regime)
      (ResonantTransitionSpectroscopyExplanationScope System Regime) where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedResonantTransitionSpectroscopyConstraint ∧
        scope = model.selectedResonantTransitionSpectroscopyExplanationScope ∧
          context.ResonantTransitionSpectroscopyRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon =
          model.selectedResonanceBasedQuantityExtractionPhenomenon ∧
        scope = model.selectedResonantTransitionSpectroscopyExplanationScope ∧
          context.ResonanceBasedQuantityExtractionPhenomenonAt candidate

/-- The complete technical route explains the selected spectroscopy result. -/
def RouteStructuralResonantTransitionSpectroscopyExplanationAt
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) :
    Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedResonanceBasedQuantityExtractionPhenomenon
      model.selectedResonantTransitionSpectroscopyExplanationScope

/-!
The source-sensitive projection retains the same selected spectroscopy
objects and phenomenon while requiring one independently realized paper-local
derivation. Identical resonance outputs therefore do not identify the
apparatus and calculation that produced them.
-/
def toSourceSensitiveStructuralExplanationContext
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ResonantTransitionSpectroscopyModel
        System State Drive Frequency Probability Readout Quantity Regime)
      (ResonantTransitionSpectroscopyDerivationSourceConstraint
        System State Drive Frequency Probability Readout Quantity Regime
          Derivation)
      (ResonanceBasedQuantityExtractionPhenomenon
        System State Drive Frequency Probability Readout Quantity Regime)
      (ResonantTransitionSpectroscopyExplanationScope System Regime) where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedResonantTransitionSpectroscopyDerivationSourceConstraint
            sourceDerivation derivationObtains ∧
        scope = model.selectedResonantTransitionSpectroscopyExplanationScope ∧
          derivationObtains sourceDerivation ∧
            context.ResonantTransitionSpectroscopyRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon =
          model.selectedResonanceBasedQuantityExtractionPhenomenon ∧
        scope = model.selectedResonantTransitionSpectroscopyExplanationScope ∧
          context.ResonanceBasedQuantityExtractionPhenomenonAt candidate

/-- A source-sensitive explanation of resonance-based quantity extraction. -/
def RouteSourceStructuralResonantTransitionSpectroscopyExplanationAt
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains model
    model.selectedResonanceBasedQuantityExtractionPhenomenon
      model.selectedResonantTransitionSpectroscopyExplanationScope

theorem established_spectroscopy_iff_selected_nonvacuous
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) :
    context.EstablishedResonantTransitionSpectroscopyAt model ↔
      context.SelectedResonantTransitionSpectroscopySemanticsAt model ∧
        model.NonvacuousResonantTransitionSpectroscopyAt :=
  Iff.rfl

def ClaimHoldsAt
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime)
    (claim : ResonantTransitionSpectroscopyClaim) : Prop :=
  match claim with
  | .selectedResonantTransitionSemantics =>
      context.SelectedResonantTransitionSpectroscopySemanticsAt model
  | .distinctStates =>
      model.statesDistinctAt
        model.initialState model.finalState model.system model.regime
  | .controlledDrive =>
      model.controlledDriveAppliedAt model.drive model.system model.regime
  | .transitionSetup => context.ControlledTransitionSetupAt model
  | .transitionCalculation => context.TransitionCalculationAt model
  | .characteristicFrequency =>
      model.characteristicFrequencyCalculatedAt
        model.characteristicFrequency model.initialState model.finalState
          model.system model.regime
  | .calculatedResponse =>
      model.drivenResponseCalculatedAt
        model.responseProbability model.initialState model.finalState
          model.drive model.driveFrequency model.system model.regime
  | .transitionRepresentation =>
      model.responseRepresentsTransitionAt
        model.responseProbability model.initialState model.finalState
          model.system model.regime
  | .establishedDrivenTransition => model.DrivenTransitionResult
  | .resonanceReadoutCalculation =>
      context.ResonanceReadoutCalculationAt model
  | .resonantDrive =>
      model.driveResonantWithCharacteristicAt
        model.driveFrequency model.characteristicFrequency model.system
          model.regime
  | .transitionReadout =>
      model.transitionReadoutEstablishedAt
        model.responseProbability model.resonanceReadout model.system
          model.regime
  | .resonanceLocated =>
      model.readoutLocatesResonanceAt
        model.resonanceReadout model.driveFrequency
          model.characteristicFrequency model.system model.regime
  | .establishedResonanceReadout => model.ResonanceReadoutResult
  | .quantityExtractionCalculation =>
      context.QuantityExtractionCalculationAt model
  | .spectroscopicQuantityExtracted =>
      model.spectroscopicQuantityExtractedAt
        model.resonanceReadout model.characteristicFrequency
          model.spectroscopicQuantity model.system model.regime
  | .routeApplicable =>
      context.ResonantTransitionSpectroscopyRouteApplicableAt model
  | .nonvacuousResonantTransitionSpectroscopy =>
      model.NonvacuousResonantTransitionSpectroscopyAt
  | .establishedResonantTransitionSpectroscopy =>
      context.EstablishedResonantTransitionSpectroscopyAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation : ResonantTransitionSpectroscopyInterpretation
      Theory World System State Drive Frequency Probability Readout Quantity
        Regime) :
    TheoryModelContext
      (ResonantTransitionSpectroscopyWorld
        World System State Drive Frequency Probability Readout Quantity Regime)
      (ResonantTransitionSpectroscopyTheory
        Theory System State Drive Frequency Probability Readout Quantity Regime)
      (ResonantTransitionSpectroscopyModel
        System State Drive Frequency Probability Readout Quantity Regime)
      ResonantTransitionSpectroscopyClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedControlledTransitionSetupAt model ∧
        interpretation.theoryUsesSpectroscopyModel theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedControlledTransitionSetupAt model ∧
        interpretation.spectroscopyModelRepresentsWorld model world.world
  modelEntails model claim _scope := context.ClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesSpectroscopyModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.spectroscopyModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def spectroscopyTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) :
    ResonantTransitionSpectroscopyTheory
      Theory System State Drive Frequency Probability Readout Quantity Regime :=
  ⟨theory, model⟩

def spectroscopyWorldAt
    {World : Type uWorld}
    (world : World)
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) :
    ResonantTransitionSpectroscopyWorld
      World System State Drive Frequency Probability Readout Quantity Regime :=
  ⟨world, model⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation : ResonantTransitionSpectroscopyInterpretation
      Theory World System State Drive Frequency Probability Readout Quantity
        Regime)
    (theory : Theory)
    (world : World)
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (spectroscopyTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (spectroscopyWorldAt world model) ()

def TheoryModelGroundedResonantTransitionSpectroscopyAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation : ResonantTransitionSpectroscopyInterpretation
      Theory World System State Drive Frequency Probability Readout Quantity
        Regime)
    (theory : Theory)
    (world : World)
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime) : Prop :=
  context.EstablishedResonantTransitionSpectroscopyAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculations_make_route_applicable
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (selectedSetup : context.SelectedControlledTransitionSetupAt model)
    (transition : context.TransitionCalculationAt model)
    (readout : context.ResonanceReadoutCalculationAt model)
    (quantity : context.QuantityExtractionCalculationAt model) :
    context.ResonantTransitionSpectroscopyRouteApplicableAt model :=
  ⟨selectedSetup.1, selectedSetup.2, transition, readout, quantity⟩

theorem applicable_route_establishes_nonvacuous_resonant_transition_spectroscopy
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (applicable :
      context.ResonantTransitionSpectroscopyRouteApplicableAt model) :
    model.NonvacuousResonantTransitionSpectroscopyAt := by
  rcases applicable with
    ⟨_selected, setup, transitionCalculation, readoutCalculation,
      quantityCalculation⟩
  rcases transitionCalculation setup with
    ⟨characteristicFrequency, calculatedResponse, representation⟩
  have transition : model.DrivenTransitionResult :=
    ⟨setup, characteristicFrequency, calculatedResponse, representation⟩
  rcases readoutCalculation transition with
    ⟨resonantDrive, transitionReadout, resonanceLocated⟩
  have readout : model.ResonanceReadoutResult :=
    ⟨transition, resonantDrive, transitionReadout, resonanceLocated⟩
  exact
    ⟨setup, characteristicFrequency, calculatedResponse,
      representation, resonantDrive, transitionReadout, resonanceLocated,
      quantityCalculation readout⟩

theorem applicable_route_establishes_resonant_transition_spectroscopy
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (applicable :
      context.ResonantTransitionSpectroscopyRouteApplicableAt model) :
    context.EstablishedResonantTransitionSpectroscopyAt model :=
  ⟨applicable.1,
    context
      |>.applicable_route_establishes_nonvacuous_resonant_transition_spectroscopy
        applicable⟩

/-- The complete route directly realizes the ordinary structural explanation. -/
theorem applicable_route_realizes_structural_resonant_spectroscopy_explanation
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (applicable :
      context.ResonantTransitionSpectroscopyRouteApplicableAt model) :
    context.RouteStructuralResonantTransitionSpectroscopyExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedResonantTransitionSpectroscopyConstraint
      model.selectedResonanceBasedQuantityExtractionPhenomenon
        model.selectedResonantTransitionSpectroscopyExplanationScope
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _constraint, _scope, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl, candidateRoute.1,
        context
          |>.applicable_route_establishes_nonvacuous_resonant_transition_spectroscopy
            candidateRoute⟩

/--
A realized paper-local derivation and the complete technical route establish
the source-sensitive explanation directly. No established spectroscopy
endpoint or ordinary explanation is consumed.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_resonant_spectroscopy_explanation
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.ResonantTransitionSpectroscopyRouteApplicableAt model) :
    context.RouteSourceStructuralResonantTransitionSpectroscopyExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model
        |>.selectedResonantTransitionSpectroscopyDerivationSourceConstraint
          sourceDerivation derivationObtains)
      model.selectedResonanceBasedQuantityExtractionPhenomenon
        model.selectedResonantTransitionSpectroscopyExplanationScope
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _constraint, _scope, _source, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl, candidateRoute.1,
        context
          |>.applicable_route_establishes_nonvacuous_resonant_transition_spectroscopy
            candidateRoute⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_resonant_spectroscopy_explanation_exposes_derivation
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralResonantTransitionSpectroscopyExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary resonant-
transition spectroscopy explanation.
-/
theorem
    source_structural_resonant_spectroscopy_explanation_entails_ordinary_explanation
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralResonantTransitionSpectroscopyExplanationAt
        model sourceDerivation derivationObtains) :
    context.RouteStructuralResonantTransitionSpectroscopyExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context.applicable_route_realizes_structural_resonant_spectroscopy_explanation
      satisfied.2.2.2.2

theorem established_spectroscopy_exposes_selected_semantics
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (established :
      context.EstablishedResonantTransitionSpectroscopyAt model) :
    context.SelectedResonantTransitionSpectroscopySemanticsAt model :=
  established.1

theorem established_spectroscopy_exposes_selected_controlled_transition_setup
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (established :
      context.EstablishedResonantTransitionSpectroscopyAt model) :
    context.SelectedControlledTransitionSetupAt model :=
  ⟨established.1, established.2.1⟩

theorem established_spectroscopy_exposes_transition_calculation
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (established :
      context.EstablishedResonantTransitionSpectroscopyAt model) :
    context.TransitionCalculationAt model :=
  fun _setup =>
    ⟨established.2.2.1, established.2.2.2.1,
      established.2.2.2.2.1⟩

theorem established_spectroscopy_exposes_readout_calculation
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (established :
      context.EstablishedResonantTransitionSpectroscopyAt model) :
    context.ResonanceReadoutCalculationAt model :=
  fun _transition =>
    ⟨established.2.2.2.2.2.1,
      established.2.2.2.2.2.2.1,
      established.2.2.2.2.2.2.2.1⟩

theorem established_spectroscopy_exposes_quantity_calculation
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (established :
      context.EstablishedResonantTransitionSpectroscopyAt model) :
    context.QuantityExtractionCalculationAt model :=
  fun _readout => established.2.2.2.2.2.2.2.2

theorem established_spectroscopy_exposes_complete_route
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (established :
      context.EstablishedResonantTransitionSpectroscopyAt model) :
    context.ResonantTransitionSpectroscopyRouteApplicableAt model :=
  ⟨established.1, established.2.1,
    context.established_spectroscopy_exposes_transition_calculation established,
    context.established_spectroscopy_exposes_readout_calculation established,
    context.established_spectroscopy_exposes_quantity_calculation established⟩

theorem established_spectroscopy_exposes_driven_transition
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (established :
      context.EstablishedResonantTransitionSpectroscopyAt model) :
    model.DrivenTransitionResult :=
  ⟨established.2.1, established.2.2.1, established.2.2.2.1,
    established.2.2.2.2.1⟩

theorem established_spectroscopy_exposes_resonance_readout
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (established :
      context.EstablishedResonantTransitionSpectroscopyAt model) :
    model.ResonanceReadoutResult :=
  ⟨context.established_spectroscopy_exposes_driven_transition established,
    established.2.2.2.2.2.1,
    established.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2.1⟩

theorem established_spectroscopy_exposes_quantity_extraction
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (established :
      context.EstablishedResonantTransitionSpectroscopyAt model) :
    model.spectroscopicQuantityExtractedAt
      model.resonanceReadout model.characteristicFrequency
        model.spectroscopicQuantity model.system model.regime :=
  established.2.2.2.2.2.2.2.2

theorem established_spectroscopy_exhibits_nonvacuous_resonant_transition_spectroscopy
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (established :
      context.EstablishedResonantTransitionSpectroscopyAt model) :
    model.NonvacuousResonantTransitionSpectroscopyAt :=
  established.2

theorem established_spectroscopy_with_operational_access_semantics_realizes_access
    {AccessQuantity : Type uAccessQuantity}
    {Procedure : Type uProcedure} {Apparatus : Type uApparatus}
    {Agent : Type uAgent}
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (accessContext :
      PhysicsLogic.Philosophy.Observability.OperationalAccessContext
        System AccessQuantity Procedure Apparatus Agent Regime)
    (agent : Agent) (accessQuantity : AccessQuantity)
    (established :
      context.EstablishedResonantTransitionSpectroscopyAt model)
    (accessBridge :
      model.spectroscopicQuantityExtractedAt
          model.resonanceReadout model.characteristicFrequency
            model.spectroscopicQuantity model.system model.regime →
        accessContext.OperationallyAccessible
          agent accessQuantity model.system model.regime) :
    accessContext.OperationallyAccessible
      agent accessQuantity model.system model.regime :=
  model
    |>.nonvacuous_spectroscopy_with_operational_access_semantics_realizes_access
      accessContext agent accessQuantity established.2 accessBridge

theorem established_spectroscopy_realizes_every_shared_claim
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (established :
      context.EstablishedResonantTransitionSpectroscopyAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  have selectedSetup :=
    context
      |>.established_spectroscopy_exposes_selected_controlled_transition_setup
        established
  have transitionCalculation :=
    context.established_spectroscopy_exposes_transition_calculation established
  have transition :=
    context.established_spectroscopy_exposes_driven_transition established
  have readoutCalculation :=
    context.established_spectroscopy_exposes_readout_calculation established
  have readout :=
    context.established_spectroscopy_exposes_resonance_readout established
  have quantityCalculation :=
    context.established_spectroscopy_exposes_quantity_calculation established
  have quantityExtracted :=
    context.established_spectroscopy_exposes_quantity_extraction established
  have route :=
    context.established_spectroscopy_exposes_complete_route established
  intro claim
  cases claim with
  | selectedResonantTransitionSemantics => exact established.1
  | distinctStates => exact selectedSetup.2.1
  | controlledDrive => exact selectedSetup.2.2
  | transitionSetup => exact selectedSetup.2
  | transitionCalculation => exact transitionCalculation
  | characteristicFrequency => exact transition.2.1
  | calculatedResponse => exact transition.2.2.1
  | transitionRepresentation => exact transition.2.2.2
  | establishedDrivenTransition => exact transition
  | resonanceReadoutCalculation => exact readoutCalculation
  | resonantDrive => exact readout.2.1
  | transitionReadout => exact readout.2.2.1
  | resonanceLocated => exact readout.2.2.2
  | establishedResonanceReadout => exact readout
  | quantityExtractionCalculation => exact quantityCalculation
  | spectroscopicQuantityExtracted => exact quantityExtracted
  | routeApplicable => exact route
  | nonvacuousResonantTransitionSpectroscopy => exact established.2
  | establishedResonantTransitionSpectroscopy => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation : ResonantTransitionSpectroscopyInterpretation
      Theory World System State Drive Frequency Probability Readout Quantity
        Regime)
    (theory : Theory)
    (world : World)
    (model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime)
    (selectedSetup : context.SelectedControlledTransitionSetupAt model)
    (theoryUses :
      interpretation.theoryUsesSpectroscopyModel theory model)
    (represents :
      interpretation.spectroscopyModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion⟩

theorem theory_model_grounding_exposes_selected_controlled_transition_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation : ResonantTransitionSpectroscopyInterpretation
      Theory World System State Drive Frequency Probability Readout Quantity
        Regime}
    {theory : Theory}
    {world : World}
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedControlledTransitionSetupAt model :=
  grounding.1.1.2.1

theorem established_spectroscopy_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation : ResonantTransitionSpectroscopyInterpretation
      Theory World System State Drive Frequency Probability Readout Quantity
        Regime)
    {theory : Theory}
    {world : World}
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (established :
      context.EstablishedResonantTransitionSpectroscopyAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedResonantTransitionSpectroscopyAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_spectroscopy_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation : ResonantTransitionSpectroscopyInterpretation
      Theory World System State Drive Frequency Probability Readout Quantity
        Regime}
    {theory : Theory}
    {world : World}
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (grounded :
      context.TheoryModelGroundedResonantTransitionSpectroscopyAt
        interpretation theory world model) :
    context.ResonantTransitionSpectroscopyRouteApplicableAt model :=
  context.established_spectroscopy_exposes_complete_route grounded.1

theorem grounded_spectroscopy_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation : ResonantTransitionSpectroscopyInterpretation
      Theory World System State Drive Frequency Probability Readout Quantity
        Regime}
    {theory : Theory}
    {world : World}
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (grounded :
      context.TheoryModelGroundedResonantTransitionSpectroscopyAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_spectroscopy_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation : ResonantTransitionSpectroscopyInterpretation
      Theory World System State Drive Frequency Probability Readout Quantity
        Regime}
    {theory : Theory}
    {world : World}
    {model : ResonantTransitionSpectroscopyModel
      System State Drive Frequency Probability Readout Quantity Regime}
    (grounded :
      context.TheoryModelGroundedResonantTransitionSpectroscopyAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (spectroscopyTheoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (spectroscopyWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    context.established_spectroscopy_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelConclusion,
      grounded.2.2.2 claim modelConclusion⟩

namespace Countermodels

structure ReducedSpectroscopyStageReadout where
  appliedDriveAmplitude : Nat
  calculatedTransitionCount : Nat
  representedTransitionCount : Nat
  detectorCount : Nat
  locatedResonanceBin : Nat
  extractedSpectroscopicQuantity : Nat

def driveWithoutCalculatedTransitionReadout :
    ReducedSpectroscopyStageReadout where
  appliedDriveAmplitude := 1
  calculatedTransitionCount := 0
  representedTransitionCount := 0
  detectorCount := 0
  locatedResonanceBin := 0
  extractedSpectroscopicQuantity := 0

def calculatedResponseWithoutRepresentationReadout :
    ReducedSpectroscopyStageReadout where
  appliedDriveAmplitude := 1
  calculatedTransitionCount := 1
  representedTransitionCount := 0
  detectorCount := 0
  locatedResonanceBin := 0
  extractedSpectroscopicQuantity := 0

def transitionWithoutDetectorCountsReadout :
    ReducedSpectroscopyStageReadout where
  appliedDriveAmplitude := 1
  calculatedTransitionCount := 1
  representedTransitionCount := 1
  detectorCount := 0
  locatedResonanceBin := 0
  extractedSpectroscopicQuantity := 0

def detectorWithoutLocatedResonanceReadout :
    ReducedSpectroscopyStageReadout where
  appliedDriveAmplitude := 1
  calculatedTransitionCount := 1
  representedTransitionCount := 1
  detectorCount := 1
  locatedResonanceBin := 0
  extractedSpectroscopicQuantity := 0

def locatedResonanceWithoutExtractedQuantityReadout :
    ReducedSpectroscopyStageReadout where
  appliedDriveAmplitude := 1
  calculatedTransitionCount := 1
  representedTransitionCount := 1
  detectorCount := 1
  locatedResonanceBin := 1
  extractedSpectroscopicQuantity := 0

def driveWithoutCalculation :
    ResonantTransitionSpectroscopyContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedInitialState := ()
  selectedFinalState := ()
  selectedDrive := ()
  selectedDriveFrequency := ()
  selectedCharacteristicFrequency := ()
  selectedResponseProbability := ()
  selectedResonanceReadout := ()
  selectedSpectroscopicQuantity := ()
  selectedRegime := ()
  statesDistinctAt := fun _ _ _ _ => True
  controlledDriveAppliedAt := fun _ _ _ => True
  characteristicFrequencyCalculatedAt := fun _ _ _ _ _ => False
  drivenResponseCalculatedAt := fun _ _ _ _ _ _ _ =>
    driveWithoutCalculatedTransitionReadout.calculatedTransitionCount =
      driveWithoutCalculatedTransitionReadout.appliedDriveAmplitude
  responseRepresentsTransitionAt := fun _ _ _ _ _ => False
  driveResonantWithCharacteristicAt := fun _ _ _ _ => False
  transitionReadoutEstablishedAt := fun _ _ _ _ => False
  readoutLocatesResonanceAt := fun _ _ _ _ _ => False
  spectroscopicQuantityExtractedAt := fun _ _ _ _ _ => False

def driveWithoutCalculationModel :
    ResonantTransitionSpectroscopyModel
      Unit Unit Unit Unit Unit Unit Unit Unit :=
  driveWithoutCalculation.selectedModel

theorem controlled_drive_does_not_supply_transition_calculation :
    driveWithoutCalculationModel.ControlledTransitionSetup ∧
      ¬driveWithoutCalculationModel.drivenResponseCalculatedAt
        () () () () () () () := by
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  intro response
  have impossible : (0 : Nat) = 1 := response
  exact Nat.noConfusion impossible

def responseWithoutRepresentation :
    ResonantTransitionSpectroscopyContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedInitialState := ()
  selectedFinalState := ()
  selectedDrive := ()
  selectedDriveFrequency := ()
  selectedCharacteristicFrequency := ()
  selectedResponseProbability := ()
  selectedResonanceReadout := ()
  selectedSpectroscopicQuantity := ()
  selectedRegime := ()
  statesDistinctAt := fun _ _ _ _ => True
  controlledDriveAppliedAt := fun _ _ _ => True
  characteristicFrequencyCalculatedAt := fun _ _ _ _ _ => True
  drivenResponseCalculatedAt := fun _ _ _ _ _ _ _ =>
    calculatedResponseWithoutRepresentationReadout.calculatedTransitionCount =
      calculatedResponseWithoutRepresentationReadout.appliedDriveAmplitude
  responseRepresentsTransitionAt := fun _ _ _ _ _ =>
    calculatedResponseWithoutRepresentationReadout.representedTransitionCount =
      calculatedResponseWithoutRepresentationReadout.calculatedTransitionCount
  driveResonantWithCharacteristicAt := fun _ _ _ _ => False
  transitionReadoutEstablishedAt := fun _ _ _ _ => False
  readoutLocatesResonanceAt := fun _ _ _ _ _ => False
  spectroscopicQuantityExtractedAt := fun _ _ _ _ _ => False

def responseWithoutRepresentationModel :
    ResonantTransitionSpectroscopyModel
      Unit Unit Unit Unit Unit Unit Unit Unit :=
  responseWithoutRepresentation.selectedModel

theorem calculated_response_does_not_supply_transition_representation :
    responseWithoutRepresentationModel.drivenResponseCalculatedAt
        () () () () () () () ∧
      ¬responseWithoutRepresentationModel.responseRepresentsTransitionAt
        () () () () () := by
  constructor
  · change (1 : Nat) = 1
    rfl
  · intro representation
    have impossible : (0 : Nat) = 1 := representation
    exact Nat.noConfusion impossible

def transitionWithoutReadout :
    ResonantTransitionSpectroscopyContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedInitialState := ()
  selectedFinalState := ()
  selectedDrive := ()
  selectedDriveFrequency := ()
  selectedCharacteristicFrequency := ()
  selectedResponseProbability := ()
  selectedResonanceReadout := ()
  selectedSpectroscopicQuantity := ()
  selectedRegime := ()
  statesDistinctAt := fun _ _ _ _ => True
  controlledDriveAppliedAt := fun _ _ _ => True
  characteristicFrequencyCalculatedAt := fun _ _ _ _ _ => True
  drivenResponseCalculatedAt := fun _ _ _ _ _ _ _ => True
  responseRepresentsTransitionAt := fun _ _ _ _ _ => True
  driveResonantWithCharacteristicAt := fun _ _ _ _ => True
  transitionReadoutEstablishedAt := fun _ _ _ _ =>
    transitionWithoutDetectorCountsReadout.detectorCount =
      transitionWithoutDetectorCountsReadout.calculatedTransitionCount
  readoutLocatesResonanceAt := fun _ _ _ _ _ => False
  spectroscopicQuantityExtractedAt := fun _ _ _ _ _ => False

def transitionWithoutReadoutModel :
    ResonantTransitionSpectroscopyModel
      Unit Unit Unit Unit Unit Unit Unit Unit :=
  transitionWithoutReadout.selectedModel

theorem established_transition_does_not_supply_physical_readout :
    transitionWithoutReadoutModel.DrivenTransitionResult ∧
      ¬transitionWithoutReadoutModel.transitionReadoutEstablishedAt
        () () () () := by
  refine ⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩, ?_⟩
  intro readout
  have impossible : (0 : Nat) = 1 := readout
  exact Nat.noConfusion impossible

def readoutWithoutResonanceLocation :
    ResonantTransitionSpectroscopyContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedInitialState := ()
  selectedFinalState := ()
  selectedDrive := ()
  selectedDriveFrequency := ()
  selectedCharacteristicFrequency := ()
  selectedResponseProbability := ()
  selectedResonanceReadout := ()
  selectedSpectroscopicQuantity := ()
  selectedRegime := ()
  statesDistinctAt := fun _ _ _ _ => True
  controlledDriveAppliedAt := fun _ _ _ => True
  characteristicFrequencyCalculatedAt := fun _ _ _ _ _ => True
  drivenResponseCalculatedAt := fun _ _ _ _ _ _ _ => True
  responseRepresentsTransitionAt := fun _ _ _ _ _ => True
  driveResonantWithCharacteristicAt := fun _ _ _ _ => True
  transitionReadoutEstablishedAt := fun _ _ _ _ =>
    detectorWithoutLocatedResonanceReadout.detectorCount =
      detectorWithoutLocatedResonanceReadout.calculatedTransitionCount
  readoutLocatesResonanceAt := fun _ _ _ _ _ =>
    detectorWithoutLocatedResonanceReadout.locatedResonanceBin =
      detectorWithoutLocatedResonanceReadout.detectorCount
  spectroscopicQuantityExtractedAt := fun _ _ _ _ _ => False

def readoutWithoutResonanceLocationModel :
    ResonantTransitionSpectroscopyModel
      Unit Unit Unit Unit Unit Unit Unit Unit :=
  readoutWithoutResonanceLocation.selectedModel

theorem transition_readout_does_not_by_itself_locate_resonance :
    readoutWithoutResonanceLocationModel.transitionReadoutEstablishedAt
        () () () () ∧
      ¬readoutWithoutResonanceLocationModel.readoutLocatesResonanceAt
        () () () () () := by
  constructor
  · change (1 : Nat) = 1
    rfl
  · intro location
    have impossible : (0 : Nat) = 1 := location
    exact Nat.noConfusion impossible

def locatedResonanceWithoutQuantity :
    ResonantTransitionSpectroscopyContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedInitialState := ()
  selectedFinalState := ()
  selectedDrive := ()
  selectedDriveFrequency := ()
  selectedCharacteristicFrequency := ()
  selectedResponseProbability := ()
  selectedResonanceReadout := ()
  selectedSpectroscopicQuantity := ()
  selectedRegime := ()
  statesDistinctAt := fun _ _ _ _ => True
  controlledDriveAppliedAt := fun _ _ _ => True
  characteristicFrequencyCalculatedAt := fun _ _ _ _ _ => True
  drivenResponseCalculatedAt := fun _ _ _ _ _ _ _ => True
  responseRepresentsTransitionAt := fun _ _ _ _ _ => True
  driveResonantWithCharacteristicAt := fun _ _ _ _ => True
  transitionReadoutEstablishedAt := fun _ _ _ _ => True
  readoutLocatesResonanceAt := fun _ _ _ _ _ => True
  spectroscopicQuantityExtractedAt := fun _ _ _ _ _ =>
    locatedResonanceWithoutExtractedQuantityReadout.extractedSpectroscopicQuantity =
      locatedResonanceWithoutExtractedQuantityReadout.locatedResonanceBin

def locatedResonanceWithoutQuantityModel :
    ResonantTransitionSpectroscopyModel
      Unit Unit Unit Unit Unit Unit Unit Unit :=
  locatedResonanceWithoutQuantity.selectedModel

theorem resonance_location_does_not_supply_quantity_extraction :
    locatedResonanceWithoutQuantityModel.ResonanceReadoutResult ∧
      ¬locatedResonanceWithoutQuantityModel.spectroscopicQuantityExtractedAt
        () () () () () := by
  refine ⟨⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩,
      trivial, trivial, trivial⟩, ?_⟩
  intro quantity
  have impossible : (0 : Nat) = 1 := quantity
  exact Nat.noConfusion impossible

def vacuousCalculationsWithoutSetup :
    ResonantTransitionSpectroscopyContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedInitialState := ()
  selectedFinalState := ()
  selectedDrive := ()
  selectedDriveFrequency := ()
  selectedCharacteristicFrequency := ()
  selectedResponseProbability := ()
  selectedResonanceReadout := ()
  selectedSpectroscopicQuantity := ()
  selectedRegime := ()
  statesDistinctAt := fun _ _ _ _ => False
  controlledDriveAppliedAt := fun _ _ _ => False
  characteristicFrequencyCalculatedAt := fun _ _ _ _ _ => False
  drivenResponseCalculatedAt := fun _ _ _ _ _ _ _ => False
  responseRepresentsTransitionAt := fun _ _ _ _ _ => False
  driveResonantWithCharacteristicAt := fun _ _ _ _ => False
  transitionReadoutEstablishedAt := fun _ _ _ _ => False
  readoutLocatesResonanceAt := fun _ _ _ _ _ => False
  spectroscopicQuantityExtractedAt := fun _ _ _ _ _ => False

def vacuousCalculationsWithoutSetupModel :
    ResonantTransitionSpectroscopyModel
      Unit Unit Unit Unit Unit Unit Unit Unit :=
  vacuousCalculationsWithoutSetup.selectedModel

theorem implication_valued_calculations_without_setup_are_not_applicable :
    vacuousCalculationsWithoutSetupModel.TransitionCalculation ∧
      vacuousCalculationsWithoutSetupModel.ResonanceReadoutCalculation ∧
        vacuousCalculationsWithoutSetupModel.QuantityExtractionCalculation ∧
          ¬(vacuousCalculationsWithoutSetup
            |>.ResonantTransitionSpectroscopyRouteApplicableAt
              vacuousCalculationsWithoutSetupModel) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro transition
    exact False.elim transition.1.1
  · intro readout
    exact False.elim readout.1.1.1
  · intro applicable
    exact applicable.2.1.1

theorem implication_valued_calculations_without_setup_do_not_exhibit_nonvacuous_spectroscopy :
    ¬(vacuousCalculationsWithoutSetupModel
      |>.NonvacuousResonantTransitionSpectroscopyAt) := by
  simp [ResonantTransitionSpectroscopyModel.NonvacuousResonantTransitionSpectroscopyAt,
    vacuousCalculationsWithoutSetupModel, vacuousCalculationsWithoutSetup,
    ResonantTransitionSpectroscopyModel.ControlledTransitionSetup,
    selectedModel, modelAt]

def completedSpectroscopy :
    ResonantTransitionSpectroscopyContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedInitialState := ()
  selectedFinalState := ()
  selectedDrive := ()
  selectedDriveFrequency := ()
  selectedCharacteristicFrequency := ()
  selectedResponseProbability := ()
  selectedResonanceReadout := ()
  selectedSpectroscopicQuantity := ()
  selectedRegime := ()
  statesDistinctAt := fun _ _ _ _ => True
  controlledDriveAppliedAt := fun _ _ _ => True
  characteristicFrequencyCalculatedAt := fun _ _ _ _ _ => True
  drivenResponseCalculatedAt := fun _ _ _ _ _ _ _ => True
  responseRepresentsTransitionAt := fun _ _ _ _ _ => True
  driveResonantWithCharacteristicAt := fun _ _ _ _ => True
  transitionReadoutEstablishedAt := fun _ _ _ _ => True
  readoutLocatesResonanceAt := fun _ _ _ _ _ => True
  spectroscopicQuantityExtractedAt := fun _ _ _ _ _ => True

def completedSpectroscopyModel :
    ResonantTransitionSpectroscopyModel
      Unit Unit Unit Unit Unit Unit Unit Unit :=
  completedSpectroscopy.selectedModel

def completedSpectroscopyRoute :
    completedSpectroscopy.ResonantTransitionSpectroscopyRouteApplicableAt
      completedSpectroscopyModel := by
  refine ⟨rfl, ⟨trivial, trivial⟩, ?_, ?_, ?_⟩
  · intro _setup
    exact ⟨trivial, trivial, trivial⟩
  · intro _transition
    exact ⟨trivial, trivial, trivial⟩
  · intro _readout
    trivial

def establishedCompletedSpectroscopy :
    completedSpectroscopy.EstablishedResonantTransitionSpectroscopyAt
      completedSpectroscopyModel :=
  completedSpectroscopy
    |>.applicable_route_establishes_resonant_transition_spectroscopy
      completedSpectroscopyRoute

/-!
A complete selected route and its ordinary structural explanation do not
determine whether the result came from Rabi's gradient-refocusing apparatus,
Ramsey's separated-field interference, or any other paper-local derivation.
-/
theorem
    completed_spectroscopy_and_route_without_source_derivation_have_no_source_structural_explanation :
    completedSpectroscopy.EstablishedResonantTransitionSpectroscopyAt
        completedSpectroscopyModel ∧
      completedSpectroscopy.ResonantTransitionSpectroscopyRouteApplicableAt
          completedSpectroscopyModel ∧
        completedSpectroscopy.RouteStructuralResonantTransitionSpectroscopyExplanationAt
            completedSpectroscopyModel ∧
          ¬completedSpectroscopy.RouteSourceStructuralResonantTransitionSpectroscopyExplanationAt
            completedSpectroscopyModel () (fun _ : Unit => False) := by
  have ordinary :=
    completedSpectroscopy
      |>.applicable_route_realizes_structural_resonant_spectroscopy_explanation
        completedSpectroscopyRoute
  refine
    ⟨establishedCompletedSpectroscopy, completedSpectroscopyRoute, ordinary,
      ?_⟩
  intro sourced
  exact
    completedSpectroscopy
      |>.source_structural_resonant_spectroscopy_explanation_exposes_derivation
        sourced

theorem completed_spectroscopy_exhibits_nonvacuous_resonant_transition_spectroscopy :
    completedSpectroscopyModel.NonvacuousResonantTransitionSpectroscopyAt :=
  completedSpectroscopy
    |>.established_spectroscopy_exhibits_nonvacuous_resonant_transition_spectroscopy
      establishedCompletedSpectroscopy

/--
The complete technical route extracts its selected quantity, while this
independent access context supplies no measuring procedure. Technical
extraction therefore cannot manufacture operational accessibility.
-/
def inaccessibleOperationalAccess :
    PhysicsLogic.Philosophy.Observability.OperationalAccessContext
      Unit Unit Unit Unit Unit Unit where
  procedureMeasures := fun _procedure _quantity _system _regime => False
  apparatusImplements := fun _apparatus _procedure _regime => True
  accessibleTo := fun _agent _apparatus _regime => True

theorem completed_spectroscopy_and_extracted_quantity_do_not_supply_operational_access :
    completedSpectroscopy.EstablishedResonantTransitionSpectroscopyAt
        completedSpectroscopyModel ∧
      completedSpectroscopyModel.spectroscopicQuantityExtractedAt
          completedSpectroscopyModel.resonanceReadout
            completedSpectroscopyModel.characteristicFrequency
              completedSpectroscopyModel.spectroscopicQuantity
                completedSpectroscopyModel.system
                  completedSpectroscopyModel.regime ∧
        ¬inaccessibleOperationalAccess.OperationallyAccessible
          () () () () := by
  refine ⟨establishedCompletedSpectroscopy, ?_, ?_⟩
  · exact
      completedSpectroscopy
        |>.established_spectroscopy_exposes_quantity_extraction
          establishedCompletedSpectroscopy
  · intro accessible
    rcases accessible with
      ⟨_procedure, _apparatus, measures, _implements, _available⟩
    exact measures

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def theoryRejectsEstablishedSpectroscopy :
    ResonantTransitionSpectroscopyInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesSpectroscopyModel := fun _ _ => True
  spectroscopyModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .establishedResonantTransitionSpectroscopy => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_technical_route_does_not_supply_grounding :
    completedSpectroscopy.EstablishedResonantTransitionSpectroscopyAt
        completedSpectroscopyModel ∧
      ¬completedSpectroscopy.TheoryModelGroundingAt
        theoryRejectsEstablishedSpectroscopy
          .selected .selected completedSpectroscopyModel := by
  refine ⟨establishedCompletedSpectroscopy, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      .establishedResonantTransitionSpectroscopy
        establishedCompletedSpectroscopy
  exact transferred.2

def declaredSpectroscopyClaimsInterpretation :
    ResonantTransitionSpectroscopyInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesSpectroscopyModel := fun _ _ => True
  spectroscopyModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredClaimsGroundingWithoutRoute :
    driveWithoutCalculation.TheoryModelGroundingAt
      declaredSpectroscopyClaimsInterpretation
        TestTheory.selected TestWorld.selected
          driveWithoutCalculationModel := by
  apply
    driveWithoutCalculation
      |>.theory_model_inputs_establish_grounding
        declaredSpectroscopyClaimsInterpretation
  · exact ⟨rfl, controlled_drive_does_not_supply_transition_calculation.1⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_spectroscopy_route :
    driveWithoutCalculation.TheoryModelGroundingAt
        declaredSpectroscopyClaimsInterpretation
          TestTheory.selected TestWorld.selected
            driveWithoutCalculationModel ∧
      ¬(driveWithoutCalculation
        |>.ResonantTransitionSpectroscopyRouteApplicableAt
          driveWithoutCalculationModel) :=
  ⟨declaredClaimsGroundingWithoutRoute,
    fun route => (route.2.2.1 route.2.1).1⟩

theorem exact_selection_without_controlled_transition_cannot_ground_model :
    (vacuousCalculationsWithoutSetup
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          vacuousCalculationsWithoutSetupModel) ∧
      ¬vacuousCalculationsWithoutSetup.SelectedControlledTransitionSetupAt
        vacuousCalculationsWithoutSetupModel ∧
      ¬vacuousCalculationsWithoutSetup.TheoryModelGroundingAt
        declaredSpectroscopyClaimsInterpretation
          TestTheory.selected TestWorld.selected
            vacuousCalculationsWithoutSetupModel := by
  have absentSetup :
      ¬vacuousCalculationsWithoutSetup.SelectedControlledTransitionSetupAt
        vacuousCalculationsWithoutSetupModel := by
    intro setup
    exact setup.2.1
  refine ⟨rfl, absentSetup, ?_⟩
  intro grounding
  exact absentSetup
    (vacuousCalculationsWithoutSetup
      |>.theory_model_grounding_exposes_selected_controlled_transition_setup
        grounding)

theorem controlled_transition_can_ground_without_spectroscopy_outputs :
    driveWithoutCalculation.TheoryModelGroundingAt
        declaredSpectroscopyClaimsInterpretation
          TestTheory.selected TestWorld.selected
            driveWithoutCalculationModel ∧
      ¬driveWithoutCalculation.EstablishedResonantTransitionSpectroscopyAt
        driveWithoutCalculationModel := by
  refine ⟨declaredClaimsGroundingWithoutRoute, ?_⟩
  intro established
  exact established.2.2.1

theorem theory_and_world_claims_do_not_reconstruct_technical_route :
    (∀ claim,
      (driveWithoutCalculation.toTheoryModelContext
        declaredSpectroscopyClaimsInterpretation
        |>.theoryEntails
          (spectroscopyTheoryAt
            TestTheory.selected driveWithoutCalculationModel)
          claim ()) ∧
        (driveWithoutCalculation.toTheoryModelContext
          declaredSpectroscopyClaimsInterpretation
          |>.trueIn
            (spectroscopyWorldAt
              TestWorld.selected driveWithoutCalculationModel)
            claim ())) ∧
      ¬(driveWithoutCalculation
        |>.ResonantTransitionSpectroscopyRouteApplicableAt
          driveWithoutCalculationModel) := by
  constructor
  · intro claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro route
    exact (route.2.2.1 route.2.1).1

def selectedSemanticsContext :
    ResonantTransitionSpectroscopyContext
      Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedSystem := false
  selectedInitialState := false
  selectedFinalState := false
  selectedDrive := false
  selectedDriveFrequency := false
  selectedCharacteristicFrequency := false
  selectedResponseProbability := false
  selectedResonanceReadout := false
  selectedSpectroscopicQuantity := false
  selectedRegime := false
  statesDistinctAt := fun initial final system regime =>
    initial = false ∧ final = false ∧ system = false ∧ regime = false
  controlledDriveAppliedAt := fun drive system regime =>
    drive = false ∧ system = false ∧ regime = false
  characteristicFrequencyCalculatedAt :=
    fun frequency initial final system regime =>
      frequency = false ∧ initial = false ∧ final = false ∧
        system = false ∧ regime = false
  drivenResponseCalculatedAt :=
    fun probability initial final drive frequency system regime =>
      probability = false ∧ initial = false ∧ final = false ∧
        drive = false ∧ frequency = false ∧ system = false ∧ regime = false
  responseRepresentsTransitionAt :=
    fun probability initial final system regime =>
      probability = false ∧ initial = false ∧ final = false ∧
        system = false ∧ regime = false
  driveResonantWithCharacteristicAt :=
    fun driveFrequency characteristicFrequency system regime =>
      driveFrequency = false ∧ characteristicFrequency = false ∧
        system = false ∧ regime = false
  transitionReadoutEstablishedAt :=
    fun probability readout system regime =>
      probability = false ∧ readout = false ∧ system = false ∧
        regime = false
  readoutLocatesResonanceAt :=
    fun readout driveFrequency characteristicFrequency system regime =>
      readout = false ∧ driveFrequency = false ∧
        characteristicFrequency = false ∧ system = false ∧ regime = false
  spectroscopicQuantityExtractedAt :=
    fun readout characteristicFrequency quantity system regime =>
      readout = false ∧ characteristicFrequency = false ∧
        quantity = false ∧ system = false ∧ regime = false

def selectedSemanticsModel :
    ResonantTransitionSpectroscopyModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedSystemModel :=
  { selectedSemanticsModel with system := true }

def changedInitialStateModel :=
  { selectedSemanticsModel with initialState := true }

def changedFinalStateModel :=
  { selectedSemanticsModel with finalState := true }

def changedDriveModel :=
  { selectedSemanticsModel with drive := true }

def changedDriveFrequencyModel :=
  { selectedSemanticsModel with driveFrequency := true }

def changedCharacteristicFrequencyModel :=
  { selectedSemanticsModel with characteristicFrequency := true }

def changedResponseProbabilityModel :=
  { selectedSemanticsModel with responseProbability := true }

def changedResonanceReadoutModel :=
  { selectedSemanticsModel with resonanceReadout := true }

def changedSpectroscopicQuantityModel :=
  { selectedSemanticsModel with spectroscopicQuantity := true }

def changedRegimeModel :=
  { selectedSemanticsModel with regime := true }

def changedStatesDistinctModel :=
  { selectedSemanticsModel with statesDistinctAt := fun _ _ _ _ => False }

def changedControlledDriveModel :=
  {
    selectedSemanticsModel with
    controlledDriveAppliedAt := fun _ _ _ => False
  }

def changedCharacteristicCalculationModel :=
  {
    selectedSemanticsModel with
    characteristicFrequencyCalculatedAt := fun _ _ _ _ _ => False
  }

def changedDrivenResponseModel :=
  {
    selectedSemanticsModel with
    drivenResponseCalculatedAt := fun _ _ _ _ _ _ _ => False
  }

def changedTransitionRepresentationModel :=
  {
    selectedSemanticsModel with
    responseRepresentsTransitionAt := fun _ _ _ _ _ => False
  }

def changedResonanceRelationModel :=
  {
    selectedSemanticsModel with
    driveResonantWithCharacteristicAt := fun _ _ _ _ => False
  }

def changedTransitionReadoutModel :=
  {
    selectedSemanticsModel with
    transitionReadoutEstablishedAt := fun _ _ _ _ => False
  }

def changedResonanceLocationModel :=
  {
    selectedSemanticsModel with
    readoutLocatesResonanceAt := fun _ _ _ _ _ => False
  }

def changedQuantityExtractionModel :=
  {
    selectedSemanticsModel with
    spectroscopicQuantityExtractedAt := fun _ _ _ _ _ => False
  }

theorem all_ten_selected_spectroscopy_indices_are_observable :
    (selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          selectedSemanticsModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedSystemModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedInitialStateModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedFinalStateModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedDriveModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedDriveFrequencyModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedCharacteristicFrequencyModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedResponseProbabilityModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedResonanceReadoutModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedSpectroscopicQuantityModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedRegimeModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.system) equal
    simp [changedSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.initialState) equal
    simp [changedInitialStateModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.finalState) equal
    simp [changedFinalStateModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.drive) equal
    simp [changedDriveModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.driveFrequency) equal
    simp [changedDriveFrequencyModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.characteristicFrequency) equal
    simp [changedCharacteristicFrequencyModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.responseProbability) equal
    simp [changedResponseProbabilityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.resonanceReadout) equal
    simp [changedResonanceReadoutModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.spectroscopicQuantity) equal
    simp [changedSpectroscopicQuantityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem all_nine_spectroscopy_relation_families_are_observable :
    ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedStatesDistinctModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedControlledDriveModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedCharacteristicCalculationModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedDrivenResponseModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedTransitionRepresentationModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedResonanceRelationModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedTransitionReadoutModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedResonanceLocationModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedQuantityExtractionModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.statesDistinctAt false false false false)
        selected
    simp [changedStatesDistinctModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.controlledDriveAppliedAt false false false)
        selected
    simp [changedControlledDriveModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.characteristicFrequencyCalculatedAt
            false false false false false)
        selected
    simp [changedCharacteristicCalculationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.drivenResponseCalculatedAt
            false false false false false false false)
        selected
    simp [changedDrivenResponseModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.responseRepresentsTransitionAt
            false false false false false)
        selected
    simp [changedTransitionRepresentationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.driveResonantWithCharacteristicAt
            false false false false)
        selected
    simp [changedResonanceRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.transitionReadoutEstablishedAt
            false false false false)
        selected
    simp [changedTransitionReadoutModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.readoutLocatesResonanceAt
            false false false false false)
        selected
    simp [changedResonanceLocationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.spectroscopicQuantityExtractedAt
            false false false false false)
        selected
    simp [changedQuantityExtractionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse

theorem selected_spectroscopy_indices_and_relations_are_not_semantically_inert :
    ((selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          selectedSemanticsModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedSystemModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedInitialStateModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedFinalStateModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedDriveModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedDriveFrequencyModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedCharacteristicFrequencyModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedResponseProbabilityModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedResonanceReadoutModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedSpectroscopicQuantityModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedRegimeModel)) ∧
    (¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedStatesDistinctModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedControlledDriveModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedCharacteristicCalculationModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedDrivenResponseModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedTransitionRepresentationModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedResonanceRelationModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedTransitionReadoutModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedResonanceLocationModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedResonantTransitionSpectroscopySemanticsAt
          changedQuantityExtractionModel)) :=
  ⟨all_ten_selected_spectroscopy_indices_are_observable,
    all_nine_spectroscopy_relation_families_are_observable⟩

theorem selected_semantics_model_exhibits_nonvacuous_resonant_transition_spectroscopy :
    selectedSemanticsModel.NonvacuousResonantTransitionSpectroscopyAt := by
  simp [ResonantTransitionSpectroscopyModel.NonvacuousResonantTransitionSpectroscopyAt,
    ResonantTransitionSpectroscopyModel.ControlledTransitionSetup,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

/--
Every selected physical value is used by the direct realized spectroscopy
proposition, not merely by exact whole-model equality.
-/
theorem all_ten_selected_spectroscopy_indices_directly_change_nonvacuous_spectroscopy :
    selectedSemanticsModel.NonvacuousResonantTransitionSpectroscopyAt ∧
      (¬changedSystemModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedInitialStateModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedFinalStateModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedDriveModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedDriveFrequencyModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedCharacteristicFrequencyModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedResponseProbabilityModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedResonanceReadoutModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedSpectroscopicQuantityModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      ¬changedRegimeModel.NonvacuousResonantTransitionSpectroscopyAt := by
  simp [ResonantTransitionSpectroscopyModel.NonvacuousResonantTransitionSpectroscopyAt,
    ResonantTransitionSpectroscopyModel.ControlledTransitionSetup,
    selectedSemanticsModel, selectedSemanticsContext, changedSystemModel,
    changedInitialStateModel, changedFinalStateModel, changedDriveModel,
    changedDriveFrequencyModel, changedCharacteristicFrequencyModel,
    changedResponseProbabilityModel, changedResonanceReadoutModel,
    changedSpectroscopicQuantityModel, changedRegimeModel, selectedModel,
    modelAt]

/--
Every retained proposition family is used by the direct realized spectroscopy
proposition, not merely by exact whole-model equality.
-/
theorem all_nine_spectroscopy_relation_families_directly_change_nonvacuous_spectroscopy :
    selectedSemanticsModel.NonvacuousResonantTransitionSpectroscopyAt ∧
      (¬changedStatesDistinctModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedControlledDriveModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedCharacteristicCalculationModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedDrivenResponseModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedTransitionRepresentationModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedResonanceRelationModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedTransitionReadoutModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedResonanceLocationModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      ¬changedQuantityExtractionModel.NonvacuousResonantTransitionSpectroscopyAt := by
  simp [ResonantTransitionSpectroscopyModel.NonvacuousResonantTransitionSpectroscopyAt,
    ResonantTransitionSpectroscopyModel.ControlledTransitionSetup,
    selectedSemanticsModel, selectedSemanticsContext, changedStatesDistinctModel,
    changedControlledDriveModel, changedCharacteristicCalculationModel,
    changedDrivenResponseModel, changedTransitionRepresentationModel,
    changedResonanceRelationModel, changedTransitionReadoutModel,
    changedResonanceLocationModel, changedQuantityExtractionModel,
    selectedModel, modelAt]

theorem all_nineteen_spectroscopy_components_directly_change_nonvacuous_spectroscopy :
    (selectedSemanticsModel.NonvacuousResonantTransitionSpectroscopyAt ∧
      (¬changedSystemModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedInitialStateModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedFinalStateModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedDriveModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedDriveFrequencyModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedCharacteristicFrequencyModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedResponseProbabilityModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedResonanceReadoutModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedSpectroscopicQuantityModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      ¬changedRegimeModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
    (selectedSemanticsModel.NonvacuousResonantTransitionSpectroscopyAt ∧
      (¬changedStatesDistinctModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedControlledDriveModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedCharacteristicCalculationModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedDrivenResponseModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedTransitionRepresentationModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedResonanceRelationModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedTransitionReadoutModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      (¬changedResonanceLocationModel.NonvacuousResonantTransitionSpectroscopyAt) ∧
      ¬changedQuantityExtractionModel.NonvacuousResonantTransitionSpectroscopyAt) :=
  ⟨all_ten_selected_spectroscopy_indices_directly_change_nonvacuous_spectroscopy,
    all_nine_spectroscopy_relation_families_directly_change_nonvacuous_spectroscopy⟩

inductive PhysicalSpectroscopySystem where
  | molecularBeam
  | separatedFieldBeam
deriving DecidableEq, Repr

inductive PhysicalSpectroscopyState where
  | molecularLower
  | molecularUpper
  | separatedLower
  | separatedUpper
deriving DecidableEq, Repr

inductive PhysicalSpectroscopyDrive where
  | singleOscillatoryField
  | separatedOscillatoryFields
deriving DecidableEq, Repr

inductive PhysicalSpectroscopyFrequency where
  | molecularResonance
  | separatedFieldResonance
  | offResonance
deriving DecidableEq, Repr

inductive PhysicalSpectroscopyProbability where
  | molecularTransition
  | separatedFieldTransition
deriving DecidableEq, Repr

inductive PhysicalSpectroscopyReadout where
  | gradientRefocusingSignal
  | separatedFieldFringe
deriving DecidableEq, Repr

inductive PhysicalSpectroscopyQuantity where
  | magneticMoment
  | transitionFrequency
deriving DecidableEq, Repr

inductive PhysicalSpectroscopyRegime where
  | molecularBeamExperiment
  | separatedFieldExperiment
deriving DecidableEq, Repr

def physicalRabiSpectroscopyContext :
    ResonantTransitionSpectroscopyContext
      PhysicalSpectroscopySystem PhysicalSpectroscopyState
        PhysicalSpectroscopyDrive PhysicalSpectroscopyFrequency
          PhysicalSpectroscopyProbability PhysicalSpectroscopyReadout
            PhysicalSpectroscopyQuantity PhysicalSpectroscopyRegime where
  selectedSystem := .molecularBeam
  selectedInitialState := .molecularLower
  selectedFinalState := .molecularUpper
  selectedDrive := .singleOscillatoryField
  selectedDriveFrequency := .molecularResonance
  selectedCharacteristicFrequency := .molecularResonance
  selectedResponseProbability := .molecularTransition
  selectedResonanceReadout := .gradientRefocusingSignal
  selectedSpectroscopicQuantity := .magneticMoment
  selectedRegime := .molecularBeamExperiment
  statesDistinctAt := fun first second system regime =>
    match first, second, system, regime with
    | .molecularLower, .molecularUpper,
        .molecularBeam, .molecularBeamExperiment => True
    | .separatedLower, .separatedUpper,
        .separatedFieldBeam, .separatedFieldExperiment => True
    | _, _, _, _ => False
  controlledDriveAppliedAt := fun drive system regime =>
    match drive, system, regime with
    | .singleOscillatoryField, .molecularBeam,
        .molecularBeamExperiment => True
    | .separatedOscillatoryFields, .separatedFieldBeam,
        .separatedFieldExperiment => True
    | _, _, _ => False
  characteristicFrequencyCalculatedAt :=
    fun frequency first second system regime =>
      match frequency, first, second, system, regime with
      | .molecularResonance, .molecularLower, .molecularUpper,
          .molecularBeam, .molecularBeamExperiment => True
      | .separatedFieldResonance, .separatedLower, .separatedUpper,
          .separatedFieldBeam, .separatedFieldExperiment => True
      | _, _, _, _, _ => False
  drivenResponseCalculatedAt :=
    fun probability first second drive frequency system regime =>
      match probability, first, second, drive, frequency, system, regime with
      | .molecularTransition, .molecularLower, .molecularUpper,
          .singleOscillatoryField, .molecularResonance,
            .molecularBeam, .molecularBeamExperiment => True
      | .separatedFieldTransition, .separatedLower, .separatedUpper,
          .separatedOscillatoryFields, .separatedFieldResonance,
            .separatedFieldBeam, .separatedFieldExperiment => True
      | _, _, _, _, _, _, _ => False
  responseRepresentsTransitionAt :=
    fun probability first second system regime =>
      match probability, first, second, system, regime with
      | .molecularTransition, .molecularLower, .molecularUpper,
          .molecularBeam, .molecularBeamExperiment => True
      | .separatedFieldTransition, .separatedLower, .separatedUpper,
          .separatedFieldBeam, .separatedFieldExperiment => True
      | _, _, _, _, _ => False
  driveResonantWithCharacteristicAt :=
    fun driveFrequency characteristicFrequency system regime =>
      match driveFrequency, characteristicFrequency, system, regime with
      | .molecularResonance, .molecularResonance,
          .molecularBeam, .molecularBeamExperiment => True
      | .separatedFieldResonance, .separatedFieldResonance,
          .separatedFieldBeam, .separatedFieldExperiment => True
      | _, _, _, _ => False
  transitionReadoutEstablishedAt := fun probability readout system regime =>
    match probability, readout, system, regime with
    | .molecularTransition, .gradientRefocusingSignal,
        .molecularBeam, .molecularBeamExperiment => True
    | .separatedFieldTransition, .separatedFieldFringe,
        .separatedFieldBeam, .separatedFieldExperiment => True
    | _, _, _, _ => False
  readoutLocatesResonanceAt :=
    fun readout driveFrequency characteristicFrequency system regime =>
      match readout, driveFrequency, characteristicFrequency, system, regime with
      | .gradientRefocusingSignal, .molecularResonance,
          .molecularResonance, .molecularBeam,
            .molecularBeamExperiment => True
      | .separatedFieldFringe, .separatedFieldResonance,
          .separatedFieldResonance, .separatedFieldBeam,
            .separatedFieldExperiment => True
      | _, _, _, _, _ => False
  spectroscopicQuantityExtractedAt :=
    fun readout frequency quantity system regime =>
      match readout, frequency, quantity, system, regime with
      | .gradientRefocusingSignal, .molecularResonance, .magneticMoment,
          .molecularBeam, .molecularBeamExperiment => True
      | .separatedFieldFringe, .separatedFieldResonance,
          .transitionFrequency, .separatedFieldBeam,
            .separatedFieldExperiment => True
      | _, _, _, _, _ => False

def physicalRabiSpectroscopyModel :
    ResonantTransitionSpectroscopyModel
      PhysicalSpectroscopySystem PhysicalSpectroscopyState
        PhysicalSpectroscopyDrive PhysicalSpectroscopyFrequency
          PhysicalSpectroscopyProbability PhysicalSpectroscopyReadout
            PhysicalSpectroscopyQuantity PhysicalSpectroscopyRegime :=
  physicalRabiSpectroscopyContext.selectedModel

def physicalOffResonantSpectroscopyContext :
    ResonantTransitionSpectroscopyContext
      PhysicalSpectroscopySystem PhysicalSpectroscopyState
        PhysicalSpectroscopyDrive PhysicalSpectroscopyFrequency
          PhysicalSpectroscopyProbability PhysicalSpectroscopyReadout
            PhysicalSpectroscopyQuantity PhysicalSpectroscopyRegime :=
  { physicalRabiSpectroscopyContext with
    selectedDriveFrequency := .offResonance
    drivenResponseCalculatedAt :=
      fun probability first second drive frequency system regime =>
        match probability, first, second, drive, frequency, system, regime with
        | .molecularTransition, .molecularLower, .molecularUpper,
            .singleOscillatoryField, .offResonance,
              .molecularBeam, .molecularBeamExperiment => True
        | _, _, _, _, _, _, _ => False }

def physicalOffResonantSpectroscopyModel :
    ResonantTransitionSpectroscopyModel
      PhysicalSpectroscopySystem PhysicalSpectroscopyState
        PhysicalSpectroscopyDrive PhysicalSpectroscopyFrequency
          PhysicalSpectroscopyProbability PhysicalSpectroscopyReadout
            PhysicalSpectroscopyQuantity PhysicalSpectroscopyRegime :=
  physicalOffResonantSpectroscopyContext.selectedModel

def physicalSpectroscopyWithoutReadoutContext :
    ResonantTransitionSpectroscopyContext
      PhysicalSpectroscopySystem PhysicalSpectroscopyState
        PhysicalSpectroscopyDrive PhysicalSpectroscopyFrequency
          PhysicalSpectroscopyProbability PhysicalSpectroscopyReadout
            PhysicalSpectroscopyQuantity PhysicalSpectroscopyRegime :=
  { physicalRabiSpectroscopyContext with
    transitionReadoutEstablishedAt := fun probability readout system regime =>
      match probability, readout, system, regime with
      | .separatedFieldTransition, .separatedFieldFringe,
          .separatedFieldBeam, .separatedFieldExperiment => True
      | _, _, _, _ => False }

def physicalSpectroscopyWithoutReadoutModel :
    ResonantTransitionSpectroscopyModel
      PhysicalSpectroscopySystem PhysicalSpectroscopyState
        PhysicalSpectroscopyDrive PhysicalSpectroscopyFrequency
          PhysicalSpectroscopyProbability PhysicalSpectroscopyReadout
            PhysicalSpectroscopyQuantity PhysicalSpectroscopyRegime :=
  physicalSpectroscopyWithoutReadoutContext.selectedModel

def separatedFieldSpectroscopyControlContext :
    ResonantTransitionSpectroscopyContext
      PhysicalSpectroscopySystem PhysicalSpectroscopyState
        PhysicalSpectroscopyDrive PhysicalSpectroscopyFrequency
          PhysicalSpectroscopyProbability PhysicalSpectroscopyReadout
            PhysicalSpectroscopyQuantity PhysicalSpectroscopyRegime :=
  { physicalRabiSpectroscopyContext with
    selectedSystem := .separatedFieldBeam
    selectedInitialState := .separatedLower
    selectedFinalState := .separatedUpper
    selectedDrive := .separatedOscillatoryFields
    selectedDriveFrequency := .separatedFieldResonance
    selectedCharacteristicFrequency := .separatedFieldResonance
    selectedResponseProbability := .separatedFieldTransition
    selectedResonanceReadout := .separatedFieldFringe
    selectedSpectroscopicQuantity := .transitionFrequency
    selectedRegime := .separatedFieldExperiment }

def separatedFieldSpectroscopyControlModel :
    ResonantTransitionSpectroscopyModel
      PhysicalSpectroscopySystem PhysicalSpectroscopyState
        PhysicalSpectroscopyDrive PhysicalSpectroscopyFrequency
          PhysicalSpectroscopyProbability PhysicalSpectroscopyReadout
            PhysicalSpectroscopyQuantity PhysicalSpectroscopyRegime :=
  separatedFieldSpectroscopyControlContext.selectedModel

theorem resonant_spectroscopy_distinguishes_states_drives_frequencies_readouts_and_controls :
    physicalRabiSpectroscopyModel.initialState ≠
        physicalRabiSpectroscopyModel.finalState ∧
      physicalRabiSpectroscopyModel.drive ≠
          separatedFieldSpectroscopyControlModel.drive ∧
        physicalRabiSpectroscopyModel.driveFrequency ≠
            separatedFieldSpectroscopyControlModel.driveFrequency ∧
          physicalRabiSpectroscopyModel.resonanceReadout ≠
              separatedFieldSpectroscopyControlModel.resonanceReadout ∧
            physicalRabiSpectroscopyModel.spectroscopicQuantity ≠
                separatedFieldSpectroscopyControlModel.spectroscopicQuantity ∧
              physicalOffResonantSpectroscopyModel.drivenResponseCalculatedAt
                  .molecularTransition .molecularLower .molecularUpper
                    .singleOscillatoryField .offResonance
                      .molecularBeam .molecularBeamExperiment ∧
                ¬physicalOffResonantSpectroscopyModel.driveResonantWithCharacteristicAt
                    .offResonance .molecularResonance
                      .molecularBeam .molecularBeamExperiment ∧
                  ¬physicalSpectroscopyWithoutReadoutModel.transitionReadoutEstablishedAt
                      .molecularTransition .gradientRefocusingSignal
                        .molecularBeam .molecularBeamExperiment ∧
                    physicalRabiSpectroscopyContext.EstablishedResonantTransitionSpectroscopyAt
                        physicalRabiSpectroscopyModel ∧
                      separatedFieldSpectroscopyControlContext.EstablishedResonantTransitionSpectroscopyAt
                          separatedFieldSpectroscopyControlModel := by
  simp [physicalRabiSpectroscopyModel, physicalOffResonantSpectroscopyModel,
    physicalSpectroscopyWithoutReadoutModel,
    separatedFieldSpectroscopyControlModel, physicalRabiSpectroscopyContext,
    physicalOffResonantSpectroscopyContext,
    physicalSpectroscopyWithoutReadoutContext,
    separatedFieldSpectroscopyControlContext,
    EstablishedResonantTransitionSpectroscopyAt,
    SelectedResonantTransitionSpectroscopySemanticsAt,
    ResonantTransitionSpectroscopyModel.NonvacuousResonantTransitionSpectroscopyAt,
    ResonantTransitionSpectroscopyModel.ControlledTransitionSetup,
    selectedModel, modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalSpectroscopySource where
  | rabiMillmanKuschZacharias1939
  | ramsey1950
deriving DecidableEq, Repr

inductive PhysicalSpectroscopySourceDerivation where
  | singleRegionLarmorGradientRefocusingAndIsotopeAssignment
  | separatedPulseFreePulseInterferenceAndVelocityAverage
deriving DecidableEq, Repr

inductive PhysicalSpectroscopySourceBranch where
  | rabiWeakOscillatingTransition
  | rabiGradientRefocusedDetectorMinimum
  | rabiCrossMoleculeNuclearMomentMagnitude
  | rabiCalibrationQualifiedPrecision
  | ramseySingleVelocityPulseInterference
  | ramseyVelocityAveragedSeparatedFieldFringe
  | ramseyPulseAreasAndThreeWidthScales
  | ramseyDriveFreeIntermediateAccess
deriving DecidableEq, Repr

inductive PhysicalSpectroscopyScopeClaim where
  | rabiWeakOscillatingTransitionFormula
  | rabiRefocusedDetectorMinimum
  | rabiCrossMoleculeMagneticMomentMagnitude
  | rabiCalibrationQualifiedPrecision
  | ramseySeparatedPulseInterference
  | ramseyVelocityAveragedFringe
  | ramseyQualifiedLinewidthImprovement
  | ramseyDriveFreeRegionAccess
  | rabiHyperfineMomentDiscrepancyExplanation
  | ramseyProposedShieldedRegionMeasurement
  | oscillatingFieldDeterminesMomentSign
  | oneMoleculeDeterminesIsotopeAssignment
  | displayedTableDigitsMultiplyExactly
  | absoluteMagneticCalibrationIsPerfect
  | singleVelocityDeterminesBeamAverage
  | intermediateCurveIsCalculatedNotInterpolated
  | longitudinalImmunityRemovesTransverseUniformity
  | comparativePointSixEqualsPointSixFourCoefficient
  | proposedApplicationIsAlreadyPerformed
  | operationalAccessDeterminesObserverIndependentOntology
deriving DecidableEq, Repr

/-- Source-valued AMO audit data, outside the neutral spectroscopy contract. -/
structure PhysicalSpectroscopySourceReadout where
  source : PhysicalSpectroscopySource
  derivation : PhysicalSpectroscopySourceDerivation
  branch : PhysicalSpectroscopySourceBranch
  model :
    ResonantTransitionSpectroscopyModel
      PhysicalSpectroscopySystem PhysicalSpectroscopyState
        PhysicalSpectroscopyDrive PhysicalSpectroscopyFrequency
          PhysicalSpectroscopyProbability PhysicalSpectroscopyReadout
            PhysicalSpectroscopyQuantity PhysicalSpectroscopyRegime
  staticFieldValue : Real
  oscillatingFieldAmplitudeValue : Real
  angularMomentumValue : Real
  planckConstantValue : Real
  magneticMomentMagnitudeValue : Real
  signedMagneticMomentValue : Real
  positiveRotatingFieldSenseValue : Real
  negativeRotatingFieldSenseValue : Real
  larmorFrequencyValue : Real
  driveFrequencyValue : Real
  interactionDurationValue : Real
  weakFieldDeltaValue : Real
  frequencyRatioValue : Real
  detuningFactorValue : Real
  rabiInteractionPhaseValue : Real
  transitionProbabilityValue : Real
  firstDeflectionGradientValue : Real
  secondDeflectionGradientValue : Real
  unchangedBeamDetectorIntensityValue : Real
  transitionedBeamDetectorIntensityValue : Real
  observedMolecularSpeciesCountValue : Nat
  gFactorCoefficientValue : Real
  lithiumSevenFrequencyFieldRatioValue : Real
  lithiumSevenGFactorValue : Real
  lithiumSevenSpinValue : Real
  lithiumSevenMomentValue : Real
  displayedLithiumSevenGFactorValue : Real
  displayedLithiumSevenMomentValue : Real
  absoluteCalibrationUncertaintyValue : Real
  relativeMomentUncertaintyValue : Real
  hyperfineMomentRatioDiscrepancyValue : Real
  interactionTransitionFrequencyValue : Real
  intermediateMeanTransitionFrequencyValue : Real
  interactionDetuningValue : Real
  intermediateDetuningValue : Real
  oscillatingCouplingValue : Real
  generalizedPulseFrequencyValue : Real
  sineMixingValue : Real
  cosineMixingValue : Real
  pulsePhaseValue : Real
  freeEvolutionPhaseValue : Real
  alternateFreeEvolutionPhaseValue : Real
  alternateTransitionProbabilityValue : Real
  pulseRegionLengthValue : Real
  freeRegionLengthValue : Real
  firstMolecularVelocityValue : Real
  secondMolecularVelocityValue : Real
  firstPulseTransitDurationValue : Real
  secondPulseTransitDurationValue : Real
  firstFreeTransitDurationValue : Real
  secondFreeTransitDurationValue : Real
  firstVelocityWeightValue : Real
  secondVelocityWeightValue : Real
  averagedTransitionProbabilityValue : Real
  selectedPulseAreaValue : Real
  weakerPulseAreaValue : Real
  mostProbableSpeedValue : Real
  centralHalfWidthValue : Real
  nearestSubsidiarySpacingValue : Real
  broadBackgroundWidthValue : Real
  conventionalSameLengthWidthValue : Real
  conventionalDrivenLengthValue : Real
  finitePulseGeometryTolerance : Real
  nominalWidthRatioErrorTarget : Real
  pureOscillatingFieldUsed : Bool
  rotatingFieldWouldDetermineSign : Bool
  momentSignDetermined : Bool
  gradientRefocusingCalibrated : Bool
  uncontrolledPathTransitionsSuppressed : Bool
  crossMoleculeIsotopeAssignmentRetained : Bool
  knownNuclearSpinImported : Bool
  physicalMomentRepresentationFaithful : Bool
  magneticMomentValueDistinctFromPhysicalQuantity : Bool
  hyperfineDiscrepancyExplanationEstablished : Bool
  firstOscillatingRegionApplied : Bool
  intermediateOscillatingDriveAbsent : Bool
  secondOscillatingRegionApplied : Bool
  separatedOscillatingFieldsMatched : Bool
  velocityDistributionAverageCalculated : Bool
  nearResonanceApproximationCalculated : Bool
  farFromResonanceApproximationCalculated : Bool
  intermediateFrequencyIntervalInterpolated : Bool
  intermediateFrequencyIntervalCalculated : Bool
  longitudinalInhomogeneityEntersSpaceMean : Bool
  transverseFieldUniformityStillRequired : Bool
  shieldedRegionApplicationProposed : Bool
  shieldedRegionMeasurementPerformed : Bool

def PhysicalRabiRotatingFieldSelectsSignedMomentAt
    (readout : PhysicalSpectroscopySourceReadout)
    (rotationSense : Real) : Prop :=
  (rotationSense = readout.positiveRotatingFieldSenseValue ∨
    rotationSense = readout.negativeRotatingFieldSenseValue) ∧
    0 < readout.signedMagneticMomentValue * rotationSense

def PhysicalRabiWeakOscillatingTransitionAt
    (readout : PhysicalSpectroscopySourceReadout) : Prop :=
  readout.source = .rabiMillmanKuschZacharias1939 ∧
    readout.derivation =
        .singleRegionLarmorGradientRefocusingAndIsotopeAssignment ∧
      readout.branch = .rabiWeakOscillatingTransition ∧
        readout.model = physicalRabiSpectroscopyModel ∧
          0 < readout.oscillatingFieldAmplitudeValue ∧
            readout.oscillatingFieldAmplitudeValue < readout.staticFieldValue ∧
              0 < readout.angularMomentumValue ∧
                0 < readout.planckConstantValue ∧
                  readout.magneticMomentMagnitudeValue =
                      |readout.signedMagneticMomentValue| ∧
                    readout.positiveRotatingFieldSenseValue = 1 ∧
                      readout.negativeRotatingFieldSenseValue = -1 ∧
                        readout.larmorFrequencyValue =
                            readout.magneticMomentMagnitudeValue *
                              readout.staticFieldValue /
                                (readout.angularMomentumValue *
                                  readout.planckConstantValue) ∧
                          readout.weakFieldDeltaValue =
                              readout.oscillatingFieldAmplitudeValue /
                                (2 * readout.staticFieldValue) ∧
                            readout.frequencyRatioValue =
                                readout.driveFrequencyValue /
                                  readout.larmorFrequencyValue ∧
                              readout.detuningFactorValue =
                                  (1 - readout.frequencyRatioValue) ^ 2 +
                                    readout.weakFieldDeltaValue ^ 2 ∧
                                0 < readout.detuningFactorValue ∧
                                  readout.rabiInteractionPhaseValue =
                                      Real.pi * readout.interactionDurationValue *
                                        readout.driveFrequencyValue *
                                          Real.sqrt readout.detuningFactorValue ∧
                                    readout.transitionProbabilityValue =
                                        readout.weakFieldDeltaValue ^ 2 /
                                          readout.detuningFactorValue *
                                            Real.sin
                                              readout.rabiInteractionPhaseValue ^ 2 ∧
                                      0 < readout.transitionProbabilityValue ∧
                                        readout.pureOscillatingFieldUsed = true ∧
                                          readout.rotatingFieldWouldDetermineSign = true ∧
                                            readout.momentSignDetermined = false

def PhysicalRabiGradientRefocusingAt
    (readout : PhysicalSpectroscopySourceReadout) : Prop :=
  readout.source = .rabiMillmanKuschZacharias1939 ∧
    readout.derivation =
        .singleRegionLarmorGradientRefocusingAndIsotopeAssignment ∧
      readout.branch = .rabiGradientRefocusedDetectorMinimum ∧
        readout.model = physicalRabiSpectroscopyModel ∧
          readout.firstDeflectionGradientValue ≠ 0 ∧
            readout.firstDeflectionGradientValue +
                readout.secondDeflectionGradientValue = 0 ∧
              0 < readout.transitionedBeamDetectorIntensityValue ∧
                readout.transitionedBeamDetectorIntensityValue <
                    readout.unchangedBeamDetectorIntensityValue ∧
                  readout.gradientRefocusingCalibrated = true ∧
                    readout.uncontrolledPathTransitionsSuppressed = true

def PhysicalRabiCrossMoleculeMomentMagnitudeAt
    (readout : PhysicalSpectroscopySourceReadout) : Prop :=
  readout.source = .rabiMillmanKuschZacharias1939 ∧
    readout.derivation =
        .singleRegionLarmorGradientRefocusingAndIsotopeAssignment ∧
      readout.branch = .rabiCrossMoleculeNuclearMomentMagnitude ∧
        readout.model = physicalRabiSpectroscopyModel ∧
          2 ≤ readout.observedMolecularSpeciesCountValue ∧
            readout.crossMoleculeIsotopeAssignmentRetained = true ∧
              readout.knownNuclearSpinImported = true ∧
                readout.gFactorCoefficientValue =
                    (13122 : Real) / 10000000 ∧
                  readout.lithiumSevenGFactorValue =
                      readout.gFactorCoefficientValue *
                        readout.lithiumSevenFrequencyFieldRatioValue ∧
                    readout.lithiumSevenSpinValue = (3 : Real) / 2 ∧
                      readout.lithiumSevenMomentValue =
                          readout.lithiumSevenGFactorValue *
                            readout.lithiumSevenSpinValue ∧
                        |readout.lithiumSevenGFactorValue -
                            readout.displayedLithiumSevenGFactorValue| <
                              (1 : Real) / 1000 ∧
                          |readout.lithiumSevenMomentValue -
                              readout.displayedLithiumSevenMomentValue| <
                                (1 : Real) / 1000 ∧
                            readout.displayedLithiumSevenGFactorValue *
                                readout.lithiumSevenSpinValue ≠
                              readout.displayedLithiumSevenMomentValue ∧
                              readout.physicalMomentRepresentationFaithful = true ∧
                                readout.magneticMomentValueDistinctFromPhysicalQuantity =
                                    true ∧
                                  readout.momentSignDetermined = false

def PhysicalRabiCalibrationQualifiedPrecisionAt
    (readout : PhysicalSpectroscopySourceReadout) : Prop :=
  readout.source = .rabiMillmanKuschZacharias1939 ∧
    readout.branch = .rabiCalibrationQualifiedPrecision ∧
      readout.model = physicalRabiSpectroscopyModel ∧
        0 < readout.relativeMomentUncertaintyValue ∧
          readout.relativeMomentUncertaintyValue <
              readout.absoluteCalibrationUncertaintyValue ∧
            readout.absoluteCalibrationUncertaintyValue = (1 : Real) / 200 ∧
              readout.absoluteCalibrationUncertaintyValue <
                  readout.hyperfineMomentRatioDiscrepancyValue ∧
                readout.hyperfineDiscrepancyExplanationEstablished = false

def PhysicalRamseySeparatedPulseInterferenceAt
    (readout : PhysicalSpectroscopySourceReadout) : Prop :=
  readout.source = .ramsey1950 ∧
    readout.derivation =
        .separatedPulseFreePulseInterferenceAndVelocityAverage ∧
      readout.branch = .ramseySingleVelocityPulseInterference ∧
        readout.model = separatedFieldSpectroscopyControlModel ∧
          readout.firstOscillatingRegionApplied = true ∧
            readout.intermediateOscillatingDriveAbsent = true ∧
              readout.secondOscillatingRegionApplied = true ∧
                readout.separatedOscillatingFieldsMatched = true ∧
                  readout.oscillatingCouplingValue ≠ 0 ∧
                    readout.generalizedPulseFrequencyValue ^ 2 =
                        readout.interactionDetuningValue ^ 2 +
                          (2 * readout.oscillatingCouplingValue) ^ 2 ∧
                      readout.sineMixingValue ^ 2 +
                          readout.cosineMixingValue ^ 2 = 1 ∧
                        readout.transitionProbabilityValue =
                          4 * readout.sineMixingValue ^ 2 *
                            Real.sin readout.pulsePhaseValue ^ 2 *
                              (Real.cos readout.freeEvolutionPhaseValue *
                                  Real.cos readout.pulsePhaseValue -
                                readout.cosineMixingValue *
                                  Real.sin readout.freeEvolutionPhaseValue *
                                    Real.sin readout.pulsePhaseValue) ^ 2

def PhysicalRamseyVelocityAveragedFringeAt
    (readout : PhysicalSpectroscopySourceReadout) : Prop :=
  readout.source = .ramsey1950 ∧
    readout.derivation =
        .separatedPulseFreePulseInterferenceAndVelocityAverage ∧
      readout.branch = .ramseyVelocityAveragedSeparatedFieldFringe ∧
        readout.model = separatedFieldSpectroscopyControlModel ∧
          0 < readout.firstMolecularVelocityValue ∧
            readout.firstMolecularVelocityValue <
                readout.secondMolecularVelocityValue ∧
              readout.firstPulseTransitDurationValue =
                  readout.pulseRegionLengthValue /
                    readout.firstMolecularVelocityValue ∧
                readout.secondPulseTransitDurationValue =
                    readout.pulseRegionLengthValue /
                      readout.secondMolecularVelocityValue ∧
                  readout.firstFreeTransitDurationValue =
                      readout.freeRegionLengthValue /
                        readout.firstMolecularVelocityValue ∧
                    readout.secondFreeTransitDurationValue =
                        readout.freeRegionLengthValue /
                          readout.secondMolecularVelocityValue ∧
                      0 < readout.firstVelocityWeightValue ∧
                        0 < readout.secondVelocityWeightValue ∧
                          readout.firstVelocityWeightValue +
                              readout.secondVelocityWeightValue = 1 ∧
                            readout.averagedTransitionProbabilityValue =
                                readout.firstVelocityWeightValue *
                                    readout.transitionProbabilityValue +
                                  readout.secondVelocityWeightValue *
                                    readout.alternateTransitionProbabilityValue ∧
                              readout.velocityDistributionAverageCalculated = true ∧
                                readout.nearResonanceApproximationCalculated = true ∧
                                  readout.farFromResonanceApproximationCalculated = true ∧
                                    readout.intermediateFrequencyIntervalInterpolated =
                                        true ∧
                                      readout.intermediateFrequencyIntervalCalculated =
                                        false

/-- Nominal coefficients from Ramsey (22) and Torrey (12). These data do
not assert exact FWHM values for either physical response. -/
def RamseyNominalWidthDataAt (readout : PhysicalSpectroscopySourceReadout) : Prop :=
  0 < readout.mostProbableSpeedValue ∧ 0 < readout.freeRegionLengthValue ∧
    0 < readout.pulseRegionLengthValue ∧
    readout.conventionalDrivenLengthValue = readout.freeRegionLengthValue + 2 * readout.pulseRegionLengthValue ∧
    readout.centralHalfWidthValue = (16 : Real) / 25 * readout.mostProbableSpeedValue / readout.freeRegionLengthValue ∧
    readout.conventionalSameLengthWidthValue =
      (134 : Real) / 125 * readout.mostProbableSpeedValue / readout.conventionalDrivenLengthValue

/-- Explicit short-pulse and comparison-accuracy controls, not error bars
reported in the original paper. -/
def ControlledRamseyNominalComparisonAt (readout : PhysicalSpectroscopySourceReadout) : Prop :=
  RamseyNominalWidthDataAt readout ∧
    0 ≤ readout.finitePulseGeometryTolerance ∧
    2 * readout.pulseRegionLengthValue / readout.freeRegionLengthValue ≤ readout.finitePulseGeometryTolerance ∧
    0 ≤ readout.nominalWidthRatioErrorTarget ∧ readout.nominalWidthRatioErrorTarget < (2 : Real) / 5 ∧
    1 / 335 + (40 : Real) / 67 * readout.finitePulseGeometryTolerance ≤ readout.nominalWidthRatioErrorTarget

set_option backward.isDefEq.respectTransparency false in
theorem ramsey_nominal_data_retains_the_actual_magnetic_lengths
    (readout : PhysicalSpectroscopySourceReadout) (data : RamseyNominalWidthDataAt readout) :
    readout.centralHalfWidthValue / readout.conventionalSameLengthWidthValue =
      (40 : Real) / 67 * (1 + 2 * readout.pulseRegionLengthValue / readout.freeRegionLengthValue) := by
  obtain ⟨speed, separation, pulse, length, central, conventional⟩ := data
  have total : 0 < readout.freeRegionLengthValue + 2 * readout.pulseRegionLengthValue := by positivity
  rw [central, conventional, length]
  field_simp [ne_of_gt speed, ne_of_gt separation, ne_of_gt total]
  ring

set_option backward.isDefEq.respectTransparency false in
theorem controlled_ramsey_nominal_data_derives_approximate_ratio_and_narrowing
    (readout : PhysicalSpectroscopySourceReadout)
    (controlled : ControlledRamseyNominalComparisonAt readout) :
    0 < readout.centralHalfWidthValue ∧ 0 < readout.conventionalSameLengthWidthValue ∧
      |readout.centralHalfWidthValue / readout.conventionalSameLengthWidthValue - 3 / 5| ≤
        readout.nominalWidthRatioErrorTarget ∧
      readout.centralHalfWidthValue < readout.conventionalSameLengthWidthValue := by
  obtain ⟨data, _geometryNonnegative, geometry, _errorNonnegative, accuracy, budget⟩ := controlled
  have ratio := ramsey_nominal_data_retains_the_actual_magnetic_lengths readout data
  obtain ⟨speed, separation, pulse, length, central, conventional⟩ := data
  have centralPositive : 0 < readout.centralHalfWidthValue := by rw [central]; positivity
  have conventionalPositive : 0 < readout.conventionalSameLengthWidthValue := by
    rw [conventional, length]; positivity
  have geometryNonnegative : 0 ≤ 2 * readout.pulseRegionLengthValue / readout.freeRegionLengthValue := by positivity
  have error : |readout.centralHalfWidthValue / readout.conventionalSameLengthWidthValue - 3 / 5| ≤
      readout.nominalWidthRatioErrorTarget := by
    rw [ratio]
    apply abs_le.mpr
    constructor <;> nlinarith
  refine ⟨centralPositive, conventionalPositive, error, ?_⟩
  apply (div_lt_one conventionalPositive).mp
  linarith [(abs_le.mp error).2]

def PhysicalRamseyPulseAreasAndWidthScalesAt
    (readout : PhysicalSpectroscopySourceReadout) : Prop :=
  readout.source = .ramsey1950 ∧
    readout.derivation =
        .separatedPulseFreePulseInterferenceAndVelocityAverage ∧
      readout.branch = .ramseyPulseAreasAndThreeWidthScales ∧
        readout.model = separatedFieldSpectroscopyControlModel ∧
          0 < readout.mostProbableSpeedValue ∧
            0 < readout.freeRegionLengthValue ∧
              0 < readout.pulseRegionLengthValue ∧
                readout.selectedPulseAreaValue = (3 : Real) / 5 * Real.pi ∧
                  readout.weakerPulseAreaValue = (1 : Real) / 5 ∧
                    readout.centralHalfWidthValue =
                        (16 : Real) / 25 *
                          readout.mostProbableSpeedValue /
                            readout.freeRegionLengthValue ∧
                      readout.nearestSubsidiarySpacingValue =
                          (123 : Real) / 100 *
                            readout.mostProbableSpeedValue /
                              readout.freeRegionLengthValue ∧
                        readout.broadBackgroundWidthValue =
                            (7 : Real) / 5 *
                              readout.mostProbableSpeedValue /
                                readout.pulseRegionLengthValue ∧
                          ControlledRamseyNominalComparisonAt readout

theorem physical_ramsey_width_branch_retains_a_controlled_nominal_comparison
    (readout : PhysicalSpectroscopySourceReadout)
    (branch : PhysicalRamseyPulseAreasAndWidthScalesAt readout) :
    ControlledRamseyNominalComparisonAt readout := by
  obtain ⟨_source, _derivation, _branch, _model, _speed, _separation, _pulse,
    _selected, _weaker, _central, _subsidiary, _broad, comparison⟩ := branch
  exact comparison

def PhysicalRamseyDriveFreeIntermediateAccessAt
    (readout : PhysicalSpectroscopySourceReadout) : Prop :=
  readout.source = .ramsey1950 ∧
    readout.derivation =
        .separatedPulseFreePulseInterferenceAndVelocityAverage ∧
      readout.branch = .ramseyDriveFreeIntermediateAccess ∧
        readout.model = separatedFieldSpectroscopyControlModel ∧
          readout.intermediateOscillatingDriveAbsent = true ∧
            readout.interactionTransitionFrequencyValue ≠
                readout.intermediateMeanTransitionFrequencyValue ∧
              readout.intermediateDetuningValue =
                  readout.intermediateMeanTransitionFrequencyValue -
                    readout.driveFrequencyValue ∧
                readout.longitudinalInhomogeneityEntersSpaceMean = true ∧
                  readout.transverseFieldUniformityStillRequired = true ∧
                    readout.shieldedRegionApplicationProposed = true ∧
                      readout.shieldedRegionMeasurementPerformed = false

def physicalRabiWeakTransitionReadout : PhysicalSpectroscopySourceReadout where
  source := .rabiMillmanKuschZacharias1939
  derivation := .singleRegionLarmorGradientRefocusingAndIsotopeAssignment
  branch := .rabiWeakOscillatingTransition
  model := physicalRabiSpectroscopyModel
  staticFieldValue := 1
  oscillatingFieldAmplitudeValue := 1 / 2
  angularMomentumValue := 1
  planckConstantValue := 1
  magneticMomentMagnitudeValue := 1
  signedMagneticMomentValue := 1
  positiveRotatingFieldSenseValue := 1
  negativeRotatingFieldSenseValue := -1
  larmorFrequencyValue := 1
  driveFrequencyValue := 1
  interactionDurationValue := 2
  weakFieldDeltaValue := 1 / 4
  frequencyRatioValue := 1
  detuningFactorValue := 1 / 16
  rabiInteractionPhaseValue := Real.pi / 2
  transitionProbabilityValue := 1
  firstDeflectionGradientValue := 1
  secondDeflectionGradientValue := -1
  unchangedBeamDetectorIntensityValue := 19 / 20
  transitionedBeamDetectorIntensityValue := 4 / 5
  observedMolecularSpeciesCountValue := 2
  gFactorCoefficientValue := 13122 / 10000000
  lithiumSevenFrequencyFieldRatioValue :=
    (13 / 6) / (13122 / 10000000)
  lithiumSevenGFactorValue := 13 / 6
  lithiumSevenSpinValue := 3 / 2
  lithiumSevenMomentValue := 13 / 4
  displayedLithiumSevenGFactorValue := 2167 / 1000
  displayedLithiumSevenMomentValue := 3250 / 1000
  absoluteCalibrationUncertaintyValue := 1 / 200
  relativeMomentUncertaintyValue := 3 / 1000
  hyperfineMomentRatioDiscrepancyValue := 1 / 50
  interactionTransitionFrequencyValue := 1
  intermediateMeanTransitionFrequencyValue := 1
  interactionDetuningValue := 0
  intermediateDetuningValue := 0
  oscillatingCouplingValue := 1 / 2
  generalizedPulseFrequencyValue := 1
  sineMixingValue := 1
  cosineMixingValue := 0
  pulsePhaseValue := Real.pi / 4
  freeEvolutionPhaseValue := 0
  alternateFreeEvolutionPhaseValue := Real.pi / 2
  alternateTransitionProbabilityValue := 0
  pulseRegionLengthValue := 1
  freeRegionLengthValue := 2
  firstMolecularVelocityValue := 1
  secondMolecularVelocityValue := 2
  firstPulseTransitDurationValue := 1
  secondPulseTransitDurationValue := 1 / 2
  firstFreeTransitDurationValue := 2
  secondFreeTransitDurationValue := 1
  firstVelocityWeightValue := 1 / 2
  secondVelocityWeightValue := 1 / 2
  averagedTransitionProbabilityValue := 1 / 2
  selectedPulseAreaValue := (3 / 5) * Real.pi
  weakerPulseAreaValue := 1 / 5
  mostProbableSpeedValue := 1
  centralHalfWidthValue := 8 / 25
  nearestSubsidiarySpacingValue := 123 / 200
  broadBackgroundWidthValue := 7 / 5
  conventionalSameLengthWidthValue := 67 / 250
  conventionalDrivenLengthValue := 4
  finitePulseGeometryTolerance := 1
  nominalWidthRatioErrorTarget := 1
  pureOscillatingFieldUsed := true
  rotatingFieldWouldDetermineSign := true
  momentSignDetermined := false
  gradientRefocusingCalibrated := true
  uncontrolledPathTransitionsSuppressed := true
  crossMoleculeIsotopeAssignmentRetained := true
  knownNuclearSpinImported := true
  physicalMomentRepresentationFaithful := true
  magneticMomentValueDistinctFromPhysicalQuantity := true
  hyperfineDiscrepancyExplanationEstablished := false
  firstOscillatingRegionApplied := false
  intermediateOscillatingDriveAbsent := false
  secondOscillatingRegionApplied := false
  separatedOscillatingFieldsMatched := false
  velocityDistributionAverageCalculated := false
  nearResonanceApproximationCalculated := false
  farFromResonanceApproximationCalculated := false
  intermediateFrequencyIntervalInterpolated := false
  intermediateFrequencyIntervalCalculated := false
  longitudinalInhomogeneityEntersSpaceMean := false
  transverseFieldUniformityStillRequired := false
  shieldedRegionApplicationProposed := false
  shieldedRegionMeasurementPerformed := false

def physicalRabiOppositeSignedMomentReadout :=
  { physicalRabiWeakTransitionReadout with
    signedMagneticMomentValue := -1 }

def physicalRabiGradientReadout :=
  { physicalRabiWeakTransitionReadout with
    branch := .rabiGradientRefocusedDetectorMinimum }

def physicalRabiMomentReadout :=
  { physicalRabiWeakTransitionReadout with
    branch := .rabiCrossMoleculeNuclearMomentMagnitude }

def physicalRabiPrecisionReadout :=
  { physicalRabiWeakTransitionReadout with
    branch := .rabiCalibrationQualifiedPrecision }

def physicalRamseyPulseReadout :=
  { physicalRabiWeakTransitionReadout with
    source := .ramsey1950
    derivation := .separatedPulseFreePulseInterferenceAndVelocityAverage
    branch := .ramseySingleVelocityPulseInterference
    model := separatedFieldSpectroscopyControlModel
    firstOscillatingRegionApplied := true
    intermediateOscillatingDriveAbsent := true
    secondOscillatingRegionApplied := true
    separatedOscillatingFieldsMatched := true }

def physicalRamseyVelocityAverageReadout :=
  { physicalRamseyPulseReadout with
    branch := .ramseyVelocityAveragedSeparatedFieldFringe
    velocityDistributionAverageCalculated := true
    nearResonanceApproximationCalculated := true
    farFromResonanceApproximationCalculated := true
    intermediateFrequencyIntervalInterpolated := true }

def physicalRamseyWidthReadout :=
  { physicalRamseyPulseReadout with
    branch := .ramseyPulseAreasAndThreeWidthScales
    pulseRegionLengthValue := 1 / 50
    broadBackgroundWidthValue := 70
    conventionalDrivenLengthValue := 51 / 25
    conventionalSameLengthWidthValue := 134 / 255
    finitePulseGeometryTolerance := 1 / 50
    nominalWidthRatioErrorTarget := 1 / 50 }

def physicalRamseyDriveFreeAccessReadout :=
  { physicalRamseyPulseReadout with
    branch := .ramseyDriveFreeIntermediateAccess
    interactionTransitionFrequencyValue := 2
    longitudinalInhomogeneityEntersSpaceMean := true
    transverseFieldUniformityStillRequired := true
    shieldedRegionApplicationProposed := true }

def physicalRabiLarmorRelationErasedControl :=
  { physicalRabiWeakTransitionReadout with larmorFrequencyValue := 2 }

def physicalRabiWeakFieldCoefficientErasedControl :=
  { physicalRabiWeakTransitionReadout with weakFieldDeltaValue := 1 / 2 }

def physicalRabiTransitionProbabilityErasedControl :=
  { physicalRabiWeakTransitionReadout with transitionProbabilityValue := 0 }

def physicalRabiOscillatingMomentSignClaimedControl :=
  { physicalRabiWeakTransitionReadout with momentSignDetermined := true }

def physicalRabiSignedMagnitudeMismatchControl :=
  { physicalRabiWeakTransitionReadout with
    signedMagneticMomentValue := 0 }

def physicalRabiCounterRotatingComponentErasedControl :=
  { physicalRabiWeakTransitionReadout with
    negativeRotatingFieldSenseValue := 1 }

def physicalRabiGradientCancellationErasedControl :=
  { physicalRabiGradientReadout with secondDeflectionGradientValue := 0 }

def physicalRabiDetectorMinimumErasedControl :=
  { physicalRabiGradientReadout with
    transitionedBeamDetectorIntensityValue := 1 }

def physicalRabiGradientCalibrationErasedControl :=
  { physicalRabiGradientReadout with gradientRefocusingCalibrated := false }

def physicalRabiOneMoleculeAssignmentClaimedControl :=
  { physicalRabiMomentReadout with observedMolecularSpeciesCountValue := 1 }

def physicalRabiKnownSpinErasedControl :=
  { physicalRabiMomentReadout with knownNuclearSpinImported := false }

def physicalRabiFrequencyFieldConversionErasedControl :=
  { physicalRabiMomentReadout with gFactorCoefficientValue := 1 }

def physicalRabiExactMomentMultiplicationErasedControl :=
  { physicalRabiMomentReadout with lithiumSevenMomentValue := 3 }

def physicalRabiDisplayedDigitsClaimedExactControl :=
  { physicalRabiMomentReadout with
    displayedLithiumSevenMomentValue := 6501 / 2000 }

def physicalRabiPhysicalMomentRepresentationErasedControl :=
  { physicalRabiMomentReadout with
    physicalMomentRepresentationFaithful := false }

def physicalRabiPerfectAbsoluteCalibrationClaimedControl :=
  { physicalRabiPrecisionReadout with absoluteCalibrationUncertaintyValue := 0 }

def physicalRabiHyperfineDiscrepancyExplainedControl :=
  { physicalRabiPrecisionReadout with
    hyperfineDiscrepancyExplanationEstablished := true }

def physicalRamseyFirstPulseErasedControl :=
  { physicalRamseyPulseReadout with firstOscillatingRegionApplied := false }

def physicalRamseyIntermediateDriveInsertedControl :=
  { physicalRamseyPulseReadout with
    intermediateOscillatingDriveAbsent := false }

def physicalRamseySecondPulseErasedControl :=
  { physicalRamseyPulseReadout with secondOscillatingRegionApplied := false }

def physicalRamseyCouplingErasedControl :=
  { physicalRamseyPulseReadout with oscillatingCouplingValue := 0 }

def physicalRamseyInterferenceProbabilityErasedControl :=
  { physicalRamseyPulseReadout with transitionProbabilityValue := 0 }

def physicalRamseySingleVelocityDistributionControl :=
  { physicalRamseyVelocityAverageReadout with
    secondMolecularVelocityValue := 1 }

def physicalRamseyTransitDurationErasedControl :=
  { physicalRamseyVelocityAverageReadout with
    secondFreeTransitDurationValue := 2 }

def physicalRamseyVelocityAverageErasedControl :=
  { physicalRamseyVelocityAverageReadout with
    averagedTransitionProbabilityValue := 1 }

def physicalRamseyIntermediateInterpolationClaimedCalculatedControl :=
  { physicalRamseyVelocityAverageReadout with
    intermediateFrequencyIntervalCalculated := true }

def physicalRamseySelectedPulseAreaErasedControl :=
  { physicalRamseyWidthReadout with selectedPulseAreaValue := 0 }

def physicalRamseyCentralWidthCoefficientConflatedControl :=
  { physicalRamseyWidthReadout with centralHalfWidthValue := 3 / 10 }

def physicalRamseySubsidiarySpacingErasedControl :=
  { physicalRamseyWidthReadout with nearestSubsidiarySpacingValue := 1 }

def physicalRamseyBroadBackgroundErasedControl :=
  { physicalRamseyWidthReadout with broadBackgroundWidthValue := 1 }

def physicalRamseySameLengthComparisonErasedControl :=
  { physicalRamseyWidthReadout with
    conventionalDrivenLengthValue := physicalRamseyWidthReadout.freeRegionLengthValue
    conventionalSameLengthWidthValue := (134 : Real) / 125 * physicalRamseyWidthReadout.mostProbableSpeedValue /
      physicalRamseyWidthReadout.freeRegionLengthValue }

def physicalRamseyExactPointSixForcedControl :=
  { physicalRamseyWidthReadout with conventionalSameLengthWidthValue := 8 / 15 }

def physicalRamseyZeroGeometryAllowanceControl :=
  { physicalRamseyWidthReadout with finitePulseGeometryTolerance := 0 }

def physicalRamseyZeroComparisonErrorControl :=
  { physicalRamseyWidthReadout with nominalWidthRatioErrorTarget := 0 }

def physicalRamseyLongPulseWidthControl :=
  { physicalRamseyWidthReadout with
    pulseRegionLengthValue := 1
    broadBackgroundWidthValue := 7 / 5
    conventionalDrivenLengthValue := 4
    conventionalSameLengthWidthValue := 67 / 250
    finitePulseGeometryTolerance := 1
    nominalWidthRatioErrorTarget := 1 }

def physicalRamseyIntermediateMeanConflatedControl :=
  { physicalRamseyDriveFreeAccessReadout with
    interactionTransitionFrequencyValue := 1 }

def physicalRamseyTransverseUniformityErasedControl :=
  { physicalRamseyDriveFreeAccessReadout with
    transverseFieldUniformityStillRequired := false }

def physicalRamseyProposedMeasurementClaimedPerformedControl :=
  { physicalRamseyDriveFreeAccessReadout with
    shieldedRegionMeasurementPerformed := true }

def physicalSpectroscopyPossibility :
    PossibilityStatusContext
      PhysicalSpectroscopyScopeClaim PhysicalSpectroscopySource where
  consideredPossibleAt
    | .rabiHyperfineMomentDiscrepancyExplanation,
        .rabiMillmanKuschZacharias1939 => True
    | .ramseyProposedShieldedRegionMeasurement, .ramsey1950 => True
    | _, _ => False

def physicalSpectroscopyEstablishment :
    EstablishmentStatusContext
      PhysicalSpectroscopyScopeClaim PhysicalSpectroscopySource where
  establishedAt
    | .rabiWeakOscillatingTransitionFormula,
        .rabiMillmanKuschZacharias1939 => True
    | .rabiRefocusedDetectorMinimum,
        .rabiMillmanKuschZacharias1939 => True
    | .rabiCrossMoleculeMagneticMomentMagnitude,
        .rabiMillmanKuschZacharias1939 => True
    | .rabiCalibrationQualifiedPrecision,
        .rabiMillmanKuschZacharias1939 => True
    | .ramseySeparatedPulseInterference, .ramsey1950 => True
    | .ramseyVelocityAveragedFringe, .ramsey1950 => True
    | .ramseyQualifiedLinewidthImprovement, .ramsey1950 => True
    | .ramseyDriveFreeRegionAccess, .ramsey1950 => True
    | _, _ => False

theorem physical_rabi_larmor_weak_field_transition_and_sign_scope_are_nonvacuous :
    PhysicalRabiWeakOscillatingTransitionAt physicalRabiWeakTransitionReadout ∧
      physicalRabiWeakTransitionReadout.weakFieldDeltaValue = 1 / 4 ∧
        physicalRabiWeakTransitionReadout.detuningFactorValue = 1 / 16 ∧
          physicalRabiWeakTransitionReadout.transitionProbabilityValue = 1 ∧
            physicalRabiWeakTransitionReadout.momentSignDetermined = false := by
  have squareRootSixteen : Real.sqrt (16 : Real) = 4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [PhysicalRabiWeakOscillatingTransitionAt,
    physicalRabiWeakTransitionReadout, squareRootSixteen,
    Real.sin_pi_div_two]
  ring

theorem physical_rabi_opposite_signed_moments_are_oscillating_indistinguishable :
    PhysicalRabiWeakOscillatingTransitionAt physicalRabiWeakTransitionReadout ∧
      PhysicalRabiWeakOscillatingTransitionAt
          physicalRabiOppositeSignedMomentReadout ∧
        physicalRabiOppositeSignedMomentReadout.signedMagneticMomentValue =
            -physicalRabiWeakTransitionReadout.signedMagneticMomentValue ∧
          physicalRabiOppositeSignedMomentReadout.signedMagneticMomentValue ≠
              physicalRabiWeakTransitionReadout.signedMagneticMomentValue ∧
            physicalRabiWeakTransitionReadout.staticFieldValue =
                physicalRabiOppositeSignedMomentReadout.staticFieldValue ∧
              physicalRabiWeakTransitionReadout.oscillatingFieldAmplitudeValue =
                  physicalRabiOppositeSignedMomentReadout.oscillatingFieldAmplitudeValue ∧
                physicalRabiWeakTransitionReadout.magneticMomentMagnitudeValue =
                    physicalRabiOppositeSignedMomentReadout.magneticMomentMagnitudeValue ∧
                  physicalRabiWeakTransitionReadout.larmorFrequencyValue =
                      physicalRabiOppositeSignedMomentReadout.larmorFrequencyValue ∧
                    physicalRabiWeakTransitionReadout.driveFrequencyValue =
                        physicalRabiOppositeSignedMomentReadout.driveFrequencyValue ∧
                      physicalRabiWeakTransitionReadout.transitionProbabilityValue =
                          physicalRabiOppositeSignedMomentReadout.transitionProbabilityValue ∧
                        0 < physicalRabiWeakTransitionReadout.transitionProbabilityValue := by
  have squareRootSixteen : Real.sqrt (16 : Real) = 4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [PhysicalRabiWeakOscillatingTransitionAt,
    physicalRabiOppositeSignedMomentReadout,
    physicalRabiWeakTransitionReadout, squareRootSixteen,
    Real.sin_pi_div_two]
  ring

theorem physical_rabi_rotating_field_direction_selects_the_signed_moment :
    PhysicalRabiRotatingFieldSelectsSignedMomentAt
        physicalRabiWeakTransitionReadout 1 ∧
      ¬PhysicalRabiRotatingFieldSelectsSignedMomentAt
          physicalRabiOppositeSignedMomentReadout 1 ∧
        PhysicalRabiRotatingFieldSelectsSignedMomentAt
            physicalRabiOppositeSignedMomentReadout (-1) ∧
          ¬PhysicalRabiRotatingFieldSelectsSignedMomentAt
            physicalRabiWeakTransitionReadout (-1) := by
  norm_num [PhysicalRabiRotatingFieldSelectsSignedMomentAt,
    physicalRabiOppositeSignedMomentReadout,
    physicalRabiWeakTransitionReadout]
  change (0 : Real) < 1
  norm_num

theorem physical_rabi_gradient_refocusing_produces_a_detector_minimum :
    PhysicalRabiGradientRefocusingAt physicalRabiGradientReadout ∧
      physicalRabiGradientReadout.firstDeflectionGradientValue = 1 ∧
        physicalRabiGradientReadout.secondDeflectionGradientValue = -1 ∧
          physicalRabiGradientReadout.transitionedBeamDetectorIntensityValue <
            physicalRabiGradientReadout.unchangedBeamDetectorIntensityValue := by
  norm_num [PhysicalRabiGradientRefocusingAt, physicalRabiGradientReadout,
    physicalRabiWeakTransitionReadout]

theorem physical_rabi_li7_moment_distinguishes_exact_value_and_printed_digits :
    PhysicalRabiCrossMoleculeMomentMagnitudeAt physicalRabiMomentReadout ∧
      physicalRabiMomentReadout.lithiumSevenSpinValue = 3 / 2 ∧
        physicalRabiMomentReadout.lithiumSevenMomentValue = 13 / 4 ∧
          physicalRabiMomentReadout.displayedLithiumSevenGFactorValue *
              physicalRabiMomentReadout.lithiumSevenSpinValue ≠
            physicalRabiMomentReadout.displayedLithiumSevenMomentValue := by
  norm_num [PhysicalRabiCrossMoleculeMomentMagnitudeAt,
    physicalRabiMomentReadout, physicalRabiWeakTransitionReadout]

theorem physical_rabi_absolute_calibration_and_hyperfine_explanation_are_qualified :
    PhysicalRabiCalibrationQualifiedPrecisionAt physicalRabiPrecisionReadout ∧
      physicalRabiPrecisionReadout.absoluteCalibrationUncertaintyValue = 1 / 200 ∧
        physicalRabiPrecisionReadout.hyperfineDiscrepancyExplanationEstablished =
          false := by
  norm_num [PhysicalRabiCalibrationQualifiedPrecisionAt,
    physicalRabiPrecisionReadout, physicalRabiWeakTransitionReadout]

theorem physical_ramsey_pulse_free_pulse_interference_is_nonvacuous :
    PhysicalRamseySeparatedPulseInterferenceAt physicalRamseyPulseReadout ∧
      physicalRamseyPulseReadout.intermediateOscillatingDriveAbsent = true ∧
        physicalRamseyPulseReadout.transitionProbabilityValue = 1 := by
  have rootSquare : Real.sqrt (2 : Real) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have rootFourth : Real.sqrt (2 : Real) ^ 4 = 4 := by
    calc
      Real.sqrt (2 : Real) ^ 4 =
          (Real.sqrt (2 : Real) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [rootSquare]; norm_num
  norm_num [PhysicalRamseySeparatedPulseInterferenceAt,
    physicalRamseyPulseReadout, physicalRabiWeakTransitionReadout,
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  constructor
  · change (1 : Real) = (1 : Real) ^ 2
    norm_num
  · nlinarith [rootFourth]

theorem physical_ramsey_velocity_distribution_and_interpolated_interval_are_distinct :
    PhysicalRamseyVelocityAveragedFringeAt
        physicalRamseyVelocityAverageReadout ∧
      physicalRamseyVelocityAverageReadout.firstMolecularVelocityValue = 1 ∧
        physicalRamseyVelocityAverageReadout.secondMolecularVelocityValue = 2 ∧
          physicalRamseyVelocityAverageReadout.averagedTransitionProbabilityValue =
            1 / 2 := by
  norm_num [PhysicalRamseyVelocityAveragedFringeAt,
    physicalRamseyVelocityAverageReadout, physicalRamseyPulseReadout,
    physicalRabiWeakTransitionReadout]

set_option backward.isDefEq.respectTransparency false in
theorem physical_ramsey_pulse_areas_and_three_printed_width_scales_are_nonvacuous :
    PhysicalRamseyPulseAreasAndWidthScalesAt physicalRamseyWidthReadout ∧
      physicalRamseyWidthReadout.centralHalfWidthValue = 8 / 25 ∧
        physicalRamseyWidthReadout.nearestSubsidiarySpacingValue = 123 / 200 ∧
          physicalRamseyWidthReadout.broadBackgroundWidthValue = 70 := by
  norm_num [PhysicalRamseyPulseAreasAndWidthScalesAt,
    ControlledRamseyNominalComparisonAt, RamseyNominalWidthDataAt,
    physicalRamseyWidthReadout, physicalRamseyPulseReadout,
    physicalRabiWeakTransitionReadout]

set_option backward.isDefEq.respectTransparency false in
theorem the_short_pulse_nominal_comparison_is_close_but_not_exactly_point_six :
    ControlledRamseyNominalComparisonAt physicalRamseyWidthReadout ∧
      physicalRamseyWidthReadout.centralHalfWidthValue / physicalRamseyWidthReadout.conventionalSameLengthWidthValue = 204 / 335 ∧
      |physicalRamseyWidthReadout.centralHalfWidthValue / physicalRamseyWidthReadout.conventionalSameLengthWidthValue - 3 / 5| = 3 / 335 ∧
      ¬physicalRamseyWidthReadout.centralHalfWidthValue / physicalRamseyWidthReadout.conventionalSameLengthWidthValue = 3 / 5 := by
  refine ⟨physical_ramsey_width_branch_retains_a_controlled_nominal_comparison _
    physical_ramsey_pulse_areas_and_three_printed_width_scales_are_nonvacuous.1, ?_⟩
  norm_num [physicalRamseyWidthReadout, physicalRamseyPulseReadout, physicalRabiWeakTransitionReadout]

set_option backward.isDefEq.respectTransparency false in
theorem the_free_gap_is_not_the_full_magnetic_comparison_length :
    0 < physicalRamseySameLengthComparisonErasedControl.conventionalDrivenLengthValue ∧
      physicalRamseySameLengthComparisonErasedControl.conventionalSameLengthWidthValue =
        (134 : Real) / 125 * physicalRamseySameLengthComparisonErasedControl.mostProbableSpeedValue /
          physicalRamseySameLengthComparisonErasedControl.conventionalDrivenLengthValue ∧
      physicalRamseySameLengthComparisonErasedControl.conventionalDrivenLengthValue =
        physicalRamseySameLengthComparisonErasedControl.freeRegionLengthValue ∧
      ¬RamseyNominalWidthDataAt physicalRamseySameLengthComparisonErasedControl := by
  norm_num [RamseyNominalWidthDataAt, physicalRamseySameLengthComparisonErasedControl,
    physicalRamseyWidthReadout, physicalRamseyPulseReadout, physicalRabiWeakTransitionReadout]

set_option backward.isDefEq.respectTransparency false in
theorem forcing_the_exact_ratio_can_break_the_conventional_nominal_formula :
    0 < physicalRamseyExactPointSixForcedControl.conventionalSameLengthWidthValue ∧
      physicalRamseyExactPointSixForcedControl.centralHalfWidthValue /
        physicalRamseyExactPointSixForcedControl.conventionalSameLengthWidthValue = 3 / 5 ∧
      ¬RamseyNominalWidthDataAt physicalRamseyExactPointSixForcedControl := by
  norm_num [RamseyNominalWidthDataAt, physicalRamseyExactPointSixForcedControl,
    physicalRamseyWidthReadout, physicalRamseyPulseReadout, physicalRabiWeakTransitionReadout]

set_option backward.isDefEq.respectTransparency false in
theorem nominal_width_data_does_not_supply_arbitrarily_small_comparison_budgets :
    RamseyNominalWidthDataAt physicalRamseyZeroGeometryAllowanceControl ∧
      RamseyNominalWidthDataAt physicalRamseyZeroComparisonErrorControl ∧
      ¬ControlledRamseyNominalComparisonAt physicalRamseyZeroGeometryAllowanceControl ∧
      ¬ControlledRamseyNominalComparisonAt physicalRamseyZeroComparisonErrorControl := by
  norm_num [ControlledRamseyNominalComparisonAt, RamseyNominalWidthDataAt,
    physicalRamseyZeroGeometryAllowanceControl, physicalRamseyZeroComparisonErrorControl,
    physicalRamseyWidthReadout, physicalRamseyPulseReadout, physicalRabiWeakTransitionReadout]

set_option backward.isDefEq.respectTransparency false in
theorem positive_long_pulse_nominal_data_does_not_imply_narrowing :
    RamseyNominalWidthDataAt physicalRamseyLongPulseWidthControl ∧
      physicalRamseyLongPulseWidthControl.centralHalfWidthValue /
        physicalRamseyLongPulseWidthControl.conventionalSameLengthWidthValue = 80 / 67 ∧
      ¬physicalRamseyLongPulseWidthControl.centralHalfWidthValue <
        physicalRamseyLongPulseWidthControl.conventionalSameLengthWidthValue ∧
      ¬ControlledRamseyNominalComparisonAt physicalRamseyLongPulseWidthControl := by
  norm_num [ControlledRamseyNominalComparisonAt, RamseyNominalWidthDataAt,
    physicalRamseyLongPulseWidthControl, physicalRamseyWidthReadout,
    physicalRamseyPulseReadout, physicalRabiWeakTransitionReadout]

theorem physical_ramsey_drive_free_mean_access_is_not_a_performed_application :
    PhysicalRamseyDriveFreeIntermediateAccessAt
        physicalRamseyDriveFreeAccessReadout ∧
      physicalRamseyDriveFreeAccessReadout.intermediateOscillatingDriveAbsent =
          true ∧
        physicalRamseyDriveFreeAccessReadout.shieldedRegionApplicationProposed =
            true ∧
          physicalRamseyDriveFreeAccessReadout.shieldedRegionMeasurementPerformed =
            false := by
  norm_num [PhysicalRamseyDriveFreeIntermediateAccessAt,
    physicalRamseyDriveFreeAccessReadout, physicalRamseyPulseReadout,
    physicalRabiWeakTransitionReadout]

theorem rabi_larmor_delta_probability_and_oscillating_sign_are_independent :
    PhysicalRabiWeakOscillatingTransitionAt physicalRabiWeakTransitionReadout ∧
      ¬PhysicalRabiWeakOscillatingTransitionAt
          physicalRabiLarmorRelationErasedControl ∧
        ¬PhysicalRabiWeakOscillatingTransitionAt
            physicalRabiWeakFieldCoefficientErasedControl ∧
          ¬PhysicalRabiWeakOscillatingTransitionAt
              physicalRabiTransitionProbabilityErasedControl ∧
            ¬PhysicalRabiWeakOscillatingTransitionAt
              physicalRabiOscillatingMomentSignClaimedControl := by
  have squareRootSixteen : Real.sqrt (16 : Real) = 4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [PhysicalRabiWeakOscillatingTransitionAt,
    physicalRabiLarmorRelationErasedControl,
    physicalRabiWeakFieldCoefficientErasedControl,
    physicalRabiTransitionProbabilityErasedControl,
    physicalRabiOscillatingMomentSignClaimedControl,
    physicalRabiWeakTransitionReadout, squareRootSixteen,
    Real.sin_pi_div_two]
  ring

theorem rabi_signed_magnitude_counterrotation_and_rotation_selection_are_independent :
    PhysicalRabiWeakOscillatingTransitionAt physicalRabiWeakTransitionReadout ∧
      PhysicalRabiWeakOscillatingTransitionAt
          physicalRabiOppositeSignedMomentReadout ∧
        ¬PhysicalRabiWeakOscillatingTransitionAt
            physicalRabiSignedMagnitudeMismatchControl ∧
          ¬PhysicalRabiWeakOscillatingTransitionAt
              physicalRabiCounterRotatingComponentErasedControl ∧
            PhysicalRabiRotatingFieldSelectsSignedMomentAt
                physicalRabiWeakTransitionReadout 1 ∧
              ¬PhysicalRabiRotatingFieldSelectsSignedMomentAt
                  physicalRabiOppositeSignedMomentReadout 1 := by
  obtain ⟨positive, negative, _⟩ :=
    physical_rabi_opposite_signed_moments_are_oscillating_indistinguishable
  obtain ⟨positiveRotation, negativeRotation, _⟩ :=
    physical_rabi_rotating_field_direction_selects_the_signed_moment
  refine ⟨positive, negative, ?_, ?_, positiveRotation, negativeRotation⟩
  · norm_num [PhysicalRabiWeakOscillatingTransitionAt,
      physicalRabiSignedMagnitudeMismatchControl,
      physicalRabiWeakTransitionReadout]
  · norm_num [PhysicalRabiWeakOscillatingTransitionAt,
      physicalRabiCounterRotatingComponentErasedControl,
      physicalRabiWeakTransitionReadout]

theorem rabi_gradient_minimum_calibration_and_cross_molecule_moment_are_independent :
    PhysicalRabiGradientRefocusingAt physicalRabiGradientReadout ∧
      ¬PhysicalRabiGradientRefocusingAt
          physicalRabiGradientCancellationErasedControl ∧
        ¬PhysicalRabiGradientRefocusingAt
            physicalRabiDetectorMinimumErasedControl ∧
          ¬PhysicalRabiGradientRefocusingAt
              physicalRabiGradientCalibrationErasedControl ∧
            PhysicalRabiCrossMoleculeMomentMagnitudeAt
                physicalRabiMomentReadout ∧
              ¬PhysicalRabiCrossMoleculeMomentMagnitudeAt
                  physicalRabiOneMoleculeAssignmentClaimedControl ∧
                ¬PhysicalRabiCrossMoleculeMomentMagnitudeAt
                    physicalRabiKnownSpinErasedControl ∧
                  ¬PhysicalRabiCrossMoleculeMomentMagnitudeAt
                      physicalRabiFrequencyFieldConversionErasedControl ∧
                    ¬PhysicalRabiCrossMoleculeMomentMagnitudeAt
                        physicalRabiExactMomentMultiplicationErasedControl ∧
                      ¬PhysicalRabiCrossMoleculeMomentMagnitudeAt
                          physicalRabiDisplayedDigitsClaimedExactControl ∧
                        ¬PhysicalRabiCrossMoleculeMomentMagnitudeAt
                          physicalRabiPhysicalMomentRepresentationErasedControl := by
  norm_num [PhysicalRabiGradientRefocusingAt,
    PhysicalRabiCrossMoleculeMomentMagnitudeAt,
    physicalRabiGradientCancellationErasedControl,
    physicalRabiDetectorMinimumErasedControl,
    physicalRabiGradientCalibrationErasedControl,
    physicalRabiOneMoleculeAssignmentClaimedControl,
    physicalRabiKnownSpinErasedControl,
    physicalRabiFrequencyFieldConversionErasedControl,
    physicalRabiExactMomentMultiplicationErasedControl,
    physicalRabiDisplayedDigitsClaimedExactControl,
    physicalRabiPhysicalMomentRepresentationErasedControl,
    physicalRabiGradientReadout, physicalRabiMomentReadout,
    physicalRabiWeakTransitionReadout]

theorem rabi_absolute_calibration_and_hyperfine_interpretation_are_independent :
    PhysicalRabiCalibrationQualifiedPrecisionAt physicalRabiPrecisionReadout ∧
      ¬PhysicalRabiCalibrationQualifiedPrecisionAt
          physicalRabiPerfectAbsoluteCalibrationClaimedControl ∧
        ¬PhysicalRabiCalibrationQualifiedPrecisionAt
          physicalRabiHyperfineDiscrepancyExplainedControl := by
  norm_num [PhysicalRabiCalibrationQualifiedPrecisionAt,
    physicalRabiPerfectAbsoluteCalibrationClaimedControl,
    physicalRabiHyperfineDiscrepancyExplainedControl,
    physicalRabiPrecisionReadout, physicalRabiWeakTransitionReadout]

theorem ramsey_pulses_free_region_coupling_and_interference_are_independent :
    PhysicalRamseySeparatedPulseInterferenceAt physicalRamseyPulseReadout ∧
      ¬PhysicalRamseySeparatedPulseInterferenceAt
          physicalRamseyFirstPulseErasedControl ∧
        ¬PhysicalRamseySeparatedPulseInterferenceAt
            physicalRamseyIntermediateDriveInsertedControl ∧
          ¬PhysicalRamseySeparatedPulseInterferenceAt
              physicalRamseySecondPulseErasedControl ∧
            ¬PhysicalRamseySeparatedPulseInterferenceAt
                physicalRamseyCouplingErasedControl ∧
              ¬PhysicalRamseySeparatedPulseInterferenceAt
                physicalRamseyInterferenceProbabilityErasedControl := by
  have rootSquare : Real.sqrt (2 : Real) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have rootFourth : Real.sqrt (2 : Real) ^ 4 = 4 := by
    calc
      Real.sqrt (2 : Real) ^ 4 =
          (Real.sqrt (2 : Real) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [rootSquare]; norm_num
  norm_num [PhysicalRamseySeparatedPulseInterferenceAt,
    physicalRamseyFirstPulseErasedControl,
    physicalRamseyIntermediateDriveInsertedControl,
    physicalRamseySecondPulseErasedControl,
    physicalRamseyCouplingErasedControl,
    physicalRamseyInterferenceProbabilityErasedControl,
    physicalRamseyPulseReadout, physicalRabiWeakTransitionReadout,
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  constructor
  · change (1 : Real) = (1 : Real) ^ 2
    norm_num
  · nlinarith [rootFourth]

theorem ramsey_velocity_weights_transit_times_and_interpolation_are_independent :
    PhysicalRamseyVelocityAveragedFringeAt
        physicalRamseyVelocityAverageReadout ∧
      ¬PhysicalRamseyVelocityAveragedFringeAt
          physicalRamseySingleVelocityDistributionControl ∧
        ¬PhysicalRamseyVelocityAveragedFringeAt
            physicalRamseyTransitDurationErasedControl ∧
          ¬PhysicalRamseyVelocityAveragedFringeAt
              physicalRamseyVelocityAverageErasedControl ∧
            ¬PhysicalRamseyVelocityAveragedFringeAt
              physicalRamseyIntermediateInterpolationClaimedCalculatedControl := by
  norm_num [PhysicalRamseyVelocityAveragedFringeAt,
    physicalRamseySingleVelocityDistributionControl,
    physicalRamseyTransitDurationErasedControl,
    physicalRamseyVelocityAverageErasedControl,
    physicalRamseyIntermediateInterpolationClaimedCalculatedControl,
    physicalRamseyVelocityAverageReadout, physicalRamseyPulseReadout,
    physicalRabiWeakTransitionReadout]

set_option backward.isDefEq.respectTransparency false in
theorem ramsey_pulse_area_three_widths_and_same_length_comparison_are_independent :
    PhysicalRamseyPulseAreasAndWidthScalesAt physicalRamseyWidthReadout ∧
      ¬PhysicalRamseyPulseAreasAndWidthScalesAt
          physicalRamseySelectedPulseAreaErasedControl ∧
        ¬PhysicalRamseyPulseAreasAndWidthScalesAt
            physicalRamseyCentralWidthCoefficientConflatedControl ∧
          ¬PhysicalRamseyPulseAreasAndWidthScalesAt
              physicalRamseySubsidiarySpacingErasedControl ∧
            ¬PhysicalRamseyPulseAreasAndWidthScalesAt
                physicalRamseyBroadBackgroundErasedControl ∧
              ¬PhysicalRamseyPulseAreasAndWidthScalesAt
                physicalRamseySameLengthComparisonErasedControl := by
  norm_num [PhysicalRamseyPulseAreasAndWidthScalesAt,
    ControlledRamseyNominalComparisonAt, RamseyNominalWidthDataAt,
    physicalRamseySelectedPulseAreaErasedControl,
    physicalRamseyCentralWidthCoefficientConflatedControl,
    physicalRamseySubsidiarySpacingErasedControl,
    physicalRamseyBroadBackgroundErasedControl,
    physicalRamseySameLengthComparisonErasedControl,
    physicalRamseyWidthReadout, physicalRamseyPulseReadout,
    physicalRabiWeakTransitionReadout]

theorem ramsey_intermediate_mean_transverse_uniformity_and_application_scope_are_independent :
    PhysicalRamseyDriveFreeIntermediateAccessAt
        physicalRamseyDriveFreeAccessReadout ∧
      ¬PhysicalRamseyDriveFreeIntermediateAccessAt
          physicalRamseyIntermediateMeanConflatedControl ∧
        ¬PhysicalRamseyDriveFreeIntermediateAccessAt
            physicalRamseyTransverseUniformityErasedControl ∧
          ¬PhysicalRamseyDriveFreeIntermediateAccessAt
            physicalRamseyProposedMeasurementClaimedPerformedControl := by
  norm_num [PhysicalRamseyDriveFreeIntermediateAccessAt,
    physicalRamseyIntermediateMeanConflatedControl,
    physicalRamseyTransverseUniformityErasedControl,
    physicalRamseyProposedMeasurementClaimedPerformedControl,
    physicalRamseyDriveFreeAccessReadout, physicalRamseyPulseReadout,
    physicalRabiWeakTransitionReadout]

theorem spectroscopy_source_overclaims_remain_epistemically_unestablished :
    ¬physicalSpectroscopyEstablishment.establishedAt
        .oscillatingFieldDeterminesMomentSign
          .rabiMillmanKuschZacharias1939 ∧
      ¬physicalSpectroscopyEstablishment.establishedAt
          .oneMoleculeDeterminesIsotopeAssignment
            .rabiMillmanKuschZacharias1939 ∧
        ¬physicalSpectroscopyEstablishment.establishedAt
            .displayedTableDigitsMultiplyExactly
              .rabiMillmanKuschZacharias1939 ∧
          ¬physicalSpectroscopyEstablishment.establishedAt
              .absoluteMagneticCalibrationIsPerfect
                .rabiMillmanKuschZacharias1939 ∧
            ¬physicalSpectroscopyEstablishment.establishedAt
                .singleVelocityDeterminesBeamAverage .ramsey1950 ∧
              ¬physicalSpectroscopyEstablishment.establishedAt
                  .intermediateCurveIsCalculatedNotInterpolated .ramsey1950 ∧
                ¬physicalSpectroscopyEstablishment.establishedAt
                    .longitudinalImmunityRemovesTransverseUniformity
                      .ramsey1950 ∧
                  ¬physicalSpectroscopyEstablishment.establishedAt
                      .comparativePointSixEqualsPointSixFourCoefficient
                        .ramsey1950 ∧
                    ¬physicalSpectroscopyEstablishment.establishedAt
                        .proposedApplicationIsAlreadyPerformed .ramsey1950 ∧
                      ¬physicalSpectroscopyEstablishment.establishedAt
                          .operationalAccessDeterminesObserverIndependentOntology
                            .ramsey1950 ∧
                        physicalSpectroscopyPossibility.TentativeAt
                            physicalSpectroscopyEstablishment
                              .rabiHyperfineMomentDiscrepancyExplanation
                                .rabiMillmanKuschZacharias1939 ∧
                          physicalSpectroscopyPossibility.TentativeAt
                            physicalSpectroscopyEstablishment
                              .ramseyProposedShieldedRegionMeasurement
                                .ramsey1950 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalSpectroscopyPossibility, physicalSpectroscopyEstablishment]

theorem
    spectroscopy_sources_distinguish_rabi_larmor_gradient_moments_ramsey_interference_velocity_width_and_scope :
    PhysicalRabiWeakOscillatingTransitionAt physicalRabiWeakTransitionReadout ∧
      PhysicalRabiGradientRefocusingAt physicalRabiGradientReadout ∧
        PhysicalRabiCrossMoleculeMomentMagnitudeAt physicalRabiMomentReadout ∧
          physicalRabiMomentReadout.displayedLithiumSevenGFactorValue *
              physicalRabiMomentReadout.lithiumSevenSpinValue ≠
                physicalRabiMomentReadout.displayedLithiumSevenMomentValue ∧
            PhysicalRabiCalibrationQualifiedPrecisionAt
                physicalRabiPrecisionReadout ∧
              PhysicalRamseySeparatedPulseInterferenceAt
                  physicalRamseyPulseReadout ∧
                PhysicalRamseyVelocityAveragedFringeAt
                    physicalRamseyVelocityAverageReadout ∧
                  PhysicalRamseyPulseAreasAndWidthScalesAt
                      physicalRamseyWidthReadout ∧
                    PhysicalRamseyDriveFreeIntermediateAccessAt
                        physicalRamseyDriveFreeAccessReadout ∧
                      ¬physicalSpectroscopyEstablishment.establishedAt
                          .oscillatingFieldDeterminesMomentSign
                            .rabiMillmanKuschZacharias1939 ∧
                        physicalSpectroscopyPossibility.TentativeAt
                          physicalSpectroscopyEstablishment
                            .ramseyProposedShieldedRegionMeasurement
                              .ramsey1950 := by
  exact
    ⟨physical_rabi_larmor_weak_field_transition_and_sign_scope_are_nonvacuous.1,
      physical_rabi_gradient_refocusing_produces_a_detector_minimum.1,
      physical_rabi_li7_moment_distinguishes_exact_value_and_printed_digits.1,
      physical_rabi_li7_moment_distinguishes_exact_value_and_printed_digits.2.2.2,
      physical_rabi_absolute_calibration_and_hyperfine_explanation_are_qualified.1,
      physical_ramsey_pulse_free_pulse_interference_is_nonvacuous.1,
      physical_ramsey_velocity_distribution_and_interpolated_interval_are_distinct.1,
      physical_ramsey_pulse_areas_and_three_printed_width_scales_are_nonvacuous.1,
      physical_ramsey_drive_free_mean_access_is_not_a_performed_application.1,
      spectroscopy_source_overclaims_remain_epistemically_unestablished.1,
      spectroscopy_source_overclaims_remain_epistemically_unestablished.2.2.2.2.2.2.2.2.2.2.2⟩

end

end Countermodels

end ResonantTransitionSpectroscopyContext

end PhysicsLogic.Framework
