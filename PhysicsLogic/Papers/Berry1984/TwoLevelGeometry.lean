import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Berry's Canonical Two-Level Geometry

Source: Berry (1984), journal pp. 46-50, equations (2), (6), and (10)-(19).
The archived author scan supplies the canonical linear Hamiltonian. This
module reconstructs its Hermitian spectral projectors and actual parameter
derivatives, then evaluates the two-level spectral curvature formula.

The real circuit uses X=sin(2a), Y=0, Z=cos(2a), with a from zero to pi.
Its normalized eigenvector has zero local connection but changes sign;
a periodic complex eigenframe represents the same ray and has phase -1.
This is a checked canonical circuit, not a claim that a globally smooth
single-valued eigenvector exists on all of punctured parameter space.

The general-system two-level approximation, physical adiabatic evolution,
and arbitrary-surface integration remain separate paper inputs. No physical
adiabaticity or global topological theorem follows just from this calculation.
-/

set_option autoImplicit false
namespace PhysicsLogic.Papers.Berry1984.TwoLevelGeometry
noncomputable section

abbrev Operator := Matrix (Fin 2) (Fin 2) Complex
abbrev State := Fin 2 -> Complex

structure Parameters where
  x : Real
  y : Real
  z : Real

def radius (p : Parameters) : Real := Real.sqrt (p.x ^ 2 + p.y ^ 2 + p.z ^ 2)

def Regular (p : Parameters) : Prop := 0 < radius p

def hamiltonian (p : Parameters) : Operator :=
  !![(p.z : Complex) / 2, ((p.x : Complex) - Complex.I * (p.y : Complex)) / 2;
    ((p.x : Complex) + Complex.I * (p.y : Complex)) / 2, -(p.z : Complex) / 2]

theorem radius_squared (p : Parameters) :
    radius p ^ 2 = p.x ^ 2 + p.y ^ 2 + p.z ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem hamiltonian_is_hermitian (p : Parameters) : (hamiltonian p).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hamiltonian, sub_eq_add_neg]

theorem hamiltonian_squared (p : Parameters) :
    hamiltonian p * hamiltonian p = (((radius p : Complex) ^ 2) / 4) • (1 : Operator) := by
  have squared := radius_squared p
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [hamiltonian, Matrix.mul_apply, Fin.sum_univ_two, pow_two,
      Complex.mul_re, Complex.mul_im] <;>
    nlinarith

def upperProjector (p : Parameters) : Operator :=
  (1 / 2 : Complex) • (1 : Operator) + (radius p : Complex)⁻¹ • hamiltonian p

def lowerProjector (p : Parameters) : Operator := 1 - upperProjector p

theorem upper_projector_trace (p : Parameters) : (upperProjector p).trace = 1 := by
  simp [upperProjector, Matrix.trace, Fin.sum_univ_two, hamiltonian]
  ring

theorem upper_projector_idempotent (p : Parameters) (regular : Regular p) :
    upperProjector p * upperProjector p = upperProjector p := by
  have nonzero : radius p ≠ 0 := ne_of_gt regular
  have squared := radius_squared p
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [upperProjector, hamiltonian, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;>
    field_simp [nonzero] <;> nlinarith

theorem upper_projector_selects_eigenvalue (p : Parameters) (regular : Regular p) :
    hamiltonian p * upperProjector p = ((radius p : Complex) / 2) • upperProjector p := by
  have nonzero : radius p ≠ 0 := ne_of_gt regular
  have squared := radius_squared p
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [upperProjector, hamiltonian, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;>
    field_simp [nonzero] <;> nlinarith

theorem upper_projector_is_hermitian (p : Parameters) : (upperProjector p).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upperProjector, hamiltonian, sub_eq_add_neg]

theorem upper_projector_nonzero (p : Parameters) : upperProjector p ≠ 0 := by
  intro zero
  have trace := upper_projector_trace p
  rw [zero, Matrix.trace_zero] at trace
  exact zero_ne_one trace

theorem lower_projector_is_hermitian (p : Parameters) : (lowerProjector p).IsHermitian :=
  Matrix.isHermitian_one.sub (upper_projector_is_hermitian p)

theorem lower_projector_idempotent (p : Parameters) (regular : Regular p) :
    lowerProjector p * lowerProjector p = lowerProjector p := by
  simp [lowerProjector, sub_mul, mul_sub, upper_projector_idempotent p regular]

theorem projector_orthogonality (p : Parameters) (regular : Regular p) :
    upperProjector p * lowerProjector p = 0 := by
  simp [lowerProjector, mul_sub, upper_projector_idempotent p regular]

theorem projector_completeness (p : Parameters) : upperProjector p + lowerProjector p = 1 := by
  simp [lowerProjector]

theorem lower_projector_trace (p : Parameters) : (lowerProjector p).trace = 1 := by
  simp [lowerProjector, Matrix.trace_sub, Matrix.trace_one, upper_projector_trace]
  ring

theorem lower_projector_nonzero (p : Parameters) : lowerProjector p ≠ 0 := by
  intro zero
  have trace := lower_projector_trace p
  rw [zero, Matrix.trace_zero] at trace
  exact zero_ne_one trace

def coordinate (p : Parameters) : Fin 3 -> Real := ![p.x, p.y, p.z]

def coordinateCurve (p : Parameters) (axis : Fin 3) (value : Real) : Parameters :=
  ![Parameters.mk value p.y p.z, Parameters.mk p.x value p.z,
    Parameters.mk p.x p.y value] axis

def halfPauli : Fin 3 -> Operator :=
  ![!![0, 1 / 2; 1 / 2, 0],
    !![0, -Complex.I / 2; Complex.I / 2, 0],
    !![1 / 2, 0; 0, -1 / 2]]

def hamiltonianDerivative (p : Parameters) (axis : Fin 3) : Operator :=
  fun i j => deriv (fun value => hamiltonian (coordinateCurve p axis value) i j)
    (coordinate p axis)

theorem hamiltonian_entry_has_actual_derivative (p : Parameters) (axis : Fin 3) (i j : Fin 2) :
    HasDerivAt (fun value => hamiltonian (coordinateCurve p axis value) i j)
      (halfPauli axis i j) (coordinate p axis) := by
  have coeDerivative (value : Real) : HasDerivAt (fun t : Real => (t : Complex)) 1 value := by
    simpa using (hasDerivAt_id value).ofReal_comp
  fin_cases axis
  · fin_cases i <;> fin_cases j <;> dsimp [hamiltonian, coordinateCurve, coordinate, halfPauli]
    · exact hasDerivAt_const _ _
    · simpa using ((coeDerivative p.x).sub_const (Complex.I * (p.y : Complex))).div_const 2
    · simpa using ((coeDerivative p.x).add_const (Complex.I * (p.y : Complex))).div_const 2
    · exact hasDerivAt_const _ _
  · fin_cases i <;> fin_cases j <;> dsimp [hamiltonian, coordinateCurve, coordinate, halfPauli]
    · exact hasDerivAt_const _ _
    · simpa using (((coeDerivative p.y).const_mul Complex.I).const_sub (p.x : Complex)).div_const 2
    · simpa using (((coeDerivative p.y).const_mul Complex.I).const_add (p.x : Complex)).div_const 2
    · exact hasDerivAt_const _ _
  · fin_cases i <;> fin_cases j <;> dsimp [hamiltonian, coordinateCurve, coordinate, halfPauli]
    · simpa using (coeDerivative p.z).div_const 2
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · simpa using (coeDerivative p.z).neg.div_const 2

theorem hamiltonian_derivative_is_half_pauli (p : Parameters) (axis : Fin 3) :
    hamiltonianDerivative p axis = halfPauli axis := by
  ext i j
  exact (hamiltonian_entry_has_actual_derivative p axis i j).deriv

def spectralNumerator (p : Parameters) (i j : Fin 3) : Complex :=
  (upperProjector p * hamiltonianDerivative p i * lowerProjector p * hamiltonianDerivative p j).trace -
    (upperProjector p * hamiltonianDerivative p j * lowerProjector p * hamiltonianDerivative p i).trace

def spectralCurvatureComponent (p : Parameters) (i j : Fin 3) : Real :=
  (spectralNumerator p i j).im / radius p ^ 2

def spectralCurvature (p : Parameters) : Fin 3 -> Real :=
  ![spectralCurvatureComponent p 1 2, spectralCurvatureComponent p 2 0,
    spectralCurvatureComponent p 0 1]

def lowerSpectralNumerator (p : Parameters) (i j : Fin 3) : Complex :=
  (lowerProjector p * hamiltonianDerivative p i * upperProjector p * hamiltonianDerivative p j).trace -
    (lowerProjector p * hamiltonianDerivative p j * upperProjector p * hamiltonianDerivative p i).trace

theorem lower_spectral_numerator_is_opposite (p : Parameters) (i j : Fin 3) :
    lowerSpectralNumerator p i j = -spectralNumerator p i j := by
  have first := Matrix.trace_mul_comm (lowerProjector p * hamiltonianDerivative p i)
    (upperProjector p * hamiltonianDerivative p j)
  have second := Matrix.trace_mul_comm (lowerProjector p * hamiltonianDerivative p j)
    (upperProjector p * hamiltonianDerivative p i)
  simp only [Matrix.mul_assoc] at first second
  simp only [lowerSpectralNumerator, spectralNumerator, Matrix.mul_assoc]
  rw [first, second]
  ring

theorem spectral_numerator_equals_commutator (p : Parameters) (i j : Fin 3) :
    spectralNumerator p i j =
      (upperProjector p *
        (hamiltonianDerivative p i * hamiltonianDerivative p j -
          hamiltonianDerivative p j * hamiltonianDerivative p i)).trace := by
  have cyclic := Matrix.trace_mul_comm (upperProjector p * hamiltonianDerivative p i)
    (upperProjector p * hamiltonianDerivative p j)
  simp only [Matrix.mul_assoc] at cyclic
  simp only [spectralNumerator, lowerProjector, mul_sub, sub_mul, mul_one,
    Matrix.trace_sub, Matrix.mul_assoc]
  rw [cyclic]
  ring

theorem the_actual_spectral_curvature_is_the_half_monopole (p : Parameters) (regular : Regular p) :
    ∀ axis, spectralCurvature p axis = coordinate p axis / (2 * radius p ^ 3) := by
  have nonzero : radius p ≠ 0 := ne_of_gt regular
  intro axis
  fin_cases axis <;>
    simp only [spectralCurvature, spectralCurvatureComponent, spectral_numerator_equals_commutator,
      hamiltonian_derivative_is_half_pauli] <;>
    simp [halfPauli, upperProjector, hamiltonian, coordinate, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;>
    field_simp [nonzero] <;> ring

def realCircuit (angle : Real) : Parameters :=
  ⟨Real.sin (2 * angle), 0, Real.cos (2 * angle)⟩

def realEigenframe (angle : Real) : State :=
  ![(Real.cos angle : Complex), (Real.sin angle : Complex)]

def phaseGauge (angle : Real) : Complex :=
  (Real.cos angle : Complex) + Complex.I * (Real.sin angle : Complex)

def periodicEigenframe (angle : Real) : State := phaseGauge angle • realEigenframe angle

def overlap (left right : State) : Complex :=
  star (left 0) * right 0 + star (left 1) * right 1

def rayProjector (state : State) : Operator := fun i j => state i * star (state j)

def connection (frame : Real -> State) (angle : Real) : Complex :=
  Complex.I * overlap (frame angle) (fun i => deriv (fun t => frame t i) angle)

def ClosedEigenframe (frame : Real -> State) : Prop := frame Real.pi = frame 0

def closedFrameIntegralPhase (frame : Real -> State) : Complex :=
  Complex.exp ((∫ angle in (0 : Real)..Real.pi, connection frame angle) * Complex.I)

theorem real_circuit_radius (angle : Real) : radius (realCircuit angle) = 1 := by
  simp [radius, realCircuit, Real.sin_sq_add_cos_sq]

theorem real_circuit_is_closed : realCircuit Real.pi = realCircuit 0 := by
  simp [realCircuit]

theorem real_eigenframe_normalized (angle : Real) : overlap (realEigenframe angle) (realEigenframe angle) = 1 := by
  apply Complex.ext <;>
    simp [overlap, realEigenframe, Complex.mul_re, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  nlinarith [Real.sin_sq_add_cos_sq angle]

theorem real_eigenframe_is_an_actual_eigenstate (angle : Real) :
    (hamiltonian (realCircuit angle)).mulVec (realEigenframe angle) =
      (1 / 2 : Complex) • realEigenframe angle := by
  ext i
  fin_cases i <;> apply Complex.ext <;>
    simp [hamiltonian, realCircuit, realEigenframe, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Real.sin_two_mul, Real.cos_two_mul, pow_two,
      Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · linear_combination Real.cos angle * Real.sin_sq_add_cos_sq angle
  · ring

theorem real_eigenframe_endpoint_sign : realEigenframe Real.pi = -realEigenframe 0 := by
  ext i
  fin_cases i <;> simp [realEigenframe]

theorem real_eigenframe_is_not_closed : ¬ ClosedEigenframe realEigenframe := by
  intro closed
  have first := congrFun closed 0
  norm_num [realEigenframe] at first

theorem the_eigenray_returns : rayProjector (realEigenframe Real.pi) = rayProjector (realEigenframe 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rayProjector, realEigenframe]

theorem periodic_eigenframe_is_closed : ClosedEigenframe periodicEigenframe := by
  ext i
  fin_cases i <;> simp [periodicEigenframe, phaseGauge, realEigenframe]

theorem phase_gauge_is_unit (angle : Real) : star (phaseGauge angle) * phaseGauge angle = 1 := by
  apply Complex.ext <;> simp [phaseGauge, Complex.mul_re, Complex.mul_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · nlinarith [Real.sin_sq_add_cos_sq angle]
  · ring

theorem the_periodic_frame_represents_the_same_ray (angle : Real) :
    rayProjector (periodicEigenframe angle) = rayProjector (realEigenframe angle) := by
  ext i j
  simp only [rayProjector, periodicEigenframe, Pi.smul_apply, smul_eq_mul, star_mul]
  calc
    _ = (star (phaseGauge angle) * phaseGauge angle) *
        (realEigenframe angle i * star (realEigenframe angle j)) := by ring
    _ = _ := by rw [phase_gauge_is_unit]; simp

theorem periodic_eigenframe_normalized (angle : Real) :
    overlap (periodicEigenframe angle) (periodicEigenframe angle) = 1 := by
  calc
    _ = (star (phaseGauge angle) * phaseGauge angle) *
        overlap (realEigenframe angle) (realEigenframe angle) := by
      simp only [overlap, periodicEigenframe, Pi.smul_apply, smul_eq_mul, star_mul]
      ring
    _ = 1 := by rw [phase_gauge_is_unit, real_eigenframe_normalized]; simp

theorem periodic_eigenframe_is_an_actual_eigenstate (angle : Real) :
    (hamiltonian (realCircuit angle)).mulVec (periodicEigenframe angle) =
      (1 / 2 : Complex) • periodicEigenframe angle := by
  simp only [periodicEigenframe, Matrix.mulVec_smul, real_eigenframe_is_an_actual_eigenstate,
    smul_smul]
  congr 1
  ring

theorem real_eigenframe_has_derivative (angle : Real) (i : Fin 2) :
    HasDerivAt (fun t => realEigenframe t i)
      (![(-(Real.sin angle) : Complex), (Real.cos angle : Complex)] i) angle := by
  fin_cases i
  · simpa [realEigenframe] using (Real.hasDerivAt_cos angle).ofReal_comp
  · simpa [realEigenframe] using (Real.hasDerivAt_sin angle).ofReal_comp

theorem real_eigenframe_connection_zero (angle : Real) : connection realEigenframe angle = 0 := by
  simp only [connection, overlap, (real_eigenframe_has_derivative angle 0).deriv,
    (real_eigenframe_has_derivative angle 1).deriv]
  apply Complex.ext <;>
    simp [realEigenframe, Complex.mul_re, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring

theorem phase_gauge_has_derivative (angle : Real) :
    HasDerivAt phaseGauge (Complex.I * phaseGauge angle) angle := by
  convert (Real.hasDerivAt_cos angle).ofReal_comp.add
    ((Real.hasDerivAt_sin angle).ofReal_comp.const_mul Complex.I) using 1
  simp [phaseGauge]
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

theorem periodic_eigenframe_has_derivative (angle : Real) (i : Fin 2) :
    HasDerivAt (fun t => periodicEigenframe t i)
      (Complex.I * phaseGauge angle * realEigenframe angle i +
        phaseGauge angle * ![(-(Real.sin angle) : Complex), (Real.cos angle : Complex)] i) angle := by
  exact (phase_gauge_has_derivative angle).mul (real_eigenframe_has_derivative angle i)

theorem periodic_eigenframe_connection (angle : Real) : connection periodicEigenframe angle = -1 := by
  simp only [connection, overlap, (periodic_eigenframe_has_derivative angle 0).deriv,
    (periodic_eigenframe_has_derivative angle 1).deriv]
  apply Complex.ext <;>
    simp [periodicEigenframe, phaseGauge, realEigenframe, Complex.mul_re, Complex.mul_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · nlinarith [congrArg (fun value : Real => value ^ 2) (Real.sin_sq_add_cos_sq angle)]
  · ring

theorem the_periodic_frame_has_minus_one_geometrical_phase :
    closedFrameIntegralPhase periodicEigenframe = -1 := by
  simp only [closedFrameIntegralPhase, periodic_eigenframe_connection, intervalIntegral.integral_const,
    sub_zero]
  have scalar : Real.pi • (-1 : Complex) = -(Real.pi : Complex) := by
    rw [Complex.real_smul]
    ring
  change Complex.exp ((Real.pi • (-1 : Complex)) * Complex.I) = -1
  rw [scalar, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem lower_projector_selects_eigenvalue (p : Parameters) (regular : Regular p) :
    hamiltonian p * lowerProjector p = (-(radius p : Complex) / 2) • lowerProjector p := by
  have nonzero : radius p ≠ 0 := ne_of_gt regular
  have squared := radius_squared p
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [lowerProjector, upperProjector, hamiltonian, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;>
    field_simp [nonzero] <;> nlinarith

def SpectralGeometry (p : Parameters) : Prop :=
  Regular p /\ (hamiltonian p).IsHermitian /\
    (upperProjector p).IsHermitian /\ (lowerProjector p).IsHermitian /\
    upperProjector p * upperProjector p = upperProjector p /\
    lowerProjector p * lowerProjector p = lowerProjector p /\
    upperProjector p * lowerProjector p = 0 /\
    upperProjector p + lowerProjector p = 1 /\
    (upperProjector p).trace = 1 /\ (lowerProjector p).trace = 1 /\
    upperProjector p ≠ 0 /\ lowerProjector p ≠ 0 /\
    hamiltonian p * upperProjector p = ((radius p : Complex) / 2) • upperProjector p /\
    hamiltonian p * lowerProjector p = (-(radius p : Complex) / 2) • lowerProjector p /\
    (∀ axis, spectralCurvature p axis = coordinate p axis / (2 * radius p ^ 3))

theorem regular_parameters_realize_actual_spectral_geometry (p : Parameters) (regular : Regular p) :
    SpectralGeometry p :=
  ⟨regular, hamiltonian_is_hermitian p, upper_projector_is_hermitian p,
    lower_projector_is_hermitian p, upper_projector_idempotent p regular,
    lower_projector_idempotent p regular, projector_orthogonality p regular,
    projector_completeness p, upper_projector_trace p, lower_projector_trace p,
    upper_projector_nonzero p, lower_projector_nonzero p,
    upper_projector_selects_eigenvalue p regular, lower_projector_selects_eigenvalue p regular,
    the_actual_spectral_curvature_is_the_half_monopole p regular⟩

def CanonicalRealCircuitGeometry : Prop :=
  realCircuit Real.pi = realCircuit 0 /\
    (∀ angle, Regular (realCircuit angle)) /\
    (∀ angle, overlap (realEigenframe angle) (realEigenframe angle) = 1) /\
    (∀ angle, (hamiltonian (realCircuit angle)).mulVec (realEigenframe angle) =
      (1 / 2 : Complex) • realEigenframe angle) /\
    (∀ angle, connection realEigenframe angle = 0) /\
    realEigenframe Real.pi = -realEigenframe 0 /\
    rayProjector (realEigenframe Real.pi) = rayProjector (realEigenframe 0) /\
    ClosedEigenframe periodicEigenframe /\
    (∀ angle, overlap (periodicEigenframe angle) (periodicEigenframe angle) = 1) /\
    (∀ angle, (hamiltonian (realCircuit angle)).mulVec (periodicEigenframe angle) =
      (1 / 2 : Complex) • periodicEigenframe angle) /\
    (∀ angle, rayProjector (periodicEigenframe angle) = rayProjector (realEigenframe angle)) /\
    (∀ angle, connection periodicEigenframe angle = -1) /\
    closedFrameIntegralPhase periodicEigenframe = -1

theorem the_canonical_real_circuit_realizes_the_source_sign_change : CanonicalRealCircuitGeometry := by
  refine ⟨real_circuit_is_closed, ?_, real_eigenframe_normalized,
    real_eigenframe_is_an_actual_eigenstate, real_eigenframe_connection_zero,
    real_eigenframe_endpoint_sign, the_eigenray_returns, periodic_eigenframe_is_closed,
    periodic_eigenframe_normalized, periodic_eigenframe_is_an_actual_eigenstate,
    the_periodic_frame_represents_the_same_ray, periodic_eigenframe_connection,
    the_periodic_frame_has_minus_one_geometrical_phase⟩
  intro angle
  rw [Regular, real_circuit_radius]
  norm_num

/-- Spectral readouts retain the actual energy gap before it is identified with R. -/
def upperCurvatureAtGap (p : Parameters) (gap : Real) : Fin 3 -> Real :=
  ![(spectralNumerator p 1 2).im / gap ^ 2,
    (spectralNumerator p 2 0).im / gap ^ 2,
    (spectralNumerator p 0 1).im / gap ^ 2]

def lowerCurvatureAtGap (p : Parameters) (gap : Real) : Fin 3 -> Real :=
  ![(lowerSpectralNumerator p 1 2).im / gap ^ 2,
    (lowerSpectralNumerator p 2 0).im / gap ^ 2,
    (lowerSpectralNumerator p 0 1).im / gap ^ 2]

theorem upper_curvature_at_radius_is_spectral_curvature (p : Parameters) :
    upperCurvatureAtGap p (radius p) = spectralCurvature p := rfl

theorem lower_curvature_at_gap_is_opposite (p : Parameters) (gap : Real) :
    lowerCurvatureAtGap p gap = -upperCurvatureAtGap p gap := by
  ext axis
  fin_cases axis <;>
    simp [lowerCurvatureAtGap, upperCurvatureAtGap, lower_spectral_numerator_is_opposite, neg_div]

theorem the_upper_eigenvalue_equation_identifies_the_energy
    (p : Parameters) (regular : Regular p) (energy : Real)
    (equation : hamiltonian p * upperProjector p = (energy : Complex) • upperProjector p) :
    energy = radius p / 2 := by
  have equality := congrArg Matrix.trace
    (equation.symm.trans (upper_projector_selects_eigenvalue p regular))
  simp only [Matrix.trace_smul, upper_projector_trace, smul_eq_mul, mul_one] at equality
  exact_mod_cast equality

theorem the_lower_eigenvalue_equation_identifies_the_energy
    (p : Parameters) (regular : Regular p) (energy : Real)
    (equation : hamiltonian p * lowerProjector p = (energy : Complex) • lowerProjector p) :
    energy = -(radius p / 2) := by
  have equality := congrArg Matrix.trace
    (equation.symm.trans (lower_projector_selects_eigenvalue p regular))
  simp only [Matrix.trace_smul, lower_projector_trace, smul_eq_mul, mul_one] at equality
  rw [← neg_div]
  exact_mod_cast equality

theorem regular_parameters_have_a_nonzero_coordinate
    (p : Parameters) (regular : Regular p) : ∃ axis, coordinate p axis ≠ 0 := by
  by_contra! zero
  have hx := zero 0
  have hy := zero 1
  have hz := zero 2
  change p.x = 0 at hx
  change p.y = 0 at hy
  change p.z = 0 at hz
  have zeroRadius : radius p = 0 := by simp [radius, hx, hy, hz]
  exact (ne_of_gt regular) zeroRadius

theorem the_spectral_vector_identifies_its_radial_coefficient
    (p : Parameters) (regular : Regular p) (coefficient : Real)
    (readout : ∀ axis, coefficient * coordinate p axis = spectralCurvature p axis) :
    coefficient = 1 / (2 * radius p ^ 3) := by
  obtain ⟨axis, nonzero⟩ := regular_parameters_have_a_nonzero_coordinate p regular
  apply mul_right_cancel₀ nonzero
  calc
    coefficient * coordinate p axis = spectralCurvature p axis := readout axis
    _ = (1 / (2 * radius p ^ 3)) * coordinate p axis := by
      rw [the_actual_spectral_curvature_is_the_half_monopole p regular axis]
      ring

namespace Countermodels

def ClosedHamiltonianWithReturnedEigenray : Prop :=
  hamiltonian (realCircuit Real.pi) = hamiltonian (realCircuit 0) /\
    (∀ angle, overlap (realEigenframe angle) (realEigenframe angle) = 1) /\
    (∀ angle, (hamiltonian (realCircuit angle)).mulVec (realEigenframe angle) =
      (1 / 2 : Complex) • realEigenframe angle) /\
    rayProjector (realEigenframe Real.pi) = rayProjector (realEigenframe 0)

theorem closed_hamiltonian_and_returned_ray_do_not_return_the_real_eigenvector :
    ClosedHamiltonianWithReturnedEigenray /\ ¬ ClosedEigenframe realEigenframe := by
  refine ⟨⟨?_, real_eigenframe_normalized, real_eigenframe_is_an_actual_eigenstate,
    the_eigenray_returns⟩, real_eigenframe_is_not_closed⟩
  rw [real_circuit_is_closed]

def ZeroLocalConnectionWithPeriodicGauge : Prop :=
  (∀ angle, connection realEigenframe angle = 0) /\
    ClosedEigenframe periodicEigenframe /\
    (∀ angle, rayProjector (periodicEigenframe angle) = rayProjector (realEigenframe angle))

theorem zero_nonperiodic_connection_does_not_give_a_trivial_closed_frame_phase :
    ZeroLocalConnectionWithPeriodicGauge /\ ¬ closedFrameIntegralPhase periodicEigenframe = 1 := by
  refine ⟨⟨real_eigenframe_connection_zero, periodic_eigenframe_is_closed,
    the_periodic_frame_represents_the_same_ray⟩, ?_⟩
  rw [the_periodic_frame_has_minus_one_geometrical_phase]
  norm_num

def degeneracy : Parameters := ⟨0, 0, 0⟩

def TraceOneAtDegeneracy : Prop :=
  hamiltonian degeneracy = 0 /\ radius degeneracy = 0 /\ (upperProjector degeneracy).trace = 1

theorem a_trace_one_matrix_at_degeneracy_is_not_a_spectral_projector :
    TraceOneAtDegeneracy /\ ¬ upperProjector degeneracy * upperProjector degeneracy = upperProjector degeneracy := by
  refine ⟨⟨?_, by simp [degeneracy, radius], upper_projector_trace _⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hamiltonian, degeneracy]
  · intro idempotent
    have entry := congrArg (fun operator : Operator => operator 0 0) idempotent
    norm_num [upperProjector, hamiltonian, degeneracy, radius,
      Matrix.mul_apply, Fin.sum_univ_two] at entry

end Countermodels

end
end PhysicsLogic.Papers.Berry1984.TwoLevelGeometry
