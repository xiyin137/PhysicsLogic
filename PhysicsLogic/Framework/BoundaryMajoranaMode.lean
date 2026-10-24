import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic

/-!
# Boundary Majorana Modes

Kitaev 2001, Oreg-Refael-von Oppen 2010, and Fu-Kane 2009 independently use
the same narrow physical inference.  A valid one-dimensional superconducting
or Bogoliubov-de Gennes description has two distinct gapped bulk phases
separated by a physical interface.  A paper-local bulk calculation identifies
the two phases.  A separate paper-local boundary calculation solves the
interface equation and yields a localized zero-energy self-conjugate mode.

The common inference does not require a lattice chain, semiconductor,
quantum-spin-Hall edge, spin-orbit coupling, superconducting or magnetic mass,
Zeeman field, Pfaffian, Majorana number, chemical potential, SSH reduction,
explicit wavefunction, Josephson response, braid operation, protected qubit,
or material realization. Separate source-valued witnesses below preserve the
distinct chain, nanowire, and helical-edge formulas without expanding that
neutral contract. Fu and Kane's use of the known SSH sign-changing-mass zero
mode remains an explicit imported paper-local calculation, and their
subsequent BdG particle-hole identification remains a separate bridge.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uSystem uHamiltonian uPhase uInterface uMode uRegime
  uTheory uWorld uDerivation

/-!
## Actual Finite Fermionic Operators

Kitaev's equations (1)-(3), Oreg's equation (6), and Fu-Kane's BdG
redundancy and equation (5) use creation/annihilation operators, not just a
named self-conjugacy predicate. The finite representation below supplies
their common algebra. A continuum field requires a separately justified
smearing or finite-mode representation; no point-field CAR is asserted.
-/

namespace FermionicModeAlgebra

noncomputable section

universe uOrbital uBasis

abbrev Operator (Basis : Type uBasis) := Matrix Basis Basis Complex

variable {Orbital : Type uOrbital} {Basis : Type uBasis}
variable [Fintype Basis] [DecidableEq Basis]

def anticommutator (a b : Operator Basis) : Operator Basis := a * b + b * a

def commutator (a b : Operator Basis) : Operator Basis := a * b - b * a

def SelfConjugateAt (a : Operator Basis) : Prop := star a = a

/-- Positive signed energy here means an energy-raising operator. -/
def EigenoperatorAt (hamiltonian mode : Operator Basis) (energy : Real) : Prop :=
  mode ≠ 0 ∧ commutator hamiltonian mode = (energy : Complex) • mode

structure Coefficients (Orbital : Type uOrbital) where
  annihilation : Orbital -> Complex
  creation : Orbital -> Complex

namespace Coefficients

def adjoint (coefficients : Coefficients Orbital) : Coefficients Orbital where
  annihilation := fun orbital => star (coefficients.creation orbital)
  creation := fun orbital => star (coefficients.annihilation orbital)

def SelfConjugateCoefficientsAt (coefficients : Coefficients Orbital) : Prop :=
  ∀ orbital, coefficients.creation orbital = star (coefficients.annihilation orbital)

def majorana (weight : Orbital -> Complex) : Coefficients Orbital where
  annihilation := weight
  creation := fun orbital => star (weight orbital)

theorem adjoint_coefficients_are_involutive (coefficients : Coefficients Orbital) :
    coefficients.adjoint.adjoint = coefficients := by
  cases coefficients
  simp [adjoint]

theorem majorana_coefficients_are_self_conjugate (weight : Orbital -> Complex) :
    (majorana weight).SelfConjugateCoefficientsAt := by
  intro orbital
  rfl

theorem conjugate_coefficients_are_fixed_by_adjoint
    (coefficients : Coefficients Orbital)
    (conjugate : coefficients.SelfConjugateCoefficientsAt) :
    coefficients.adjoint = coefficients := by
  cases coefficients with
  | mk annihilation creation =>
    change ∀ orbital, creation orbital = star (annihilation orbital) at conjugate
    simp only [adjoint, Coefficients.mk.injEq]
    exact ⟨funext fun orbital => by simp [conjugate orbital],
      funext fun orbital => (conjugate orbital).symm⟩

end Coefficients

/-- Raw finite-mode data; canonical anticommutation is an explicit premise. -/
structure Family (Orbital : Type uOrbital) (Basis : Type uBasis) where
  annihilation : Orbital -> Operator Basis

omit [DecidableEq Basis] in
theorem anticommutator_add_left (a b c : Operator Basis) :
    anticommutator (a + b) c = anticommutator a c + anticommutator b c := by
  simp only [anticommutator]
  noncomm_ring

omit [DecidableEq Basis] in
theorem anticommutator_add_right (a b c : Operator Basis) :
    anticommutator a (b + c) = anticommutator a b + anticommutator a c := by
  simp only [anticommutator]
  noncomm_ring

omit [DecidableEq Basis] in
theorem anticommutator_smul_left (z : Complex) (a b : Operator Basis) :
    anticommutator (z • a) b = z • anticommutator a b := by
  simp only [anticommutator, Matrix.smul_mul, Matrix.mul_smul]
  ext first second
  change z * (a * b) first second + z * (b * a) first second =
    z * ((a * b) first second + (b * a) first second)
  ring

omit [DecidableEq Basis] in
theorem anticommutator_smul_right (z : Complex) (a b : Operator Basis) :
    anticommutator a (z • b) = z • anticommutator a b := by
  simp only [anticommutator, Matrix.smul_mul, Matrix.mul_smul]
  ext first second
  change z * (a * b) first second + z * (b * a) first second =
    z * ((a * b) first second + (b * a) first second)
  ring

omit [DecidableEq Basis] in
theorem anticommutator_sum_left [Fintype Orbital]
    (a : Orbital -> Operator Basis) (b : Operator Basis) :
    anticommutator (∑ orbital, a orbital) b =
      ∑ orbital, anticommutator (a orbital) b := by
  simp [anticommutator, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]

omit [DecidableEq Basis] in
theorem anticommutator_sum_right [Fintype Orbital]
    (a : Operator Basis) (b : Orbital -> Operator Basis) :
    anticommutator a (∑ orbital, b orbital) =
      ∑ orbital, anticommutator a (b orbital) := by
  simp [anticommutator, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]

omit [Fintype Basis] in
theorem scalar_identity_is_injective [Nonempty Basis] :
    Function.Injective (fun z : Complex => z • (1 : Operator Basis)) := by
  intro z w equality
  let basis : Basis := Classical.choice inferInstance
  have diagonal := congrArg (fun matrix : Operator Basis => matrix basis basis) equality
  simpa using diagonal

namespace Family

variable [Fintype Orbital] [DecidableEq Orbital]

def CARAt (family : Family Orbital Basis) : Prop :=
  ∀ first second,
    anticommutator (family.annihilation first) (family.annihilation second) = 0 ∧
      anticommutator (family.annihilation first) (star (family.annihilation second)) =
        if first = second then 1 else 0

def linearOperator (family : Family Orbital Basis)
    (coefficients : Coefficients Orbital) : Operator Basis :=
  ∑ orbital, (coefficients.annihilation orbital • family.annihilation orbital +
    coefficients.creation orbital • star (family.annihilation orbital))

def NonvacuousLinearMajoranaAt (family : Family Orbital Basis)
    (coefficients : Coefficients Orbital) : Prop :=
  family.CARAt ∧ coefficients.SelfConjugateCoefficientsAt ∧
    (∃ orbital, coefficients.annihilation orbital ≠ 0) ∧
      family.linearOperator coefficients ≠ 0 ∧
        SelfConjugateAt (family.linearOperator coefficients)

omit [Fintype Basis] [DecidableEq Basis] [DecidableEq Orbital] in
theorem adjoint_of_the_actual_linear_operator
    (family : Family Orbital Basis) (coefficients : Coefficients Orbital) :
    star (family.linearOperator coefficients) =
      family.linearOperator coefficients.adjoint := by
  simp [linearOperator, Coefficients.adjoint, star_sum, add_comm]

omit [Fintype Basis] [DecidableEq Basis] [DecidableEq Orbital] in
theorem actual_conjugate_coefficients_give_self_conjugate_operator
    (family : Family Orbital Basis) (coefficients : Coefficients Orbital)
    (conjugate : coefficients.SelfConjugateCoefficientsAt) :
    SelfConjugateAt (family.linearOperator coefficients) := by
  rw [SelfConjugateAt, family.adjoint_of_the_actual_linear_operator,
    coefficients.conjugate_coefficients_are_fixed_by_adjoint conjugate]

omit [Fintype Orbital] in
theorem creation_operators_anticommute
    (family : Family Orbital Basis) (canonical : family.CARAt)
    (first second : Orbital) :
    anticommutator (star (family.annihilation first))
      (star (family.annihilation second)) = 0 := by
  have adjoint := congrArg star (canonical first second).1
  simpa [anticommutator, add_comm] using adjoint

omit [Fintype Orbital] in
theorem creation_annihilation_anticommutator
    (family : Family Orbital Basis) (canonical : family.CARAt)
    (first second : Orbital) :
    anticommutator (star (family.annihilation first))
      (family.annihilation second) = if first = second then 1 else 0 := by
  simpa [anticommutator, add_comm, eq_comm] using (canonical second first).2

theorem actual_operator_anticommutator_extracts_annihilation_coefficient
    (family : Family Orbital Basis) (canonical : family.CARAt)
    (coefficients : Coefficients Orbital) (orbital : Orbital) :
    anticommutator (family.linearOperator coefficients)
      (star (family.annihilation orbital)) =
        coefficients.annihilation orbital • (1 : Operator Basis) := by
  simp only [linearOperator, anticommutator_sum_left, anticommutator_add_left,
    anticommutator_smul_left]
  simp [fun first second => (canonical first second).2,
    family.creation_operators_anticommute canonical]

theorem actual_operator_anticommutator_extracts_creation_coefficient
    (family : Family Orbital Basis) (canonical : family.CARAt)
    (coefficients : Coefficients Orbital) (orbital : Orbital) :
    anticommutator (family.linearOperator coefficients)
      (family.annihilation orbital) =
        coefficients.creation orbital • (1 : Operator Basis) := by
  simp only [linearOperator, anticommutator_sum_left, anticommutator_add_left,
    anticommutator_smul_left]
  simp [fun first second => (canonical first second).1,
    family.creation_annihilation_anticommutator canonical]

theorem canonical_linear_operator_representation_is_injective [Nonempty Basis]
    (family : Family Orbital Basis) (canonical : family.CARAt) :
    Function.Injective family.linearOperator := by
  intro first second equality
  have ann : first.annihilation = second.annihilation := by
    funext orbital
    apply scalar_identity_is_injective (Basis := Basis)
    simpa only [family.actual_operator_anticommutator_extracts_annihilation_coefficient
      canonical] using congrArg
        (fun operator => anticommutator operator (star (family.annihilation orbital)))
        equality
  have cre : first.creation = second.creation := by
    funext orbital
    apply scalar_identity_is_injective (Basis := Basis)
    simpa only [family.actual_operator_anticommutator_extracts_creation_coefficient
      canonical] using congrArg
        (fun operator => anticommutator operator (family.annihilation orbital)) equality
  cases first
  cases second
  simp_all

theorem actual_self_conjugacy_iff_conjugate_coefficients [Nonempty Basis]
    (family : Family Orbital Basis) (canonical : family.CARAt)
    (coefficients : Coefficients Orbital) :
    SelfConjugateAt (family.linearOperator coefficients) ↔
      coefficients.SelfConjugateCoefficientsAt := by
  constructor
  · intro conjugate
    have fixed := family.canonical_linear_operator_representation_is_injective canonical
      ((family.adjoint_of_the_actual_linear_operator coefficients).symm.trans conjugate)
    intro orbital
    exact (congrArg (fun c : Coefficients Orbital => c.creation orbital) fixed).symm
  · exact family.actual_conjugate_coefficients_give_self_conjugate_operator coefficients

theorem nonzero_canonical_coefficient_gives_nonzero_operator [Nonempty Basis]
    (family : Family Orbital Basis) (canonical : family.CARAt)
    (coefficients : Coefficients Orbital)
    (nonzero : ∃ orbital, coefficients.annihilation orbital ≠ 0) :
    family.linearOperator coefficients ≠ 0 := by
  rintro zero
  obtain ⟨orbital, nonzero⟩ := nonzero
  have extracted := family.actual_operator_anticommutator_extracts_annihilation_coefficient
    canonical coefficients orbital
  rw [zero] at extracted
  have scalar : coefficients.annihilation orbital • (1 : Operator Basis) =
      (0 : Complex) • (1 : Operator Basis) := by
    simpa [anticommutator] using extracted.symm
  exact nonzero (scalar_identity_is_injective scalar)

theorem conjugate_nonzero_weights_realize_an_actual_majorana [Nonempty Basis]
    (family : Family Orbital Basis) (canonical : family.CARAt)
    (coefficients : Coefficients Orbital)
    (conjugate : coefficients.SelfConjugateCoefficientsAt)
    (nonzero : ∃ orbital, coefficients.annihilation orbital ≠ 0) :
    family.NonvacuousLinearMajoranaAt coefficients :=
  ⟨canonical, conjugate, nonzero,
    family.nonzero_canonical_coefficient_gives_nonzero_operator canonical coefficients nonzero,
    family.actual_conjugate_coefficients_give_self_conjugate_operator coefficients conjugate⟩

theorem anticommutator_of_actual_linear_modes
    (family : Family Orbital Basis) (canonical : family.CARAt)
    (first second : Coefficients Orbital) :
    anticommutator (family.linearOperator first) (family.linearOperator second) =
      (∑ orbital, (first.annihilation orbital * second.creation orbital +
        first.creation orbital * second.annihilation orbital)) • (1 : Operator Basis) := by
  conv_lhs => rw [linearOperator]
  simp only [anticommutator_sum_left, anticommutator_add_left,
    anticommutator_smul_left]
  have commute (a b : Operator Basis) : anticommutator a b = anticommutator b a := by
    simp [anticommutator, add_comm]
  simp_rw [commute (family.annihilation _), commute (star (family.annihilation _)),
    family.actual_operator_anticommutator_extracts_creation_coefficient canonical,
    family.actual_operator_anticommutator_extracts_annihilation_coefficient canonical,
    smul_smul, ← _root_.add_smul, ← Finset.sum_smul]
theorem actual_majorana_square_has_its_own_normalization
    (family : Family Orbital Basis) (canonical : family.CARAt)
    (weight : Orbital -> Complex) :
    family.linearOperator (Coefficients.majorana weight) *
        family.linearOperator (Coefficients.majorana weight) =
      ((∑ orbital, Complex.normSq (weight orbital) : Real) : Complex) •
        (1 : Operator Basis) := by
  have square := family.anticommutator_of_actual_linear_modes canonical
    (Coefficients.majorana weight) (Coefficients.majorana weight)
  have coefficients :
      (∑ orbital, ((Coefficients.majorana weight).annihilation orbital *
          (Coefficients.majorana weight).creation orbital +
        (Coefficients.majorana weight).creation orbital *
          (Coefficients.majorana weight).annihilation orbital)) =
      2 * ((∑ orbital, Complex.normSq (weight orbital) : Real) : Complex) := by
    simp only [Coefficients.majorana]
    simp_rw [Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_conj_mul_self]
    push_cast
    simp only [two_mul, Finset.sum_add_distrib]
  rw [coefficients] at square
  have twoSquare := square
  simp only [anticommutator, two_mul, _root_.add_smul] at twoSquare
  ext first second
  have entry := congrArg (fun matrix : Operator Basis => matrix first second) twoSquare
  simp only [Matrix.add_apply] at entry
  linear_combination (1 / 2 : Complex) * entry

end Family


/-- The usual single complex fermion, with its adjoint computed in the same algebra. -/
def CanonicalFermionAt (annihilation : Operator Basis) : Prop :=
  annihilation * annihilation = 0 ∧
    anticommutator annihilation (star annihilation) = 1

structure MajoranaPair (Basis : Type uBasis) where
  first : Operator Basis
  second : Operator Basis

namespace MajoranaPair

def CanonicalAt (pair : MajoranaPair Basis) : Prop :=
  SelfConjugateAt pair.first ∧ SelfConjugateAt pair.second ∧
    pair.first * pair.first = 1 ∧ pair.second * pair.second = 1 ∧
      anticommutator pair.first pair.second = 0

def NonvacuousCanonicalMajoranaPairAt (pair : MajoranaPair Basis) : Prop :=
  pair.CanonicalAt ∧ pair.first ≠ 0 ∧ pair.second ≠ 0

def ofFermion (annihilation : Operator Basis) : MajoranaPair Basis where
  first := annihilation + star annihilation
  second := (-Complex.I) • (annihilation - star annihilation)

def fermion (pair : MajoranaPair Basis) : Operator Basis :=
  (1 / 2 : Complex) • (pair.first + Complex.I • pair.second)

def parity (pair : MajoranaPair Basis) : Operator Basis :=
  (-Complex.I) • (pair.first * pair.second)

def effectiveHamiltonian (pair : MajoranaPair Basis) (splitting : Real) : Operator Basis :=
  (Complex.I * (splitting : Complex) / 2) • (pair.first * pair.second)

theorem canonical_fermion_gives_actual_majorana_pair
    (annihilation : Operator Basis) (canonical : CanonicalFermionAt annihilation) :
    (ofFermion annihilation).CanonicalAt := by
  have creationNilpotent : star annihilation * star annihilation = 0 := by
    simpa using congrArg star canonical.1
  have mixed : annihilation * star annihilation + star annihilation * annihilation = 1 :=
    canonical.2
  have sumSquare : (annihilation + star annihilation) *
      (annihilation + star annihilation) = 1 := by
    calc
      _ = annihilation * annihilation +
          (annihilation * star annihilation + star annihilation * annihilation) +
          star annihilation * star annihilation := by noncomm_ring
      _ = 1 := by rw [canonical.1, mixed, creationNilpotent]; simp
  have differenceSquare : (annihilation - star annihilation) *
      (annihilation - star annihilation) = -(1 : Operator Basis) := by
    calc
      _ = annihilation * annihilation -
          (annihilation * star annihilation + star annihilation * annihilation) +
          star annihilation * star annihilation := by noncomm_ring
      _ = -1 := by rw [canonical.1, mixed, creationNilpotent]; simp
  have mixedZero : anticommutator (annihilation + star annihilation)
      (annihilation - star annihilation) = 0 := by
    simp only [anticommutator]
    noncomm_ring [canonical.1, creationNilpotent]
  refine ⟨?_, ?_, sumSquare, ?_, ?_⟩
  · simp [SelfConjugateAt, ofFermion, add_comm]
  · change star ((-Complex.I) • (annihilation - star annihilation)) =
      (-Complex.I) • (annihilation - star annihilation)
    simp only [star_smul, star_sub, star_star, star_neg, Complex.star_def, Complex.conj_I,
      neg_neg]
    rw [show star annihilation - annihilation = -(annihilation - star annihilation) by abel]
    ext row column
    simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  · change ((-Complex.I) • (annihilation - star annihilation)) *
      ((-Complex.I) • (annihilation - star annihilation)) = 1
    simp [smul_smul, differenceSquare]
  · change anticommutator (annihilation + star annihilation)
      ((-Complex.I) • (annihilation - star annihilation)) = 0
    rw [anticommutator_smul_right, mixedZero, smul_zero]

theorem canonical_pair_is_nonvacuous [Nonempty Basis]
    (pair : MajoranaPair Basis) (canonical : pair.CanonicalAt) :
    pair.NonvacuousCanonicalMajoranaPairAt := by
  refine ⟨canonical, ?_, ?_⟩
  · intro zero
    have square := canonical.2.2.1
    rw [zero, zero_mul] at square
    exact zero_ne_one square
  · intro zero
    have square := canonical.2.2.2.1
    rw [zero, zero_mul] at square
    exact zero_ne_one square

theorem canonical_fermion_realizes_nonvacuous_majorana_pair [Nonempty Basis]
    (annihilation : Operator Basis) (canonical : CanonicalFermionAt annihilation) :
    (ofFermion annihilation).NonvacuousCanonicalMajoranaPairAt :=
  canonical_pair_is_nonvacuous _ (canonical_fermion_gives_actual_majorana_pair _ canonical)

omit [Fintype Basis] [DecidableEq Basis] in
theorem actual_pair_reconstructs_the_original_complex_fermion
    (annihilation : Operator Basis) :
    (ofFermion annihilation).fermion = annihilation := by
  simp only [fermion, ofFermion, smul_smul, smul_sub]
  ext row column
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  ring_nf
  simp
  ring

theorem canonical_pair_anticommutation_reverses_product
    (pair : MajoranaPair Basis) (canonical : pair.CanonicalAt) :
    pair.second * pair.first = -(pair.first * pair.second) := by
  have relation := canonical.2.2.2.2
  exact (eq_neg_iff_add_eq_zero).2 (by simpa [anticommutator, add_comm] using relation)

theorem actual_pair_parity_is_self_conjugate
    (pair : MajoranaPair Basis) (canonical : pair.CanonicalAt) :
    SelfConjugateAt pair.parity := by
  have first : star pair.first = pair.first := canonical.1
  have second : star pair.second = pair.second := canonical.2.1
  simp only [SelfConjugateAt, parity, star_smul, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg, star_mul, first, second]
  rw [pair.canonical_pair_anticommutation_reverses_product canonical]
  simp

theorem actual_pair_parity_squares_to_identity
    (pair : MajoranaPair Basis) (canonical : pair.CanonicalAt) :
    pair.parity * pair.parity = 1 := by
  have productSquare : (pair.first * pair.second) * (pair.first * pair.second) =
      -(1 : Operator Basis) := by
    calc
      _ = pair.first * (pair.second * pair.first) * pair.second := by noncomm_ring
      _ = -(pair.first * pair.first) * (pair.second * pair.second) := by
        rw [pair.canonical_pair_anticommutation_reverses_product canonical]
        noncomm_ring
      _ = -1 := by rw [canonical.2.2.1, canonical.2.2.2.1]; simp
  simp [parity, smul_smul, productSquare]

theorem actual_majorana_pair_has_odd_parity
    (pair : MajoranaPair Basis) (canonical : pair.CanonicalAt) :
    pair.parity * pair.first * pair.parity = -pair.first ∧
      pair.parity * pair.second * pair.parity = -pair.second := by
  have firstSquare := canonical.2.2.1
  have secondSquare := canonical.2.2.2.1
  have firstProduct :
      (pair.first * pair.second) * pair.first * (pair.first * pair.second) =
        pair.first := by
    calc
      _ = pair.first * pair.second * (pair.first * pair.first) * pair.second := by
        noncomm_ring
      _ = pair.first := by rw [firstSquare]; simp [mul_assoc, secondSquare]
  have secondProduct :
      (pair.first * pair.second) * pair.second * (pair.first * pair.second) =
        pair.second := by
    calc
      _ = pair.first * (pair.second * pair.second) * pair.first * pair.second := by
        noncomm_ring
      _ = pair.second := by rw [secondSquare]; simp [firstSquare]
  constructor <;>
    simp [parity, smul_smul, firstProduct, secondProduct]

omit [DecidableEq Basis] in
theorem effective_pair_coupling_preserves_parity
    (pair : MajoranaPair Basis) (splitting : Real) :
    commutator (pair.effectiveHamiltonian splitting) pair.parity = 0 := by
  simp only [commutator, effectiveHamiltonian, parity, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  rw [mul_comm (Complex.I * (splitting : Complex) / 2) (-Complex.I), sub_self]

theorem effective_pair_coupling_has_actual_majorana_residuals
    (pair : MajoranaPair Basis) (canonical : pair.CanonicalAt) (splitting : Real) :
    commutator (pair.effectiveHamiltonian splitting) pair.first =
        (-Complex.I * (splitting : Complex)) • pair.second ∧
      commutator (pair.effectiveHamiltonian splitting) pair.second =
        (Complex.I * (splitting : Complex)) • pair.first := by
  have reverse := pair.canonical_pair_anticommutation_reverses_product canonical
  have ff := canonical.2.2.1
  have ss := canonical.2.2.2.1
  have fsf : (pair.first * pair.second) * pair.first = -pair.second := by
    rw [mul_assoc, reverse]
    simp [← mul_assoc, ff]
  have sfs : pair.second * (pair.first * pair.second) = -pair.first := by
    rw [← mul_assoc, reverse]
    simp [mul_assoc, ss]
  constructor
  · simp only [commutator, effectiveHamiltonian, Matrix.smul_mul, Matrix.mul_smul,
      fsf, ← mul_assoc, ff, one_mul]
    ext row column
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]
    ring
  · simp only [commutator, effectiveHamiltonian, Matrix.smul_mul, Matrix.mul_smul,
      mul_assoc, ss, mul_one, sfs]
    ext row column
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]
    ring

end MajoranaPair

namespace MajoranaPair

theorem actual_majorana_pair_has_source_scaled_squares
    (pair : MajoranaPair Basis) (canonical : pair.CanonicalAt) :
    ((1 / 2 : Complex) • pair.first) * ((1 / 2 : Complex) • pair.first) =
        (1 / 4 : Complex) • (1 : Operator Basis) ∧
      ((1 / 2 : Complex) • pair.second) * ((1 / 2 : Complex) • pair.second) =
        (1 / 4 : Complex) • (1 : Operator Basis) := by
  constructor <;>
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      canonical.2.2.1, canonical.2.2.2.1] <;> norm_num

theorem fermion_number_is_the_actual_majorana_bilinear
    (annihilation : Operator Basis) (canonical : CanonicalFermionAt annihilation) :
    Complex.I • ((ofFermion annihilation).first * (ofFermion annihilation).second) =
      (2 : Complex) • (star annihilation * annihilation) - 1 := by
  have creationNilpotent : star annihilation * star annihilation = 0 := by
    simpa using congrArg star canonical.1
  have mixed : annihilation * star annihilation + star annihilation * annihilation = 1 :=
    canonical.2
  have product : (annihilation + star annihilation) *
      (annihilation - star annihilation) =
        (star annihilation * annihilation + star annihilation * annihilation) - 1 := by
    calc
      _ = -(annihilation * star annihilation) + star annihilation * annihilation := by
        noncomm_ring [canonical.1, creationNilpotent]
      _ = _ := by rw [← mixed]; noncomm_ring
  simp only [ofFermion, Matrix.mul_smul, smul_smul]
  norm_num
  rw [product]
  ext row column
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem effective_pair_hamiltonian_is_the_number_splitting
    (annihilation : Operator Basis) (canonical : CanonicalFermionAt annihilation)
    (splitting : Real) :
    (ofFermion annihilation).effectiveHamiltonian splitting =
      (splitting : Complex) •
        (star annihilation * annihilation - (1 / 2 : Complex) • (1 : Operator Basis)) := by
  have bilinear := fermion_number_is_the_actual_majorana_bilinear annihilation canonical
  ext row column
  have entry := congrArg (fun matrix : Operator Basis => matrix row column) bilinear
  simp only [effectiveHamiltonian, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at *
  linear_combination ((splitting : Complex) / 2) * entry

theorem actual_fermion_parity_is_one_minus_twice_occupation
    (annihilation : Operator Basis) (canonical : CanonicalFermionAt annihilation) :
    (ofFermion annihilation).parity =
      1 - (2 : Complex) • (star annihilation * annihilation) := by
  have bilinear := fermion_number_is_the_actual_majorana_bilinear annihilation canonical
  ext row column
  have entry := congrArg (fun matrix : Operator Basis => matrix row column) bilinear
  simp only [parity, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at *
  linear_combination -entry

end MajoranaPair

omit [Fintype Basis] [DecidableEq Basis] in
theorem nonzero_operator_scalar_is_injective (operator : Operator Basis) (nonzero : operator ≠ 0) :
    Function.Injective (fun z : Complex => z • operator) := by
  classical
  have entry : ∃ row column, operator row column ≠ 0 := by
    by_contra absent
    push_neg at absent
    exact nonzero (Matrix.ext absent)
  obtain ⟨row, column, nonzeroEntry⟩ := entry
  intro first second equality
  apply mul_right_cancel₀ nonzeroEntry
  exact congrArg (fun matrix : Operator Basis => matrix row column) equality

omit [DecidableEq Basis] in
theorem adjoint_eigenoperator_has_opposite_signed_energy
    (hamiltonian mode : Operator Basis) (energy : Real)
    (hermitian : SelfConjugateAt hamiltonian)
    (eigenmode : EigenoperatorAt hamiltonian mode energy) :
    EigenoperatorAt hamiltonian (star mode) (-energy) := by
  refine ⟨by simpa using eigenmode.1, ?_⟩
  have adjoint := congrArg star eigenmode.2
  have hamiltonianAdjoint : star hamiltonian = hamiltonian := hermitian
  simp only [commutator, star_sub, star_mul, star_smul, hamiltonianAdjoint,
    Complex.star_def, Complex.conj_ofReal] at adjoint
  have negative := congrArg Neg.neg adjoint
  have signed : commutator hamiltonian (star mode) = -((energy : Complex) • star mode) := by
    simpa only [commutator, neg_sub] using negative
  rw [signed]
  ext row column
  simp only [Matrix.neg_apply, Matrix.smul_apply, Complex.ofReal_neg, smul_eq_mul, neg_mul]

omit [DecidableEq Basis] in
theorem nonzero_self_conjugate_eigenoperator_must_have_zero_energy
    (hamiltonian mode : Operator Basis) (energy : Real)
    (hermitian : SelfConjugateAt hamiltonian)
    (eigenmode : EigenoperatorAt hamiltonian mode energy)
    (selfConjugate : SelfConjugateAt mode) :
    energy = 0 := by
  have partner := adjoint_eigenoperator_has_opposite_signed_energy
    hamiltonian mode energy hermitian eigenmode
  have fixed : star mode = mode := selfConjugate
  rw [fixed] at partner
  have sameScalar := nonzero_operator_scalar_is_injective mode eigenmode.1
    (eigenmode.2.symm.trans partner.2)
  have realEquality := congrArg Complex.re sameScalar
  simp only [Complex.ofReal_re] at realEquality
  linarith

omit [Fintype Basis] [DecidableEq Basis] in
theorem imaginary_rephasing_is_not_literal_self_conjugacy
    (mode : Operator Basis) (selfConjugate : SelfConjugateAt mode) (nonzero : mode ≠ 0) :
    star ((-Complex.I) • mode) = -((-Complex.I) • mode) ∧
      ¬SelfConjugateAt ((-Complex.I) • mode) ∧
        Complex.I • ((-Complex.I) • mode) = mode := by
  have fixed : star mode = mode := selfConjugate
  have opposite : star ((-Complex.I) • mode) = Complex.I • mode := by simp [fixed]
  refine ⟨?_, ?_, by simp [smul_smul]⟩
  · rw [opposite]
    ext row column
    simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  · intro purported
    have scalar := nonzero_operator_scalar_is_injective mode nonzero
      (opposite.symm.trans purported)
    have imaginary := congrArg Complex.im scalar
    norm_num at imaginary


omit [Fintype Basis] [DecidableEq Basis] in
theorem actual_complex_mode_has_two_self_conjugate_parts (mode : Operator Basis) :
    SelfConjugateAt (MajoranaPair.ofFermion mode).first ∧
      SelfConjugateAt (MajoranaPair.ofFermion mode).second := by
  constructor
  · simp [SelfConjugateAt, MajoranaPair.ofFermion, add_comm]
  · simp only [SelfConjugateAt, MajoranaPair.ofFermion, star_smul, star_sub,
      star_star, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
    ext row column
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring

omit [DecidableEq Basis] in
theorem a_zero_energy_operator_has_an_actual_self_conjugate_zero_component
    (hamiltonian mode : Operator Basis)
    (hermitian : SelfConjugateAt hamiltonian)
    (zeroMode : EigenoperatorAt hamiltonian mode 0) :
    ∃ component : Operator Basis,
      (component = (MajoranaPair.ofFermion mode).first ∨
        component = (MajoranaPair.ofFermion mode).second) ∧
        SelfConjugateAt component ∧ EigenoperatorAt hamiltonian component 0 := by
  have adjoint := adjoint_eigenoperator_has_opposite_signed_energy
    hamiltonian mode 0 hermitian zeroMode
  have firstCommute : hamiltonian * mode = mode * hamiltonian := by
    simpa [commutator, sub_eq_zero] using zeroMode.2
  have adjointCommute : hamiltonian * star mode = star mode * hamiltonian := by
    simpa [commutator, sub_eq_zero] using adjoint.2
  have selfConjugate := actual_complex_mode_has_two_self_conjugate_parts mode
  have firstZero : commutator hamiltonian (MajoranaPair.ofFermion mode).first = 0 := by
    simp only [commutator, MajoranaPair.ofFermion]
    noncomm_ring [firstCommute, adjointCommute]
  have secondZero : commutator hamiltonian (MajoranaPair.ofFermion mode).second = 0 := by
    simp only [commutator, MajoranaPair.ofFermion, Matrix.mul_smul, Matrix.smul_mul,
      mul_sub, sub_mul, firstCommute, adjointCommute, sub_self]
  by_cases firstNonzero : (MajoranaPair.ofFermion mode).first ≠ 0
  · exact ⟨_, Or.inl rfl, selfConjugate.1, firstNonzero, by simpa using firstZero⟩
  · have firstVanishes : (MajoranaPair.ofFermion mode).first = 0 := by simpa using firstNonzero
    have secondNonzero : (MajoranaPair.ofFermion mode).second ≠ 0 := by
      intro secondVanishes
      have reconstruction := MajoranaPair.actual_pair_reconstructs_the_original_complex_fermion mode
      simp [MajoranaPair.fermion, firstVanishes, secondVanishes] at reconstruction
      exact zeroMode.1 reconstruction.symm
    exact ⟨_, Or.inr rfl, selfConjugate.2, secondNonzero, by simpa using secondZero⟩

theorem nonzero_effective_splitting_prevents_exact_majorana_zero_modes
    (pair : MajoranaPair Basis) (actual : pair.NonvacuousCanonicalMajoranaPairAt)
    (splitting : Real) (nonzero : splitting ≠ 0) :
    commutator (pair.effectiveHamiltonian splitting) pair.first ≠ 0 ∧
      commutator (pair.effectiveHamiltonian splitting) pair.second ≠ 0 := by
  have residuals := pair.effective_pair_coupling_has_actual_majorana_residuals actual.1 splitting
  constructor
  · rw [residuals.1]
    exact smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr nonzero)) actual.2.2
  · rw [residuals.2]
    exact smul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr nonzero)) actual.2.1

namespace Countermodels

def oneOrbital : Operator (Fin 2) := !![0, 1; 0, 0]

def canonicalPair : MajoranaPair (Fin 2) := MajoranaPair.ofFermion oneOrbital

theorem actual_one_orbital_car : CanonicalFermionAt oneOrbital := by
  constructor <;> ext row column <;> fin_cases row <;> fin_cases column <;>
    norm_num [CanonicalFermionAt, anticommutator, oneOrbital, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.star_apply, Matrix.vecMul, dotProduct]

theorem actual_pair_is_nonvacuous : canonicalPair.NonvacuousCanonicalMajoranaPairAt :=
  MajoranaPair.canonical_fermion_realizes_nonvacuous_majorana_pair _ actual_one_orbital_car

theorem a_canonical_majorana_pair_need_not_be_at_zero_energy :
    canonicalPair.NonvacuousCanonicalMajoranaPairAt ∧
      commutator (canonicalPair.effectiveHamiltonian 1) canonicalPair.first ≠ 0 ∧
        commutator (canonicalPair.effectiveHamiltonian 1) canonicalPair.second ≠ 0 :=
  ⟨actual_pair_is_nonvacuous,
    nonzero_effective_splitting_prevents_exact_majorana_zero_modes
      canonicalPair actual_pair_is_nonvacuous 1 (by norm_num)⟩

theorem an_actual_zero_energy_fermion_need_not_be_self_conjugate :
    CanonicalFermionAt oneOrbital ∧ EigenoperatorAt 0 oneOrbital 0 ∧
      ¬SelfConjugateAt oneOrbital := by
  refine ⟨actual_one_orbital_car, ⟨?_, by simp [commutator]⟩, ?_⟩
  · intro zero
    have entry := congrArg (fun matrix : Operator (Fin 2) => matrix 0 1) zero
    norm_num [oneOrbital] at entry
  · intro same
    have entry := congrArg (fun matrix : Operator (Fin 2) => matrix 0 1) same
    norm_num [oneOrbital, Matrix.star_apply] at entry

def twoOrbitals : Family (Fin 2) (Fin 4) where
  annihilation := ![
    !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0]]

set_option maxHeartbeats 1600000 in
theorem actual_two_orbital_car : twoOrbitals.CARAt := by
  intro first second
  fin_cases first <;> fin_cases second <;>
    constructor <;> ext row column <;> fin_cases row <;> fin_cases column <;>
    norm_num [anticommutator, twoOrbitals, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.star_apply, Matrix.vecMul, dotProduct, Matrix.cons_val_two,
      Matrix.cons_val_three] <;> rfl

def spinCoefficients : Coefficients (Fin 2) :=
  Coefficients.majorana ![(1 / 2 : Complex), -Complex.I / 2]

def oppositeSpinCoefficients : Coefficients (Fin 2) :=
  Coefficients.majorana ![(1 / 2 : Complex), Complex.I / 2]

theorem actual_spin_coefficients_give_nonvacuous_majoranas :
    twoOrbitals.NonvacuousLinearMajoranaAt spinCoefficients ∧
      twoOrbitals.NonvacuousLinearMajoranaAt oppositeSpinCoefficients := by
  constructor <;> apply Family.conjugate_nonzero_weights_realize_an_actual_majorana
    twoOrbitals actual_two_orbital_car
  · exact Coefficients.majorana_coefficients_are_self_conjugate _
  · exact ⟨0, by norm_num [spinCoefficients, Coefficients.majorana]⟩
  · exact Coefficients.majorana_coefficients_are_self_conjugate _
  · exact ⟨0, by norm_num [oppositeSpinCoefficients, Coefficients.majorana]⟩

theorem self_conjugacy_does_not_fix_the_majorana_normalization :
    twoOrbitals.NonvacuousLinearMajoranaAt spinCoefficients ∧
      twoOrbitals.linearOperator spinCoefficients * twoOrbitals.linearOperator spinCoefficients =
        (1 / 2 : Complex) • (1 : Operator (Fin 4)) ∧
      twoOrbitals.linearOperator spinCoefficients * twoOrbitals.linearOperator spinCoefficients ≠
        (1 : Operator (Fin 4)) := by
  have square := twoOrbitals.actual_majorana_square_has_its_own_normalization
    actual_two_orbital_car ![(1 / 2 : Complex), -Complex.I / 2]
  norm_num [Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im] at square
  refine ⟨actual_spin_coefficients_give_nonvacuous_majoranas.1, square, ?_⟩
  intro unit
  have entry := congrArg (fun matrix : Operator (Fin 4) => matrix 0 0) (square.symm.trans unit)
  norm_num at entry

theorem the_printed_imaginary_rephase_requires_an_explicit_convention :
    let mode := twoOrbitals.linearOperator oppositeSpinCoefficients
    star ((-Complex.I) • mode) = -((-Complex.I) • mode) ∧
      ¬SelfConjugateAt ((-Complex.I) • mode) ∧
        Complex.I • ((-Complex.I) • mode) = mode := by
  have actual := actual_spin_coefficients_give_nonvacuous_majoranas.2
  exact imaginary_rephasing_is_not_literal_self_conjugacy _ actual.2.2.2.2 actual.2.2.2.1

end Countermodels


end

end FermionicModeAlgebra

/-- The complete gapped-phase interface data constrained by the shared route. -/
structure GappedPhaseInterfaceConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Hamiltonian : Type uHamiltonian)
    (Phase : Type uPhase)
    (Interface : Type uInterface)
    (Regime : Type uRegime) where
  description : Description
  system : System
  majoranaHamiltonian : Hamiltonian
  trivialHamiltonian : Hamiltonian
  majoranaPhase : Phase
  trivialPhase : Phase
  interface : Interface
  regime : Regime

/-!
The source-sensitive constraint pairs the common gapped interface with one
typed paper-local derivation. It stores the derivation relation but no proof
that the source route, bulk calculation, boundary calculation, or endpoint
has been realized.
-/
structure GappedPhaseInterfaceDerivationConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Hamiltonian : Type uHamiltonian)
    (Phase : Type uPhase)
    (Interface : Type uInterface)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  interfaceConstraint :
    GappedPhaseInterfaceConstraint
      Description System Hamiltonian Phase Interface Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- The mode properties whose joint realization is explained structurally. -/
structure LocalizedZeroEnergySelfConjugateModePhenomenon
    (Description : Type uDescription)
    (Interface : Type uInterface)
    (Mode : Type uMode) where
  description : Description
  interface : Interface
  mode : Mode

/--
Proof-free data selected from one boundary-Majorana calculation. It retains
all nine selected physical objects and all twelve relation families used by
the shared route. It stores no proof that either phase is gapped or that a
Majorana mode exists.
-/
structure BoundaryMajoranaCalculationModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (Hamiltonian : Type uHamiltonian)
    (Phase : Type uPhase)
    (Interface : Type uInterface)
    (Mode : Type uMode)
    (Regime : Type uRegime) where
  description : Description
  system : System
  majoranaHamiltonian : Hamiltonian
  trivialHamiltonian : Hamiltonian
  majoranaPhase : Phase
  trivialPhase : Phase
  interface : Interface
  mode : Mode
  regime : Regime
  validAt : Description → Regime → Prop
  descriptionModelsSystem : Description → System → Regime → Prop
  hamiltonianGovernsSystem : Hamiltonian → System → Regime → Prop
  superconductingSystem : System → Regime → Prop
  phasesPhysicallyDistinct : Phase → Phase → Prop
  interfaceSeparatesPhases : Interface → Phase → Phase → Regime → Prop
  phaseSelectedByBulkCriterion :
    Description → Hamiltonian → Phase → Regime → Prop
  bulkSpectrumGapped : Hamiltonian → Regime → Prop
  modeSolvesBoundaryEquation :
    Mode → Interface → Description → Regime → Prop
  modeLocalizedAt : Mode → Interface → Regime → Prop
  modeAtZeroEnergyFor : Mode → Description → Regime → Prop
  modeSelfConjugate : Mode → Prop

namespace BoundaryMajoranaCalculationModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Hamiltonian : Type uHamiltonian}
  {Phase : Type uPhase}
  {Interface : Type uInterface}
  {Mode : Type uMode}
  {Regime : Type uRegime}

/--
The complete inhabited boundary-Majorana route, stated directly at one
selected description, system, phase interface, and mode. Unlike the
implication-valued bulk and boundary calculations, every setup relation,
both gapped phase identifications, and every boundary-mode property hold at
one model.
-/
def NonvacuousBoundaryMajoranaModeAt
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) : Prop :=
  model.validAt model.description model.regime ∧
    model.descriptionModelsSystem
        model.description model.system model.regime ∧
      model.hamiltonianGovernsSystem
          model.majoranaHamiltonian model.system model.regime ∧
        model.hamiltonianGovernsSystem
            model.trivialHamiltonian model.system model.regime ∧
          model.superconductingSystem model.system model.regime ∧
            model.phasesPhysicallyDistinct
                model.majoranaPhase model.trivialPhase ∧
              model.majoranaPhase ≠ model.trivialPhase ∧
                model.interfaceSeparatesPhases
                    model.interface model.majoranaPhase model.trivialPhase
                      model.regime ∧
                  model.phaseSelectedByBulkCriterion
                      model.description model.majoranaHamiltonian
                        model.majoranaPhase model.regime ∧
                    model.phaseSelectedByBulkCriterion
                        model.description model.trivialHamiltonian
                          model.trivialPhase model.regime ∧
                      model.bulkSpectrumGapped
                          model.majoranaHamiltonian model.regime ∧
                        model.bulkSpectrumGapped
                            model.trivialHamiltonian model.regime ∧
                          model.modeSolvesBoundaryEquation
                              model.mode model.interface model.description
                                model.regime ∧
                            model.modeLocalizedAt
                                model.mode model.interface model.regime ∧
                              model.modeAtZeroEnergyFor
                                  model.mode model.description model.regime ∧
                                model.modeSelfConjugate model.mode

/-- The exact interface constraint retained by this calculation model. -/
def selectedGappedPhaseInterfaceConstraint
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) :
    GappedPhaseInterfaceConstraint
      Description System Hamiltonian Phase Interface Regime where
  description := model.description
  system := model.system
  majoranaHamiltonian := model.majoranaHamiltonian
  trivialHamiltonian := model.trivialHamiltonian
  majoranaPhase := model.majoranaPhase
  trivialPhase := model.trivialPhase
  interface := model.interface
  regime := model.regime

/-- The exact interface constraint paired with one paper-local derivation. -/
def selectedGappedPhaseInterfaceDerivationConstraint
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    GappedPhaseInterfaceDerivationConstraint
      Description System Hamiltonian Phase Interface Regime Derivation where
  interfaceConstraint := model.selectedGappedPhaseInterfaceConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact localized zero-energy self-conjugate mode retained by the model. -/
def selectedLocalizedZeroEnergySelfConjugateModePhenomenon
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) :
    LocalizedZeroEnergySelfConjugateModePhenomenon
      Description Interface Mode where
  description := model.description
  interface := model.interface
  mode := model.mode

end BoundaryMajoranaCalculationModel

/-- The physical theory remains distinct from its selected calculation. -/
structure BoundaryMajoranaTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Hamiltonian : Type uHamiltonian)
    (Phase : Type uPhase)
    (Interface : Type uInterface)
    (Mode : Type uMode)
    (Regime : Type uRegime) where
  theory : Theory
  calculation :
    BoundaryMajoranaCalculationModel
      Description System Hamiltonian Phase Interface Mode Regime

/-- The represented wire remains distinct from calculation and theory. -/
structure BoundaryMajoranaWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Hamiltonian : Type uHamiltonian)
    (Phase : Type uPhase)
    (Interface : Type uInterface)
    (Mode : Type uMode)
    (Regime : Type uRegime) where
  world : World
  calculation :
    BoundaryMajoranaCalculationModel
      Description System Hamiltonian Phase Interface Mode Regime

/-- Exact claims retained by the shared inference. -/
inductive BoundaryMajoranaClaim where
  | selectedBoundaryMajoranaSemantics
  | selectedInterfaceSetup
  | bulkPhaseCalculation
  | majoranaPhaseSelected
  | trivialPhaseSelected
  | bothBulkPhasesGapped
  | boundaryModeCalculation
  | boundaryEquationSolved
  | modeLocalized
  | modeAtZeroEnergy
  | modeSelfConjugate
  | establishedBoundaryMajorana
deriving DecidableEq, Repr

/--
Paper-local interpretation of one selected boundary-Majorana calculation.
Theory use, world representation, and claim transfer remain explicit.
-/
structure BoundaryMajoranaInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Hamiltonian : Type uHamiltonian)
    (Phase : Type uPhase)
    (Interface : Type uInterface)
    (Mode : Type uMode)
    (Regime : Type uRegime) where
  theoryUsesBoundaryMajoranaModel :
    Theory →
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime →
      Prop
  boundaryMajoranaModelRepresentsWorld :
    BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime →
      World → Prop
  theoryClaim :
    Theory →
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime →
      BoundaryMajoranaClaim → Prop
  physicalClaim :
    World →
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime →
      BoundaryMajoranaClaim → Prop

structure BoundaryMajoranaModeContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (Hamiltonian : Type uHamiltonian)
    (Phase : Type uPhase)
    (Interface : Type uInterface)
    (Mode : Type uMode)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedMajoranaHamiltonian : Hamiltonian
  selectedTrivialHamiltonian : Hamiltonian
  selectedMajoranaPhase : Phase
  selectedTrivialPhase : Phase
  selectedInterface : Interface
  selectedMode : Mode
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  descriptionModelsSystem :
    Description → System → Regime → Prop
  hamiltonianGovernsSystem :
    Hamiltonian → System → Regime → Prop
  superconductingSystem :
    System → Regime → Prop
  phasesPhysicallyDistinct :
    Phase → Phase → Prop
  interfaceSeparatesPhases :
    Interface → Phase → Phase → Regime → Prop
  phaseSelectedByBulkCriterion :
    Description → Hamiltonian → Phase → Regime → Prop
  bulkSpectrumGapped :
    Hamiltonian → Regime → Prop
  modeSolvesBoundaryEquation :
    Mode → Interface → Description → Regime → Prop
  modeLocalizedAt :
    Mode → Interface → Regime → Prop
  modeAtZeroEnergyFor :
    Mode → Description → Regime → Prop
  modeSelfConjugate :
    Mode → Prop

namespace BoundaryMajoranaModeContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Hamiltonian : Type uHamiltonian}
  {Phase : Type uPhase}
  {Interface : Type uInterface}
  {Mode : Type uMode}
  {Regime : Type uRegime}
  (context :
    BoundaryMajoranaModeContext
      Description System Hamiltonian Phase Interface Mode Regime)

def BoundaryMajoranaSetupAt
    (description : Description)
    (system : System)
    (majoranaHamiltonian trivialHamiltonian : Hamiltonian)
    (majoranaPhase trivialPhase : Phase)
    (interface : Interface)
    (regime : Regime) : Prop :=
  context.validity.validAt description regime ∧
    context.descriptionModelsSystem description system regime ∧
    context.hamiltonianGovernsSystem
        majoranaHamiltonian system regime ∧
      context.hamiltonianGovernsSystem
          trivialHamiltonian system regime ∧
        context.superconductingSystem system regime ∧
          context.phasesPhysicallyDistinct majoranaPhase trivialPhase ∧
            majoranaPhase ≠ trivialPhase ∧
              context.interfaceSeparatesPhases
                interface majoranaPhase trivialPhase regime

/--
The bulk classification is an explicit paper-local calculation.  The shared
layer does not identify Kitaev's Majorana number with Oreg's gap criterion.
-/
def BulkPhaseCalculationAt
    (description : Description)
    (system : System)
    (majoranaHamiltonian trivialHamiltonian : Hamiltonian)
    (majoranaPhase trivialPhase : Phase)
    (interface : Interface)
    (regime : Regime) : Prop :=
  context.BoundaryMajoranaSetupAt
      description system majoranaHamiltonian trivialHamiltonian
        majoranaPhase trivialPhase interface regime →
    context.phaseSelectedByBulkCriterion
        description majoranaHamiltonian majoranaPhase regime ∧
      context.phaseSelectedByBulkCriterion
          description trivialHamiltonian trivialPhase regime ∧
        context.bulkSpectrumGapped majoranaHamiltonian regime ∧
          context.bulkSpectrumGapped trivialHamiltonian regime

/--
The interface equation is a separate calculation.  A bulk phase label alone
does not definitionally contain a boundary mode.
-/
def BoundaryModeCalculationAt
    (description : Description)
    (system : System)
    (majoranaHamiltonian trivialHamiltonian : Hamiltonian)
    (majoranaPhase trivialPhase : Phase)
    (interface : Interface)
    (mode : Mode)
    (regime : Regime) : Prop :=
  context.BoundaryMajoranaSetupAt
      description system majoranaHamiltonian trivialHamiltonian
        majoranaPhase trivialPhase interface regime →
    context.BulkPhaseCalculationAt
      description system majoranaHamiltonian trivialHamiltonian
        majoranaPhase trivialPhase interface regime →
      context.modeSolvesBoundaryEquation
          mode interface description regime ∧
        context.modeLocalizedAt mode interface regime ∧
          context.modeAtZeroEnergyFor
              mode description regime ∧
            context.modeSelfConjugate mode

def calculationModelAt
    (description : Description)
    (system : System)
    (majoranaHamiltonian trivialHamiltonian : Hamiltonian)
    (majoranaPhase trivialPhase : Phase)
    (interface : Interface)
    (mode : Mode)
    (regime : Regime) :
    BoundaryMajoranaCalculationModel
      Description System Hamiltonian Phase Interface Mode Regime :=
  {
    description := description
    system := system
    majoranaHamiltonian := majoranaHamiltonian
    trivialHamiltonian := trivialHamiltonian
    majoranaPhase := majoranaPhase
    trivialPhase := trivialPhase
    interface := interface
    mode := mode
    regime := regime
    validAt := context.validity.validAt
    descriptionModelsSystem := context.descriptionModelsSystem
    hamiltonianGovernsSystem := context.hamiltonianGovernsSystem
    superconductingSystem := context.superconductingSystem
    phasesPhysicallyDistinct := context.phasesPhysicallyDistinct
    interfaceSeparatesPhases := context.interfaceSeparatesPhases
    phaseSelectedByBulkCriterion := context.phaseSelectedByBulkCriterion
    bulkSpectrumGapped := context.bulkSpectrumGapped
    modeSolvesBoundaryEquation := context.modeSolvesBoundaryEquation
    modeLocalizedAt := context.modeLocalizedAt
    modeAtZeroEnergyFor := context.modeAtZeroEnergyFor
    modeSelfConjugate := context.modeSelfConjugate
  }

def modelAt
    (description : Description)
    (system : System)
    (majoranaHamiltonian trivialHamiltonian : Hamiltonian)
    (majoranaPhase trivialPhase : Phase)
    (interface : Interface)
    (mode : Mode)
    (regime : Regime) :
    BoundaryMajoranaCalculationModel
      Description System Hamiltonian Phase Interface Mode Regime :=
  context.calculationModelAt description system
    majoranaHamiltonian trivialHamiltonian majoranaPhase trivialPhase
      interface mode regime

def SelectedBoundaryMajoranaSemanticsAt
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) : Prop :=
  model = context.calculationModelAt
    context.selectedDescription context.selectedSystem
      context.selectedMajoranaHamiltonian context.selectedTrivialHamiltonian
        context.selectedMajoranaPhase context.selectedTrivialPhase
          context.selectedInterface context.selectedMode context.selectedRegime

/-- Setup evaluated solely in the relations retained by the selected model. -/
def ModelSetupAt
    (_context :
      BoundaryMajoranaModeContext
        Description System Hamiltonian Phase Interface Mode Regime)
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) : Prop :=
  model.validAt model.description model.regime ∧
    model.descriptionModelsSystem
        model.description model.system model.regime ∧
      model.hamiltonianGovernsSystem
          model.majoranaHamiltonian model.system model.regime ∧
        model.hamiltonianGovernsSystem
            model.trivialHamiltonian model.system model.regime ∧
          model.superconductingSystem model.system model.regime ∧
            model.phasesPhysicallyDistinct
                model.majoranaPhase model.trivialPhase ∧
              model.majoranaPhase ≠ model.trivialPhase ∧
                model.interfaceSeparatesPhases
                  model.interface model.majoranaPhase model.trivialPhase
                    model.regime

def SelectedBoundaryMajoranaSetupAt
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) : Prop :=
  context.SelectedBoundaryMajoranaSemanticsAt model ∧
    context.ModelSetupAt model

/-- The paper-local bulk calculation, evaluated in the retained model. -/
def ModelBulkPhaseCalculationAt
    (_context :
      BoundaryMajoranaModeContext
        Description System Hamiltonian Phase Interface Mode Regime)
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) : Prop :=
  _context.ModelSetupAt model →
    model.phaseSelectedByBulkCriterion
        model.description model.majoranaHamiltonian
          model.majoranaPhase model.regime ∧
      model.phaseSelectedByBulkCriterion
          model.description model.trivialHamiltonian
            model.trivialPhase model.regime ∧
        model.bulkSpectrumGapped model.majoranaHamiltonian model.regime ∧
          model.bulkSpectrumGapped model.trivialHamiltonian model.regime

/-- The independent interface calculation, evaluated in the retained model. -/
def ModelBoundaryModeCalculationAt
    (_context :
      BoundaryMajoranaModeContext
        Description System Hamiltonian Phase Interface Mode Regime)
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) : Prop :=
  _context.ModelSetupAt model →
    _context.ModelBulkPhaseCalculationAt model →
      model.modeSolvesBoundaryEquation
          model.mode model.interface model.description model.regime ∧
        model.modeLocalizedAt model.mode model.interface model.regime ∧
          model.modeAtZeroEnergyFor
              model.mode model.description model.regime ∧
            model.modeSelfConjugate model.mode

/-- The four retained bulk outputs, stated directly at the selected model. -/
def BulkPhaseOutputsAt
    (_context :
      BoundaryMajoranaModeContext
        Description System Hamiltonian Phase Interface Mode Regime)
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) : Prop :=
  model.phaseSelectedByBulkCriterion
      model.description model.majoranaHamiltonian
        model.majoranaPhase model.regime ∧
    model.phaseSelectedByBulkCriterion
        model.description model.trivialHamiltonian
          model.trivialPhase model.regime ∧
      model.bulkSpectrumGapped model.majoranaHamiltonian model.regime ∧
        model.bulkSpectrumGapped model.trivialHamiltonian model.regime

/-- The four retained boundary-mode outputs, stated directly at the model. -/
def BoundaryModeOutputsAt
    (_context :
      BoundaryMajoranaModeContext
        Description System Hamiltonian Phase Interface Mode Regime)
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) : Prop :=
  model.modeSolvesBoundaryEquation
      model.mode model.interface model.description model.regime ∧
    model.modeLocalizedAt model.mode model.interface model.regime ∧
      model.modeAtZeroEnergyFor model.mode model.description model.regime ∧
        model.modeSelfConjugate model.mode

def BoundaryMajoranaRouteApplicableAt
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) : Prop :=
  context.SelectedBoundaryMajoranaSetupAt model ∧
    context.ModelBulkPhaseCalculationAt model ∧
      context.ModelBoundaryModeCalculationAt model

def EstablishedBoundaryMajoranaModeAt
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) : Prop :=
  context.SelectedBoundaryMajoranaSetupAt model ∧
    context.BulkPhaseOutputsAt model ∧
      context.BoundaryModeOutputsAt model

theorem established_boundary_majorana_iff_selected_setup_and_outputs
    {model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime} :
    context.EstablishedBoundaryMajoranaModeAt model ↔
      context.SelectedBoundaryMajoranaSetupAt model ∧
        context.BulkPhaseOutputsAt model ∧
          context.BoundaryModeOutputsAt model := by
  rfl

/-!
The structural projection uses the complete paper-independent route as its
satisfied constraint. It therefore includes the selected interface setup,
both gapped bulk classifications, and the separate boundary-equation
calculation. Physically distinct gapped phase labels alone are not promoted to
a boundary-mode explanation.
-/
def toStructuralExplanationContext
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) :
    StructuralExplanationContext
      (BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime)
      (GappedPhaseInterfaceConstraint
        Description System Hamiltonian Phase Interface Regime)
      (LocalizedZeroEnergySelfConjugateModePhenomenon
        Description Interface Mode)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedGappedPhaseInterfaceConstraint ∧
        regime = model.regime ∧
          context.BoundaryMajoranaRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
        model.selectedLocalizedZeroEnergySelfConjugateModePhenomenon ∧
        regime = model.regime ∧
          candidate.modeSolvesBoundaryEquation
              phenomenon.mode phenomenon.interface phenomenon.description
                regime ∧
            candidate.modeLocalizedAt
                phenomenon.mode phenomenon.interface regime ∧
              candidate.modeAtZeroEnergyFor
                  phenomenon.mode phenomenon.description regime ∧
                candidate.modeSelfConjugate phenomenon.mode

/-- The complete selected interface route structurally explains its mode. -/
def DirectStructuralBoundaryMajoranaExplanationAt
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedLocalizedZeroEnergySelfConjugateModePhenomenon
      model.regime

/-!
The source-sensitive projection retains the same physical interface and mode
while independently requiring a typed paper-local derivation and the complete
shared technical route.
-/
def toSourceSensitiveStructuralExplanationContext
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime)
      (GappedPhaseInterfaceDerivationConstraint
        Description System Hamiltonian Phase Interface Regime Derivation)
      (LocalizedZeroEnergySelfConjugateModePhenomenon
        Description Interface Mode)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedGappedPhaseInterfaceDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.BoundaryMajoranaRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
        model.selectedLocalizedZeroEnergySelfConjugateModePhenomenon ∧
        regime = model.regime ∧
          candidate.modeSolvesBoundaryEquation
              phenomenon.mode phenomenon.interface phenomenon.description
                regime ∧
            candidate.modeLocalizedAt
                phenomenon.mode phenomenon.interface regime ∧
              candidate.modeAtZeroEnergyFor
                  phenomenon.mode phenomenon.description regime ∧
                candidate.modeSelfConjugate phenomenon.mode

/-- Source-sensitive explanation of one boundary Majorana mode. -/
def DirectSourceStructuralBoundaryMajoranaExplanationAt
    (model :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedLocalizedZeroEnergySelfConjugateModePhenomenon
      model.regime

def boundaryMajoranaTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) :
    BoundaryMajoranaTheory
      Theory Description System Hamiltonian Phase Interface Mode Regime :=
  ⟨theory, calculation⟩

def boundaryMajoranaWorldAt
    {World : Type uWorld}
    (world : World)
    (calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) :
    BoundaryMajoranaWorld
      World Description System Hamiltonian Phase Interface Mode Regime :=
  ⟨world, calculation⟩

def SharedClaimHoldsAt
    (calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) :
    BoundaryMajoranaClaim → Prop
  | .selectedBoundaryMajoranaSemantics =>
      context.SelectedBoundaryMajoranaSemanticsAt calculation
  | .selectedInterfaceSetup =>
      context.SelectedBoundaryMajoranaSetupAt calculation
  | .bulkPhaseCalculation =>
      context.ModelBulkPhaseCalculationAt calculation
  | .majoranaPhaseSelected =>
      calculation.phaseSelectedByBulkCriterion
        calculation.description calculation.majoranaHamiltonian
          calculation.majoranaPhase calculation.regime
  | .trivialPhaseSelected =>
      calculation.phaseSelectedByBulkCriterion
        calculation.description calculation.trivialHamiltonian
          calculation.trivialPhase calculation.regime
  | .bothBulkPhasesGapped =>
      calculation.bulkSpectrumGapped
          calculation.majoranaHamiltonian calculation.regime ∧
        calculation.bulkSpectrumGapped
          calculation.trivialHamiltonian calculation.regime
  | .boundaryModeCalculation =>
      context.ModelBoundaryModeCalculationAt calculation
  | .boundaryEquationSolved =>
      calculation.modeSolvesBoundaryEquation
        calculation.mode calculation.interface
          calculation.description calculation.regime
  | .modeLocalized =>
      calculation.modeLocalizedAt
        calculation.mode calculation.interface calculation.regime
  | .modeAtZeroEnergy =>
      calculation.modeAtZeroEnergyFor
        calculation.mode calculation.description calculation.regime
  | .modeSelfConjugate =>
      calculation.modeSelfConjugate calculation.mode
  | .establishedBoundaryMajorana =>
      context.EstablishedBoundaryMajoranaModeAt calculation

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BoundaryMajoranaInterpretation
        Theory World Description System Hamiltonian Phase
          Interface Mode Regime) :
    TheoryModelContext
      (BoundaryMajoranaWorld
        World Description System Hamiltonian Phase Interface Mode Regime)
      (BoundaryMajoranaTheory
        Theory Description System Hamiltonian Phase Interface Mode Regime)
      (BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime)
      BoundaryMajoranaClaim
      Unit where
  modelOf calculation theoryUse :=
    theoryUse.calculation = calculation ∧
      context.SelectedBoundaryMajoranaSetupAt calculation ∧
        interpretation.theoryUsesBoundaryMajoranaModel
          theoryUse.theory calculation
  represents calculation representedWorld _ :=
    representedWorld.calculation = calculation ∧
      context.SelectedBoundaryMajoranaSetupAt calculation ∧
        interpretation.boundaryMajoranaModelRepresentsWorld
          calculation representedWorld.world
  modelEntails calculation claim _ :=
    context.SelectedBoundaryMajoranaSemanticsAt calculation ∧
      context.SharedClaimHoldsAt calculation claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesBoundaryMajoranaModel
        theoryUse.theory theoryUse.calculation ∧
      interpretation.theoryClaim
        theoryUse.theory theoryUse.calculation claim
  trueIn representedWorld claim _ :=
    interpretation.boundaryMajoranaModelRepresentsWorld
        representedWorld.calculation representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.calculation claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BoundaryMajoranaInterpretation
        Theory World Description System Hamiltonian Phase
          Interface Mode Regime)
    (theory : Theory)
    (world : World)
    (calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) : Prop :=
  let theoryUse := boundaryMajoranaTheoryAt theory calculation
  let representedWorld := boundaryMajoranaWorldAt world calculation
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory calculation theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound calculation representedWorld ())

def TheoryModelGroundedBoundaryMajoranaModeAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BoundaryMajoranaInterpretation
        Theory World Description System Hamiltonian Phase
          Interface Mode Regime)
    (theory : Theory)
    (world : World)
    (calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime) : Prop :=
  context.EstablishedBoundaryMajoranaModeAt calculation ∧
    context.TheoryModelGroundingAt
      interpretation theory world calculation

def SelectedBoundaryMajoranaSetup : Prop :=
  context.BoundaryMajoranaSetupAt
    context.selectedDescription context.selectedSystem
      context.selectedMajoranaHamiltonian context.selectedTrivialHamiltonian
        context.selectedMajoranaPhase context.selectedTrivialPhase
          context.selectedInterface context.selectedRegime

def SelectedBulkPhaseCalculation : Prop :=
  context.BulkPhaseCalculationAt
    context.selectedDescription context.selectedSystem
      context.selectedMajoranaHamiltonian context.selectedTrivialHamiltonian
        context.selectedMajoranaPhase context.selectedTrivialPhase
          context.selectedInterface context.selectedRegime

def SelectedBoundaryModeCalculation : Prop :=
  context.BoundaryModeCalculationAt
    context.selectedDescription context.selectedSystem
      context.selectedMajoranaHamiltonian context.selectedTrivialHamiltonian
        context.selectedMajoranaPhase context.selectedTrivialPhase
          context.selectedInterface context.selectedMode context.selectedRegime

theorem selected_semantics_and_interface_setup_establish_selected_setup
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (selected : context.SelectedBoundaryMajoranaSemanticsAt calculation)
    (setup : context.SelectedBoundaryMajoranaSetup) :
    context.SelectedBoundaryMajoranaSetupAt calculation := by
  refine ⟨selected, ?_⟩
  rw [selected]
  simpa [ModelSetupAt, SelectedBoundaryMajoranaSetup,
    BoundaryMajoranaSetupAt, calculationModelAt] using setup

theorem setup_bulk_and_boundary_calculations_make_route_applicable
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (selected : context.SelectedBoundaryMajoranaSemanticsAt calculation)
    (setup : context.SelectedBoundaryMajoranaSetup)
    (bulk : context.SelectedBulkPhaseCalculation)
    (boundary : context.SelectedBoundaryModeCalculation) :
    context.BoundaryMajoranaRouteApplicableAt calculation := by
  refine
    ⟨context.selected_semantics_and_interface_setup_establish_selected_setup
        selected setup,
      ?_, ?_⟩
  · rw [selected]
    simpa [ModelBulkPhaseCalculationAt, SelectedBulkPhaseCalculation,
      BulkPhaseCalculationAt, ModelSetupAt, BoundaryMajoranaSetupAt,
      calculationModelAt] using bulk
  · rw [selected]
    simpa [ModelBoundaryModeCalculationAt,
      SelectedBoundaryModeCalculation, BoundaryModeCalculationAt,
      ModelBulkPhaseCalculationAt, BulkPhaseCalculationAt, ModelSetupAt,
      BoundaryMajoranaSetupAt, calculationModelAt] using boundary

theorem applicable_route_establishes_boundary_majorana_mode
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (applicable :
      context.BoundaryMajoranaRouteApplicableAt calculation) :
    context.EstablishedBoundaryMajoranaModeAt calculation := by
  rcases applicable with
    ⟨selectedSetup, bulkCalculation, boundaryCalculation⟩
  exact
    ⟨selectedSetup, bulkCalculation selectedSetup.2,
      boundaryCalculation selectedSetup.2 bulkCalculation⟩

/--
The complete selected interface route is a satisfied structural constraint
that necessitates its solved, localized, zero-energy, self-conjugate mode.
-/
theorem applicable_route_realizes_structural_boundary_majorana_explanation
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (applicable :
      context.BoundaryMajoranaRouteApplicableAt calculation) :
    context.DirectStructuralBoundaryMajoranaExplanationAt calculation := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext calculation) calculation
      calculation.selectedGappedPhaseInterfaceConstraint
        calculation.selectedLocalizedZeroEnergySelfConjugateModePhenomenon
          calculation.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, candidateRoute⟩
    have established :=
      context
        |>.applicable_route_establishes_boundary_majorana_mode candidateRoute
    exact
      ⟨rfl, rfl, rfl, established.2.2.1, established.2.2.2.1,
        established.2.2.2.2.1, established.2.2.2.2.2⟩

/-!
A realized paper-local derivation and the complete applicable interface route
yield the source-sensitive explanation without consuming an established
endpoint or the ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_boundary_majorana_explanation
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.BoundaryMajoranaRouteApplicableAt calculation) :
    context.DirectSourceStructuralBoundaryMajoranaExplanationAt calculation
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      calculation sourceDerivation derivationObtains)
    calculation
      (calculation.selectedGappedPhaseInterfaceDerivationConstraint
        sourceDerivation derivationObtains)
      calculation.selectedLocalizedZeroEnergySelfConjugateModePhenomenon
        calculation.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _source, candidateRoute⟩
    have boundaryOutputs :=
      candidateRoute.2.2 candidateRoute.1.2 candidateRoute.2.1
    exact
      ⟨rfl, rfl, rfl, boundaryOutputs.1, boundaryOutputs.2.1,
        boundaryOutputs.2.2.1, boundaryOutputs.2.2.2⟩

/-- A source-sensitive boundary-mode explanation exposes its derivation. -/
theorem source_structural_boundary_majorana_explanation_exposes_derivation
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralBoundaryMajoranaExplanationAt calculation
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/-- A source-sensitive boundary-mode explanation entails the ordinary one. -/
theorem
    source_structural_boundary_majorana_explanation_entails_ordinary_explanation
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralBoundaryMajoranaExplanationAt calculation
        sourceDerivation derivationObtains) :
    context.DirectStructuralBoundaryMajoranaExplanationAt calculation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context.applicable_route_realizes_structural_boundary_majorana_explanation
      satisfied.2.2.2.2

/--
An established shared result exposes one actual selected interface whose
setup, two gapped bulk phases, localized zero-energy boundary solution, and
self-conjugacy all hold directly.
-/
theorem established_boundary_majorana_exhibits_nonvacuous_mode
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (established :
      context.EstablishedBoundaryMajoranaModeAt calculation) :
    calculation.NonvacuousBoundaryMajoranaModeAt := by
  rcases established.1.2 with
    ⟨validity, description, majoranaGovernance, trivialGovernance,
      superconducting, phaseDistinction, distinctPhases, interface⟩
  exact
    ⟨validity, description, majoranaGovernance, trivialGovernance,
      superconducting, phaseDistinction, distinctPhases, interface,
      established.2.1.1, established.2.1.2.1,
      established.2.1.2.2.1, established.2.1.2.2.2,
      established.2.2.1, established.2.2.2.1,
      established.2.2.2.2.1, established.2.2.2.2.2⟩

theorem established_boundary_majorana_exposes_selected_semantics
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (established :
      context.EstablishedBoundaryMajoranaModeAt calculation) :
    context.SelectedBoundaryMajoranaSemanticsAt calculation :=
  established.1.1

theorem established_boundary_majorana_exposes_selected_setup
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (established :
      context.EstablishedBoundaryMajoranaModeAt calculation) :
    context.SelectedBoundaryMajoranaSetupAt calculation :=
  established.1

theorem established_boundary_majorana_reconstructs_bulk_phase_calculation
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (established :
      context.EstablishedBoundaryMajoranaModeAt calculation) :
    context.ModelBulkPhaseCalculationAt calculation := by
  intro _setup
  exact established.2.1

theorem established_boundary_majorana_reconstructs_boundary_mode_calculation
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (established :
      context.EstablishedBoundaryMajoranaModeAt calculation) :
    context.ModelBoundaryModeCalculationAt calculation := by
  intro _setup _bulkCalculation
  exact established.2.2

theorem established_boundary_majorana_exposes_complete_route
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (established :
      context.EstablishedBoundaryMajoranaModeAt calculation) :
    context.BoundaryMajoranaRouteApplicableAt calculation :=
  ⟨established.1,
    context.established_boundary_majorana_reconstructs_bulk_phase_calculation
      established,
    context
      |>.established_boundary_majorana_reconstructs_boundary_mode_calculation
        established⟩

/-- An established mode reconstructs the route and its structural account. -/
theorem established_boundary_majorana_realizes_structural_explanation
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (established :
      context.EstablishedBoundaryMajoranaModeAt calculation) :
    context.DirectStructuralBoundaryMajoranaExplanationAt calculation :=
  context
    |>.applicable_route_realizes_structural_boundary_majorana_explanation
      (context.established_boundary_majorana_exposes_complete_route
        established)

/-- A boundary interface cannot identify its two selected bulk-phase roles. -/
theorem established_boundary_majorana_exposes_distinct_selected_phases
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (established :
      context.EstablishedBoundaryMajoranaModeAt calculation) :
    calculation.majoranaPhase ≠ calculation.trivialPhase := by
  rcases established.1.2 with
    ⟨_, _, _, _, _, _, distinctPhases, _⟩
  exact distinctPhases

theorem established_boundary_majorana_exposes_bulk_outputs
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (established :
      context.EstablishedBoundaryMajoranaModeAt calculation) :
    calculation.phaseSelectedByBulkCriterion
        calculation.description calculation.majoranaHamiltonian
          calculation.majoranaPhase calculation.regime ∧
      calculation.phaseSelectedByBulkCriterion
          calculation.description calculation.trivialHamiltonian
            calculation.trivialPhase calculation.regime ∧
        calculation.bulkSpectrumGapped
            calculation.majoranaHamiltonian calculation.regime ∧
          calculation.bulkSpectrumGapped
            calculation.trivialHamiltonian calculation.regime :=
  established.2.1

theorem established_boundary_majorana_exposes_mode_outputs
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (established :
      context.EstablishedBoundaryMajoranaModeAt calculation) :
    calculation.modeSolvesBoundaryEquation
        calculation.mode calculation.interface
          calculation.description calculation.regime ∧
      calculation.modeLocalizedAt
          calculation.mode calculation.interface calculation.regime ∧
        calculation.modeAtZeroEnergyFor
            calculation.mode calculation.description calculation.regime ∧
          calculation.modeSelfConjugate calculation.mode :=
  established.2.2

theorem established_boundary_majorana_realizes_every_shared_claim
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (established :
      context.EstablishedBoundaryMajoranaModeAt calculation) :
    ∀ claim, context.SharedClaimHoldsAt calculation claim := by
  intro claim
  cases claim with
  | selectedBoundaryMajoranaSemantics => exact established.1.1
  | selectedInterfaceSetup => exact established.1
  | bulkPhaseCalculation =>
      exact
        context
          |>.established_boundary_majorana_reconstructs_bulk_phase_calculation
            established
  | majoranaPhaseSelected => exact established.2.1.1
  | trivialPhaseSelected => exact established.2.1.2.1
  | bothBulkPhasesGapped =>
      exact ⟨established.2.1.2.2.1, established.2.1.2.2.2⟩
  | boundaryModeCalculation =>
      exact
        context
          |>.established_boundary_majorana_reconstructs_boundary_mode_calculation
            established
  | boundaryEquationSolved => exact established.2.2.1
  | modeLocalized => exact established.2.2.2.1
  | modeAtZeroEnergy => exact established.2.2.2.2.1
  | modeSelfConjugate => exact established.2.2.2.2.2
  | establishedBoundaryMajorana => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BoundaryMajoranaInterpretation
        Theory World Description System Hamiltonian Phase
          Interface Mode Regime)
    {theory : Theory}
    {world : World}
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (selectedSetup :
      context.SelectedBoundaryMajoranaSetupAt calculation)
    (theoryUse :
      interpretation.theoryUsesBoundaryMajoranaModel theory calculation)
    (worldRepresentation :
      interpretation.boundaryMajoranaModelRepresentsWorld calculation world)
    (theoryTransfer :
      ∀ claim, context.SharedClaimHoldsAt calculation claim →
        interpretation.theoryClaim theory calculation claim)
    (worldTransfer :
      ∀ claim, context.SharedClaimHoldsAt calculation claim →
        interpretation.physicalClaim world calculation claim) :
    context.TheoryModelGroundingAt
      interpretation theory world calculation := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        calculation (boundaryMajoranaTheoryAt theory calculation) () ∧
      semantics.ModelConclusionsAreWorldSound
        calculation (boundaryMajoranaWorldAt world calculation) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_boundary_majorana_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BoundaryMajoranaInterpretation
        Theory World Description System Hamiltonian Phase
          Interface Mode Regime)
    {theory : Theory}
    {world : World}
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world calculation) :
    context.SelectedBoundaryMajoranaSetupAt calculation :=
  grounding.1.1.2.1

theorem established_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BoundaryMajoranaInterpretation
        Theory World Description System Hamiltonian Phase
          Interface Mode Regime)
    {theory : Theory}
    {world : World}
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (established :
      context.EstablishedBoundaryMajoranaModeAt calculation)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world calculation) :
    context.TheoryModelGroundedBoundaryMajoranaModeAt
      interpretation theory world calculation :=
  ⟨established, grounding⟩

theorem grounded_boundary_majorana_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BoundaryMajoranaInterpretation
        Theory World Description System Hamiltonian Phase
          Interface Mode Regime}
    {theory : Theory}
    {world : World}
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (grounded :
      context.TheoryModelGroundedBoundaryMajoranaModeAt
        interpretation theory world calculation) :
    context.BoundaryMajoranaRouteApplicableAt calculation :=
  context.established_boundary_majorana_exposes_complete_route grounded.1

theorem grounded_boundary_majorana_exposes_distinct_selected_phases
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BoundaryMajoranaInterpretation
        Theory World Description System Hamiltonian Phase
          Interface Mode Regime}
    {theory : Theory}
    {world : World}
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (grounded :
      context.TheoryModelGroundedBoundaryMajoranaModeAt
        interpretation theory world calculation) :
    calculation.majoranaPhase ≠ calculation.trivialPhase :=
  context.established_boundary_majorana_exposes_distinct_selected_phases
    grounded.1

theorem grounded_boundary_majorana_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BoundaryMajoranaInterpretation
        Theory World Description System Hamiltonian Phase
          Interface Mode Regime}
    {theory : Theory}
    {world : World}
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (grounded :
      context.TheoryModelGroundedBoundaryMajoranaModeAt
        interpretation theory world calculation) :
    context.TheoryModelGroundingAt
      interpretation theory world calculation :=
  grounded.2

theorem grounded_boundary_majorana_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BoundaryMajoranaInterpretation
        Theory World Description System Hamiltonian Phase
          Interface Mode Regime)
    {theory : Theory}
    {world : World}
    {calculation :
      BoundaryMajoranaCalculationModel
        Description System Hamiltonian Phase Interface Mode Regime}
    (grounded :
      context.TheoryModelGroundedBoundaryMajoranaModeAt
        interpretation theory world calculation) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (boundaryMajoranaTheoryAt theory calculation)
          claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (boundaryMajoranaWorldAt world calculation)
          claim () := by
  intro claim
  have claimConclusion :=
    context.established_boundary_majorana_realizes_every_shared_claim
      grounded.1 claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        calculation claim () :=
    ⟨context.established_boundary_majorana_exposes_selected_semantics
        grounded.1,
      claimConclusion⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        calculation (boundaryMajoranaTheoryAt theory calculation)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        calculation (boundaryMajoranaWorldAt world calculation)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

inductive TestDescription where
  | selected
deriving DecidableEq

inductive TestSystem where
  | wire
deriving DecidableEq

inductive TestHamiltonian where
  | majorana
  | trivial
deriving DecidableEq

inductive TestPhase where
  | majorana
  | trivial
deriving DecidableEq

inductive TestInterface where
  | boundary
deriving DecidableEq

inductive TestMode where
  | candidate
deriving DecidableEq

inductive TestRegime where
  | selected
deriving DecidableEq

def setupWithoutBulkClassification :
    BoundaryMajoranaModeContext
      TestDescription TestSystem TestHamiltonian TestPhase
        TestInterface TestMode TestRegime where
  selectedDescription := .selected
  selectedSystem := .wire
  selectedMajoranaHamiltonian := .majorana
  selectedTrivialHamiltonian := .trivial
  selectedMajoranaPhase := .majorana
  selectedTrivialPhase := .trivial
  selectedInterface := .boundary
  selectedMode := .candidate
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  descriptionModelsSystem := fun _ _ _ => True
  hamiltonianGovernsSystem := fun _ _ _ => True
  superconductingSystem := fun _ _ => True
  phasesPhysicallyDistinct := fun first second => first ≠ second
  interfaceSeparatesPhases := fun _ _ _ _ => True
  phaseSelectedByBulkCriterion := fun _ _ _ _ => False
  bulkSpectrumGapped := fun _ _ => False
  modeSolvesBoundaryEquation := fun _ _ _ _ => False
  modeLocalizedAt := fun _ _ _ => False
  modeAtZeroEnergyFor := fun _ _ _ => False
  modeSelfConjugate := fun _ => False

def vacuousCalculationsWithoutSetup :
    BoundaryMajoranaModeContext
      TestDescription TestSystem TestHamiltonian TestPhase
        TestInterface TestMode TestRegime where
  selectedDescription := .selected
  selectedSystem := .wire
  selectedMajoranaHamiltonian := .majorana
  selectedTrivialHamiltonian := .trivial
  selectedMajoranaPhase := .majorana
  selectedTrivialPhase := .trivial
  selectedInterface := .boundary
  selectedMode := .candidate
  selectedRegime := .selected
  validity := { validAt := fun _ _ => False }
  descriptionModelsSystem := fun _ _ _ => False
  hamiltonianGovernsSystem := fun _ _ _ => False
  superconductingSystem := fun _ _ => False
  phasesPhysicallyDistinct := fun _ _ => False
  interfaceSeparatesPhases := fun _ _ _ _ => False
  phaseSelectedByBulkCriterion := fun _ _ _ _ => False
  bulkSpectrumGapped := fun _ _ => False
  modeSolvesBoundaryEquation := fun _ _ _ _ => False
  modeLocalizedAt := fun _ _ _ => False
  modeAtZeroEnergyFor := fun _ _ _ => False
  modeSelfConjugate := fun _ => False

def vacuousCalculationsWithoutSetupModel :
    BoundaryMajoranaCalculationModel
      TestDescription TestSystem TestHamiltonian TestPhase
        TestInterface TestMode TestRegime :=
  vacuousCalculationsWithoutSetup.modelAt
    .selected .wire .majorana .trivial
      .majorana .trivial .boundary .candidate .selected

/--
Both implication-valued calculations can hold with a false interface setup,
so they do not by themselves exhibit a direct boundary-Majorana mode.
-/
theorem implication_valued_bulk_and_boundary_calculations_without_setup_are_not_directly_nonvacuous :
    vacuousCalculationsWithoutSetup.ModelBulkPhaseCalculationAt
        vacuousCalculationsWithoutSetupModel ∧
      vacuousCalculationsWithoutSetup.ModelBoundaryModeCalculationAt
          vacuousCalculationsWithoutSetupModel ∧
        ¬(vacuousCalculationsWithoutSetupModel
          |>.NonvacuousBoundaryMajoranaModeAt) := by
  refine ⟨?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro nonvacuous
    exact nonvacuous.1

theorem an_interface_setup_does_not_supply_a_bulk_phase_calculation :
    setupWithoutBulkClassification.BoundaryMajoranaSetupAt
        .selected .wire .majorana .trivial
          .majorana .trivial .boundary .selected ∧
      ¬setupWithoutBulkClassification.phaseSelectedByBulkCriterion
        .selected .majorana .majorana .selected := by
  exact
    ⟨⟨trivial, trivial, trivial, trivial, trivial,
      by
        show TestPhase.majorana ≠ TestPhase.trivial
        decide,
      by
        show TestPhase.majorana ≠ TestPhase.trivial
        decide,
      trivial⟩, id⟩

def classifiedBulkWithoutBoundaryMode :
    BoundaryMajoranaModeContext
      TestDescription TestSystem TestHamiltonian TestPhase
        TestInterface TestMode TestRegime where
  selectedDescription := .selected
  selectedSystem := .wire
  selectedMajoranaHamiltonian := .majorana
  selectedTrivialHamiltonian := .trivial
  selectedMajoranaPhase := .majorana
  selectedTrivialPhase := .trivial
  selectedInterface := .boundary
  selectedMode := .candidate
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  descriptionModelsSystem := fun _ _ _ => True
  hamiltonianGovernsSystem := fun _ _ _ => True
  superconductingSystem := fun _ _ => True
  phasesPhysicallyDistinct := fun first second => first ≠ second
  interfaceSeparatesPhases := fun _ _ _ _ => True
  phaseSelectedByBulkCriterion := fun _ _ _ _ => True
  bulkSpectrumGapped := fun _ _ => True
  modeSolvesBoundaryEquation := fun _ _ _ _ => False
  modeLocalizedAt := fun _ _ _ => False
  modeAtZeroEnergyFor := fun _ _ _ => False
  modeSelfConjugate := fun _ => False

def classifiedBulkWithoutBoundaryModeModel :
    BoundaryMajoranaCalculationModel
      TestDescription TestSystem TestHamiltonian TestPhase
        TestInterface TestMode TestRegime :=
  classifiedBulkWithoutBoundaryMode.modelAt
    .selected .wire .majorana .trivial .majorana .trivial
      .boundary .candidate .selected

theorem two_classified_gapped_phases_do_not_supply_a_boundary_majorana :
    classifiedBulkWithoutBoundaryMode.phaseSelectedByBulkCriterion
        .selected .majorana .majorana .selected ∧
      classifiedBulkWithoutBoundaryMode.phaseSelectedByBulkCriterion
        .selected .trivial .trivial .selected ∧
      classifiedBulkWithoutBoundaryMode.bulkSpectrumGapped
        .majorana .selected ∧
      classifiedBulkWithoutBoundaryMode.bulkSpectrumGapped
        .trivial .selected ∧
      ¬classifiedBulkWithoutBoundaryMode.modeLocalizedAt
        .candidate .boundary .selected := by
  exact ⟨trivial, trivial, trivial, trivial, id⟩

/--
Two classified gapped phases and their separating interface do not by
themselves realize a structural explanation of a boundary Majorana mode. The
separate boundary-equation calculation remains indispensable.
-/
theorem classified_gapped_bulk_without_boundary_solution_is_not_structural_boundary_majorana_explanation :
    classifiedBulkWithoutBoundaryMode.ModelSetupAt
        classifiedBulkWithoutBoundaryModeModel ∧
      classifiedBulkWithoutBoundaryMode.BulkPhaseOutputsAt
          classifiedBulkWithoutBoundaryModeModel ∧
        ¬classifiedBulkWithoutBoundaryMode.DirectStructuralBoundaryMajoranaExplanationAt
          classifiedBulkWithoutBoundaryModeModel := by
  refine ⟨?_, ?_, ?_⟩
  · exact
      ⟨trivial, trivial, trivial, trivial, trivial,
        (by
          show TestPhase.majorana ≠ TestPhase.trivial
          decide),
        (by
          show TestPhase.majorana ≠ TestPhase.trivial
          decide),
        trivial⟩
  · exact ⟨trivial, trivial, trivial, trivial⟩
  · intro explanation
    have obtains :=
      structural_explanation_entails_explained_phenomenon
        (classifiedBulkWithoutBoundaryMode.toStructuralExplanationContext
          classifiedBulkWithoutBoundaryModeModel)
        classifiedBulkWithoutBoundaryModeModel
        (classifiedBulkWithoutBoundaryModeModel
          |>.selectedLocalizedZeroEnergySelfConjugateModePhenomenon)
        classifiedBulkWithoutBoundaryModeModel.regime explanation
    exact obtains.2.2.2.1

structure ReducedBoundaryModeReadout where
  localizationDistance : Nat
  localizationLength : Nat
  excitationEnergy : Nat
  originalAmplitude : Int
  conjugatedAmplitude : Int

def localizedNonMajoranaReadout : ReducedBoundaryModeReadout where
  localizationDistance := 1
  localizationLength := 2
  excitationEnergy := 0
  originalAmplitude := 1
  conjugatedAmplitude := -1

def localizedZeroModeWithoutSelfConjugacy :
    BoundaryMajoranaModeContext
      TestDescription TestSystem TestHamiltonian TestPhase
        TestInterface TestMode TestRegime where
  selectedDescription := .selected
  selectedSystem := .wire
  selectedMajoranaHamiltonian := .majorana
  selectedTrivialHamiltonian := .trivial
  selectedMajoranaPhase := .majorana
  selectedTrivialPhase := .trivial
  selectedInterface := .boundary
  selectedMode := .candidate
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  descriptionModelsSystem := fun _ _ _ => True
  hamiltonianGovernsSystem := fun _ _ _ => True
  superconductingSystem := fun _ _ => True
  phasesPhysicallyDistinct := fun first second => first ≠ second
  interfaceSeparatesPhases := fun _ _ _ _ => True
  phaseSelectedByBulkCriterion := fun _ _ _ _ => True
  bulkSpectrumGapped := fun _ _ => True
  modeSolvesBoundaryEquation := fun _ _ _ _ => True
  modeLocalizedAt := fun _ _ _ =>
    localizedNonMajoranaReadout.localizationDistance <
      localizedNonMajoranaReadout.localizationLength
  modeAtZeroEnergyFor := fun _ _ _ =>
    localizedNonMajoranaReadout.excitationEnergy = 0
  modeSelfConjugate := fun _ =>
    localizedNonMajoranaReadout.conjugatedAmplitude =
      localizedNonMajoranaReadout.originalAmplitude

theorem a_localized_zero_mode_need_not_be_a_majorana_mode :
    localizedZeroModeWithoutSelfConjugacy.modeLocalizedAt
        .candidate .boundary .selected ∧
      localizedZeroModeWithoutSelfConjugacy.modeAtZeroEnergyFor
        .candidate .selected .selected ∧
      ¬localizedZeroModeWithoutSelfConjugacy.modeSelfConjugate
        .candidate := by
  refine ⟨?_, ?_, ?_⟩
  · change (1 : Nat) < 2
    decide
  · change (0 : Nat) = 0
    rfl
  · intro conjugacy
    have impossible : (-1 : Int) = 1 := conjugacy
    cases impossible

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def establishedContext :
    BoundaryMajoranaModeContext
      TestDescription TestSystem TestHamiltonian TestPhase
        TestInterface TestMode TestRegime where
  selectedDescription := .selected
  selectedSystem := .wire
  selectedMajoranaHamiltonian := .majorana
  selectedTrivialHamiltonian := .trivial
  selectedMajoranaPhase := .majorana
  selectedTrivialPhase := .trivial
  selectedInterface := .boundary
  selectedMode := .candidate
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  descriptionModelsSystem := fun _ _ _ => True
  hamiltonianGovernsSystem := fun _ _ _ => True
  superconductingSystem := fun _ _ => True
  phasesPhysicallyDistinct := fun first second => first ≠ second
  interfaceSeparatesPhases := fun _ _ _ _ => True
  phaseSelectedByBulkCriterion := fun _ _ _ _ => True
  bulkSpectrumGapped := fun _ _ => True
  modeSolvesBoundaryEquation := fun _ _ _ _ => True
  modeLocalizedAt := fun _ _ _ => True
  modeAtZeroEnergyFor := fun _ _ _ => True
  modeSelfConjugate := fun _ => True

def nominalSamePhaseContext :
    BoundaryMajoranaModeContext
      TestDescription TestSystem TestHamiltonian TestPhase
        TestInterface TestMode TestRegime where
  selectedDescription := .selected
  selectedSystem := .wire
  selectedMajoranaHamiltonian := .majorana
  selectedTrivialHamiltonian := .trivial
  selectedMajoranaPhase := .majorana
  selectedTrivialPhase := .majorana
  selectedInterface := .boundary
  selectedMode := .candidate
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  descriptionModelsSystem := fun _ _ _ => True
  hamiltonianGovernsSystem := fun _ _ _ => True
  superconductingSystem := fun _ _ => True
  phasesPhysicallyDistinct := fun _ _ => True
  interfaceSeparatesPhases := fun _ _ _ _ => True
  phaseSelectedByBulkCriterion := fun _ _ _ _ => True
  bulkSpectrumGapped := fun _ _ => True
  modeSolvesBoundaryEquation := fun _ _ _ _ => True
  modeLocalizedAt := fun _ _ _ => True
  modeAtZeroEnergyFor := fun _ _ _ => True
  modeSelfConjugate := fun _ => True

def nominalSamePhaseModel :
    BoundaryMajoranaCalculationModel
      TestDescription TestSystem TestHamiltonian TestPhase
        TestInterface TestMode TestRegime :=
  nominalSamePhaseContext.modelAt
    .selected .wire .majorana .trivial
      .majorana .majorana .boundary .candidate .selected

/-- Nominal phase and interface predicates cannot turn one phase into two. -/
theorem same_phase_roles_cannot_make_boundary_majorana_route_applicable :
    ¬nominalSamePhaseContext.BoundaryMajoranaRouteApplicableAt
      nominalSamePhaseModel := by
  intro applicable
  rcases applicable.1.2 with
    ⟨_, _, _, _, _, _, distinctPhases, _⟩
  exact distinctPhases rfl

def rejectingInterpretation :
    BoundaryMajoranaInterpretation
      TestTheory TestWorld TestDescription TestSystem TestHamiltonian
        TestPhase TestInterface TestMode TestRegime where
  theoryUsesBoundaryMajoranaModel := fun _ _ => False
  boundaryMajoranaModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

def establishedModel :
    BoundaryMajoranaCalculationModel
      TestDescription TestSystem TestHamiltonian TestPhase
        TestInterface TestMode TestRegime :=
  establishedContext.modelAt
    .selected .wire .majorana .trivial
      .majorana .trivial .boundary .candidate .selected

theorem a_completed_boundary_mode_calculation_does_not_supply_grounding :
    establishedContext.EstablishedBoundaryMajoranaModeAt establishedModel ∧
      ¬establishedContext.TheoryModelGroundingAt
        rejectingInterpretation .selected .selected establishedModel := by
  constructor
  · apply establishedContext.applicable_route_establishes_boundary_majorana_mode
    apply establishedContext.setup_bulk_and_boundary_calculations_make_route_applicable
        (calculation := establishedModel)
    · rfl
    · exact
        ⟨trivial, trivial, trivial, trivial, trivial,
          by
            show TestPhase.majorana ≠ TestPhase.trivial
            decide,
          by
            show TestPhase.majorana ≠ TestPhase.trivial
            decide,
          trivial⟩
    · intro _
      exact ⟨trivial, trivial, trivial, trivial⟩
    · intro _ _
      exact ⟨trivial, trivial, trivial, trivial⟩
  · intro grounding
    exact grounding.1.1.2.2

def acceptingInterpretation :
    BoundaryMajoranaInterpretation
      TestTheory TestWorld TestDescription TestSystem TestHamiltonian
        TestPhase TestInterface TestMode TestRegime where
  theoryUsesBoundaryMajoranaModel := fun _ _ => True
  boundaryMajoranaModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def unclassifiedModel :
    BoundaryMajoranaCalculationModel
      TestDescription TestSystem TestHamiltonian TestPhase
        TestInterface TestMode TestRegime :=
  setupWithoutBulkClassification.modelAt
    .selected .wire .majorana .trivial
      .majorana .trivial .boundary .candidate .selected

def unclassifiedModelGrounding :
    setupWithoutBulkClassification.TheoryModelGroundingAt
      acceptingInterpretation .selected .selected unclassifiedModel := by
  apply
    setupWithoutBulkClassification.theory_model_inputs_establish_grounding
      acceptingInterpretation (calculation := unclassifiedModel)
  · refine ⟨rfl, ?_⟩
    exact
      ⟨trivial, trivial, trivial, trivial, trivial,
        by
          show TestPhase.majorana ≠ TestPhase.trivial
          decide,
        by
          show TestPhase.majorana ≠ TestPhase.trivial
          decide,
        trivial⟩
  · trivial
  · trivial
  · intro _ _
    trivial
  · intro _ _
    trivial

/--
The exact selected interface setup can be grounded while every later bulk and
boundary output, and hence the established result, remains false.
-/
theorem selected_boundary_majorana_setup_can_ground_without_outputs :
    setupWithoutBulkClassification.SelectedBoundaryMajoranaSetupAt
        unclassifiedModel ∧
      setupWithoutBulkClassification.TheoryModelGroundingAt
          acceptingInterpretation .selected .selected unclassifiedModel ∧
        ¬setupWithoutBulkClassification.BulkPhaseOutputsAt
            unclassifiedModel ∧
          ¬setupWithoutBulkClassification.EstablishedBoundaryMajoranaModeAt
            unclassifiedModel := by
  refine ⟨?_, unclassifiedModelGrounding, ?_, ?_⟩
  · exact
      setupWithoutBulkClassification
        |>.theory_model_grounding_exposes_selected_boundary_majorana_setup
          acceptingInterpretation unclassifiedModelGrounding
  · intro outputs
    exact outputs.1
  · intro established
    exact established.2.1.1

theorem theory_model_grounding_does_not_supply_technical_route :
    setupWithoutBulkClassification.TheoryModelGroundingAt
        acceptingInterpretation .selected .selected unclassifiedModel ∧
      ¬setupWithoutBulkClassification.BoundaryMajoranaRouteApplicableAt
        unclassifiedModel := by
  constructor
  · exact unclassifiedModelGrounding
  · intro route
    exact (route.2.1 route.1.2).1

/-- Direct output predicates cannot replace the selected physical setup. -/
theorem all_boundary_outputs_without_selected_setup_cannot_ground :
    nominalSamePhaseContext.BulkPhaseOutputsAt nominalSamePhaseModel ∧
      nominalSamePhaseContext.BoundaryModeOutputsAt nominalSamePhaseModel ∧
        ¬nominalSamePhaseContext.TheoryModelGroundingAt
          acceptingInterpretation .selected .selected nominalSamePhaseModel := by
  refine
    ⟨⟨trivial, trivial, trivial, trivial⟩,
      ⟨trivial, trivial, trivial, trivial⟩, ?_⟩
  intro grounding
  have selectedSetup :=
    nominalSamePhaseContext
      |>.theory_model_grounding_exposes_selected_boundary_majorana_setup
        acceptingInterpretation grounding
  rcases selectedSetup.2 with
    ⟨_, _, _, _, _, _, distinctSelectedPhases, _⟩
  exact distinctSelectedPhases rfl

theorem theory_and_world_claims_do_not_reconstruct_technical_route :
    let semantics :=
      setupWithoutBulkClassification.toTheoryModelContext
        acceptingInterpretation
    semantics.theoryEntails
        (boundaryMajoranaTheoryAt TestTheory.selected unclassifiedModel)
        .establishedBoundaryMajorana () ∧
      semantics.trueIn
          (boundaryMajoranaWorldAt TestWorld.selected unclassifiedModel)
          .establishedBoundaryMajorana () ∧
        ¬setupWithoutBulkClassification.BoundaryMajoranaRouteApplicableAt
          unclassifiedModel := by
  exact
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
      fun route => (route.2.1 route.1.2).1⟩

/-!
The completed endpoint, reconstructed route, and ordinary structural
explanation do not determine which paper-local derivation obtained.
-/
theorem
    completed_boundary_majorana_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    establishedContext.BoundaryMajoranaRouteApplicableAt establishedModel ∧
      establishedContext.EstablishedBoundaryMajoranaModeAt establishedModel ∧
        establishedContext.DirectStructuralBoundaryMajoranaExplanationAt
            establishedModel ∧
          ¬(establishedContext
            |>.DirectSourceStructuralBoundaryMajoranaExplanationAt
              establishedModel () (fun _ : Unit => False)) := by
  have established :=
    a_completed_boundary_mode_calculation_does_not_supply_grounding.1
  have route :=
    establishedContext
      |>.established_boundary_majorana_exposes_complete_route established
  have ordinary :=
    establishedContext
      |>.applicable_route_realizes_structural_boundary_majorana_explanation
        route
  refine ⟨route, established, ordinary, ?_⟩
  intro sourced
  exact
    establishedContext
      |>.source_structural_boundary_majorana_explanation_exposes_derivation
        sourced

inductive PhysicalBoundaryDescription where
  | kitaevChain
  | helicalWire
  | quantumSpinHallJunction
deriving DecidableEq, Repr

inductive PhysicalBoundarySystem where
  | spinlessChain
  | semiconductorWire
  | quantumSpinHallEdge
deriving DecidableEq, Repr

inductive PhysicalBoundaryHamiltonian where
  | chainTopological
  | chainTrivial
  | wireSpinGap
  | wireSuperconducting
  | surfaceSuperconducting
  | surfaceMagnetic
deriving DecidableEq, Repr

inductive PhysicalBoundaryPhase where
  | chainTopological
  | chainTrivial
  | wireSpinGap
  | wireSuperconducting
  | surfaceSuperconducting
  | surfaceMagnetic
deriving DecidableEq, Repr

inductive PhysicalBoundaryInterface where
  | chainEnd
  | chemicalPotentialDomainWall
  | superconductingMagneticInterface
deriving DecidableEq, Repr

inductive PhysicalBoundaryMode where
  | chainEndMajorana
  | wireDomainWallMajorana
  | surfaceInterfaceMajorana
  | ordinaryZeroMode
deriving DecidableEq, Repr

inductive PhysicalBoundaryRegime where
  | chainGapped
  | helicalWireGapped
  | interfaceGapped
deriving DecidableEq, Repr

def physicalKitaevBoundaryContext :
    BoundaryMajoranaModeContext
      PhysicalBoundaryDescription PhysicalBoundarySystem
        PhysicalBoundaryHamiltonian PhysicalBoundaryPhase
          PhysicalBoundaryInterface PhysicalBoundaryMode
            PhysicalBoundaryRegime where
  selectedDescription := .kitaevChain
  selectedSystem := .spinlessChain
  selectedMajoranaHamiltonian := .chainTopological
  selectedTrivialHamiltonian := .chainTrivial
  selectedMajoranaPhase := .chainTopological
  selectedTrivialPhase := .chainTrivial
  selectedInterface := .chainEnd
  selectedMode := .chainEndMajorana
  selectedRegime := .chainGapped
  validity :=
    { validAt := fun description regime =>
        match description, regime with
        | .kitaevChain, .chainGapped => True
        | .helicalWire, .helicalWireGapped => True
        | .quantumSpinHallJunction, .interfaceGapped => True
        | _, _ => False }
  descriptionModelsSystem := fun description system regime =>
    match description, system, regime with
    | .kitaevChain, .spinlessChain, .chainGapped => True
    | .helicalWire, .semiconductorWire, .helicalWireGapped => True
    | .quantumSpinHallJunction, .quantumSpinHallEdge,
        .interfaceGapped => True
    | _, _, _ => False
  hamiltonianGovernsSystem := fun hamiltonian system regime =>
    match hamiltonian, system, regime with
    | .chainTopological, .spinlessChain, .chainGapped => True
    | .chainTrivial, .spinlessChain, .chainGapped => True
    | .wireSpinGap, .semiconductorWire, .helicalWireGapped => True
    | .wireSuperconducting, .semiconductorWire, .helicalWireGapped => True
    | .surfaceSuperconducting, .quantumSpinHallEdge,
        .interfaceGapped => True
    | .surfaceMagnetic, .quantumSpinHallEdge, .interfaceGapped => True
    | _, _, _ => False
  superconductingSystem := fun system regime =>
    match system, regime with
    | .spinlessChain, .chainGapped => True
    | .semiconductorWire, .helicalWireGapped => True
    | .quantumSpinHallEdge, .interfaceGapped => True
    | _, _ => False
  phasesPhysicallyDistinct := fun first second => first ≠ second
  interfaceSeparatesPhases := fun boundary first second regime =>
    match boundary, first, second, regime with
    | .chainEnd, .chainTopological, .chainTrivial,
        .chainGapped => True
    | .chemicalPotentialDomainWall, .wireSpinGap,
        .wireSuperconducting, .helicalWireGapped => True
    | .superconductingMagneticInterface, .surfaceSuperconducting,
        .surfaceMagnetic, .interfaceGapped => True
    | _, _, _, _ => False
  phaseSelectedByBulkCriterion := fun description hamiltonian phase regime =>
    match description, hamiltonian, phase, regime with
    | .kitaevChain, .chainTopological, .chainTopological,
        .chainGapped => True
    | .kitaevChain, .chainTrivial, .chainTrivial,
        .chainGapped => True
    | .helicalWire, .wireSpinGap, .wireSpinGap,
        .helicalWireGapped => True
    | .helicalWire, .wireSuperconducting, .wireSuperconducting,
        .helicalWireGapped => True
    | .quantumSpinHallJunction, .surfaceSuperconducting,
        .surfaceSuperconducting, .interfaceGapped => True
    | .quantumSpinHallJunction, .surfaceMagnetic,
        .surfaceMagnetic, .interfaceGapped => True
    | _, _, _, _ => False
  bulkSpectrumGapped := fun hamiltonian regime =>
    match hamiltonian, regime with
    | .chainTopological, .chainGapped => True
    | .chainTrivial, .chainGapped => True
    | .wireSpinGap, .helicalWireGapped => True
    | .wireSuperconducting, .helicalWireGapped => True
    | .surfaceSuperconducting, .interfaceGapped => True
    | .surfaceMagnetic, .interfaceGapped => True
    | _, _ => False
  modeSolvesBoundaryEquation := fun mode boundary description regime =>
    match mode, boundary, description, regime with
    | .chainEndMajorana, .chainEnd, .kitaevChain,
        .chainGapped => True
    | .wireDomainWallMajorana, .chemicalPotentialDomainWall,
        .helicalWire, .helicalWireGapped => True
    | .surfaceInterfaceMajorana, .superconductingMagneticInterface,
        .quantumSpinHallJunction, .interfaceGapped => True
    | _, _, _, _ => False
  modeLocalizedAt := fun mode boundary regime =>
    match mode, boundary, regime with
    | .chainEndMajorana, .chainEnd, .chainGapped => True
    | .wireDomainWallMajorana, .chemicalPotentialDomainWall,
        .helicalWireGapped => True
    | .surfaceInterfaceMajorana, .superconductingMagneticInterface,
        .interfaceGapped => True
    | _, _, _ => False
  modeAtZeroEnergyFor := fun mode description regime =>
    match mode, description, regime with
    | .chainEndMajorana, .kitaevChain, .chainGapped => True
    | .wireDomainWallMajorana, .helicalWire, .helicalWireGapped => True
    | .surfaceInterfaceMajorana, .quantumSpinHallJunction,
        .interfaceGapped => True
    | _, _, _ => False
  modeSelfConjugate := fun mode =>
    match mode with
    | .chainEndMajorana | .wireDomainWallMajorana |
        .surfaceInterfaceMajorana => True
    | .ordinaryZeroMode => False

def physicalKitaevBoundaryModel :
    BoundaryMajoranaCalculationModel
      PhysicalBoundaryDescription PhysicalBoundarySystem
        PhysicalBoundaryHamiltonian PhysicalBoundaryPhase
          PhysicalBoundaryInterface PhysicalBoundaryMode
            PhysicalBoundaryRegime :=
  physicalKitaevBoundaryContext.modelAt
    .kitaevChain .spinlessChain .chainTopological .chainTrivial
      .chainTopological .chainTrivial .chainEnd .chainEndMajorana
        .chainGapped

def physicalTopologicalBulkWithoutBoundaryContext :
    BoundaryMajoranaModeContext
      PhysicalBoundaryDescription PhysicalBoundarySystem
        PhysicalBoundaryHamiltonian PhysicalBoundaryPhase
          PhysicalBoundaryInterface PhysicalBoundaryMode
            PhysicalBoundaryRegime :=
  { physicalKitaevBoundaryContext with
    modeSolvesBoundaryEquation := fun mode boundary description regime =>
      match mode, boundary, description, regime with
      | .wireDomainWallMajorana, .chemicalPotentialDomainWall,
          .helicalWire, .helicalWireGapped => True
      | .surfaceInterfaceMajorana, .superconductingMagneticInterface,
          .quantumSpinHallJunction, .interfaceGapped => True
      | _, _, _, _ => False }

def physicalTopologicalBulkWithoutBoundaryModel :
    BoundaryMajoranaCalculationModel
      PhysicalBoundaryDescription PhysicalBoundarySystem
        PhysicalBoundaryHamiltonian PhysicalBoundaryPhase
          PhysicalBoundaryInterface PhysicalBoundaryMode
            PhysicalBoundaryRegime :=
  physicalTopologicalBulkWithoutBoundaryContext.modelAt
    .kitaevChain .spinlessChain .chainTopological .chainTrivial
      .chainTopological .chainTrivial .chainEnd .chainEndMajorana
        .chainGapped

def physicalOrdinaryZeroModeContext :
    BoundaryMajoranaModeContext
      PhysicalBoundaryDescription PhysicalBoundarySystem
        PhysicalBoundaryHamiltonian PhysicalBoundaryPhase
          PhysicalBoundaryInterface PhysicalBoundaryMode
            PhysicalBoundaryRegime :=
  { physicalKitaevBoundaryContext with
    selectedMode := .ordinaryZeroMode
    modeSolvesBoundaryEquation := fun mode boundary description regime =>
      match mode, boundary, description, regime with
      | .ordinaryZeroMode, .chainEnd, .kitaevChain,
          .chainGapped => True
      | _, _, _, _ => False
    modeLocalizedAt := fun mode boundary regime =>
      match mode, boundary, regime with
      | .ordinaryZeroMode, .chainEnd, .chainGapped => True
      | _, _, _ => False
    modeAtZeroEnergyFor := fun mode description regime =>
      match mode, description, regime with
      | .ordinaryZeroMode, .kitaevChain, .chainGapped => True
      | _, _, _ => False }

def physicalOrdinaryZeroModeModel :
    BoundaryMajoranaCalculationModel
      PhysicalBoundaryDescription PhysicalBoundarySystem
        PhysicalBoundaryHamiltonian PhysicalBoundaryPhase
          PhysicalBoundaryInterface PhysicalBoundaryMode
            PhysicalBoundaryRegime :=
  physicalOrdinaryZeroModeContext.modelAt
    .kitaevChain .spinlessChain .chainTopological .chainTrivial
      .chainTopological .chainTrivial .chainEnd .ordinaryZeroMode
        .chainGapped

def helicalWireMajoranaControlContext :
    BoundaryMajoranaModeContext
      PhysicalBoundaryDescription PhysicalBoundarySystem
        PhysicalBoundaryHamiltonian PhysicalBoundaryPhase
          PhysicalBoundaryInterface PhysicalBoundaryMode
            PhysicalBoundaryRegime :=
  { physicalKitaevBoundaryContext with
    selectedDescription := .helicalWire
    selectedSystem := .semiconductorWire
    selectedMajoranaHamiltonian := .wireSpinGap
    selectedTrivialHamiltonian := .wireSuperconducting
    selectedMajoranaPhase := .wireSpinGap
    selectedTrivialPhase := .wireSuperconducting
    selectedInterface := .chemicalPotentialDomainWall
    selectedMode := .wireDomainWallMajorana
    selectedRegime := .helicalWireGapped }

def helicalWireMajoranaControlModel :
    BoundaryMajoranaCalculationModel
      PhysicalBoundaryDescription PhysicalBoundarySystem
        PhysicalBoundaryHamiltonian PhysicalBoundaryPhase
          PhysicalBoundaryInterface PhysicalBoundaryMode
            PhysicalBoundaryRegime :=
  helicalWireMajoranaControlContext.modelAt
    .helicalWire .semiconductorWire .wireSpinGap .wireSuperconducting
      .wireSpinGap .wireSuperconducting .chemicalPotentialDomainWall
        .wireDomainWallMajorana .helicalWireGapped

def fuKaneMajoranaControlContext :
    BoundaryMajoranaModeContext
      PhysicalBoundaryDescription PhysicalBoundarySystem
        PhysicalBoundaryHamiltonian PhysicalBoundaryPhase
          PhysicalBoundaryInterface PhysicalBoundaryMode
            PhysicalBoundaryRegime :=
  { physicalKitaevBoundaryContext with
    selectedDescription := .quantumSpinHallJunction
    selectedSystem := .quantumSpinHallEdge
    selectedMajoranaHamiltonian := .surfaceSuperconducting
    selectedTrivialHamiltonian := .surfaceMagnetic
    selectedMajoranaPhase := .surfaceSuperconducting
    selectedTrivialPhase := .surfaceMagnetic
    selectedInterface := .superconductingMagneticInterface
    selectedMode := .surfaceInterfaceMajorana
    selectedRegime := .interfaceGapped }

def fuKaneMajoranaControlModel :
    BoundaryMajoranaCalculationModel
      PhysicalBoundaryDescription PhysicalBoundarySystem
        PhysicalBoundaryHamiltonian PhysicalBoundaryPhase
          PhysicalBoundaryInterface PhysicalBoundaryMode
            PhysicalBoundaryRegime :=
  fuKaneMajoranaControlContext.modelAt
    .quantumSpinHallJunction .quantumSpinHallEdge
      .surfaceSuperconducting .surfaceMagnetic .surfaceSuperconducting
        .surfaceMagnetic .superconductingMagneticInterface
          .surfaceInterfaceMajorana .interfaceGapped

theorem boundary_majorana_distinguishes_systems_phases_interfaces_modes_and_controls :
    physicalKitaevBoundaryModel.system ≠
        helicalWireMajoranaControlModel.system ∧
      physicalKitaevBoundaryModel.majoranaPhase ≠
          physicalKitaevBoundaryModel.trivialPhase ∧
        physicalKitaevBoundaryModel.majoranaHamiltonian ≠
            physicalKitaevBoundaryModel.trivialHamiltonian ∧
          physicalKitaevBoundaryModel.interface ≠
              fuKaneMajoranaControlModel.interface ∧
            physicalKitaevBoundaryModel.mode ≠
                physicalOrdinaryZeroModeModel.mode ∧
              physicalTopologicalBulkWithoutBoundaryModel.phaseSelectedByBulkCriterion
                  .kitaevChain .chainTopological .chainTopological
                    .chainGapped ∧
                ¬physicalTopologicalBulkWithoutBoundaryModel.modeSolvesBoundaryEquation
                    .chainEndMajorana .chainEnd .kitaevChain
                      .chainGapped ∧
                  physicalOrdinaryZeroModeModel.modeLocalizedAt
                      .ordinaryZeroMode .chainEnd .chainGapped ∧
                    physicalOrdinaryZeroModeModel.modeAtZeroEnergyFor
                        .ordinaryZeroMode .kitaevChain .chainGapped ∧
                      ¬physicalOrdinaryZeroModeModel.modeSelfConjugate
                          .ordinaryZeroMode ∧
                        physicalKitaevBoundaryContext.EstablishedBoundaryMajoranaModeAt
                            physicalKitaevBoundaryModel ∧
                          helicalWireMajoranaControlContext.EstablishedBoundaryMajoranaModeAt
                              helicalWireMajoranaControlModel ∧
                            fuKaneMajoranaControlContext.EstablishedBoundaryMajoranaModeAt
                                fuKaneMajoranaControlModel := by
  simp [physicalKitaevBoundaryModel, helicalWireMajoranaControlModel,
    fuKaneMajoranaControlModel, physicalOrdinaryZeroModeModel,
    physicalTopologicalBulkWithoutBoundaryModel,
    physicalKitaevBoundaryContext, helicalWireMajoranaControlContext,
    fuKaneMajoranaControlContext, physicalOrdinaryZeroModeContext,
    physicalTopologicalBulkWithoutBoundaryContext,
    EstablishedBoundaryMajoranaModeAt, SelectedBoundaryMajoranaSetupAt,
    SelectedBoundaryMajoranaSemanticsAt, ModelSetupAt, BulkPhaseOutputsAt,
    BoundaryModeOutputsAt, modelAt, calculationModelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalMajoranaSource where
  | kitaev2001
  | fuKane2009
  | oregRefaelVonOppen2010
deriving DecidableEq, Repr

inductive PhysicalMajoranaDerivation where
  | spinlessPairedChainAndFiniteEndTunneling
  | helicalEdgeMagneticMassAndParityBranch
  | spinOrbitWirePhaseBoundaryAndLocalizedDomainWall
deriving DecidableEq, Repr

inductive PhysicalMajoranaSourceBranch where
  | kitaevSolvableUnpairedEndpoints
  | kitaevTopologicalRootsAndTrivialPhase
  | kitaevExponentiallySplitFiniteWire
  | oregCentralGapAndCriticalSurface
  | oregChemicalPotentialDomainWall
  | oregLinearMassOscillator
  | oregDoubleModePairingSignWall
  | fuKaneSuperconductingMagneticInterface
  | fuKaneParityProtectedHalfPhaseBranch
  | fuKaneParitySwitchingEquilibrium
deriving DecidableEq, Repr

inductive PhysicalMajoranaScopeClaim where
  | kitaevPairedChainSupportsOppositeParityEndpoints
  | kitaevFiniteWireSplittingIsExponentiallySmall
  | oregZeemanPairingChemicalPotentialDetermineCriticalSurface
  | oregChemicalPotentialProfileSuppliesAnInterface
  | oregPairingSignWallCanHostTwoModes
  | fuKaneMagneticSuperconductingMassChangesSign
  | fuKaneFixedParityJosephsonBranchIsFourPiPeriodic
  | kitaevFiniteWireGroundStatesAreExactlyDegenerate
  | uniformTopologicalBulkAloneCreatesABoundaryMode
  | oregSingleModeFollowsFromEveryPairingSignChange
  | oregBraidingNetworkIsAlreadyPhysicallyRealized
  | fuKaneHamiltonianItselfIsFourPiPeriodic
  | fuKaneLocalParityCannotExchangeWithTheEnvironment
  | fuKanePredictedTelegraphNoiseIsAlreadyObserved
deriving DecidableEq, Repr

/-- Distinct source mechanisms remain falsifiable by their selected values. -/
structure PhysicalMajoranaSourceReadout where
  source : PhysicalMajoranaSource
  derivation : PhysicalMajoranaDerivation
  branch : PhysicalMajoranaSourceBranch
  model :
    BoundaryMajoranaCalculationModel
      PhysicalBoundaryDescription PhysicalBoundarySystem
        PhysicalBoundaryHamiltonian PhysicalBoundaryPhase
          PhysicalBoundaryInterface PhysicalBoundaryMode
            PhysicalBoundaryRegime
  hoppingValue : Real
  chainChemicalPotentialValue : Real
  chainPairingMagnitudeValue : Real
  trivialChainChemicalPotentialValue : Real
  onsiteMajoranaCouplingValue : Real
  forwardMajoranaCouplingValue : Real
  reverseMajoranaCouplingValue : Real
  boundaryRootPlusValue : Real
  boundaryRootMinusValue : Real
  trivialRootOutsideValue : Real
  trivialRootInsideValue : Real
  endpointCountValue : Nat
  evenParityValue : Int
  oddParityValue : Int
  chainLengthValue : Real
  localizationLengthValue : Real
  tunnelingPrefactorValue : Real
  finiteWireSplittingValue : Real
  zeemanGapValue : Real
  wirePairingGapValue : Real
  leftChemicalPotentialValue : Real
  criticalChemicalPotentialValue : Real
  rightChemicalPotentialValue : Real
  leftCentralGapValue : Real
  criticalCentralGapValue : Real
  finiteMomentumGapValue : Real
  spinOrbitVelocityValue : Real
  magneticGradientValue : Real
  oscillatorZeroBranchEnergySquaredValue : Real
  oscillatorExcitedBranchEnergySquaredValue : Real
  signChangingPairingModeCountValue : Nat
  pairedModeSplittingValue : Real
  edgeChemicalPotentialValue : Real
  edgePairingGapValue : Real
  magneticMassValue : Real
  superconductingSideMassValue : Real
  magneticSideMassValue : Real
  combinedEdgeGapValue : Real
  transmissionProbabilityValue : Real
  zeroPhaseEnergyValue : Real
  piPhaseEnergyValue : Real
  twoPiPhaseEnergyValue : Real
  fourPiPhaseEnergyValue : Real
  localHamiltonianPeriodPiValue : Nat
  fixedParityBranchPeriodPiValue : Nat
  equilibriumPeriodPiValue : Nat
  perpendicularZeemanAndSpinOrbitRetained : Bool
  spatialInterfaceRetained : Bool
  bdgSelfConjugacyRetained : Bool
  localJunctionParityConserved : Bool
  localParityExchangeAllowed : Bool
  globalParityConserved : Bool
  shortJunctionSinglePairRetained : Bool
  exactFiniteWireDegeneracyClaimed : Bool
  braidingNetworkAlreadyRealized : Bool
  telegraphNoiseAlreadyObserved : Bool

def PhysicalKitaevSolvableUnpairedEndpointsAt
    (readout : PhysicalMajoranaSourceReadout) : Prop :=
  readout.source = .kitaev2001 ∧
    readout.derivation = .spinlessPairedChainAndFiniteEndTunneling ∧
      readout.branch = .kitaevSolvableUnpairedEndpoints ∧
        readout.model = physicalKitaevBoundaryModel ∧
          0 < readout.hoppingValue ∧
            readout.chainPairingMagnitudeValue = readout.hoppingValue ∧
              readout.chainChemicalPotentialValue = 0 ∧
                readout.onsiteMajoranaCouplingValue =
                    -readout.chainChemicalPotentialValue ∧
                  readout.forwardMajoranaCouplingValue =
                      readout.hoppingValue + readout.chainPairingMagnitudeValue ∧
                    readout.reverseMajoranaCouplingValue =
                        -readout.hoppingValue + readout.chainPairingMagnitudeValue ∧
                      readout.endpointCountValue = 2 ∧
                        readout.evenParityValue = -readout.oddParityValue

def PhysicalKitaevTopologicalRootsAndTrivialPhaseAt
    (readout : PhysicalMajoranaSourceReadout) : Prop :=
  readout.source = .kitaev2001 ∧
    readout.derivation = .spinlessPairedChainAndFiniteEndTunneling ∧
      readout.branch = .kitaevTopologicalRootsAndTrivialPhase ∧
        readout.model = physicalKitaevBoundaryModel ∧
          2 * abs readout.hoppingValue > abs readout.chainChemicalPotentialValue ∧
            readout.chainPairingMagnitudeValue ≠ 0 ∧
              abs readout.boundaryRootPlusValue < 1 ∧
                abs readout.boundaryRootMinusValue < 1 ∧
                  2 * abs readout.hoppingValue <
                      abs readout.trivialChainChemicalPotentialValue ∧
                    1 < abs readout.trivialRootOutsideValue ∧
                      abs readout.trivialRootInsideValue < 1

def PhysicalKitaevExponentiallySplitFiniteWireAt
    (readout : PhysicalMajoranaSourceReadout) : Prop :=
  readout.source = .kitaev2001 ∧
    readout.derivation = .spinlessPairedChainAndFiniteEndTunneling ∧
      readout.branch = .kitaevExponentiallySplitFiniteWire ∧
        readout.model = physicalKitaevBoundaryModel ∧
          0 < readout.chainLengthValue ∧
            0 < readout.localizationLengthValue ∧
              0 < readout.tunnelingPrefactorValue ∧
                readout.finiteWireSplittingValue =
                    readout.tunnelingPrefactorValue *
                      Real.exp
                        (-readout.chainLengthValue / readout.localizationLengthValue) ∧
                  0 < readout.finiteWireSplittingValue ∧
                    readout.exactFiniteWireDegeneracyClaimed = false

def PhysicalOregCentralGapAndCriticalSurfaceAt
    (readout : PhysicalMajoranaSourceReadout) : Prop :=
  readout.source = .oregRefaelVonOppen2010 ∧
    readout.derivation = .spinOrbitWirePhaseBoundaryAndLocalizedDomainWall ∧
      (readout.branch = .oregCentralGapAndCriticalSurface ∨
        readout.branch = .oregChemicalPotentialDomainWall) ∧
        readout.model = helicalWireMajoranaControlModel ∧
          0 < readout.spinOrbitVelocityValue ∧
            0 < readout.wirePairingGapValue ∧
              readout.zeemanGapValue ^ 2 >
                  readout.wirePairingGapValue ^ 2 +
                    readout.leftChemicalPotentialValue ^ 2 ∧
                readout.zeemanGapValue ^ 2 =
                    readout.wirePairingGapValue ^ 2 +
                      readout.criticalChemicalPotentialValue ^ 2 ∧
                  readout.zeemanGapValue ^ 2 <
                      readout.wirePairingGapValue ^ 2 +
                        readout.rightChemicalPotentialValue ^ 2 ∧
                    readout.leftCentralGapValue =
                        abs
                          (readout.zeemanGapValue -
                            Real.sqrt
                              (readout.wirePairingGapValue ^ 2 +
                                readout.leftChemicalPotentialValue ^ 2)) ∧
                      readout.criticalCentralGapValue = 0 ∧
                        0 < readout.finiteMomentumGapValue ∧
                          readout.perpendicularZeemanAndSpinOrbitRetained = true

def PhysicalOregChemicalPotentialDomainWallAt
    (readout : PhysicalMajoranaSourceReadout) : Prop :=
  PhysicalOregCentralGapAndCriticalSurfaceAt readout ∧
    readout.branch = .oregChemicalPotentialDomainWall ∧
      readout.leftChemicalPotentialValue < readout.criticalChemicalPotentialValue ∧
        readout.criticalChemicalPotentialValue < readout.rightChemicalPotentialValue ∧
          readout.spatialInterfaceRetained = true ∧
            readout.bdgSelfConjugacyRetained = true

def PhysicalOregLinearMassOscillatorAt
    (readout : PhysicalMajoranaSourceReadout) : Prop :=
  readout.source = .oregRefaelVonOppen2010 ∧
    readout.derivation = .spinOrbitWirePhaseBoundaryAndLocalizedDomainWall ∧
      readout.branch = .oregLinearMassOscillator ∧
        readout.model = helicalWireMajoranaControlModel ∧
          0 < readout.spinOrbitVelocityValue ∧
            0 < readout.magneticGradientValue ∧
              readout.oscillatorZeroBranchEnergySquaredValue =
                  2 * readout.spinOrbitVelocityValue *
                      readout.magneticGradientValue * (1 / 2 : Real) -
                    readout.spinOrbitVelocityValue * readout.magneticGradientValue ∧
                readout.oscillatorExcitedBranchEnergySquaredValue =
                    2 * readout.spinOrbitVelocityValue *
                        readout.magneticGradientValue * (1 / 2 : Real) +
                      readout.spinOrbitVelocityValue * readout.magneticGradientValue ∧
                  readout.oscillatorZeroBranchEnergySquaredValue = 0 ∧
                    0 < readout.oscillatorExcitedBranchEnergySquaredValue

def PhysicalOregDoubleModePairingSignWallAt
    (readout : PhysicalMajoranaSourceReadout) : Prop :=
  readout.source = .oregRefaelVonOppen2010 ∧
    readout.derivation = .spinOrbitWirePhaseBoundaryAndLocalizedDomainWall ∧
      readout.branch = .oregDoubleModePairingSignWall ∧
        readout.model = helicalWireMajoranaControlModel ∧
          readout.signChangingPairingModeCountValue = 2 ∧
            0 < readout.pairedModeSplittingValue

def PhysicalFuKaneSuperconductingMagneticInterfaceAt
    (readout : PhysicalMajoranaSourceReadout) : Prop :=
  readout.source = .fuKane2009 ∧
    readout.derivation = .helicalEdgeMagneticMassAndParityBranch ∧
      readout.branch = .fuKaneSuperconductingMagneticInterface ∧
        readout.model = fuKaneMajoranaControlModel ∧
          readout.edgeChemicalPotentialValue < readout.magneticMassValue ∧
            0 < readout.edgePairingGapValue ∧
              0 < readout.superconductingSideMassValue ∧
                readout.magneticSideMassValue < 0 ∧
                  readout.combinedEdgeGapValue =
                      min
                        (abs (readout.edgePairingGapValue + readout.magneticMassValue))
                        (abs (readout.edgePairingGapValue - readout.magneticMassValue)) ∧
                    readout.spatialInterfaceRetained = true ∧
                      readout.bdgSelfConjugacyRetained = true

def PhysicalFuKaneParityProtectedHalfPhaseBranchAt
    (readout : PhysicalMajoranaSourceReadout) : Prop :=
  readout.source = .fuKane2009 ∧
    readout.derivation = .helicalEdgeMagneticMassAndParityBranch ∧
      readout.branch = .fuKaneParityProtectedHalfPhaseBranch ∧
        readout.model = fuKaneMajoranaControlModel ∧
          0 < readout.transmissionProbabilityValue ∧
            readout.transmissionProbabilityValue ≤ 1 ∧
              readout.zeroPhaseEnergyValue =
                  Real.sqrt readout.transmissionProbabilityValue *
                    readout.edgePairingGapValue * Real.cos 0 ∧
                readout.piPhaseEnergyValue =
                    Real.sqrt readout.transmissionProbabilityValue *
                      readout.edgePairingGapValue * Real.cos (Real.pi / 2) ∧
                  readout.twoPiPhaseEnergyValue =
                      Real.sqrt readout.transmissionProbabilityValue *
                        readout.edgePairingGapValue * Real.cos Real.pi ∧
                    readout.fourPiPhaseEnergyValue =
                        Real.sqrt readout.transmissionProbabilityValue *
                          readout.edgePairingGapValue * Real.cos (2 * Real.pi) ∧
                      readout.localHamiltonianPeriodPiValue = 2 ∧
                        readout.fixedParityBranchPeriodPiValue = 4 ∧
                          readout.localJunctionParityConserved = true ∧
                            readout.shortJunctionSinglePairRetained = true

def PhysicalFuKaneParitySwitchingEquilibriumAt
    (readout : PhysicalMajoranaSourceReadout) : Prop :=
  readout.source = .fuKane2009 ∧
    readout.derivation = .helicalEdgeMagneticMassAndParityBranch ∧
      readout.branch = .fuKaneParitySwitchingEquilibrium ∧
        readout.model = fuKaneMajoranaControlModel ∧
          readout.localHamiltonianPeriodPiValue = 2 ∧
            readout.equilibriumPeriodPiValue = 2 ∧
              readout.localJunctionParityConserved = false ∧
                readout.localParityExchangeAllowed = true ∧
                  readout.globalParityConserved = true

def physicalKitaevSolvableEndpointReadout : PhysicalMajoranaSourceReadout where
  source := .kitaev2001
  derivation := .spinlessPairedChainAndFiniteEndTunneling
  branch := .kitaevSolvableUnpairedEndpoints
  model := physicalKitaevBoundaryModel
  hoppingValue := 2
  chainChemicalPotentialValue := 0
  chainPairingMagnitudeValue := 2
  trivialChainChemicalPotentialValue := 5
  onsiteMajoranaCouplingValue := 0
  forwardMajoranaCouplingValue := 4
  reverseMajoranaCouplingValue := 0
  boundaryRootPlusValue := 0
  boundaryRootMinusValue := 0
  trivialRootOutsideValue := 2
  trivialRootInsideValue := 1 / 2
  endpointCountValue := 2
  evenParityValue := 1
  oddParityValue := -1
  chainLengthValue := 6
  localizationLengthValue := 2
  tunnelingPrefactorValue := 2
  finiteWireSplittingValue := 2 * Real.exp (-3)
  zeemanGapValue := 5
  wirePairingGapValue := 3
  leftChemicalPotentialValue := 0
  criticalChemicalPotentialValue := 4
  rightChemicalPotentialValue := 5
  leftCentralGapValue := 2
  criticalCentralGapValue := 0
  finiteMomentumGapValue := 1
  spinOrbitVelocityValue := 2
  magneticGradientValue := 1
  oscillatorZeroBranchEnergySquaredValue := 0
  oscillatorExcitedBranchEnergySquaredValue := 4
  signChangingPairingModeCountValue := 2
  pairedModeSplittingValue := 1
  edgeChemicalPotentialValue := 1
  edgePairingGapValue := 3
  magneticMassValue := 5
  superconductingSideMassValue := 3
  magneticSideMassValue := -2
  combinedEdgeGapValue := 2
  transmissionProbabilityValue := 1
  zeroPhaseEnergyValue := 3
  piPhaseEnergyValue := 0
  twoPiPhaseEnergyValue := -3
  fourPiPhaseEnergyValue := 3
  localHamiltonianPeriodPiValue := 2
  fixedParityBranchPeriodPiValue := 4
  equilibriumPeriodPiValue := 2
  perpendicularZeemanAndSpinOrbitRetained := true
  spatialInterfaceRetained := true
  bdgSelfConjugacyRetained := true
  localJunctionParityConserved := true
  localParityExchangeAllowed := false
  globalParityConserved := true
  shortJunctionSinglePairRetained := true
  exactFiniteWireDegeneracyClaimed := false
  braidingNetworkAlreadyRealized := false
  telegraphNoiseAlreadyObserved := false

def physicalKitaevTopologicalRootsReadout :=
  { physicalKitaevSolvableEndpointReadout with
    branch := .kitaevTopologicalRootsAndTrivialPhase }

def physicalKitaevFiniteSplittingReadout :=
  { physicalKitaevSolvableEndpointReadout with
    branch := .kitaevExponentiallySplitFiniteWire }

def physicalOregCentralGapReadout :=
  { physicalKitaevSolvableEndpointReadout with
    source := .oregRefaelVonOppen2010
    derivation := .spinOrbitWirePhaseBoundaryAndLocalizedDomainWall
    branch := .oregCentralGapAndCriticalSurface
    model := helicalWireMajoranaControlModel }

def physicalOregChemicalDomainWallReadout :=
  { physicalOregCentralGapReadout with branch := .oregChemicalPotentialDomainWall }

def physicalOregOscillatorReadout :=
  { physicalOregCentralGapReadout with branch := .oregLinearMassOscillator }

def physicalOregDoubleModeReadout :=
  { physicalOregCentralGapReadout with branch := .oregDoubleModePairingSignWall }

def physicalFuKaneMassInterfaceReadout :=
  { physicalKitaevSolvableEndpointReadout with
    source := .fuKane2009
    derivation := .helicalEdgeMagneticMassAndParityBranch
    branch := .fuKaneSuperconductingMagneticInterface
    model := fuKaneMajoranaControlModel }

def physicalFuKaneHalfPhaseReadout :=
  { physicalFuKaneMassInterfaceReadout with
    branch := .fuKaneParityProtectedHalfPhaseBranch }

def physicalFuKanePoisonedEquilibriumReadout :=
  { physicalFuKaneMassInterfaceReadout with
    branch := .fuKaneParitySwitchingEquilibrium
    localJunctionParityConserved := false
    localParityExchangeAllowed := true }

def physicalKitaevUnpairedButNormalMetalControl :=
  { physicalKitaevTopologicalRootsReadout with chainPairingMagnitudeValue := 0 }

def physicalKitaevNondecayingBoundaryRootControl :=
  { physicalKitaevTopologicalRootsReadout with boundaryRootPlusValue := 1 }

def physicalKitaevExactlyDegenerateFiniteWireControl :=
  { physicalKitaevFiniteSplittingReadout with finiteWireSplittingValue := 0 }

def physicalOregWrongCriticalSurfaceControl :=
  { physicalOregCentralGapReadout with criticalChemicalPotentialValue := 3 }

def physicalOregUniformBulkWithoutDomainWallControl :=
  { physicalOregChemicalDomainWallReadout with spatialInterfaceRetained := false }

def physicalOregWrongOscillatorZeroControl :=
  { physicalOregOscillatorReadout with oscillatorZeroBranchEnergySquaredValue := 2 }

def physicalOregPairingSignWallDeclaredSingleModeControl :=
  { physicalOregDoubleModeReadout with signChangingPairingModeCountValue := 1 }

def physicalFuKaneSameSignMassInterfaceControl :=
  { physicalFuKaneMassInterfaceReadout with magneticSideMassValue := 2 }

def physicalFuKaneHamiltonianDeclaredFourPiControl :=
  { physicalFuKaneHalfPhaseReadout with localHamiltonianPeriodPiValue := 4 }

def physicalFuKaneUnprotectedParityBranchControl :=
  { physicalFuKaneHalfPhaseReadout with localJunctionParityConserved := false }

def physicalFuKanePoisonedBranchDeclaredFourPiControl :=
  { physicalFuKanePoisonedEquilibriumReadout with equilibriumPeriodPiValue := 4 }

def physicalMajoranaPossibility :
    PossibilityStatusContext PhysicalMajoranaScopeClaim PhysicalMajoranaSource where
  consideredPossibleAt
    | .oregBraidingNetworkIsAlreadyPhysicallyRealized,
        .oregRefaelVonOppen2010 => True
    | .fuKanePredictedTelegraphNoiseIsAlreadyObserved, .fuKane2009 => True
    | _, _ => False

def physicalMajoranaEstablishment :
    EstablishmentStatusContext PhysicalMajoranaScopeClaim PhysicalMajoranaSource where
  establishedAt
    | .kitaevPairedChainSupportsOppositeParityEndpoints, .kitaev2001 => True
    | .kitaevFiniteWireSplittingIsExponentiallySmall, .kitaev2001 => True
    | .oregZeemanPairingChemicalPotentialDetermineCriticalSurface,
        .oregRefaelVonOppen2010 => True
    | .oregChemicalPotentialProfileSuppliesAnInterface,
        .oregRefaelVonOppen2010 => True
    | .oregPairingSignWallCanHostTwoModes, .oregRefaelVonOppen2010 => True
    | .fuKaneMagneticSuperconductingMassChangesSign, .fuKane2009 => True
    | .fuKaneFixedParityJosephsonBranchIsFourPiPeriodic, .fuKane2009 => True
    | _, _ => False

theorem physical_kitaev_solvable_chain_has_two_opposite_parity_endpoints :
    PhysicalKitaevSolvableUnpairedEndpointsAt physicalKitaevSolvableEndpointReadout ∧
      physicalKitaevSolvableEndpointReadout.forwardMajoranaCouplingValue = 4 := by
  norm_num [PhysicalKitaevSolvableUnpairedEndpointsAt,
    physicalKitaevSolvableEndpointReadout]

theorem physical_kitaev_topological_domain_requires_pairing_and_two_decaying_roots :
    PhysicalKitaevTopologicalRootsAndTrivialPhaseAt physicalKitaevTopologicalRootsReadout ∧
      physicalKitaevTopologicalRootsReadout.chainPairingMagnitudeValue ≠ 0 := by
  norm_num [PhysicalKitaevTopologicalRootsAndTrivialPhaseAt,
    physicalKitaevTopologicalRootsReadout, physicalKitaevSolvableEndpointReadout]

theorem physical_kitaev_finite_wire_splitting_is_positive_and_exponentially_small :
    PhysicalKitaevExponentiallySplitFiniteWireAt physicalKitaevFiniteSplittingReadout ∧
      0 < physicalKitaevFiniteSplittingReadout.finiteWireSplittingValue := by
  have exponentialPositive : 0 < Real.exp (-3 : Real) := Real.exp_pos _
  norm_num [PhysicalKitaevExponentiallySplitFiniteWireAt,
    physicalKitaevFiniteSplittingReadout, physicalKitaevSolvableEndpointReadout,
    exponentialPositive]

theorem physical_oreg_central_gap_distinguishes_topological_trivial_and_critical_sides :
    PhysicalOregCentralGapAndCriticalSurfaceAt physicalOregCentralGapReadout ∧
      physicalOregCentralGapReadout.leftCentralGapValue = 2 ∧
        physicalOregCentralGapReadout.criticalCentralGapValue = 0 := by
  norm_num [PhysicalOregCentralGapAndCriticalSurfaceAt,
    physicalOregCentralGapReadout, physicalKitaevSolvableEndpointReadout]
  exact (abs_of_nonneg (by norm_num : (0 : Real) ≤ 2)).symm

theorem physical_oreg_domain_wall_and_oscillator_retain_distinct_localization_mechanisms :
    PhysicalOregChemicalPotentialDomainWallAt physicalOregChemicalDomainWallReadout ∧
      PhysicalOregLinearMassOscillatorAt physicalOregOscillatorReadout ∧
        physicalOregOscillatorReadout.oscillatorExcitedBranchEnergySquaredValue = 4 := by
  norm_num [PhysicalOregChemicalPotentialDomainWallAt,
    PhysicalOregCentralGapAndCriticalSurfaceAt, PhysicalOregLinearMassOscillatorAt,
    physicalOregChemicalDomainWallReadout, physicalOregOscillatorReadout,
    physicalOregCentralGapReadout, physicalKitaevSolvableEndpointReadout]
  exact ⟨(abs_of_nonneg (by norm_num : (0 : Real) ≤ 2)).symm,
    (sub_self (2 : Real)).symm, by
      change (4 : Real) = 2 + 2
      norm_num⟩

theorem physical_oreg_pairing_sign_wall_can_support_two_splittable_modes :
    PhysicalOregDoubleModePairingSignWallAt physicalOregDoubleModeReadout ∧
      physicalOregDoubleModeReadout.signChangingPairingModeCountValue = 2 := by
  norm_num [PhysicalOregDoubleModePairingSignWallAt, physicalOregDoubleModeReadout,
    physicalOregCentralGapReadout, physicalKitaevSolvableEndpointReadout]

theorem physical_fu_kane_interface_uses_opposite_superconducting_and_magnetic_masses :
    PhysicalFuKaneSuperconductingMagneticInterfaceAt
        physicalFuKaneMassInterfaceReadout ∧
      physicalFuKaneMassInterfaceReadout.combinedEdgeGapValue = 2 := by
  norm_num [PhysicalFuKaneSuperconductingMagneticInterfaceAt,
    physicalFuKaneMassInterfaceReadout, physicalKitaevSolvableEndpointReadout]

theorem physical_fu_kane_two_pi_hamiltonian_supports_a_four_pi_fixed_parity_branch :
    PhysicalFuKaneParityProtectedHalfPhaseBranchAt physicalFuKaneHalfPhaseReadout ∧
      physicalFuKaneHalfPhaseReadout.piPhaseEnergyValue = 0 ∧
        physicalFuKaneHalfPhaseReadout.twoPiPhaseEnergyValue = -3 := by
  norm_num [PhysicalFuKaneParityProtectedHalfPhaseBranchAt,
    physicalFuKaneHalfPhaseReadout, physicalFuKaneMassInterfaceReadout,
    physicalKitaevSolvableEndpointReadout, Real.cos_pi, Real.cos_two_pi,
    Real.cos_pi_div_two]

theorem physical_fu_kane_local_parity_exchange_restores_two_pi_equilibrium :
    PhysicalFuKaneParitySwitchingEquilibriumAt
        physicalFuKanePoisonedEquilibriumReadout ∧
      physicalFuKanePoisonedEquilibriumReadout.globalParityConserved = true := by
  simp [PhysicalFuKaneParitySwitchingEquilibriumAt,
    physicalFuKanePoisonedEquilibriumReadout, physicalFuKaneMassInterfaceReadout,
    physicalKitaevSolvableEndpointReadout]

theorem kitaev_pairing_roots_finite_tunneling_and_oreg_interfaces_are_independent :
    PhysicalKitaevTopologicalRootsAndTrivialPhaseAt physicalKitaevTopologicalRootsReadout ∧
      ¬PhysicalKitaevTopologicalRootsAndTrivialPhaseAt
          physicalKitaevUnpairedButNormalMetalControl ∧
        ¬PhysicalKitaevTopologicalRootsAndTrivialPhaseAt
            physicalKitaevNondecayingBoundaryRootControl ∧
          PhysicalKitaevExponentiallySplitFiniteWireAt
              physicalKitaevFiniteSplittingReadout ∧
            ¬PhysicalKitaevExponentiallySplitFiniteWireAt
                physicalKitaevExactlyDegenerateFiniteWireControl ∧
              PhysicalOregCentralGapAndCriticalSurfaceAt physicalOregCentralGapReadout ∧
                ¬PhysicalOregCentralGapAndCriticalSurfaceAt
                    physicalOregWrongCriticalSurfaceControl ∧
                  PhysicalOregChemicalPotentialDomainWallAt
                      physicalOregChemicalDomainWallReadout ∧
                    ¬PhysicalOregChemicalPotentialDomainWallAt
                      physicalOregUniformBulkWithoutDomainWallControl := by
  refine ⟨physical_kitaev_topological_domain_requires_pairing_and_two_decaying_roots.1,
    ?_, ?_, physical_kitaev_finite_wire_splitting_is_positive_and_exponentially_small.1,
    ?_, physical_oreg_central_gap_distinguishes_topological_trivial_and_critical_sides.1,
    ?_, physical_oreg_domain_wall_and_oscillator_retain_distinct_localization_mechanisms.1,
    ?_⟩
  · norm_num [PhysicalKitaevTopologicalRootsAndTrivialPhaseAt,
      physicalKitaevUnpairedButNormalMetalControl, physicalKitaevTopologicalRootsReadout,
      physicalKitaevSolvableEndpointReadout]
  · norm_num [PhysicalKitaevTopologicalRootsAndTrivialPhaseAt,
      physicalKitaevNondecayingBoundaryRootControl, physicalKitaevTopologicalRootsReadout,
      physicalKitaevSolvableEndpointReadout]
  · norm_num [PhysicalKitaevExponentiallySplitFiniteWireAt,
      physicalKitaevExactlyDegenerateFiniteWireControl,
      physicalKitaevFiniteSplittingReadout, physicalKitaevSolvableEndpointReadout]
  · norm_num [PhysicalOregCentralGapAndCriticalSurfaceAt,
      physicalOregWrongCriticalSurfaceControl, physicalOregCentralGapReadout,
      physicalKitaevSolvableEndpointReadout]
  · simp [PhysicalOregChemicalPotentialDomainWallAt,
      physicalOregUniformBulkWithoutDomainWallControl,
      physicalOregChemicalDomainWallReadout, physicalOregCentralGapReadout,
      physicalKitaevSolvableEndpointReadout]

theorem oreg_mode_count_fu_kane_mass_sign_and_parity_branches_are_independent :
    PhysicalOregLinearMassOscillatorAt physicalOregOscillatorReadout ∧
      ¬PhysicalOregLinearMassOscillatorAt physicalOregWrongOscillatorZeroControl ∧
        PhysicalOregDoubleModePairingSignWallAt physicalOregDoubleModeReadout ∧
          ¬PhysicalOregDoubleModePairingSignWallAt
              physicalOregPairingSignWallDeclaredSingleModeControl ∧
            PhysicalFuKaneSuperconductingMagneticInterfaceAt
                physicalFuKaneMassInterfaceReadout ∧
              ¬PhysicalFuKaneSuperconductingMagneticInterfaceAt
                  physicalFuKaneSameSignMassInterfaceControl ∧
                PhysicalFuKaneParityProtectedHalfPhaseBranchAt
                    physicalFuKaneHalfPhaseReadout ∧
                  ¬PhysicalFuKaneParityProtectedHalfPhaseBranchAt
                      physicalFuKaneHamiltonianDeclaredFourPiControl ∧
                    ¬PhysicalFuKaneParityProtectedHalfPhaseBranchAt
                        physicalFuKaneUnprotectedParityBranchControl ∧
                      PhysicalFuKaneParitySwitchingEquilibriumAt
                          physicalFuKanePoisonedEquilibriumReadout ∧
                        ¬PhysicalFuKaneParitySwitchingEquilibriumAt
                          physicalFuKanePoisonedBranchDeclaredFourPiControl := by
  refine ⟨physical_oreg_domain_wall_and_oscillator_retain_distinct_localization_mechanisms.2.1,
    ?_, physical_oreg_pairing_sign_wall_can_support_two_splittable_modes.1, ?_,
    physical_fu_kane_interface_uses_opposite_superconducting_and_magnetic_masses.1, ?_,
    physical_fu_kane_two_pi_hamiltonian_supports_a_four_pi_fixed_parity_branch.1,
    ?_, ?_, physical_fu_kane_local_parity_exchange_restores_two_pi_equilibrium.1,
    ?_⟩
  · norm_num [PhysicalOregLinearMassOscillatorAt,
      physicalOregWrongOscillatorZeroControl, physicalOregOscillatorReadout,
      physicalOregCentralGapReadout, physicalKitaevSolvableEndpointReadout]
  · norm_num [PhysicalOregDoubleModePairingSignWallAt,
      physicalOregPairingSignWallDeclaredSingleModeControl,
      physicalOregDoubleModeReadout, physicalOregCentralGapReadout,
      physicalKitaevSolvableEndpointReadout]
  · norm_num [PhysicalFuKaneSuperconductingMagneticInterfaceAt,
      physicalFuKaneSameSignMassInterfaceControl, physicalFuKaneMassInterfaceReadout,
      physicalKitaevSolvableEndpointReadout]
  · simp [PhysicalFuKaneParityProtectedHalfPhaseBranchAt,
      physicalFuKaneHamiltonianDeclaredFourPiControl, physicalFuKaneHalfPhaseReadout,
      physicalFuKaneMassInterfaceReadout, physicalKitaevSolvableEndpointReadout]
  · simp [PhysicalFuKaneParityProtectedHalfPhaseBranchAt,
      physicalFuKaneUnprotectedParityBranchControl, physicalFuKaneHalfPhaseReadout,
      physicalFuKaneMassInterfaceReadout, physicalKitaevSolvableEndpointReadout]
  · simp [PhysicalFuKaneParitySwitchingEquilibriumAt,
      physicalFuKanePoisonedBranchDeclaredFourPiControl,
      physicalFuKanePoisonedEquilibriumReadout, physicalFuKaneMassInterfaceReadout,
      physicalKitaevSolvableEndpointReadout]

theorem majorana_source_overclaims_remain_epistemically_unestablished :
    ¬physicalMajoranaEstablishment.establishedAt
        .kitaevFiniteWireGroundStatesAreExactlyDegenerate .kitaev2001 ∧
      ¬physicalMajoranaEstablishment.establishedAt
          .uniformTopologicalBulkAloneCreatesABoundaryMode
            .oregRefaelVonOppen2010 ∧
        physicalMajoranaPossibility.consideredPossibleAt
            .oregBraidingNetworkIsAlreadyPhysicallyRealized
              .oregRefaelVonOppen2010 ∧
          ¬physicalMajoranaEstablishment.establishedAt
              .oregBraidingNetworkIsAlreadyPhysicallyRealized
                .oregRefaelVonOppen2010 ∧
            ¬physicalMajoranaEstablishment.establishedAt
                .fuKaneHamiltonianItselfIsFourPiPeriodic .fuKane2009 ∧
              ¬physicalMajoranaEstablishment.establishedAt
                  .fuKaneLocalParityCannotExchangeWithTheEnvironment .fuKane2009 ∧
                physicalMajoranaPossibility.consideredPossibleAt
                    .fuKanePredictedTelegraphNoiseIsAlreadyObserved .fuKane2009 ∧
                  ¬physicalMajoranaEstablishment.establishedAt
                    .fuKanePredictedTelegraphNoiseIsAlreadyObserved .fuKane2009 := by
  simp [physicalMajoranaPossibility, physicalMajoranaEstablishment]

theorem majorana_sources_distinguish_paired_chain_zeeman_domain_walls_helical_interfaces_parity_and_scope :
    PhysicalKitaevSolvableUnpairedEndpointsAt physicalKitaevSolvableEndpointReadout ∧
      PhysicalKitaevTopologicalRootsAndTrivialPhaseAt physicalKitaevTopologicalRootsReadout ∧
        PhysicalKitaevExponentiallySplitFiniteWireAt
            physicalKitaevFiniteSplittingReadout ∧
          PhysicalOregCentralGapAndCriticalSurfaceAt physicalOregCentralGapReadout ∧
            PhysicalOregChemicalPotentialDomainWallAt
                physicalOregChemicalDomainWallReadout ∧
              PhysicalOregLinearMassOscillatorAt physicalOregOscillatorReadout ∧
                PhysicalOregDoubleModePairingSignWallAt physicalOregDoubleModeReadout ∧
                  PhysicalFuKaneSuperconductingMagneticInterfaceAt
                      physicalFuKaneMassInterfaceReadout ∧
                    PhysicalFuKaneParityProtectedHalfPhaseBranchAt
                        physicalFuKaneHalfPhaseReadout ∧
                      PhysicalFuKaneParitySwitchingEquilibriumAt
                          physicalFuKanePoisonedEquilibriumReadout ∧
                        ¬physicalMajoranaEstablishment.establishedAt
                            .kitaevFiniteWireGroundStatesAreExactlyDegenerate
                              .kitaev2001 ∧
                          ¬physicalMajoranaEstablishment.establishedAt
                            .fuKaneHamiltonianItselfIsFourPiPeriodic .fuKane2009 := by
  exact ⟨physical_kitaev_solvable_chain_has_two_opposite_parity_endpoints.1,
    physical_kitaev_topological_domain_requires_pairing_and_two_decaying_roots.1,
    physical_kitaev_finite_wire_splitting_is_positive_and_exponentially_small.1,
    physical_oreg_central_gap_distinguishes_topological_trivial_and_critical_sides.1,
    physical_oreg_domain_wall_and_oscillator_retain_distinct_localization_mechanisms.1,
    physical_oreg_domain_wall_and_oscillator_retain_distinct_localization_mechanisms.2.1,
    physical_oreg_pairing_sign_wall_can_support_two_splittable_modes.1,
    physical_fu_kane_interface_uses_opposite_superconducting_and_magnetic_masses.1,
    physical_fu_kane_two_pi_hamiltonian_supports_a_four_pi_fixed_parity_branch.1,
    physical_fu_kane_local_parity_exchange_restores_two_pi_equilibrium.1,
    majorana_source_overclaims_remain_epistemically_unestablished.1,
    majorana_source_overclaims_remain_epistemically_unestablished.2.2.2.2.1⟩

end

end Countermodels

namespace ModelSensitivity

def retainedContext :
    BoundaryMajoranaModeContext Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedMajoranaHamiltonian := false
  selectedTrivialHamiltonian := false
  selectedMajoranaPhase := false
  selectedTrivialPhase := false
  selectedInterface := false
  selectedMode := false
  selectedRegime := false
  validity := { validAt := fun _ _ => True }
  descriptionModelsSystem := fun _ _ _ => True
  hamiltonianGovernsSystem := fun _ _ _ => True
  superconductingSystem := fun _ _ => True
  phasesPhysicallyDistinct := fun _ _ => True
  interfaceSeparatesPhases := fun _ _ _ _ => True
  phaseSelectedByBulkCriterion := fun _ _ _ _ => True
  bulkSpectrumGapped := fun _ _ => True
  modeSolvesBoundaryEquation := fun _ _ _ _ => True
  modeLocalizedAt := fun _ _ _ => True
  modeAtZeroEnergyFor := fun _ _ _ => True
  modeSelfConjugate := fun _ => True

def retainedModel :
    BoundaryMajoranaCalculationModel Bool Bool Bool Bool Bool Bool Bool :=
  retainedContext.modelAt
    false false false false false false false false false

def changedDescriptionModel := { retainedModel with description := true }
def changedSystemModel := { retainedModel with system := true }
def changedMajoranaHamiltonianModel :=
  { retainedModel with majoranaHamiltonian := true }
def changedTrivialHamiltonianModel :=
  { retainedModel with trivialHamiltonian := true }
def changedMajoranaPhaseModel :=
  { retainedModel with majoranaPhase := true }
def changedTrivialPhaseModel :=
  { retainedModel with trivialPhase := true }
def changedInterfaceModel := { retainedModel with interface := true }
def changedModeModel := { retainedModel with mode := true }
def changedRegimeModel := { retainedModel with regime := true }
def changedValidityModel :=
  { retainedModel with validAt := fun _ _ => False }
def changedDescriptionModelsSystemModel :=
  { retainedModel with descriptionModelsSystem := fun _ _ _ => False }
def changedHamiltonianGovernsSystemModel :=
  { retainedModel with hamiltonianGovernsSystem := fun _ _ _ => False }
def changedSuperconductingSystemModel :=
  { retainedModel with superconductingSystem := fun _ _ => False }
def changedDistinctPhasesModel :=
  { retainedModel with phasesPhysicallyDistinct := fun _ _ => False }
def changedInterfaceSeparationModel :=
  { retainedModel with interfaceSeparatesPhases := fun _ _ _ _ => False }
def changedBulkCriterionModel :=
  { retainedModel with phaseSelectedByBulkCriterion := fun _ _ _ _ => False }
def changedBulkGapModel :=
  { retainedModel with bulkSpectrumGapped := fun _ _ => False }
def changedBoundaryEquationModel :=
  { retainedModel with modeSolvesBoundaryEquation := fun _ _ _ _ => False }
def changedLocalizationModel :=
  { retainedModel with modeLocalizedAt := fun _ _ _ => False }
def changedZeroEnergyModel :=
  { retainedModel with modeAtZeroEnergyFor := fun _ _ _ => False }
def changedSelfConjugacyModel :=
  { retainedModel with modeSelfConjugate := fun _ => False }

theorem description_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedDescriptionModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg BoundaryMajoranaCalculationModel.description selected)

theorem system_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedSystemModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg BoundaryMajoranaCalculationModel.system selected)

theorem majorana_hamiltonian_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedMajoranaHamiltonianModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg BoundaryMajoranaCalculationModel.majoranaHamiltonian selected)

theorem trivial_hamiltonian_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedTrivialHamiltonianModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg BoundaryMajoranaCalculationModel.trivialHamiltonian selected)

theorem majorana_phase_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedMajoranaPhaseModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg BoundaryMajoranaCalculationModel.majoranaPhase selected)

theorem trivial_phase_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedTrivialPhaseModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg BoundaryMajoranaCalculationModel.trivialPhase selected)

theorem interface_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedInterfaceModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg BoundaryMajoranaCalculationModel.interface selected)

theorem mode_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt changedModeModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg BoundaryMajoranaCalculationModel.mode selected)

theorem regime_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedRegimeModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg BoundaryMajoranaCalculationModel.regime selected)

theorem validity_relation_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedValidityModel := by
  intro selected
  have functionEquality :=
    congrArg BoundaryMajoranaCalculationModel.validAt selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  exact Eq.mpr pointEquality trivial

theorem description_relation_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedDescriptionModelsSystemModel := by
  intro selected
  have functionEquality :=
    congrArg BoundaryMajoranaCalculationModel.descriptionModelsSystem selected
  have pointEquality :=
    congrFun (congrFun (congrFun functionEquality false) false) false
  exact Eq.mpr pointEquality trivial

theorem hamiltonian_relation_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedHamiltonianGovernsSystemModel := by
  intro selected
  have functionEquality :=
    congrArg BoundaryMajoranaCalculationModel.hamiltonianGovernsSystem selected
  have pointEquality :=
    congrFun (congrFun (congrFun functionEquality false) false) false
  exact Eq.mpr pointEquality trivial

theorem superconducting_relation_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedSuperconductingSystemModel := by
  intro selected
  have functionEquality :=
    congrArg BoundaryMajoranaCalculationModel.superconductingSystem selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  exact Eq.mpr pointEquality trivial

theorem phase_distinction_relation_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedDistinctPhasesModel := by
  intro selected
  have functionEquality :=
    congrArg BoundaryMajoranaCalculationModel.phasesPhysicallyDistinct selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  exact Eq.mpr pointEquality trivial

theorem interface_separation_relation_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedInterfaceSeparationModel := by
  intro selected
  have functionEquality :=
    congrArg BoundaryMajoranaCalculationModel.interfaceSeparatesPhases selected
  have pointEquality :=
    congrFun
      (congrFun (congrFun (congrFun functionEquality false) false) false)
      false
  exact Eq.mpr pointEquality trivial

theorem bulk_criterion_relation_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedBulkCriterionModel := by
  intro selected
  have functionEquality :=
    congrArg
      BoundaryMajoranaCalculationModel.phaseSelectedByBulkCriterion selected
  have pointEquality :=
    congrFun
      (congrFun (congrFun (congrFun functionEquality false) false) false)
      false
  exact Eq.mpr pointEquality trivial

theorem bulk_gap_relation_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedBulkGapModel := by
  intro selected
  have functionEquality :=
    congrArg BoundaryMajoranaCalculationModel.bulkSpectrumGapped selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  exact Eq.mpr pointEquality trivial

theorem boundary_equation_relation_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedBoundaryEquationModel := by
  intro selected
  have functionEquality :=
    congrArg BoundaryMajoranaCalculationModel.modeSolvesBoundaryEquation selected
  have pointEquality :=
    congrFun
      (congrFun (congrFun (congrFun functionEquality false) false) false)
      false
  exact Eq.mpr pointEquality trivial

theorem localization_relation_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedLocalizationModel := by
  intro selected
  have functionEquality :=
    congrArg BoundaryMajoranaCalculationModel.modeLocalizedAt selected
  have pointEquality :=
    congrFun (congrFun (congrFun functionEquality false) false) false
  exact Eq.mpr pointEquality trivial

theorem zero_energy_relation_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedZeroEnergyModel := by
  intro selected
  have functionEquality :=
    congrArg BoundaryMajoranaCalculationModel.modeAtZeroEnergyFor selected
  have pointEquality :=
    congrFun (congrFun (congrFun functionEquality false) false) false
  exact Eq.mpr pointEquality trivial

theorem self_conjugacy_relation_is_retained :
    ¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
      changedSelfConjugacyModel := by
  intro selected
  have functionEquality :=
    congrArg BoundaryMajoranaCalculationModel.modeSelfConjugate selected
  have pointEquality := congrFun functionEquality false
  exact Eq.mpr pointEquality trivial

theorem all_twenty_one_boundary_majorana_model_components_are_observable :
    (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedDescriptionModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedSystemModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedMajoranaHamiltonianModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedTrivialHamiltonianModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedMajoranaPhaseModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedTrivialPhaseModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedInterfaceModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedModeModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedRegimeModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedValidityModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedDescriptionModelsSystemModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedHamiltonianGovernsSystemModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedSuperconductingSystemModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedDistinctPhasesModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedInterfaceSeparationModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedBulkCriterionModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedBulkGapModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedBoundaryEquationModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedLocalizationModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedZeroEnergyModel) ∧
      (¬retainedContext.SelectedBoundaryMajoranaSemanticsAt
        changedSelfConjugacyModel) := by
  exact
    ⟨description_is_retained, system_is_retained,
      majorana_hamiltonian_is_retained, trivial_hamiltonian_is_retained,
      majorana_phase_is_retained, trivial_phase_is_retained,
      interface_is_retained, mode_is_retained, regime_is_retained,
      validity_relation_is_retained, description_relation_is_retained,
      hamiltonian_relation_is_retained, superconducting_relation_is_retained,
      phase_distinction_relation_is_retained,
      interface_separation_relation_is_retained,
      bulk_criterion_relation_is_retained, bulk_gap_relation_is_retained,
      boundary_equation_relation_is_retained, localization_relation_is_retained,
      zero_energy_relation_is_retained, self_conjugacy_relation_is_retained⟩

/--
A separate finite directly inhabited model. Unlike the exact-retention audit
above, its two selected phase roles are distinct and every selected physical
object participates in a relation used by the direct boundary-mode route.
-/
def directContext :
    BoundaryMajoranaModeContext Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedMajoranaHamiltonian := false
  selectedTrivialHamiltonian := true
  selectedMajoranaPhase := false
  selectedTrivialPhase := true
  selectedInterface := false
  selectedMode := false
  selectedRegime := false
  validity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  descriptionModelsSystem := fun description system regime =>
    description = false ∧ system = false ∧ regime = false
  hamiltonianGovernsSystem := fun _hamiltonian system regime =>
    system = false ∧ regime = false
  superconductingSystem := fun system regime =>
    system = false ∧ regime = false
  phasesPhysicallyDistinct := fun majoranaPhase trivialPhase =>
    majoranaPhase = false ∧ trivialPhase = true
  interfaceSeparatesPhases :=
    fun interface majoranaPhase trivialPhase regime =>
      interface = false ∧ majoranaPhase = false ∧
        trivialPhase = true ∧ regime = false
  phaseSelectedByBulkCriterion :=
    fun description hamiltonian phase regime =>
      description = false ∧
        ((hamiltonian = false ∧ phase = false) ∨
          (hamiltonian = true ∧ phase = true)) ∧
        regime = false
  bulkSpectrumGapped := fun _hamiltonian regime =>
    regime = false
  modeSolvesBoundaryEquation :=
    fun mode interface description regime =>
      mode = false ∧ interface = false ∧ description = false ∧
        regime = false
  modeLocalizedAt := fun mode interface regime =>
    mode = false ∧ interface = false ∧ regime = false
  modeAtZeroEnergyFor := fun mode description regime =>
    mode = false ∧ description = false ∧ regime = false
  modeSelfConjugate := fun mode => mode = false

def directModel :
    BoundaryMajoranaCalculationModel Bool Bool Bool Bool Bool Bool Bool :=
  directContext.modelAt
    false false false true false true false false false

def changedDirectDescriptionModel :=
  { directModel with description := true }

def changedDirectSystemModel :=
  { directModel with system := true }

def changedDirectMajoranaHamiltonianModel :=
  { directModel with majoranaHamiltonian := true }

def changedDirectTrivialHamiltonianModel :=
  { directModel with trivialHamiltonian := false }

def changedDirectMajoranaPhaseModel :=
  { directModel with majoranaPhase := true }

def changedDirectTrivialPhaseModel :=
  { directModel with trivialPhase := false }

def changedDirectInterfaceModel :=
  { directModel with interface := true }

def changedDirectModeModel :=
  { directModel with mode := true }

def changedDirectRegimeModel :=
  { directModel with regime := true }

def changedDirectValidityModel :=
  { directModel with validAt := fun _ _ => False }

def changedDirectDescriptionModelsSystemModel :=
  { directModel with descriptionModelsSystem := fun _ _ _ => False }

def changedDirectHamiltonianGovernsSystemModel :=
  { directModel with hamiltonianGovernsSystem := fun _ _ _ => False }

def changedDirectSuperconductingSystemModel :=
  { directModel with superconductingSystem := fun _ _ => False }

def changedDirectDistinctPhasesModel :=
  { directModel with phasesPhysicallyDistinct := fun _ _ => False }

def changedDirectInterfaceSeparationModel :=
  { directModel with interfaceSeparatesPhases := fun _ _ _ _ => False }

def changedDirectBulkCriterionModel :=
  { directModel with phaseSelectedByBulkCriterion := fun _ _ _ _ => False }

def changedDirectBulkGapModel :=
  { directModel with bulkSpectrumGapped := fun _ _ => False }

def changedDirectBoundaryEquationModel :=
  { directModel with modeSolvesBoundaryEquation := fun _ _ _ _ => False }

def changedDirectLocalizationModel :=
  { directModel with modeLocalizedAt := fun _ _ _ => False }

def changedDirectZeroEnergyModel :=
  { directModel with modeAtZeroEnergyFor := fun _ _ _ => False }

def changedDirectSelfConjugacyModel :=
  { directModel with modeSelfConjugate := fun _ => False }

theorem direct_model_realizes_nonvacuous_boundary_majorana_mode :
    directModel.NonvacuousBoundaryMajoranaModeAt := by
  simp [BoundaryMajoranaCalculationModel.NonvacuousBoundaryMajoranaModeAt,
    directModel, directContext, modelAt, calculationModelAt]

inductive SelectedBoundaryMajoranaIndex where
  | description
  | system
  | majoranaHamiltonian
  | trivialHamiltonian
  | majoranaPhase
  | trivialPhase
  | interface
  | mode
  | regime
deriving DecidableEq, Repr

def mutateSelectedBoundaryMajoranaIndex :
    SelectedBoundaryMajoranaIndex →
      BoundaryMajoranaCalculationModel Bool Bool Bool Bool Bool Bool Bool
  | .description => changedDirectDescriptionModel
  | .system => changedDirectSystemModel
  | .majoranaHamiltonian => changedDirectMajoranaHamiltonianModel
  | .trivialHamiltonian => changedDirectTrivialHamiltonianModel
  | .majoranaPhase => changedDirectMajoranaPhaseModel
  | .trivialPhase => changedDirectTrivialPhaseModel
  | .interface => changedDirectInterfaceModel
  | .mode => changedDirectModeModel
  | .regime => changedDirectRegimeModel

inductive BoundaryMajoranaRetainedFamily where
  | validity
  | descriptionModelsSystem
  | hamiltonianGovernsSystem
  | superconductingSystem
  | phasesPhysicallyDistinct
  | interfaceSeparatesPhases
  | phaseSelectedByBulkCriterion
  | bulkSpectrumGapped
  | modeSolvesBoundaryEquation
  | modeLocalizedAt
  | modeAtZeroEnergyFor
  | modeSelfConjugate
deriving DecidableEq, Repr

def mutateBoundaryMajoranaRetainedFamily :
    BoundaryMajoranaRetainedFamily →
      BoundaryMajoranaCalculationModel Bool Bool Bool Bool Bool Bool Bool
  | .validity => changedDirectValidityModel
  | .descriptionModelsSystem => changedDirectDescriptionModelsSystemModel
  | .hamiltonianGovernsSystem => changedDirectHamiltonianGovernsSystemModel
  | .superconductingSystem => changedDirectSuperconductingSystemModel
  | .phasesPhysicallyDistinct => changedDirectDistinctPhasesModel
  | .interfaceSeparatesPhases => changedDirectInterfaceSeparationModel
  | .phaseSelectedByBulkCriterion => changedDirectBulkCriterionModel
  | .bulkSpectrumGapped => changedDirectBulkGapModel
  | .modeSolvesBoundaryEquation => changedDirectBoundaryEquationModel
  | .modeLocalizedAt => changedDirectLocalizationModel
  | .modeAtZeroEnergyFor => changedDirectZeroEnergyModel
  | .modeSelfConjugate => changedDirectSelfConjugacyModel

theorem all_nine_selected_boundary_majorana_indices_change_direct_semantics
    (index : SelectedBoundaryMajoranaIndex) :
    directModel.NonvacuousBoundaryMajoranaModeAt ∧
      ¬((mutateSelectedBoundaryMajoranaIndex index)
        |>.NonvacuousBoundaryMajoranaModeAt) := by
  refine ⟨direct_model_realizes_nonvacuous_boundary_majorana_mode, ?_⟩
  cases index <;>
    simp [mutateSelectedBoundaryMajoranaIndex,
      changedDirectDescriptionModel, changedDirectSystemModel,
      changedDirectMajoranaHamiltonianModel,
      changedDirectTrivialHamiltonianModel,
      changedDirectMajoranaPhaseModel, changedDirectTrivialPhaseModel,
      changedDirectInterfaceModel, changedDirectModeModel,
      changedDirectRegimeModel,
      BoundaryMajoranaCalculationModel.NonvacuousBoundaryMajoranaModeAt,
      directModel, directContext, modelAt, calculationModelAt]

theorem all_twelve_boundary_majorana_relation_families_change_direct_semantics
    (family : BoundaryMajoranaRetainedFamily) :
    directModel.NonvacuousBoundaryMajoranaModeAt ∧
      ¬((mutateBoundaryMajoranaRetainedFamily family)
        |>.NonvacuousBoundaryMajoranaModeAt) := by
  refine ⟨direct_model_realizes_nonvacuous_boundary_majorana_mode, ?_⟩
  cases family <;>
    simp [mutateBoundaryMajoranaRetainedFamily,
      changedDirectValidityModel, changedDirectDescriptionModelsSystemModel,
      changedDirectHamiltonianGovernsSystemModel,
      changedDirectSuperconductingSystemModel,
      changedDirectDistinctPhasesModel, changedDirectInterfaceSeparationModel,
      changedDirectBulkCriterionModel, changedDirectBulkGapModel,
      changedDirectBoundaryEquationModel, changedDirectLocalizationModel,
      changedDirectZeroEnergyModel, changedDirectSelfConjugacyModel,
      BoundaryMajoranaCalculationModel.NonvacuousBoundaryMajoranaModeAt,
      directModel, directContext, modelAt, calculationModelAt]

end ModelSensitivity

end BoundaryMajoranaModeContext




end PhysicsLogic.Framework
