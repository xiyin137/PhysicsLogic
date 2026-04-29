import PhysicsLogic.Assumptions
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic

namespace PhysicsLogic.Symmetries

open scoped BigOperators

set_option autoImplicit false

/-- Endomorphisms of a complex representation space. -/
abbrev Endomorphism (H : Type*) [AddCommGroup H] [Module ℂ H] := Module.End ℂ H

/-- Mathlib-backed Clifford module.

This is the preferred semantic interface for spinor constructions: a spinor
space is acted on by the actual Clifford algebra of a quadratic form, and gamma
operators are obtained by composing the universal Clifford injection with the
representation. The index-convention packages below remain useful for physics
normalizations, but they should refine this interface rather than replace it. -/
structure CliffordModule (V S : Type*) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup S] [Module ℂ S] where
  /-- Quadratic form on the vector representation. -/
  quadraticForm : QuadraticForm ℂ V
  /-- Ring representation of the Clifford algebra on the spinor space. -/
  representation : CliffordAlgebra quadraticForm →+* Endomorphism S
  /-- Scalar compatibility of the representation. This replaces ad hoc gamma
  scalar rules with an explicit algebra-action condition. -/
  representation_smul : ∀ (z : ℂ) (x : CliffordAlgebra quadraticForm),
    representation (z • x) = z • representation x

namespace CliffordModule

/-- Gamma map induced by the universal Clifford-algebra injection. -/
def gamma {V S : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup S] [Module ℂ S] (data : CliffordModule V S) :
    V →ₗ[ℂ] Endomorphism S where
  toFun v := data.representation ((CliffordAlgebra.ι data.quadraticForm) v)
  map_add' v w := by simp
  map_smul' z v := by
    change data.representation ((CliffordAlgebra.ι data.quadraticForm) (z • v)) =
      z • data.representation ((CliffordAlgebra.ι data.quadraticForm) v)
    rw [map_smul]
    exact data.representation_smul z ((CliffordAlgebra.ι data.quadraticForm) v)

/-- Squaring a gamma operator gives the quadratic form times the identity. -/
theorem gamma_square {V S : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup S] [Module ℂ S] (data : CliffordModule V S) (v : V) :
    data.gamma v * data.gamma v = data.quadraticForm v • (1 : Endomorphism S) := by
  change data.representation ((CliffordAlgebra.ι data.quadraticForm) v) *
      data.representation ((CliffordAlgebra.ι data.quadraticForm) v) =
    data.quadraticForm v • (1 : Endomorphism S)
  rw [← RingHom.map_mul data.representation, CliffordAlgebra.ι_sq_scalar]
  simpa [Algebra.smul_def] using
    data.representation_smul (data.quadraticForm v) (1 : CliffordAlgebra data.quadraticForm)

/-- Anticommuting two gamma operators gives the polar form times the identity. -/
theorem gamma_anticomm {V S : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup S] [Module ℂ S] (data : CliffordModule V S) (v w : V) :
    data.gamma v * data.gamma w + data.gamma w * data.gamma v =
      (QuadraticMap.polar data.quadraticForm v w) • (1 : Endomorphism S) := by
  change data.representation ((CliffordAlgebra.ι data.quadraticForm) v) *
        data.representation ((CliffordAlgebra.ι data.quadraticForm) w) +
      data.representation ((CliffordAlgebra.ι data.quadraticForm) w) *
        data.representation ((CliffordAlgebra.ι data.quadraticForm) v) =
    (QuadraticMap.polar data.quadraticForm v w) • (1 : Endomorphism S)
  rw [← RingHom.map_mul data.representation, ← RingHom.map_mul data.representation,
    ← RingHom.map_add data.representation, CliffordAlgebra.ι_mul_ι_add_swap]
  simpa [Algebra.smul_def] using
    data.representation_smul (QuadraticMap.polar data.quadraticForm v w)
      (1 : CliffordAlgebra data.quadraticForm)

end CliffordModule

/-- Operator commutator. -/
def opComm {H : Type*} [AddCommGroup H] [Module ℂ H]
    (A B : Endomorphism H) : Endomorphism H :=
  A * B - B * A

/-- Operator anticommutator. -/
def opAntiComm {H : Type*} [AddCommGroup H] [Module ℂ H]
    (A B : Endomorphism H) : Endomorphism H :=
  A * B + B * A

/-- Kronecker delta on finite indices. -/
def deltaFin {n : ℕ} (i j : Fin n) : ℂ :=
  if i = j then 1 else 0

/-- Law-bearing index-convention data for `so(1,d-1)` spinor constructions.
New semantic work should prefer `CliffordModule`, using these finite-index
records only to record physics normalization and basis conventions. -/
structure CliffordRepresentationData (d : ℕ) (H : Type*) [AddCommGroup H] [Module ℂ H] where
  eta : Fin d → Fin d → ℂ
  gamma : Fin d → Endomorphism H
  clifford_relation : ∀ mu nu : Fin d,
    opAntiComm (gamma mu) (gamma nu) =
      (2 * eta mu nu) • (1 : Endomorphism H)

/-- Coordinate gamma-matrix presentation refined by a Mathlib Clifford module.

This is the preferred way to use finite gamma matrices in new code: the
coordinate labels and metric components are tied to vectors in a genuine
`CliffordModule`, so the old index package cannot float independently of the
Clifford-algebra semantics. -/
structure CliffordCoordinatePresentation (d : ℕ)
    (V H : Type*) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup H] [Module ℂ H] where
  /-- Semantic Clifford-module data. -/
  moduleData : CliffordModule V H
  /-- Coordinate vector assigned to each gamma-matrix label. -/
  basisVector : Fin d → V
  /-- Metric components in the coordinate basis are the Clifford quadratic
      form's polar pairing, with the standard factor matching
      `{γᵢ,γⱼ}=polar(eᵢ,eⱼ)`. -/
  eta : Fin d → Fin d → ℂ
  eta_eq_polar : ∀ i j : Fin d,
    2 * eta i j =
      QuadraticMap.polar moduleData.quadraticForm (basisVector i) (basisVector j)
  /-- Coordinate gamma matrices are induced from the Clifford-module action. -/
  gamma_eq_module : ∀ i : Fin d,
    moduleData.gamma (basisVector i) = moduleData.representation
      ((CliffordAlgebra.ι moduleData.quadraticForm) (basisVector i))

/-- Forget a semantic coordinate presentation to the legacy finite-index
gamma-matrix record. -/
def CliffordCoordinatePresentation.toLegacy {d : ℕ}
    {V H : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup H] [Module ℂ H]
    (data : CliffordCoordinatePresentation d V H) :
    CliffordRepresentationData d H where
  eta := data.eta
  gamma := fun i => data.moduleData.gamma (data.basisVector i)
  clifford_relation := by
    intro mu nu
    rw [opAntiComm, CliffordModule.gamma_anticomm, data.eta_eq_polar]

/-- Fermionic-oscillator data for even-dimensional Clifford constructions. -/
structure EvenCliffordFockData (n : ℕ) (H : Type*) [AddCommGroup H] [Module ℂ H] where
  gammaPlus : Fin n → Endomorphism H
  gammaMinus : Fin n → Endomorphism H
  vacuum : H
  chirality : Endomorphism H
  plus_minus_anticomm : ∀ a b : Fin n,
    opAntiComm (gammaPlus a) (gammaMinus b) =
      (deltaFin a b) • (1 : Endomorphism H)
  plus_plus_anticomm : ∀ a b : Fin n,
    opAntiComm (gammaPlus a) (gammaPlus b) = 0
  minus_minus_anticomm : ∀ a b : Fin n,
    opAntiComm (gammaMinus a) (gammaMinus b) = 0
  vacuum_annihilated : ∀ a : Fin n, gammaMinus a vacuum = 0
  chirality_square : chirality * chirality = 1

/-- Chiral/anti-chiral dimension split data in even dimensions (`d = 2n`). -/
structure ChiralityEigenspaceData where
  n : ℕ
  leftDim : ℕ
  rightDim : ℕ
  dimension_split : n > 0 → leftDim = 2 ^ (n - 1) ∧ rightDim = 2 ^ (n - 1)

/-- Mod-8 admissibility data for Majorana reality constraints in even dimensions. -/
structure MajoranaAdmissibleEvenData where
  d : ℕ
  even_dimension : d % 2 = 0
  not_six_mod_eight : d % 8 ≠ 6

/-- Mod-8 admissibility data for simultaneous Majorana and Weyl constraints. -/
structure MajoranaWeylAdmissibleData where
  d : ℕ
  mod_eight : d % 8 = 2

/-- Charge-conjugation data for gamma-matrix transpose relations. -/
structure ChargeConjugationData (d : ℕ) (H : Type*) [AddCommGroup H] [Module ℂ H] where
  gamma : Fin d → Endomorphism H
  gammaTranspose : Fin d → Endomorphism H
  chargeConj : Endomorphism H
  chargeConjInv : Endomorphism H
  left_inverse : chargeConj * chargeConjInv = 1
  right_inverse : chargeConjInv * chargeConj = 1
  conjugates_gamma_transpose : ∀ mu : Fin d,
    chargeConj * gamma mu * chargeConjInv = -gammaTranspose mu

/-- `so(1,9)` spinor convention data (Majorana-Weyl index conventions). -/
structure So19SpinorConventionData where
  chargeConj : Fin 16 → Fin 16 → ℂ
  gammaLower : Fin 10 → Fin 16 → Fin 16 → ℂ
  gammaUpper : Fin 10 → Fin 16 → Fin 16 → ℂ
  charge_conj_antisymmetric : ∀ a b : Fin 16, chargeConj a b = -chargeConj b a
  gamma_lower_symmetric : ∀ m : Fin 10, ∀ a b : Fin 16,
    gammaLower m a b = gammaLower m b a
  gamma_upper_symmetric : ∀ m : Fin 10, ∀ a b : Fin 16,
    gammaUpper m a b = gammaUpper m b a
  cyclic_gamma_identity : ∀ m : Fin 10, ∀ a b c d : Fin 16,
    gammaLower m a b * gammaUpper m c d +
      gammaLower m a c * gammaUpper m b d +
      gammaLower m a d * gammaUpper m b c = 0

/-- `so(1,3)` Weyl/Majorana spinor convention data. -/
structure So13SpinorConventionData where
  metric : Fin 4 → Fin 4 → ℂ
  gammaChiral : Fin 4 → Fin 2 → Fin 2 → ℂ
  gammaAnti : Fin 4 → Fin 2 → Fin 2 → ℂ
  fromWeyl : (Fin 2 → ℂ) → (Fin 4 → ℂ)
  bilinearMajorana : (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ
  bilinearWeyl : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ
  gamma_contraction : ∀ mu nu : Fin 4,
    (∑ a : Fin 2, ∑ adot : Fin 2,
      gammaChiral mu a adot * gammaAnti nu adot a) =
      2 * metric mu nu
  majorana_weyl_bilinear : ∀ chi1 chi2 : Fin 2 → ℂ,
    bilinearMajorana (fromWeyl chi1) (fromWeyl chi2) =
      bilinearWeyl chi1 chi2 + bilinearWeyl chi2 chi1

/-- `so(1,2)` spinor convention data. -/
structure So12SpinorConventionData where
  gamma : Fin 3 → Fin 2 → Fin 2 → ℂ
  gammaSym : Fin 3 → Fin 2 → Fin 2 → ℂ
  gamma_real : ∀ mu : Fin 3, ∀ a b : Fin 2,
    star (gamma mu a b) = gamma mu a b
  gamma_sym_symmetric : ∀ mu : Fin 3, ∀ a b : Fin 2,
    gammaSym mu a b = gammaSym mu b a

/-- Euclidean `d=8` triality gamma-data interface. -/
structure D8TrialityData where
  C : Fin 8 → Fin 8 → Fin 8 → ℂ
  vector_spinor_clifford : ∀ i j : Fin 8, ∀ a b : Fin 8,
    (∑ c : Fin 8, (C i a c * C j c b +
      C j a c * C i c b)) =
      2 * deltaFin i j * deltaFin a b
  vector_cospinor_clifford : ∀ i j : Fin 8, ∀ adot bdot : Fin 8,
    (∑ c : Fin 8, (C i adot c * C j c bdot +
      C j adot c * C i c bdot)) =
      2 * deltaFin i j * deltaFin adot bdot
  triality_fierz : ∀ a b c d : Fin 8,
    (∑ i : Fin 8, (C i a c * C i d b +
      C i b c * C i d a)) =
      2 * deltaFin a b * deltaFin c d

/-- Euclidean `d=6` `su(4) ~= so(6)` gamma-data interface. -/
structure D6Su4GammaData where
  gammaLower : Fin 6 → Fin 4 → Fin 4 → ℂ
  gammaUpper : Fin 6 → Fin 4 → Fin 4 → ℂ
  contraction_identity : ∀ I J K L : Fin 4,
    (∑ i : Fin 6, gammaLower i I J * gammaUpper i K L) =
      -2 * (deltaFin I K * deltaFin J L - deltaFin I L * deltaFin J K)

end PhysicsLogic.Symmetries
