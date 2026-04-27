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

/-- Compatibility index-convention data for `so(1,d-1)` spinor constructions.
New semantic work should prefer `CliffordModule`, using these finite-index
packages only to record physics normalization and basis conventions. -/
structure CliffordRepresentationData (d : ℕ) (H : Type*) [AddCommGroup H] [Module ℂ H] where
  eta : Fin d → Fin d → ℂ
  gamma : Fin d → Endomorphism H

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

/-- Clifford relation `{Gamma^mu, Gamma^nu} = 2 eta^{mu nu}` in operator form. -/
def CliffordAlgebraRelation {d : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (data : CliffordRepresentationData d H) : Prop :=
  ∀ mu nu : Fin d,
    opAntiComm (data.gamma mu) (data.gamma nu) =
      (2 * data.eta mu nu) • (1 : Endomorphism H)

/-- A Mathlib-backed coordinate presentation satisfies the legacy Clifford
anticommutation relation. -/
theorem CliffordCoordinatePresentation.cliffordRelation {d : ℕ}
    {V H : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup H] [Module ℂ H]
    (data : CliffordCoordinatePresentation d V H) :
    CliffordAlgebraRelation data.toLegacy := by
  intro mu nu
  change
    opAntiComm (data.moduleData.gamma (data.basisVector mu))
      (data.moduleData.gamma (data.basisVector nu)) =
      (2 * data.eta mu nu) • (1 : Endomorphism H)
  rw [opAntiComm, CliffordModule.gamma_anticomm, data.eta_eq_polar]

/-- Source-claim discharge definition for Clifford-algebra representation relation from Appendix L. -/
def clifford_algebra_relation_via_source_claim {d : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (data : CliffordRepresentationData d H)
    (h_source : SourceClaimFor
      AssumptionId.symSpinorCliffordAlgebraRelation
      (CliffordAlgebraRelation data)) :
    CliffordAlgebraRelation data := by
  exact h_source.discharge

/-- Fermionic-oscillator data for even-dimensional Clifford constructions. -/
structure EvenCliffordFockData (n : ℕ) (H : Type*) [AddCommGroup H] [Module ℂ H] where
  gammaPlus : Fin n → Endomorphism H
  gammaMinus : Fin n → Endomorphism H
  vacuum : H
  chirality : Endomorphism H

/-- Even-dimensional Fock-style construction relations for spinor representations. -/
def EvenCliffordFockRelation {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (data : EvenCliffordFockData n H) : Prop :=
  (∀ a b : Fin n,
    opAntiComm (data.gammaPlus a) (data.gammaMinus b) =
      (deltaFin a b) • (1 : Endomorphism H)) ∧
  (∀ a b : Fin n, opAntiComm (data.gammaPlus a) (data.gammaPlus b) = 0) ∧
  (∀ a b : Fin n, opAntiComm (data.gammaMinus a) (data.gammaMinus b) = 0) ∧
  (∀ a : Fin n, data.gammaMinus a data.vacuum = 0) ∧
  (data.chirality * data.chirality = 1)

/-- Source-claim discharge definition for even-dimensional Clifford/Fock construction package. -/
def even_clifford_fock_relation_via_source_claim {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (data : EvenCliffordFockData n H)
    (h_source : SourceClaimFor
      AssumptionId.symSpinorEvenCliffordFockRelation
      (EvenCliffordFockRelation data)) :
    EvenCliffordFockRelation data := by
  exact h_source.discharge

/-- Chiral/anti-chiral dimension split in even dimensions (`d = 2n`). -/
def ChiralityEigenspaceDimensions (n leftDim rightDim : ℕ) : Prop :=
  n > 0 → leftDim = 2 ^ (n - 1) ∧ rightDim = 2 ^ (n - 1)

/-- Source-claim discharge definition for chiral/anti-chiral dimension split for even-dimensional spinors. -/
def chirality_eigenspace_dimensions_via_source_claim
    (n leftDim rightDim : ℕ)
    (h_source : SourceClaimFor
      AssumptionId.symSpinorChiralityEigenspaceDimensions
      (ChiralityEigenspaceDimensions n leftDim rightDim)) :
    ChiralityEigenspaceDimensions n leftDim rightDim := by
  exact h_source.discharge

/-- Mod-8 admissibility condition for Majorana reality constraints in even dimensions. -/
def MajoranaConditionAdmissibleEven (d : ℕ) : Prop :=
  d % 2 = 0 ∧ d % 8 ≠ 6

/-- Source-claim discharge definition for mod-8 Majorana admissibility condition in even dimensions. -/
def majorana_condition_admissible_even_via_source_claim
    (d : ℕ)
    (h_source : SourceClaimFor
      AssumptionId.symSpinorMajoranaAdmissibleEven
      (MajoranaConditionAdmissibleEven d)) :
    MajoranaConditionAdmissibleEven d := by
  exact h_source.discharge

/-- Mod-8 admissibility condition for simultaneous Majorana and Weyl constraints. -/
def MajoranaWeylAdmissible (d : ℕ) : Prop :=
  d % 8 = 2

/-- Source-claim discharge definition for mod-8 Majorana-Weyl admissibility condition. -/
def majorana_weyl_admissible_via_source_claim
    (d : ℕ)
    (h_source : SourceClaimFor
      AssumptionId.symSpinorMajoranaWeylAdmissible
      (MajoranaWeylAdmissible d)) :
    MajoranaWeylAdmissible d := by
  exact h_source.discharge

/-- Charge-conjugation package for gamma-matrix transpose relations. -/
structure ChargeConjugationData (d : ℕ) (H : Type*) [AddCommGroup H] [Module ℂ H] where
  gamma : Fin d → Endomorphism H
  gammaTranspose : Fin d → Endomorphism H
  chargeConj : Endomorphism H
  chargeConjInv : Endomorphism H

/-- Charge-conjugation relation `C Gamma C^{-1} = - Gamma^T`. -/
def ChargeConjugationRelation {d : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (data : ChargeConjugationData d H) : Prop :=
  data.chargeConj * data.chargeConjInv = 1 ∧
  data.chargeConjInv * data.chargeConj = 1 ∧
  ∀ mu : Fin d,
    data.chargeConj * data.gamma mu * data.chargeConjInv = -data.gammaTranspose mu

/-- Source-claim discharge definition for charge-conjugation relation package for spinor conventions. -/
def charge_conjugation_relation_via_source_claim {d : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (data : ChargeConjugationData d H)
    (h_source : SourceClaimFor
      AssumptionId.symSpinorChargeConjugationRelation
      (ChargeConjugationRelation data)) :
    ChargeConjugationRelation data := by
  exact h_source.discharge

/-- `so(1,9)` spinor convention data (Majorana-Weyl index conventions). -/
structure So19SpinorConventionData where
  chargeConj : Fin 16 → Fin 16 → ℂ
  gammaLower : Fin 10 → Fin 16 → Fin 16 → ℂ
  gammaUpper : Fin 10 → Fin 16 → Fin 16 → ℂ

/-- Core `so(1,9)` convention identities, including the cyclic Fierz-type relation. -/
def So19ConventionPackage (data : So19SpinorConventionData) : Prop :=
  (∀ a b : Fin 16, data.chargeConj a b = -data.chargeConj b a) ∧
  (∀ m : Fin 10, ∀ a b : Fin 16, data.gammaLower m a b = data.gammaLower m b a) ∧
  (∀ m : Fin 10, ∀ a b : Fin 16, data.gammaUpper m a b = data.gammaUpper m b a) ∧
  (∀ m : Fin 10, ∀ a b c d : Fin 16,
    data.gammaLower m a b * data.gammaUpper m c d +
      data.gammaLower m a c * data.gammaUpper m b d +
      data.gammaLower m a d * data.gammaUpper m b c = 0)

/-- Source-claim discharge definition for `so(1,9)` spinor convention package from Appendix L. -/
def so19_convention_package_via_source_claim
    (data : So19SpinorConventionData)
    (h_source : SourceClaimFor
      AssumptionId.symSpinorSo19ConventionPackage
      (So19ConventionPackage data)) :
    So19ConventionPackage data := by
  exact h_source.discharge

/-- `so(1,3)` Weyl/Majorana spinor convention data. -/
structure So13SpinorConventionData where
  metric : Fin 4 → Fin 4 → ℂ
  gammaChiral : Fin 4 → Fin 2 → Fin 2 → ℂ
  gammaAnti : Fin 4 → Fin 2 → Fin 2 → ℂ
  fromWeyl : (Fin 2 → ℂ) → (Fin 4 → ℂ)
  bilinearMajorana : (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ
  bilinearWeyl : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ

/-- Core `so(1,3)` convention relations used in this abstraction layer. -/
def So13ConventionPackage (data : So13SpinorConventionData) : Prop :=
  (∀ mu nu : Fin 4,
    (∑ a : Fin 2, ∑ adot : Fin 2,
      data.gammaChiral mu a adot * data.gammaAnti nu adot a) =
      2 * data.metric mu nu) ∧
  (∀ chi1 chi2 : Fin 2 → ℂ,
    data.bilinearMajorana (data.fromWeyl chi1) (data.fromWeyl chi2) =
      data.bilinearWeyl chi1 chi2 + data.bilinearWeyl chi2 chi1)

/-- Source-claim discharge definition for `so(1,3)` spinor convention package from Appendix L. -/
def so13_convention_package_via_source_claim
    (data : So13SpinorConventionData)
    (h_source : SourceClaimFor
      AssumptionId.symSpinorSo13ConventionPackage
      (So13ConventionPackage data)) :
    So13ConventionPackage data := by
  exact h_source.discharge

/-- `so(1,2)` spinor convention data. -/
structure So12SpinorConventionData where
  gamma : Fin 3 → Fin 2 → Fin 2 → ℂ
  gammaSym : Fin 3 → Fin 2 → Fin 2 → ℂ

/-- Core `so(1,2)` convention relations used in this abstraction layer. -/
def So12ConventionPackage (data : So12SpinorConventionData) : Prop :=
  (∀ mu : Fin 3, ∀ a b : Fin 2,
    star (data.gamma mu a b) = data.gamma mu a b) ∧
  (∀ mu : Fin 3, ∀ a b : Fin 2, data.gammaSym mu a b = data.gammaSym mu b a)

/-- Source-claim discharge definition for `so(1,2)` spinor convention package from Appendix L. -/
def so12_convention_package_via_source_claim
    (data : So12SpinorConventionData)
    (h_source : SourceClaimFor
      AssumptionId.symSpinorSo12ConventionPackage
      (So12ConventionPackage data)) :
    So12ConventionPackage data := by
  exact h_source.discharge

/-- Euclidean `d=8` triality gamma-data interface. -/
structure D8TrialityData where
  C : Fin 8 → Fin 8 → Fin 8 → ℂ

/-- `d=8` triality/Clifford relations in index notation. -/
def D8TrialityRelations (data : D8TrialityData) : Prop :=
  (∀ i j : Fin 8, ∀ a b : Fin 8,
    (∑ c : Fin 8, (data.C i a c * data.C j c b +
      data.C j a c * data.C i c b)) =
      2 * deltaFin i j * deltaFin a b) ∧
  (∀ i j : Fin 8, ∀ adot bdot : Fin 8,
    (∑ c : Fin 8, (data.C i adot c * data.C j c bdot +
      data.C j adot c * data.C i c bdot)) =
      2 * deltaFin i j * deltaFin adot bdot) ∧
  (∀ a b c d : Fin 8,
    (∑ i : Fin 8, (data.C i a c * data.C i d b +
      data.C i b c * data.C i d a)) =
      2 * deltaFin a b * deltaFin c d)

/-- Source-claim discharge definition for Euclidean `d=8` triality gamma relations from Appendix L. -/
def d8_triality_relations_via_source_claim
    (data : D8TrialityData)
    (h_source : SourceClaimFor
      AssumptionId.symSpinorEuclideanD8TrialityRelations
      (D8TrialityRelations data)) :
    D8TrialityRelations data := by
  exact h_source.discharge

/-- Euclidean `d=6` `su(4) ~= so(6)` gamma-data interface. -/
structure D6Su4GammaData where
  gammaLower : Fin 6 → Fin 4 → Fin 4 → ℂ
  gammaUpper : Fin 6 → Fin 4 → Fin 4 → ℂ

/-- Core `d=6` gamma-index contraction identity for the `su(4)` spinor conventions. -/
def D6Su4GammaIdentity (data : D6Su4GammaData) : Prop :=
  ∀ I J K L : Fin 4,
    (∑ i : Fin 6, data.gammaLower i I J * data.gammaUpper i K L) =
      -2 * (deltaFin I K * deltaFin J L - deltaFin I L * deltaFin J K)

/-- Source-claim discharge definition for Euclidean `d=6` gamma-index identity from Appendix L. -/
def d6_su4_gamma_identity_via_source_claim
    (data : D6Su4GammaData)
    (h_source : SourceClaimFor
      AssumptionId.symSpinorEuclideanD6Su4GammaIdentity
      (D6Su4GammaIdentity data)) :
    D6Su4GammaIdentity data := by
  exact h_source.discharge

end PhysicsLogic.Symmetries
