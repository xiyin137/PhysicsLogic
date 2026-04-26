import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic

namespace PhysicsLogic.Symmetries

open Matrix

universe u v

/-- Commutator for matrices: [A,B] = AB - BA -/
def commutator {n : ℕ} {R : Type*} [Ring R] (A B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  A * B - B * A

/-- Notation for commutator -/
notation:90 "[" A "," B "]" => commutator A B

/-- Preferred Mathlib-backed carrier for a Lie algebra.

This is the bridge away from purely matrix-indexed structure constants: any
physics-facing Lie algebra model should expose an actual `LieRing`/
`LieAlgebra` instance so Jacobi, bilinearity, morphisms, ideals, quotients, and
representations can use Mathlib's algebraic API rather than being re-stated as
isolated predicates. -/
structure MathlibLieAlgebraModel (R : Type u) [CommRing R] where
  /-- The underlying carrier. -/
  Carrier : Type v
  /-- Additive abelian group structure. -/
  [instAdd : AddCommGroup Carrier]
  /-- Scalar action over the base ring. -/
  [instModule : Module R Carrier]
  /-- Lie ring bracket and Jacobi identity. -/
  [instLieRing : LieRing Carrier]
  /-- Compatibility between scalar multiplication and the Lie bracket. -/
  [instLieAlgebra : LieAlgebra R Carrier]

attribute [instance] MathlibLieAlgebraModel.instAdd
attribute [instance] MathlibLieAlgebraModel.instModule
attribute [instance] MathlibLieAlgebraModel.instLieRing
attribute [instance] MathlibLieAlgebraModel.instLieAlgebra

/-- Mathlib-backed Lorentz Lie algebra with a distinguished six-generator
physics basis. The older matrix-structure-constant interface below is kept as a
finite-coordinate presentation, but this is the preferred semantic interface. -/
structure MathlibLorentzLieAlgebra where
  /-- Real Lie algebra model. -/
  model : MathlibLieAlgebraModel ℝ
  /-- Six Lorentz generators: three rotations and three boosts, convention
  chosen by the client theory. -/
  generators : Fin 6 → model.Carrier
  /-- Structure constants in the chosen physics basis. -/
  structureConstants : Fin 6 → Fin 6 → Fin 6 → ℝ
  /-- The Mathlib Lie bracket is represented by the displayed structure
  constants in the chosen basis. -/
  commutation_relations : ∀ i j : Fin 6,
    ⁅generators i, generators j⁆ = ∑ k : Fin 6, structureConstants i j k • generators k

/-- Mathlib-backed Poincare Lie algebra presentation. The structure separates
the semantic Lie algebra from the basis-index bookkeeping and makes the
Lorentz/translation split explicit rather than hiding it in comments. -/
structure MathlibPoincareLieAlgebra where
  /-- Real Lie algebra model. -/
  model : MathlibLieAlgebraModel ℝ
  /-- Embedding of Lorentz generator labels into the ten-generator basis. -/
  lorentzIndex : Fin 6 → Fin 10
  /-- Embedding of translation generator labels into the ten-generator basis. -/
  translationIndex : Fin 4 → Fin 10
  /-- The Lorentz and translation labels are disjoint. -/
  index_disjoint : ∀ i a, lorentzIndex i ≠ translationIndex a
  /-- The ten labels are exhausted by Lorentz plus translation generators. -/
  index_exhaustive :
    ∀ k : Fin 10, (∃ i : Fin 6, k = lorentzIndex i) ∨
      (∃ a : Fin 4, k = translationIndex a)
  /-- Ten Poincare generators. -/
  generators : Fin 10 → model.Carrier
  /-- Structure constants in the chosen physics basis. -/
  structureConstants : Fin 10 → Fin 10 → Fin 10 → ℝ
  /-- The Mathlib Lie bracket is represented by the displayed structure
  constants in the chosen basis. -/
  commutation_relations : ∀ i j : Fin 10,
    ⁅generators i, generators j⁆ = ∑ k : Fin 10, structureConstants i j k • generators k

/-- Structure for Lie algebra exponential maps -/
structure LieExponentialMaps where
  /-- Exponential map: Lie algebra → Lie group (complex) -/
  lieExp : {n : ℕ} → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ
  /-- Real exponential map for real matrices -/
  lieExpReal : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ

/-- Compatibility finite-matrix presentation for the Lorentz Lie algebra.
New semantic work should prefer `MathlibLorentzLieAlgebra`; this record is a
coordinate presentation with explicit generators and structure constants. -/
structure LorentzLieAlgebra where
  /-- Lorentz algebra generators: 3 boosts + 3 rotations = 6 generators -/
  generators : Fin 6 → Matrix (Fin 4) (Fin 4) ℝ
  /-- Structure constants for Lorentz algebra -/
  structureConstants : Fin 6 → Fin 6 → Fin 6 → ℝ
  /-- Antisymmetry of the Lie bracket in structure constants. -/
  structureConstants_antisym :
    ∀ i j k, structureConstants i j k = -structureConstants j i k
  /-- Jacobi identity in structure-constant form. -/
  structureConstants_jacobi :
    ∀ i j k l,
      (∑ m : Fin 6,
        structureConstants i j m * structureConstants m k l +
        structureConstants j k m * structureConstants m i l +
        structureConstants k i m * structureConstants m j l) = 0
  /-- Commutation relations: [L_i, L_j] = f^k_ij L_k -/
  commutation_relations : ∀ (i j : Fin 6),
    commutator (generators i) (generators j) =
      ∑ k, structureConstants i j k • generators k

/-- Matrix coordinate presentation refined by a Mathlib-backed Lorentz Lie
algebra.  New code that needs matrices should prefer this bridge: the matrices
are an explicit representation of the semantic Lie algebra, rather than an
independent table of structure constants. -/
structure LorentzMatrixCoordinatePresentation where
  semantic : MathlibLorentzLieAlgebra
  matrixOf : semantic.model.Carrier → Matrix (Fin 4) (Fin 4) ℝ
  map_add : ∀ X Y, matrixOf (X + Y) = matrixOf X + matrixOf Y
  map_smul : ∀ (a : ℝ) X, matrixOf (a • X) = a • matrixOf X
  map_bracket : ∀ X Y,
    matrixOf ⁅X, Y⁆ = commutator (matrixOf X) (matrixOf Y)
  generators_matrix : Fin 6 → Matrix (Fin 4) (Fin 4) ℝ
  generators_matrix_eq : ∀ i,
    generators_matrix i = matrixOf (semantic.generators i)
  /-- Coordinate-basis antisymmetry witness for the legacy table. -/
  structureConstants_antisym :
    ∀ i j k, semantic.structureConstants i j k =
      -semantic.structureConstants j i k
  /-- Coordinate-basis Jacobi witness for the legacy table. -/
  structureConstants_jacobi :
    ∀ i j k l,
      (∑ m : Fin 6,
        semantic.structureConstants i j m * semantic.structureConstants m k l +
        semantic.structureConstants j k m * semantic.structureConstants m i l +
        semantic.structureConstants k i m * semantic.structureConstants m j l) = 0
  /-- Matrix commutator law in the chosen coordinate representation. -/
  matrix_commutation_relations : ∀ i j : Fin 6,
    commutator (generators_matrix i) (generators_matrix j) =
      ∑ k, semantic.structureConstants i j k • generators_matrix k

/-- Forget the semantic bridge to the legacy coordinate-only record. -/
def LorentzMatrixCoordinatePresentation.toLegacy
    (data : LorentzMatrixCoordinatePresentation) : LorentzLieAlgebra where
  generators := data.generators_matrix
  structureConstants := data.semantic.structureConstants
  structureConstants_antisym := data.structureConstants_antisym
  structureConstants_jacobi := data.structureConstants_jacobi
  commutation_relations := data.matrix_commutation_relations

/-- Compatibility finite-matrix presentation for the Poincare Lie algebra.
New semantic work should prefer `MathlibPoincareLieAlgebra`; this record is a
coordinate presentation with explicit generators and structure constants. -/
structure PoincareLieAlgebra (lorentz : LorentzLieAlgebra) where
  /-- Poincaré algebra generators: 6 Lorentz + 4 translations = 10 generators -/
  generators : Fin 10 → Matrix (Fin 4) (Fin 4) ℝ
  /-- Structure constants for Poincaré algebra -/
  structureConstants : Fin 10 → Fin 10 → Fin 10 → ℝ
  /-- Antisymmetry of the Lie bracket in structure constants. -/
  structureConstants_antisym :
    ∀ i j k, structureConstants i j k = -structureConstants j i k
  /-- Jacobi identity in structure-constant form. -/
  structureConstants_jacobi :
    ∀ i j k l,
      (∑ m : Fin 10,
        structureConstants i j m * structureConstants m k l +
        structureConstants j k m * structureConstants m i l +
        structureConstants k i m * structureConstants m j l) = 0
  /-- Commutation relations: [P_i, P_j] = f^k_ij P_k -/
  commutation_relations : ∀ (i j : Fin 10),
    commutator (generators i) (generators j) =
      ∑ k, structureConstants i j k • generators k
  /-- First 6 generators are Lorentz generators -/
  lorentz_embedding : ∀ (i : Fin 6),
    generators ⟨i.val, by omega⟩ = lorentz.generators i

/-- Matrix coordinate presentation refined by a Mathlib-backed Poincare Lie
algebra.  This is the preferred bridge when legacy matrix presentations are
needed for calculations: semantic Lie-algebra data, representation by matrices,
and coordinate-table obligations are bundled together. -/
structure PoincareMatrixCoordinatePresentation
    (lorentz : LorentzMatrixCoordinatePresentation) where
  semantic : MathlibPoincareLieAlgebra
  matrixOf : semantic.model.Carrier → Matrix (Fin 4) (Fin 4) ℝ
  map_add : ∀ X Y, matrixOf (X + Y) = matrixOf X + matrixOf Y
  map_smul : ∀ (a : ℝ) X, matrixOf (a • X) = a • matrixOf X
  map_bracket : ∀ X Y,
    matrixOf ⁅X, Y⁆ = commutator (matrixOf X) (matrixOf Y)
  generators_matrix : Fin 10 → Matrix (Fin 4) (Fin 4) ℝ
  generators_matrix_eq : ∀ i,
    generators_matrix i = matrixOf (semantic.generators i)
  structureConstants_antisym :
    ∀ i j k, semantic.structureConstants i j k =
      -semantic.structureConstants j i k
  structureConstants_jacobi :
    ∀ i j k l,
      (∑ m : Fin 10,
        semantic.structureConstants i j m * semantic.structureConstants m k l +
        semantic.structureConstants j k m * semantic.structureConstants m i l +
        semantic.structureConstants k i m * semantic.structureConstants m j l) = 0
  matrix_commutation_relations : ∀ i j : Fin 10,
    commutator (generators_matrix i) (generators_matrix j) =
      ∑ k, semantic.structureConstants i j k • generators_matrix k
  lorentz_embedding : ∀ i : Fin 6,
    generators_matrix ⟨i.val, by omega⟩ = lorentz.generators_matrix i

/-- Forget the semantic bridge to the legacy Poincare coordinate record. -/
def PoincareMatrixCoordinatePresentation.toLegacy
    {lorentz : LorentzMatrixCoordinatePresentation}
    (data : PoincareMatrixCoordinatePresentation lorentz) :
    PoincareLieAlgebra lorentz.toLegacy where
  generators := data.generators_matrix
  structureConstants := data.semantic.structureConstants
  structureConstants_antisym := data.structureConstants_antisym
  structureConstants_jacobi := data.structureConstants_jacobi
  commutation_relations := data.matrix_commutation_relations
  lorentz_embedding := data.lorentz_embedding

end PhysicsLogic.Symmetries
