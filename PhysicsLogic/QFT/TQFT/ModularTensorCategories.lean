-- ModularPhysics/Core/QFT/TQFT/ModularTensorCategories.lean
-- Modular Tensor Categories and their relation to 3D TQFT
import PhysicsLogic.QFT.TQFT.Axioms
import PhysicsLogic.QFT.TQFT.ChernSimons
import PhysicsLogic.QFT.TQFT.FusionCategories
import PhysicsLogic.Assumptions
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic

namespace PhysicsLogic.QFT.TQFT


/- ============= MODULAR TENSOR CATEGORIES ============= -/

/-- Modular tensor category element

    A modular tensor category is a semisimple ribbon category with
    finitely many simple objects and a non-degenerate S-matrix.

    Key data:
    - Finite set of simple objects X_0, X_1, ..., X_{r-1}
    - X_0 = 1 (tensor unit)
    - Fusion rules: X_i ⊗ X_j = ⊕_k N_{ij}^k X_k
    - Braiding: c_{X,Y} : X ⊗ Y → Y ⊗ X
    - S-matrix and T-matrix satisfying modular relations -/
structure ModularTensorCategoryElement where
  /-- Number of simple objects (rank) -/
  rank : ℕ
  /-- Rank is at least 1 (contains the tensor unit) -/
  rank_pos : rank ≥ 1
  /-- Rigorous algebraic MTC core data (fusion, braiding, ribbon, modular
      non-degeneracy, Verlinde) from `FusionCategories.lean`. -/
  coreData : ModularCategoryData rank rank_pos

/-- Modular tensor category type -/
abbrev ModularTensorCategory := ModularTensorCategoryElement

/-- Number of simple objects (rank) in MTC -/
def mtcRank (MTC : ModularTensorCategory) : ℕ := MTC.rank

/-- Rank is at least 1 (contains the tensor unit) -/
theorem mtcRank_pos (MTC : ModularTensorCategory) : mtcRank MTC ≥ 1 := MTC.rank_pos

/-- Algebraic-core fusion multiplicities for a modular tensor category. -/
def ModularTensorCategory.coreFusionRules (MTC : ModularTensorCategory) :
    Fin (mtcRank MTC) → Fin (mtcRank MTC) → Fin (mtcRank MTC) → ℕ :=
  MTC.coreData.N

/-- Algebraic-core S-matrix for a modular tensor category. -/
def ModularTensorCategory.coreSMatrix (MTC : ModularTensorCategory) :
    Fin (mtcRank MTC) → Fin (mtcRank MTC) → ℂ :=
  MTC.coreData.S

/-- Algebraic-core twists (topological spins) of simple objects. -/
def ModularTensorCategory.coreTwist (MTC : ModularTensorCategory) :
    Fin (mtcRank MTC) → ℂ :=
  MTC.coreData.theta

/-- Algebraic-core modular non-degeneracy:
the only transparent simple object is the tensor unit. -/
theorem ModularTensorCategory.coreSMatrix_nondegenerate
    (MTC : ModularTensorCategory) :
    ∀ (i : Fin (mtcRank MTC)),
      (∀ (j : Fin (mtcRank MTC)),
        MTC.coreSMatrix i j *
          MTC.coreSMatrix ⟨0, mtcRank_pos MTC⟩ ⟨0, mtcRank_pos MTC⟩ =
        MTC.coreSMatrix ⟨0, mtcRank_pos MTC⟩ j *
          MTC.coreSMatrix i ⟨0, mtcRank_pos MTC⟩) →
      i = ⟨0, mtcRank_pos MTC⟩ :=
  MTC.coreData.S_nondegenerate

/-- Complete modular tensor category theory.

    Bundles all algebraic data and properties of MTCs:
    fusion rules, S-matrix, T-matrix, modular relations,
    Verlinde formula, and RT construction.

    Parameterized by `StandaloneManifoldData` for the RT invariant
    (which produces a 3D TQFT, i.e., a function on closed 3-manifolds). -/
structure MTCData (md : StandaloneManifoldData) (cs : ChernSimonsData md) where
  /- === Fusion rules === -/

  /-- Fusion rules: N_{ij}^k = multiplicity of X_k in X_i ⊗ X_j
      X_i ⊗ X_j = ⊕_k N_{ij}^k X_k -/
  fusionRules : (MTC : ModularTensorCategory) →
    Fin (mtcRank MTC) → Fin (mtcRank MTC) → Fin (mtcRank MTC) → ℕ
  /-- Fusion with the unit is trivial: N_{0j}^k = δ_{jk} -/
  fusion_unit : ∀ (MTC : ModularTensorCategory) (j k : Fin (mtcRank MTC)),
    fusionRules MTC ⟨0, mtcRank_pos MTC⟩ j k = if j = k then 1 else 0
  /-- Fusion is commutative: N_{ij}^k = N_{ji}^k -/
  fusion_comm : ∀ (MTC : ModularTensorCategory) (i j k : Fin (mtcRank MTC)),
    fusionRules MTC i j k = fusionRules MTC j i k
  /-- Fusion is associative: ∑_m N_{ij}^m N_{mk}^l = ∑_n N_{jk}^n N_{in}^l -/
  fusion_assoc : ∀ (MTC : ModularTensorCategory) (i j k l : Fin (mtcRank MTC)),
    ∑ m, fusionRules MTC i j m * fusionRules MTC m k l =
    ∑ n, fusionRules MTC j k n * fusionRules MTC i n l
  /-- Coherence with algebraic core fusion multiplicities. -/
  fusionRules_core :
    ∀ (MTC : ModularTensorCategory) (i j k : Fin (mtcRank MTC)),
      fusionRules MTC i j k = MTC.coreFusionRules i j k

  /- === S-matrix === -/

  /-- S-matrix (modular S-transformation)
      S_{ij} = normalized trace of braiding c_{X_i,X_j} c_{X_j,X_i} -/
  sMatrix : (MTC : ModularTensorCategory) →
    Matrix (Fin (mtcRank MTC)) (Fin (mtcRank MTC)) ℂ
  /-- S-matrix is symmetric -/
  sMatrix_symm : ∀ (MTC : ModularTensorCategory) (i j : Fin (mtcRank MTC)),
    sMatrix MTC i j = sMatrix MTC j i
  /-- S-matrix is unitary: S S† = 1 -/
  sMatrix_unitary : ∀ (MTC : ModularTensorCategory) (i k : Fin (mtcRank MTC)),
    ∑ j : Fin (mtcRank MTC), sMatrix MTC i j * starRingEnd ℂ (sMatrix MTC k j) =
    if i = k then 1 else 0
  /-- Non-degeneracy: S-matrix has full rank (is invertible) -/
  sMatrix_nondegenerate : ∀ (MTC : ModularTensorCategory),
    ∃ (S_inv : Matrix (Fin (mtcRank MTC)) (Fin (mtcRank MTC)) ℂ),
      ∀ i k : Fin (mtcRank MTC),
        ∑ j, sMatrix MTC i j * S_inv j k = if i = k then 1 else 0
  /-- Coherence with algebraic core S-matrix. -/
  sMatrix_core :
    ∀ (MTC : ModularTensorCategory) (i j : Fin (mtcRank MTC)),
      sMatrix MTC i j = MTC.coreSMatrix i j

  /- === T-matrix === -/

  /-- T-matrix (modular T-transformation, diagonal twist matrix)
      T_{ij} = δ_{ij} θ_i where θ_i is the twist (ribbon element) of X_i -/
  tMatrix : (MTC : ModularTensorCategory) →
    Matrix (Fin (mtcRank MTC)) (Fin (mtcRank MTC)) ℂ
  /-- T-matrix is diagonal -/
  tMatrix_diagonal : ∀ (MTC : ModularTensorCategory) (i j : Fin (mtcRank MTC)),
    i ≠ j → tMatrix MTC i j = 0
  /-- T-matrix entries are roots of unity (phases): |T_{ii}| = 1 -/
  tMatrix_phase : ∀ (MTC : ModularTensorCategory) (i : Fin (mtcRank MTC)),
    Complex.normSq (tMatrix MTC i i) = 1
  /-- Coherence with algebraic core twists:
      T is the diagonal matrix with entries θ_i. -/
  tMatrix_core : ∀ (MTC : ModularTensorCategory) (i j : Fin (mtcRank MTC)),
    tMatrix MTC i j = if i = j then MTC.coreTwist i else 0

  /- === Modular relation === -/

  /-- Selected scalar for the modular relation `(ST)^3 = c · 1`. -/
  modularRelationScalar : ModularTensorCategory → ℂ
  modularRelationScalar_nonzero : ∀ (MTC : ModularTensorCategory),
    modularRelationScalar MTC ≠ 0

  /-- Modular relation: (ST)³ = c · 1 where `c` is `modularRelationScalar MTC`.

      More precisely, define P± = ∑_i θ_i^{±1} d_i².
      Then (ST)³ = (p₊/D²) · S² and S² = C (the charge conjugation matrix).
      Together with T diagonal, this generates a projective representation
      of SL(2,ℤ) on the space spanned by simple objects. -/
  modular_relation : ∀ (MTC : ModularTensorCategory),
    ∀ i j : Fin (mtcRank MTC),
      (∑ k : Fin (mtcRank MTC), ∑ l : Fin (mtcRank MTC), ∑ m : Fin (mtcRank MTC),
        sMatrix MTC i k * tMatrix MTC k l * sMatrix MTC l m *
        tMatrix MTC m j) =
      modularRelationScalar MTC * (if i = j then 1 else 0)

  /- === Verlinde formula === -/

  /-- Total dimension D (square root of ∑_i d_i²) -/
  totalDimension : ModularTensorCategory → ℂ
  /-- Total dimension squared equals sum of quantum dimensions squared -/
  totalDimension_squared : ∀ (MTC : ModularTensorCategory),
    totalDimension MTC * totalDimension MTC =
    ∑ i : Fin (mtcRank MTC),
      (sMatrix MTC ⟨0, mtcRank_pos MTC⟩ i / sMatrix MTC ⟨0, mtcRank_pos MTC⟩ ⟨0, mtcRank_pos MTC⟩) *
      (sMatrix MTC ⟨0, mtcRank_pos MTC⟩ i / sMatrix MTC ⟨0, mtcRank_pos MTC⟩ ⟨0, mtcRank_pos MTC⟩)
  /-- Selected Verlinde dimension value for genus-`g` conformal blocks. -/
  verlindeDimension : ModularTensorCategory → ℕ → ℂ
  /-- Verlinde formula: dimension of TQFT vector space on genus g surface

      dim Z(Σ_g) = ∑_i (d_i / D)^{2-2g} -/
  verlinde_formula : ∀ (MTC : ModularTensorCategory) (g : ℕ),
    verlindeDimension MTC g =
      ∑ i : Fin (mtcRank MTC),
        ((sMatrix MTC ⟨0, mtcRank_pos MTC⟩ i /
          sMatrix MTC ⟨0, mtcRank_pos MTC⟩ ⟨0, mtcRank_pos MTC⟩) /
         totalDimension MTC) ^ (2 - 2 * (g : ℤ))
  /-- Verlinde dimensions are real-valued in unitary MTC examples. -/
  verlindeDimension_real : ∀ (MTC : ModularTensorCategory) (g : ℕ),
    (verlindeDimension MTC g).im = 0
  /-- Verlinde dimensions are non-negative. -/
  verlindeDimension_nonneg : ∀ (MTC : ModularTensorCategory) (g : ℕ),
    0 ≤ (verlindeDimension MTC g).re

  /- === Reshetikhin-Turaev construction === -/

  /-- Reshetikhin-Turaev invariant: MTC → 3D TQFT

      Given a modular tensor category, there is a canonical 3D TQFT
      Z_MTC : Bord_3 → Vect defined by:
      - To a surface: space of conformal blocks
      - To a 3-manifold: invariant computed via surgery presentation -/
  reshetikhinTuraev : ModularTensorCategory → md.TQFTTypeOf 3
  /-- RT invariant factors through surgery presentation -/
  rt_via_surgery : ∀ (MTC : ModularTensorCategory) (L : cs.Link) (framing : cs.Link → ℤ),
    reshetikhinTuraev MTC ⟨cs.surgery (md.sphereOf 3) L framing, cs.surgery_closed L framing⟩ =
    cs.surgeryInvariant (mtcRank MTC : ℤ) L framing
  /-- RT invariant is multiplicative under connected sum.

      Z(M # N) = Z(M) · Z(N) / Z(S³) -/
  rt_multiplicative : ∀ (MTC : ModularTensorCategory) (M N : md.ClosedManifoldOf 3),
    ∃ (Z_connected_sum Z_M Z_N Z_sphere : ℂ),
      Z_M = reshetikhinTuraev MTC M ∧
      Z_N = reshetikhinTuraev MTC N ∧
      Z_sphere = reshetikhinTuraev MTC (md.sphereAsClosedOf 3) ∧
      Z_sphere ≠ 0 ∧
      Z_connected_sum * Z_sphere = Z_M * Z_N
  /-- RT invariant of sphere is 1 -/
  rt_sphere : ∀ (MTC : ModularTensorCategory),
    reshetikhinTuraev MTC (md.sphereAsClosedOf 3) = 1

  /- === Relationship to Chern-Simons === -/

  /-- Modular tensor category associated to SU(2) at level `k`. -/
  su2LevelMTC : (k : ℕ) → k ≥ 1 → ModularTensorCategory
  /-- SU(2) at level k gives MTC with rank k+1 -/
  su2_level_k_rank : ∀ (k : ℕ) (hk : k ≥ 1),
    mtcRank (su2LevelMTC k hk) = k + 1
  /-- The MTC from SU(2)_k reproduces Witten's Chern-Simons theory -/
  su2_chernsimons_equivalence : ∀ (k : ℕ) (_ : k ≥ 1)
    (MTC : ModularTensorCategory) (_ : mtcRank MTC = k + 1),
    ∀ (M : md.ClosedManifoldOf 3),
      reshetikhinTuraev MTC M = cs.chernSimonsTheory cs.SU2 cs.su2LieGroup k M

/- === Convenience definitions === -/

variable {md : StandaloneManifoldData} {cs : ChernSimonsData md}

/-- Quantum dimension of simple object X_i: d_i = S_{0i} / S_{00} -/
noncomputable def MTCData.quantumDimension (mtc : MTCData md cs)
    (MTC : ModularTensorCategory) (i : Fin (mtcRank MTC)) : ℂ :=
  mtc.sMatrix MTC ⟨0, mtcRank_pos MTC⟩ i /
  mtc.sMatrix MTC ⟨0, mtcRank_pos MTC⟩ ⟨0, mtcRank_pos MTC⟩

/-- Total dimension squared: D² = ∑_i d_i² -/
noncomputable def MTCData.totalDimensionSquared (mtc : MTCData md cs)
    (MTC : ModularTensorCategory) : ℂ :=
  ∑ i : Fin (mtcRank MTC), mtc.quantumDimension MTC i * mtc.quantumDimension MTC i

/- === Bridge to standalone FusionCategories.lean === -/

-- Bridge note: this file now imports `FusionCategories.lean`, and each
-- `ModularTensorCategory` stores a `ModularCategoryData` core (`coreData`).
-- `MTCData` adds manifold/surgery/TQFT structure while requiring coherence
-- fields (`fusionRules_core`, `sMatrix_core`, `tMatrix_core`) with that core.

end PhysicsLogic.QFT.TQFT
