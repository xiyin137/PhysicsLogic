-- ModularPhysics/Core/QFT/CFT/TwoDimensional/OPE.lean
import PhysicsLogic.QFT.CFT.TwoDimensional.Virasoro
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic

namespace PhysicsLogic.QFT.CFT.TwoDimensional

open CFT


/- ============= OPERATOR PRODUCT EXPANSION (OPE) ============= -/

/-- Ordered pair of 2D primary fields. -/
structure PrimaryPair2D (H : Type _) where
  left : Primary2D H
  right : Primary2D H

/-- Ordered triple of 2D primary fields. -/
structure PrimaryTriple2D (H : Type _) where
  first : Primary2D H
  second : Primary2D H
  third : Primary2D H

/-- Local insertion data for a pair of 2D primaries. -/
structure PrimaryPairInsertion2D (H : Type _) where
  pair : PrimaryPair2D H
  z : ℂ
  w : ℂ

/-- Local insertion data for a triple of 2D primaries. -/
structure PrimaryTripleInsertion2D (H : Type _) where
  triple : PrimaryTriple2D H
  z₁ : ℂ
  z₂ : ℂ
  z₃ : ℂ

/-- Triple insertion in the overlap domain for comparing nested 2D OPE
channels. -/
structure PrimaryTripleOverlap2D (H : Type _) where
  insertion : PrimaryTripleInsertion2D H
  overlap : ‖insertion.z₁ - insertion.z₂‖ < ‖insertion.z₂ - insertion.z₃‖

/-- Primary insertions used in global Ward identities. -/
structure PrimaryInsertionConfiguration2D (H : Type _) (n : ℕ) where
  operators : Fin n → Primary2D H
  points : Fin n → ℂ

/-- Triple of primaries together with an inner-product pairing. -/
structure PrimaryTriplePairing2D (H : Type _) where
  triple : PrimaryTriple2D H
  innerProduct : H → H → ℂ

/-- OPE theory in 2D CFT.

    OPE in 2D: φ_i(z,z̄) φ_j(w,w̄) = ∑_k C^k_{ij} (z-w)^{h_k-h_i-h_j} (z̄-w̄)^{h̄_k-h̄_i-h̄_j} φ_k(w,w̄)
    Fundamental structure of 2D CFT!

    This expansion follows from the state-operator correspondence:
    φ_i(z) φ_j(w) creates a state |ψ⟩ = φ_i(z) φ_j(w) |0⟩
    Expanding in energy eigenstates gives the OPE -/
structure OPE2DTheory where
  /-- OPE expansion of two primary fields -/
  ope2D : ∀ {H : Type _}, PrimaryPairInsertion2D H → List (ℂ × Primary2D H)
  /-- OPE coefficient (3-point function coefficient) for a chosen triple of
      primary fields. -/
  opeCoeff2D : ∀ {H : Type _}, PrimaryTriple2D H → ℂ
  /-- Convergence radius for the local OPE channel of two primaries. -/
  convergenceRadius : ∀ {H : Type _}, PrimaryPair2D H → ℝ
  /-- Convergence radius is strictly positive. -/
  convergenceRadius_pos : ∀ {H : Type _}
    (pair : PrimaryPair2D H), convergenceRadius pair > 0
  /-- Left-nested OPE channel `(φ_i φ_j) φ_k`. -/
  leftNestedOPE2D : ∀ {H : Type _},
    PrimaryTripleInsertion2D H → List (ℂ × Primary2D H)
  /-- Right-nested OPE channel `φ_i (φ_j φ_k)`. -/
  rightNestedOPE2D : ∀ {H : Type _},
    PrimaryTripleInsertion2D H → List (ℂ × Primary2D H)
  /-- Associativity of OPE: both nested channel decompositions agree
      in the overlap region `|z_i-z_j| < |z_j-z_k|`. -/
  ope_associativity_2d : ∀ {H : Type _}
    (domain : PrimaryTripleOverlap2D H),
    leftNestedOPE2D domain.insertion =
      rightNestedOPE2D domain.insertion

namespace OPE2DTheory

/-- Derived convergence predicate for the displayed local OPE channel:
insertions converge inside their selected OPE radius. -/
structure opeConvergesInChannel (theory : OPE2DTheory)
    {H : Type _} (insertion : PrimaryPairInsertion2D H) : Prop where
  inside_convergence_radius :
    ‖insertion.z - insertion.w‖ < theory.convergenceRadius insertion.pair

end OPE2DTheory

/- ============= STRUCTURE CONSTANTS ============= -/

/-- Structure constants in 2D CFT -/
structure StructureConstant2DTheory where
  /-- Structure constant from 3-point function
      ⟨φ_i(z_i,z̄_i) φ_j(z_j,z̄_j) φ_k(z_k,z̄_k)⟩ = C_ijk / |z_i-z_j|^... |z_j-z_k|^... |z_i-z_k|^... -/
  structure_constant_from_3pt : ∀ {H : Type _}, PrimaryTriple2D H → ℂ
  /-- Phase entering the reality condition of structure constants. -/
  realityPhase : ∀ {H : Type _}, PrimaryTriple2D H → ℂ
  /-- The reality phase is unit-norm. -/
  realityPhase_unit : ∀ {H : Type _}
    (triple : PrimaryTriple2D H),
    ‖realityPhase triple‖ = 1
  /-- Reality condition for unitary CFT: C_{ijk}* = C_{ijk} up to phases -/
  structure_constant_reality : ∀ {H : Type _}
    (triple : PrimaryTriple2D H),
    IsUnitary2D ⟨triple.first.h⟩ →
    starRingEnd ℂ (structure_constant_from_3pt triple) =
      realityPhase triple * structure_constant_from_3pt triple
  /-- Polynomial associativity constraints on a chosen operator list. -/
  associativityPolynomialConstraints : ∀ {H : Type _},
    List (List (Primary2D H) → ℂ)
  /-- Structure constants satisfy polynomial equations from associativity -/
  structure_constant_polynomial_equations : ∀ {H : Type _}
    (operators : List (Primary2D H)),
    ∀ P ∈ associativityPolynomialConstraints (H := H), P operators = 0

/- ============= GLOBAL CONFORMAL TRANSFORMATIONS ============= -/

/-- SL(2,ℂ) transformations: z → (az+b)/(cz+d) -/
structure MoebiusTransform where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  determinant_condition : a * d - b * c = 1

/-- Primary field with Möbius image coordinates. -/
structure PrimaryMoebiusInsertion2D (H : Type _) where
  primary : Primary2D H
  transform : MoebiusTransform
  z : ℂ
  zBar : ℂ

/-- Apply Moebius transformation -/
noncomputable def applyMoebius (m : MoebiusTransform) (z : ℂ) : ℂ :=
  (m.a * z + m.b) / (m.c * z + m.d)

/-- Global conformal transformation theory in 2D -/
structure GlobalConformalTheory2D where
  /-- Holomorphic Möbius Jacobian factor for the given primary insertion. -/
  holomorphicFactor : ∀ {H : Type _}, PrimaryMoebiusInsertion2D H → ℂ
  /-- Antiholomorphic Möbius Jacobian factor for the given primary insertion. -/
  antiholomorphicFactor : ∀ {H : Type _}, PrimaryMoebiusInsertion2D H → ℂ
  /-- Holomorphic factor is nonzero. -/
  holomorphicFactor_nonzero : ∀ {H : Type _}
    (insertion : PrimaryMoebiusInsertion2D H),
    holomorphicFactor insertion ≠ 0
  /-- Antiholomorphic factor is nonzero. -/
  antiholomorphicFactor_nonzero : ∀ {H : Type _}
    (insertion : PrimaryMoebiusInsertion2D H),
    antiholomorphicFactor insertion ≠ 0
  /-- Primary field transforms under Moebius: φ(z) → (cz+d)^{-2h} φ((az+b)/(cz+d)) -/
  primary_moebius_transform : ∀ {H : Type _} [SMul ℂ H]
    (insertion : PrimaryMoebiusInsertion2D H)
    (state : H),
    insertion.primary.field
        (applyMoebius insertion.transform insertion.z)
        (applyMoebius insertion.transform insertion.zBar) state =
      (holomorphicFactor insertion * antiholomorphicFactor insertion) •
        insertion.primary.field insertion.z insertion.zBar state
  /-- Ward insertion generated by global conformal transformations. -/
  globalWardInsertion : ∀ {H : Type _} {n : ℕ},
    PrimaryInsertionConfiguration2D H n → ℂ
  /-- Contact-term side of the global Ward identity. -/
  globalWardContactTerm : ∀ {H : Type _} {n : ℕ},
    PrimaryInsertionConfiguration2D H n → ℂ
  /-- Global conformal Ward identity from SL(2,ℂ) -/
  global_conformal_ward : ∀ {H : Type _} {n : ℕ}
    (insertions : PrimaryInsertionConfiguration2D H n),
    globalWardInsertion insertions = globalWardContactTerm insertions

/- ============= OPE FROM STATE-OPERATOR CORRESPONDENCE ============= -/

/-- State-operator correspondence in 2D CFT.
    Every state |ψ⟩ in the Hilbert space corresponds to a local operator O_ψ(0)
    via |ψ⟩ = O_ψ(0)|0⟩ -/
structure StateOperatorCorrespondence2D where
  /-- OPE state decomposition coefficients/states in a fixed channel. -/
  opeDecomposition : ∀ {H : Type _}, PrimaryPairInsertion2D H → H → List (ℂ × H)
  /-- State produced by the operator product in radial quantization. -/
  stateFromOperatorProduct : ∀ {H : Type _}, PrimaryPairInsertion2D H → H → H
  /-- The operator-product state is reconstructed by summing decomposition terms. -/
  decomposition_reconstructs_state : ∀ {H : Type _} [AddCommMonoid H] [SMul ℂ H]
    (insertion : PrimaryPairInsertion2D H)
    (vacuum : H),
    stateFromOperatorProduct insertion vacuum =
      (opeDecomposition insertion vacuum).foldl
        (fun acc term => acc + term.1 • term.2) 0
  /-- Nontrivial operator-product state requires a nonempty decomposition list. -/
  nontrivial_state_implies_nonempty : ∀ {H : Type _} [AddCommMonoid H] [SMul ℂ H]
    (insertion : PrimaryPairInsertion2D H)
    (vacuum : H),
    stateFromOperatorProduct insertion vacuum ≠ 0 →
    (opeDecomposition insertion vacuum) ≠ []
  /-- OPE coefficient extracted from a chosen inner product pairing. -/
  opeCoefficientFromInnerProduct : ∀ {H : Type _},
    PrimaryTriplePairing2D H → ℂ
  /-- Reference matrix element used to define OPE coefficients from states. -/
  referenceMatrixElement : ∀ {H : Type _},
    PrimaryTriplePairing2D H → ℂ
  /-- OPE coefficients determined by inner products of states -/
  ope_coeff_from_inner_product : ∀ {H : Type _}
    (pairing : PrimaryTriplePairing2D H),
    opeCoefficientFromInnerProduct pairing =
      referenceMatrixElement pairing

end PhysicsLogic.QFT.CFT.TwoDimensional
