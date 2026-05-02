-- ModularPhysics/Core/QFT/CFT/Basic.lean
-- Conformal Field Theory: Basic Definitions and Structures
import PhysicsLogic.SpaceTime.Basic
import PhysicsLogic.SpaceTime.Causality
import PhysicsLogic.SpaceTime.Minkowski
import PhysicsLogic.SpaceTime.Conformal
import PhysicsLogic.Symmetries.Poincare
import PhysicsLogic.Symmetries.LieAlgebras
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace PhysicsLogic.QFT.CFT

open SpaceTime Symmetries Real Complex


/- ============= CONFORMAL GROUP AS COORDINATE TRANSFORMATIONS =============

   Note: This is distinct from conformal transformations of the metric (Weyl transformations)
   defined in SpaceTime.Conformal. Here we consider coordinate transformations x → x'
   that preserve angles: the metric transforms as g_μν(x') = Ω²(x) g_μν(x).

   The conformal group includes:
   - Poincaré transformations (Ω = 1)
   - Dilatations: x^μ → λx^μ (Ω = λ)
   - Special conformal transformations (SCT)
-/

/-- Dilatation: x^μ → λx^μ with λ > 0 -/
structure Dilatation where
  scale : ScalingDimension
  positive : scale > 0

/-- Apply dilatation to coordinates -/
def Dilatation.apply (D : Dilatation) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ => D.scale * x μ

/-- Special conformal transformation parameter in `d` dimensions. -/
structure SCTParameter (d : ℕ) where
  b : Fin d → ℝ

/-- Euclidean dot product in `d` dimensions. -/
noncomputable def euclideanDot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ μ, x μ * y μ

/-- Apply Euclidean SCT in `d` dimensions:
`x^μ ↦ (x^μ + b^μ x²)/(1 + 2 b·x + b² x²)`. -/
noncomputable def applySCT {d : ℕ} (param : SCTParameter d) (x : Fin d → ℝ) : Fin d → ℝ :=
  let x_squared := euclideanDot x x
  let b_dot_x := euclideanDot param.b x
  let b_squared := euclideanDot param.b param.b
  let denominator := 1 + 2 * b_dot_x + b_squared * x_squared
  fun μ => (x μ + param.b μ * x_squared) / denominator

/-- Dimension of the conformal group SO(d,2) for d ≥ 3.
    dim SO(d,2) = (d+1)(d+2)/2.
    For d=2, the conformal group is infinite-dimensional
    (Witt/Virasoro algebra, see TwoDimensional/Virasoro.lean). -/
def conformalGroupDim (d : ℕ) : ℕ := (d + 1) * (d + 2) / 2

/- ============= SCALING DIMENSIONS AND SPINS ============= -/

/-- Scaling dimension Δ (eigenvalue under dilatations). -/
abbrev ScalingDimension := PhysicsLogic.ScalingDimension

/-- Spin label in units where physical spin is integer/half-integer. -/
abbrev SpinLabel := ℚ

/-- Physical spin quantization condition: `s ∈ (1/2)ℤ`. -/
structure IsPhysicalSpin (s : SpinLabel) : Prop where
  half_integer : ∃ n : ℤ, s = (n : ℚ) / 2

/- ============= QUASI-PRIMARY OPERATORS ============= -/

/-- Quasi-primary operator: transforms covariantly under global conformal transformations

    In d≥3: quasi-primaries = primaries (no distinction)
    In d=2: quasi-primaries = globally primary fields (may have Virasoro descendants L_{-n}|φ⟩)
            true Virasoro primaries satisfy L_n|φ⟩ = 0 for n>0 (defined in TwoDimensional/Virasoro.lean)
-/
structure QuasiPrimary (d : ℕ) (H : Type _) where
  field : (Fin d → ℝ) → (H → H)
  scaling_dim : ScalingDimension
  spin : SpinLabel
  spin_quantized : IsPhysicalSpin spin

/-- Descendant operator: obtained by applying derivatives to quasi-primary -/
structure Descendant (d : ℕ) (H : Type _) where
  quasi_primary : QuasiPrimary d H
  level : ℕ
  derivative_structure : List (Fin d)
  /-- The derivative word carries exactly the stated descendant level. -/
  derivative_structure_length : derivative_structure.length = level

/-- Conformal multiplet: quasi-primary plus all its descendants -/
structure ConformalMultiplet (d : ℕ) (H : Type _) where
  quasi_primary : QuasiPrimary d H
  descendants : ℕ → List (Descendant d H)

/- ============= TRANSFORMATION PROPERTIES ============= -/

/-- Apply dilatation to coordinates in d dimensions -/
def Dilatation.applyGen {d : ℕ} (D : Dilatation) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun μ => D.scale * x μ

/-- Structure for conformal transformation properties.

    Encodes how quasi-primary operators transform under the conformal group:
    - Dilatations: φ(λx)|ψ⟩ = λ^(-Δ) · φ(x)|ψ⟩
    - SCT: φ transforms with conformal factor Ω^Δ
    - Poincaré: standard covariance under translations and Lorentz rotations -/
structure ConformalTransformationTheory (d : ℕ) where
  /-- Dilatation covariance: φ(λx)|ψ⟩ = λ^(-Δ) · φ(x)|ψ⟩.
      The operator at the dilated point equals the operator at the original
      point scaled by the conformal factor λ^(-Δ). -/
  dilatation_covariance : ∀ {H : Type _} [AddCommGroup H] [Module ℂ H]
    (φ : QuasiPrimary d H)
    (D : Dilatation)
    (x : Fin d → ℝ)
    (state : H),
    φ.field (D.applyGen x) state =
      ((D.scale : ℂ) ^ ((-φ.scaling_dim : ℝ) : ℂ)) • φ.field x state
  /-- Selected positive conformal factor for a special conformal transformation. -/
  sctConformalFactor : SCTParameter d → (Fin d → ℝ) → ScalingDimension
  /-- The SCT conformal factor is positive on the displayed patch. -/
  sctConformalFactor_pos : ∀ (param : SCTParameter d) (x : Fin d → ℝ),
    sctConformalFactor param x > 0
  /-- Special conformal transformation covariance.
      Under SCT x → x', the quasi-primary transforms as:
      φ'(x') = Ω(x)^Δ · φ(x) where Ω(x) is the conformal factor.
      The conformal factor is selected data, not chosen after the equality. -/
  sct_covariance : ∀ {H : Type _} [SMul ℂ H]
    (φ : QuasiPrimary d H)
    (param : SCTParameter d)
    (x : Fin d → ℝ)
    (state : H),
    φ.field (applySCT param x) state =
      (((sctConformalFactor param x) : ℂ) ^ ((-φ.scaling_dim : ℝ) : ℂ)) •
        φ.field x state
  /-- Selected Poincaré transformation factor for a four-dimensional
      quasi-primary.  For scalar primaries this can be `1`; spinning fields can
      use the relevant finite-dimensional Lorentz representation matrix element. -/
  poincareTransformFactor : ∀ {H : Type _},
    QuasiPrimary 4 H → PoincareTransform → (Fin 4 → ℝ) → ComplexAmplitude
  /-- Poincaré transformation factor is nonzero in the chosen representation. -/
  poincareTransformFactor_nonzero : ∀ {H : Type _}
    (φ : QuasiPrimary 4 H)
    (P : PoincareTransform)
    (x : Fin 4 → ℝ),
    poincareTransformFactor φ P x ≠ 0
  /-- Poincaré covariance (for d=4): translations and Lorentz rotations
      preserve the field up to a representation matrix factor. -/
  poincare_covariance : ∀ {H : Type _} [AddCommGroup H] [Module ℂ H]
    (φ : QuasiPrimary 4 H)
    (P : PoincareTransform)
    (x : Fin 4 → ℝ)
    (state : H),
    φ.field (P.apply x) state = (poincareTransformFactor φ P x) • φ.field x state

/- ============= OPERATOR PRODUCT EXPANSION ============= -/

/-- Euclidean distance (for Euclidean signature correlation functions) -/
noncomputable def euclideanDistance {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ μ, (x μ - y μ)^2)

/-- OPE coefficient C_ijk -/
structure OPECoefficient (d : ℕ) where
  value : ComplexAmplitude

/-- A concrete ordered pair of operator insertions for an OPE channel. -/
structure OPEPairConfiguration (d : ℕ) (H : Type _) where
  left : QuasiPrimary d H
  right : QuasiPrimary d H
  leftPoint : Fin d → ℝ
  rightPoint : Fin d → ℝ

/-- Three ordered operator insertions used to compare nested OPE channels. -/
structure OPETripleConfiguration (d : ℕ) (H : Type _) where
  first : QuasiPrimary d H
  second : QuasiPrimary d H
  third : QuasiPrimary d H
  firstPoint : Fin d → ℝ
  secondPoint : Fin d → ℝ
  thirdPoint : Fin d → ℝ

/-- An OPE channel together with the standard separated-insertions domain. -/
structure OPESeparatedConfiguration (d : ℕ) (H : Type _) where
  channel : OPEPairConfiguration d H
  otherInsertions : List (Fin d → ℝ)
  separated : ∀ z ∈ otherInsertions,
    euclideanDistance channel.leftPoint channel.rightPoint <
      euclideanDistance channel.rightPoint z

/-- Three insertions in the overlap region where the two nested OPE channels
can be compared. -/
structure OPETripleOverlapConfiguration (d : ℕ) (H : Type _) where
  channel : OPETripleConfiguration d H
  overlap :
    euclideanDistance channel.firstPoint channel.secondPoint <
      euclideanDistance channel.secondPoint channel.thirdPoint

/-- Structure for Operator Product Expansion theory

    OPE: φ_i(x) φ_j(y) = ∑_k C_ijk |x-y|^(Δ_k-Δ_i-Δ_j) O_k(y) + descendants -/
structure OPETheory (d : ℕ) where
  /-- Operator Product Expansion -/
  operatorProductExpansion : ∀ {H : Type _},
    OPEPairConfiguration d H → List (OPECoefficient d × QuasiPrimary d H)
  /-- OPE convergence supplies a positive local radius in the standard
      separated-insertions domain `|x-y| < |y-z|`. -/
  ope_convergence : ∀ {H : Type _}
    (domain : OPESeparatedConfiguration d H),
    ∃ (radius : LengthScale), radius > 0 ∧
      euclideanDistance domain.channel.leftPoint domain.channel.rightPoint < radius
  /-- Left-nested OPE channel `(φ_i φ_j) φ_k` in the overlap region. -/
  leftNestedOPE : ∀ {H : Type _},
    OPETripleConfiguration d H → List (OPECoefficient d × QuasiPrimary d H)
  /-- Right-nested OPE channel `φ_i (φ_j φ_k)` in the overlap region. -/
  rightNestedOPE : ∀ {H : Type _},
    OPETripleConfiguration d H → List (OPECoefficient d × QuasiPrimary d H)
  /-- OPE associativity: both nested decompositions agree in the common domain. -/
  ope_associativity : ∀ {H : Type _}
    (domain : OPETripleOverlapConfiguration d H),
    leftNestedOPE domain.channel = rightNestedOPE domain.channel
  /-- Identity operator (Δ=0, ℓ=0) -/
  identityOperator : ∀ (H : Type _), QuasiPrimary d H
  /-- Identity dimension is 0 -/
  identity_dimension : ∀ (H : Type _), (identityOperator H).scaling_dim = 0

namespace OPETheory

/-- Derived OPE convergence predicate for a displayed channel and its other
insertions: the two OPE insertions are separated from every other insertion. -/
structure opeConvergesInConfiguration {d : ℕ} (_theory : OPETheory d)
    {H : Type _} (channel : OPEPairConfiguration d H)
    (otherInsertions : List (Fin d → ℝ)) : Prop where
  separated_from_other_insertions : ∀ z ∈ otherInsertions,
    euclideanDistance channel.leftPoint channel.rightPoint <
      euclideanDistance channel.rightPoint z

end OPETheory

/- ============= CORRELATION FUNCTIONS ============= -/

/-- Cross-ratios for 4-point functions -/
structure CrossRatios (d : ℕ) where
  u : ScalingDimension
  v : ScalingDimension
  positive : u > 0 ∧ v > 0

/-- Operator insertions and positions for an `n`-point correlator. -/
structure CorrelationInsertionConfiguration (d : ℕ) (H : Type _) (n : ℕ) where
  operators : Fin n → QuasiPrimary d H
  points : Fin n → (Fin d → ℝ)

/-- Directional Ward-identity insertion data. -/
structure DirectionalWardConfiguration (d : ℕ) (H : Type _) (n : ℕ) where
  insertions : CorrelationInsertionConfiguration d H n
  direction : Fin d

/-- Structure for correlation function theory -/
structure CorrelationFunctionTheory (d : ℕ) where
  /-- n-point correlation function ⟨φ_1(x_1)...φ_n(x_n)⟩ -/
  correlationFunction : ∀ {H : Type _} {n : ℕ},
    CorrelationInsertionConfiguration d H n → ComplexAmplitude
  /-- Operator-dependent normalization of the two-point conformal form. -/
  twopointCoefficient : ∀ {H : Type _}, QuasiPrimary d H -> ComplexAmplitude
  /-- 2-point function: ⟨φ(x)φ(y)⟩ = C/|x-y|^(2Δ) -/
  twopoint_conformal_form : ∀ {H : Type _}
    (φ : QuasiPrimary d H)
    (x y : Fin d → ℝ),
    correlationFunction
      ({ operators := ![φ, φ], points := ![x, y] } :
        CorrelationInsertionConfiguration d H 2) =
      twopointCoefficient φ *
        ((euclideanDistance x y : ℂ) ^ (-(2 * φ.scaling_dim : ℂ)))
  /-- Operator-dependent coefficient of the three-point conformal form. -/
  threepointCoefficient : ∀ {H : Type _},
    QuasiPrimary d H -> QuasiPrimary d H -> QuasiPrimary d H -> ComplexAmplitude
  /-- Operator-dependent exponents appearing in the three-point conformal form. -/
  threepointExponents : ∀ {H : Type _},
    QuasiPrimary d H -> QuasiPrimary d H -> QuasiPrimary d H ->
      ScalingDimension × ScalingDimension × ScalingDimension
  /-- 3-point function fixed by conformal symmetry up to one constant -/
  threepoint_conformal_form : ∀ {H : Type _}
    (φ_i φ_j φ_k : QuasiPrimary d H)
    (x_i x_j x_k : Fin d → ℝ),
    let exponents := threepointExponents φ_i φ_j φ_k
    correlationFunction
      ({ operators := ![φ_i, φ_j, φ_k], points := ![x_i, x_j, x_k] } :
        CorrelationInsertionConfiguration d H 3) =
      threepointCoefficient φ_i φ_j φ_k *
        ((euclideanDistance x_i x_j : ℂ) ^ (-exponents.1 : ℂ)) *
        ((euclideanDistance x_j x_k : ℂ) ^ (-exponents.2.1 : ℂ)) *
        ((euclideanDistance x_i x_k : ℂ) ^ (-exponents.2.2 : ℂ))
  /-- Cross-ratios assigned to a concrete four-point configuration. -/
  fourpointCrossRatiosOf : ∀ {H : Type _},
    CorrelationInsertionConfiguration d H 4 → CrossRatios d
  /-- Operator-family function of cross-ratios. -/
  fourpointFunctionOfCrossRatios : ∀ {H : Type _},
    (Fin 4 → QuasiPrimary d H) → CrossRatios d → ComplexAmplitude
  /-- 4-point function depends on cross-ratios -/
  fourpoint_cross_ratios : ∀ {H : Type _}
    (config : CorrelationInsertionConfiguration d H 4),
    correlationFunction config =
      fourpointFunctionOfCrossRatios config.operators
        (fourpointCrossRatiosOf config)

/- ============= CONFORMAL WARD IDENTITIES ============= -/

/-- Structure for conformal Ward identities -/
structure ConformalWardIdentities (d : ℕ) where
  /-- Residual of the translation Ward identity. Vanishing expresses
      conservation of the translation current, including contact terms. -/
  translationWardResidual : ∀ {H : Type _} {n : ℕ},
    DirectionalWardConfiguration d H n → ComplexAmplitude
  /-- Ward identity for translations. -/
  translation_ward : ∀ {H : Type _} {n : ℕ}
    (config : DirectionalWardConfiguration d H n),
    translationWardResidual config = 0
  /-- Residual of the dilatation Ward identity. -/
  dilatationWardResidual : ∀ {H : Type _} {n : ℕ},
    CorrelationInsertionConfiguration d H n → ComplexAmplitude
  /-- Ward identity for dilatations. -/
  dilatation_ward : ∀ {H : Type _} {n : ℕ}
    (config : CorrelationInsertionConfiguration d H n),
    dilatationWardResidual config = 0
  /-- Residual of the special-conformal Ward identity. -/
  sctWardResidual : ∀ {H : Type _} {n : ℕ},
    DirectionalWardConfiguration d H n → ComplexAmplitude
  /-- Ward identity for special conformal transformations. -/
  sct_ward : ∀ {H : Type _} {n : ℕ}
    (config : DirectionalWardConfiguration d H n),
    sctWardResidual config = 0

/- ============= UNITARITY ============= -/

/-- Structure for unitarity theory -/
structure UnitarityTheory (d : ℕ) where
  /-- Unitarity bound: Δ ≥ (d-2)/2 + ℓ for spin ℓ -/
  unitarity_bound : ∀ {H : Type _} (φ : QuasiPrimary d H),
    φ.scaling_dim ≥ φ.spin + (d - 2 : ℝ) / 2
  /-- Typed free-scalar witnesses present in this CFT package. A generic CFT
      may have an empty witness family. -/
  freeScalarWitness : (H : Type _) → Type _
  freeScalarPrimary : ∀ {H : Type _},
    freeScalarWitness H → QuasiPrimary d H
  /-- Free scalar witnesses saturate the scalar unitarity bound. -/
  free_scalar_saturates : ∀ {H : Type _}
    (witness : freeScalarWitness H),
    (freeScalarPrimary witness).scaling_dim = (d - 2 : ℝ) / 2 ∧
      (freeScalarPrimary witness).spin = 0
  /-- Radial-reflection pairing used for Euclidean reflection positivity. -/
  reflectionPairing : ∀ {H : Type _},
    QuasiPrimary d H → QuasiPrimary d H → ComplexAmplitude
  /-- Norm square induced by the reflection pairing. -/
  reflectionNormSq : ∀ {H : Type _}, QuasiPrimary d H → ℝ
  /-- The selected norm square is the real part of the diagonal pairing. -/
  reflectionNormSq_eq_pairing : ∀ {H : Type _}
    (φ : QuasiPrimary d H),
    reflectionNormSq φ = (reflectionPairing φ φ).re
  /-- Hermiticity of the reflection pairing. -/
  reflectionPairing_hermitian : ∀ {H : Type _}
    (φ ψ : QuasiPrimary d H),
    starRingEnd ℂ (reflectionPairing φ ψ) = reflectionPairing ψ φ
  /-- Reflection positivity (Euclidean signature): radial-reflection norm
      squares are nonnegative. -/
  reflection_positivity : ∀ {H : Type _}
    (φ : QuasiPrimary d H),
    0 ≤ reflectionNormSq φ

namespace UnitarityTheory

/-- Derived predicate view: a quasi-primary is a free scalar when it is the
image of a typed free-scalar witness. -/
structure IsFreeScalar {d : ℕ} (theory : UnitarityTheory d)
    {H : Type _} (φ : QuasiPrimary d H) : Prop where
  witness_exists : ∃ witness, theory.freeScalarPrimary witness = φ

end UnitarityTheory

/- ============= STRESS-ENERGY TENSOR ============= -/

/-- Stress-energy tensor T_μν(x) as a rank-2 symmetric tensor field of operators.
    Components T_μν(x) act on the Hilbert space H. -/
structure StressTensorElement (d : ℕ) (H : Type _) where
  /-- Component T_μν(x) acting on the Hilbert space H -/
  component : (Fin d → ℝ) → Fin d → Fin d → (H → H)

/-- Stress-energy tensor (conserved, symmetric, traceless) -/
abbrev StressTensor (d : ℕ) (H : Type _) := StressTensorElement d H

/-- Structure for stress tensor theory -/
structure StressTensorTheory (d : ℕ) where
  /-- Quasi-primary field corresponding to the displayed stress tensor. -/
  stressTensorPrimary : ∀ (H : Type _), StressTensor d H → QuasiPrimary d H
  /-- Stress tensor as quasi-primary: dimension d, spin 2 -/
  stress_as_quasiprimary : ∀ (H : Type _) (T : StressTensor d H),
    (stressTensorPrimary H T).scaling_dim = d ∧
      (stressTensorPrimary H T).spin = 2
  /-- Divergence of the stress tensor, acting on a state. -/
  stressDivergence : ∀ (H : Type _) [Zero H],
    StressTensor d H →
    (Fin d → ℝ) → Fin d → H → H
  /-- Conservation: `∂^μ T_μν = 0` as componentwise vanishing of the selected
      divergence operator. -/
  stress_conservation : ∀ (H : Type _) [Zero H]
    (T : StressTensor d H),
    ∀ x ν state, stressDivergence H T x ν state = 0
  /-- Symmetry: T_μν = T_νμ -/
  stress_symmetry : ∀ (H : Type _) (T : StressTensor d H),
    ∀ x μ ν state, T.component x μ ν state = T.component x ν μ state
  /-- Tracelessness: T^μ_μ = 0 (classically, may be anomalous quantum mechanically) -/
  stress_traceless : ∀ (H : Type _) [AddCommMonoid H] (T : StressTensor d H),
    ∀ x state, ∑ μ : Fin d, T.component x μ μ state = 0

/-- Appendix-D naming for the stress-tensor/conformal-current interface. -/
structure StressTensorConformalCurrents (d : ℕ) where
  theory : StressTensorTheory d

/- ============= CONFORMAL BLOCKS ============= -/

/-- Conformal block: universal function of cross-ratios determined by
    external and exchanged operator quantum numbers.

    g_{Δ,ℓ}^{Δ₁,Δ₂,Δ₃,Δ₄}(u,v) encodes the contribution of a conformal
    family (primary + all descendants) to a 4-point function. -/
structure ConformalBlockElement (d : ℕ) where
  /-- External operator scaling dimensions Δ₁, Δ₂, Δ₃, Δ₄ -/
  external_dims : Fin 4 → ScalingDimension
  /-- Exchanged operator scaling dimension Δ -/
  exchanged_dim : ScalingDimension
  /-- Exchanged operator spin ℓ -/
  exchanged_spin : SpinLabel
  /-- The conformal block function g(u,v) -/
  blockFunction : CrossRatios d → ComplexAmplitude

/-- Conformal block: universal function from conformal symmetry -/
abbrev ConformalBlock (d : ℕ) := ConformalBlockElement d

/-- Structure for conformal block theory -/
structure ConformalBlockTheory (d : ℕ) where
  /-- Correlators whose four-point functions are expanded by this block package. -/
  correlations : CorrelationFunctionTheory d
  /-- Evaluation of a finite conformal-block expansion at the selected cross-ratios. -/
  evaluateBlockExpansion :
    List (OPECoefficient d × OPECoefficient d × ConformalBlock d) ->
      CrossRatios d -> ComplexAmplitude
  /-- 4-point function = sum over conformal blocks.
      Each term has two OPE coefficients C_{12k} C_{34k} and a conformal block g_k. -/
  conformal_block_expansion : ∀ {H : Type _}
    (config : CorrelationInsertionConfiguration d H 4),
    ∃ (terms : List (OPECoefficient d × OPECoefficient d × ConformalBlock d)),
      terms ≠ [] ∧
        correlations.correlationFunction config =
          evaluateBlockExpansion terms
            (correlations.fourpointCrossRatiosOf config)
  /-- Conformal blocks are uniquely determined by conformal symmetry:
      given external and exchanged quantum numbers, the block function is unique. -/
  blocks_unique : ∀ (b₁ b₂ : ConformalBlock d),
    b₁.external_dims = b₂.external_dims →
    b₁.exchanged_dim = b₂.exchanged_dim →
    b₁.exchanged_spin = b₂.exchanged_spin →
    b₁.blockFunction = b₂.blockFunction

/- ============= STATE-OPERATOR CORRESPONDENCE ============= -/

/-- Structure for state-operator correspondence via radial quantization.

    In a CFT, there is a bijection between local operators and states on S^{d-1}:
    φ(0)|0⟩ = |φ⟩. This means the spectrum of the theory IS the set of local operators. -/
structure StateOperatorCorrespondence (d : ℕ) where
  /-- State-operator map: quasi-primary → state in H -/
  stateOperatorMap : ∀ {H : Type _}, QuasiPrimary d H → H
  /-- Operator at origin creates non-vacuum state (for non-identity operators) -/
  operator_creates_state : ∀ {H : Type _}
    (φ : QuasiPrimary d H)
    (vacuum : H)
    (_h_nontriv : φ.scaling_dim > 0),
    stateOperatorMap φ ≠ vacuum
  /-- Selected finite approximation/reconstruction of a state from local
      operator-created states. This is intentionally a data field: exact
      finite spanning is not automatic in infinite-dimensional CFT Hilbert
      spaces, while benchmark formalizations can choose finite truncations or
      complete bases appropriate to the context. -/
  stateExpansion : ∀ {H : Type _} [AddCommMonoid H] [Module ℂ H],
    List (QuasiPrimary d H) → H → H
  /-- The selected operator list reconstructs the displayed state. -/
  hilbert_completeness : ∀ {H : Type _} [AddCommMonoid H] [Module ℂ H]
    (operators : List (QuasiPrimary d H))
    (state : H),
    stateExpansion operators state = state

/-- Radial-quantization/OPE decomposition interface: combines state-operator
correspondence data with OPE expansion/convergence data. -/
structure RadialQuantizationOPEDecomposition (d : ℕ) where
  stateOperator : StateOperatorCorrespondence d
  ope : OPETheory d

/-- Appendix-D convergence interface:
the radial-quantization OPE converges in the standard separated-insertions domain. -/
structure RadialQuantizationOPEConvergence {d : ℕ}
    (data : RadialQuantizationOPEDecomposition d) : Prop where
  separated_domain :
    ∀ (H : Type) (domain : OPESeparatedConfiguration d H),
      data.ope.opeConvergesInConfiguration domain.channel domain.otherInsertions
  positive_radius :
    ∀ (H : Type) (domain : OPESeparatedConfiguration d H),
      ∃ (radius : LengthScale), radius > 0 ∧
        euclideanDistance domain.channel.leftPoint domain.channel.rightPoint < radius

/- ============= COMPLETE CFT STRUCTURE ============= -/

/-- Complete structure for a conformal field theory in d dimensions.

    Bundles all the defining data and properties of a CFT:
    transformation laws, OPE, correlation functions, Ward identities,
    unitarity, stress tensor, conformal blocks, and state-operator correspondence. -/
structure CFTTheory (d : ℕ) where
  /-- Conformal transformation theory -/
  transformations : ConformalTransformationTheory d
  /-- OPE theory -/
  ope : OPETheory d
  /-- Correlation functions -/
  correlations : CorrelationFunctionTheory d
  /-- Ward identities -/
  wardIdentities : ConformalWardIdentities d
  /-- Unitarity -/
  unitarity : UnitarityTheory d
  /-- Stress tensor -/
  stressTensor : StressTensorTheory d
  /-- Conformal blocks -/
  conformalBlocks : ConformalBlockTheory d
  /-- The block package expands the same correlators carried by the CFT theory. -/
  conformalBlocks_correlations : conformalBlocks.correlations = correlations
  /-- State-operator correspondence -/
  stateOperator : StateOperatorCorrespondence d

/-- Extract radial-quantization/OPE decomposition data from a complete CFT package. -/
def CFTTheory.toRadialQuantizationOPEDecomposition {d : ℕ}
    (theory : CFTTheory d) : RadialQuantizationOPEDecomposition d where
  stateOperator := theory.stateOperator
  ope := theory.ope

end PhysicsLogic.QFT.CFT
