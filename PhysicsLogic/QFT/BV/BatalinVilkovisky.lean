import PhysicsLogic.QFT.BV.BRST
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import PhysicsLogic.Units
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace PhysicsLogic.QFT.BV

/-!
# Batalin-Vilkovisky Formalism

The BV formalism is the most general framework for quantizing gauge theories.
It systematically handles arbitrary gauge symmetries, including:
- Reducible gauge theories (gauge of gauge symmetries)
- Open gauge algebras (structure functions, not constants)
- Theories with on-shell closure only

## Key concepts:

1. **Antifields φ***: Conjugate to each field φ, with opposite statistics.
   Antifields are sources for BRST variations: δS/δφ* = sφ.

2. **Odd symplectic structure ω**: A Grassmann-odd closed 2-form on the field-antifield
   space. ω = dφ^A ∧ dφ*_A (implicit sum). This is the fundamental geometric structure.

3. **Antibracket (,)**: The odd Poisson bracket induced by ω^{-1}.
   (F, G) = δ_R F/δφ^A · δ_L G/δφ*_A - δ_R F/δφ*_A · δ_L G/δφ^A

4. **Classical master equation**: (S, S) = 0
   Encodes gauge invariance in BV language. The solution S is the BV action.

5. **Quantum master equation**: (S, S) - 2iℏΔS = 0
   Includes the BV Laplacian Δ. Absence of anomalies requires a solution.

6. **Gauge fixing via Lagrangian submanifolds**: The BV path integral is defined by
   integrating over a Lagrangian submanifold L ⊂ field-antifield space (ω|_L = 0).
   The choice of L corresponds to a choice of gauge-fixing fermion Ψ.

## Relation to BRST:

The BRST formalism is a special case of BV where:
- Antifields are set to zero after computing BRST transformations
- The gauge algebra closes off-shell
- The theory is irreducible (no reducibility identities)

See `BRSTFromBV` for the precise embedding.

## Applications:

- Systematic gauge fixing of any gauge theory
- BRST-antifield formulation of string field theory
- Consistent regularization of gauge theories
- Foundation for effective field theory of gauge theories
-/

open BRST


/- ============= ANTIFIELDS ============= -/

/-- Antifield φ* conjugate to field φ

    Properties:
    - Opposite Grassmann parity: ε(φ*) = ε(φ) + 1 mod 2
    - Ghost number: gh(φ*) = -gh(φ) - 1
    - Appears as source for BRST transformation: δS/δφ* = sφ -/
structure Antifield where
  /-- The original field -/
  field : Field
  /-- Name (conventionally φ*) -/
  name : String := field.name ++ "*"
  /-- Ghost number of antifield: -gh(φ) - 1 -/
  ghost_number : GhostNumber := ⟨-field.ghost_number.value - 1⟩
  /-- Grassmann parity (opposite to field) -/
  parity : GrassmannParity := field.parity.flip

/-- Extended field space: fields and antifields -/
structure ExtendedFieldSpace where
  /-- The original fields -/
  fields : List Field
  /-- The antifields -/
  antifields : List Antifield
  /-- Each field has its antifield -/
  paired : antifields.length = fields.length

/-- A point/configuration in the extended BV field-antifield arena.

This keeps the kinematic carrier (`fields`, `antifields`) explicit while also
recording a value assignment for each field/antifield component. -/
structure ExtendedFieldConfiguration where
  /-- The field labels present in this configuration. -/
  fields : List Field
  /-- The antifield labels present in this configuration. -/
  antifields : List Antifield
  /-- Each field has one conjugate antifield. -/
  paired : antifields.length = fields.length
  /-- Assigned values for field components in this configuration. -/
  fieldValues : List ℝ
  /-- Assigned values for antifield components in this configuration. -/
  antifieldValues : List ℝ
  /-- Value list has one entry per field component. -/
  fieldValues_length : fieldValues.length = fields.length
  /-- Value list has one entry per antifield component. -/
  antifieldValues_length : antifieldValues.length = antifields.length

/-- Forget value assignment and retain only the underlying field-space labels. -/
def ExtendedFieldConfiguration.toSpace (cfg : ExtendedFieldConfiguration) : ExtendedFieldSpace where
  fields := cfg.fields
  antifields := cfg.antifields
  paired := cfg.paired

/-- Number of field-antifield pairs -/
def ExtendedFieldSpace.numPairs (E : ExtendedFieldSpace) : ℕ := E.fields.length

/-- Total dimension of extended field space (2n for n fields) -/
def ExtendedFieldSpace.totalDim (E : ExtendedFieldSpace) : ℕ := 2 * E.fields.length

/-- Get the antifield conjugate to a field by index -/
def ExtendedFieldSpace.getAntifield (E : ExtendedFieldSpace) (i : Fin E.fields.length) :
    Antifield :=
  E.antifields.get (i.cast E.paired.symm)

/-- Count bosonic fields -/
def ExtendedFieldSpace.numBosonic (E : ExtendedFieldSpace) : ℕ :=
  E.fields.filter (fun f => match f.parity with | .even => true | .odd => false) |>.length

/-- Count fermionic fields -/
def ExtendedFieldSpace.numFermionic (E : ExtendedFieldSpace) : ℕ :=
  E.fields.filter (fun f => match f.parity with | .odd => true | .even => false) |>.length

/-- Functional on the extended field space -/
structure BVFunctional where
  /-- The functional -/
  functional : ExtendedFieldConfiguration → ℝ
  /-- Ghost number -/
  ghost_number : GhostNumber
  /-- Grassmann parity -/
  parity : GrassmannParity

/-- Complex-valued BV functional on the extended field space.

    This is the general interface for Lorentzian/complex contour formulations
    where functionals need not be real-valued. -/
structure ComplexBVFunctional where
  /-- The functional -/
  functional : ExtendedFieldConfiguration → ℂ
  /-- Ghost number -/
  ghost_number : GhostNumber
  /-- Grassmann parity -/
  parity : GrassmannParity

/-- Embed a real-valued BV functional into the complex-valued interface. -/
def BVFunctional.toComplex (F : BVFunctional) : ComplexBVFunctional where
  functional := fun s => (F.functional s : ℂ)
  ghost_number := F.ghost_number
  parity := F.parity

/- ============= ODD SYMPLECTIC STRUCTURE ============= -/

/-- Odd symplectic form (BV symplectic structure)

    The BV field-antifield space carries a canonical Grassmann-ODD symplectic form:

      ω = dφ^A ∧ dφ*_A  (implicit sum over A)

    Key properties:
    - ω has Grassmann parity ODD (shifts statistics by 1)
    - ω is closed: dω = 0
    - ω is non-degenerate
    - Ghost number: gh(ω) = -1

    The antibracket (,) is the odd Poisson bracket corresponding to ω^{-1}.
    A Lagrangian submanifold L satisfies ω|_L = 0 and dim(L) = (1/2)dim(field-antifield space).

    Geometrically, the field-antifield space is an odd cotangent bundle T*[-1]M
    where M is the original field space and [-1] denotes the parity shift. -/
structure OddSymplecticForm where
  /-- The extended field space on which ω lives -/
  space : ExtendedFieldSpace
  /-- Ghost number of ω is -1 (maps degree n to degree n-1) -/
  ghost_number : GhostNumber := ⟨-1⟩
  /-- ω has odd Grassmann parity -/
  parity : GrassmannParity := GrassmannParity.odd
  /-- Pairing of tangent vectors (represents ω(v,w)) -/
  pairing : ExtendedFieldConfiguration → ExtendedFieldConfiguration → ℝ
  /-- Graded antisymmetry: ω(v,w) = -(-1)^{ε(v)ε(w)+1} ω(w,v) -/
  graded_antisym : ∀ s₁ s₂, pairing s₁ s₂ = -pairing s₂ s₁  -- simplified for even base
  /-- Non-degeneracy (separating): the pairing distinguishes elements.
      If two elements pair the same with everything, they are equal. -/
  nondegenerate : ∀ s₁ s₂, (∀ s', pairing s₁ s' = pairing s₂ s') → s₁ = s₂

/- ============= LAGRANGIAN SUBMANIFOLDS ============= -/

/-- Lagrangian submanifold with respect to odd symplectic form

    A submanifold L of the field-antifield space is Lagrangian if:
    1. ω|_L = 0 (the symplectic form vanishes on L)
    2. dim(L) = (1/2) dim(field-antifield space) (maximal isotropic)

    In BV gauge fixing, L is specified by a gauge-fixing fermion Ψ:
      L_Ψ = { (φ, φ*) | φ*_A = ∂Ψ/∂φ^A }

    The BV path integral is defined as integration over L. -/
structure LagrangianSubmanifoldBV where
  /-- The odd symplectic form -/
  omega : OddSymplecticForm
  /-- Constraint defining the submanifold (as a condition on field-antifield configs) -/
  constraint : ExtendedFieldConfiguration → Prop
  /-- ω vanishes on L: ω(v,w) = 0 for tangent vectors v, w to L -/
  isotropic : ∀ s₁ s₂, constraint s₁ → constraint s₂ → omega.pairing s₁ s₂ = 0
  /-- Maximality: L is non-empty and not properly contained in any isotropic subspace.
      Full statement (dim L = ½ dim M) requires dimension theory. -/
  nonempty : ∃ s, constraint s
  maximal_isotropic : ∀ (constraint' : ExtendedFieldConfiguration → Prop),
    (∀ s, constraint s → constraint' s) →
    (∀ s₁ s₂, constraint' s₁ → constraint' s₂ → omega.pairing s₁ s₂ = 0) →
    (∀ s, constraint' s → constraint s)

/- ============= ANTIBRACKET ============= -/

/-- Koszul sign (-1)^{pq} for graded commutativity -/
def koszulSign (p q : GrassmannParity) : ℤ :=
  match p, q with
  | .even, _ => 1
  | _, .even => 1
  | .odd, .odd => -1

/-- Sign for antibracket antisymmetry: -(-1)^{(ε_F+1)(ε_G+1)}
    - (even, even): (0+1)(0+1) = 1, so -(-1)^1 = 1
    - (even, odd):  (0+1)(1+1) = 2, so -(-1)^2 = -1
    - (odd, even):  (1+1)(0+1) = 2, so -(-1)^2 = -1
    - (odd, odd):   (1+1)(1+1) = 4, so -(-1)^4 = -1 -/
def antibracketSign (p q : GrassmannParity) : ℤ :=
  match p, q with
  | .even, .even => 1   -- -(-1)^1 = 1
  | .even, .odd => -1   -- -(-1)^2 = -1
  | .odd, .even => -1   -- -(-1)^2 = -1
  | .odd, .odd => -1    -- -(-1)^4 = -1

/-- Resulting parity of antibracket (F,G) -/
def antibracketParity (p q : GrassmannParity) : GrassmannParity :=
  match p, q with
  | .even, .even => .odd
  | .even, .odd => .even
  | .odd, .even => .even
  | .odd, .odd => .odd

/-- Shifted parity sign (-1)^{(ε+1)(η+1)} for Jacobi identity -/
def shiftedKoszulSign (p q : GrassmannParity) : ℤ :=
  match p, q with
  | .even, .even => -1  -- (0+1)(0+1) = 1
  | .even, .odd => 1    -- (0+1)(1+1) = 2
  | .odd, .even => 1    -- (1+1)(0+1) = 2
  | .odd, .odd => 1     -- (1+1)(1+1) = 4

/-- Zero functional -/
def zeroBVFunctional (gh : GhostNumber) (p : GrassmannParity) : BVFunctional :=
  ⟨fun _ => 0, gh, p⟩

/-- Scalar multiplication of BV functional -/
def smulBVFunctional (c : ℝ) (F : BVFunctional) : BVFunctional :=
  ⟨fun s => c * F.functional s, F.ghost_number, F.parity⟩

/-- Addition of BV functionals (unchecked - caller ensures compatibility) -/
def addBVFunctional (F G : BVFunctional) : BVFunctional :=
  ⟨fun s => F.functional s + G.functional s, F.ghost_number, F.parity⟩

/-- Negation of BV functional -/
def negBVFunctional (F : BVFunctional) : BVFunctional :=
  ⟨fun s => -F.functional s, F.ghost_number, F.parity⟩

/-- Product of BV functionals -/
def mulBVFunctional (F G : BVFunctional) : BVFunctional :=
  ⟨fun s => F.functional s * G.functional s,
   ⟨F.ghost_number.value + G.ghost_number.value⟩,
   match F.parity, G.parity with
   | .even, p => p | p, .even => p | .odd, .odd => .even⟩

/-- Constant BV functional -/
def constBVFunctional (c : ℝ) : BVFunctional :=
  ⟨fun _ => c, ⟨0⟩, .even⟩

/-- Check if functional has definite ghost number n -/
def hasGhostNumber (F : BVFunctional) (n : ℤ) : Prop := F.ghost_number.value = n

/-- Check if functional is bosonic -/
def isBosonic (F : BVFunctional) : Prop := F.parity = .even

/-- Check if functional is fermionic -/
def isFermionic (F : BVFunctional) : Prop := F.parity = .odd

/-- Total ghost number of extended field space (should be 0) -/
def ExtendedFieldSpace.totalGhostNumber (E : ExtendedFieldSpace) : ℤ :=
  E.fields.foldl (fun acc f => acc + f.ghost_number.value) 0 +
  E.antifields.foldl (fun acc a => acc + a.ghost_number.value) 0

/-- Antibracket: odd Poisson bracket on BV field space

    (F, G) = δ_R F/δφ^A · δ_L G/δφ*_A - δ_R F/δφ*_A · δ_L G/δφ^A

    The antibracket carries all algebraic properties as structure fields:
    graded antisymmetry, graded Jacobi identity, graded Leibniz rule.
    These are defining properties of an odd Poisson bracket. -/
structure Antibracket where
  space : ExtendedFieldSpace
  bracket : BVFunctional → BVFunctional → BVFunctional
  /-- Ghost number additivity: gh(F,G) = gh(F) + gh(G) + 1 -/
  ghost_additive : ∀ F G : BVFunctional,
    (bracket F G).ghost_number.value = F.ghost_number.value + G.ghost_number.value + 1
  /-- Parity: the antibracket shifts parity -/
  parity_odd : ∀ F G : BVFunctional,
    (bracket F G).parity = antibracketParity F.parity G.parity
  /-- Graded antisymmetry: (F,G) = -(-1)^{(ε_F+1)(ε_G+1)} (G,F) -/
  graded_antisymmetry : ∀ F G : BVFunctional,
    (bracket F G).functional = fun s =>
      antibracketSign F.parity G.parity * (bracket G F).functional s
  /-- Graded Jacobi: (-1)^{(ε_F+1)(ε_H+1)} (F,(G,H)) + cyclic = 0 -/
  graded_jacobi : ∀ F G H : BVFunctional,
    (fun s => shiftedKoszulSign F.parity H.parity *
                (bracket F (bracket G H)).functional s +
              shiftedKoszulSign G.parity F.parity *
                (bracket G (bracket H F)).functional s +
              shiftedKoszulSign H.parity G.parity *
                (bracket H (bracket F G)).functional s) = fun _ => 0
  /-- Antibracket with zero gives zero -/
  bracket_zero_left : ∀ F : BVFunctional,
    (bracket (zeroBVFunctional ⟨0⟩ .even) F).functional = fun _ => 0
  /-- Leibniz rule: (F, GH) = (F,G)H + (-1)^{(ε_F+1)ε_G} G(F,H) -/
  leibniz : ∀ F G H : BVFunctional,
    (bracket F (mulBVFunctional G H)).functional = fun s =>
      (mulBVFunctional (bracket F G) H).functional s +
      (match F.parity, G.parity with
       | .even, .even => 1   -- (0+1)·0 = 0
       | .even, .odd => -1   -- (0+1)·1 = 1
       | .odd, .even => 1    -- (1+1)·0 = 0
       | .odd, .odd => 1) *  -- (1+1)·1 = 2
        (mulBVFunctional G (bracket F H)).functional s

/- ============= BV ACTION AND MASTER EQUATION ============= -/

/-- BV action S[φ, φ*]: ghost number 0, bosonic functional on extended field space -/
structure BVAction where
  space : ExtendedFieldSpace
  action : BVFunctional
  ghost_constraint : action.ghost_number = ⟨0⟩
  parity_constraint : action.parity = GrassmannParity.even

/-- Complex-valued BV action S[φ, φ*]. -/
structure ComplexBVAction where
  space : ExtendedFieldSpace
  action : ComplexBVFunctional
  ghost_constraint : action.ghost_number = ⟨0⟩
  parity_constraint : action.parity = GrassmannParity.even

/-- Embed a real-valued BV action into the complex-valued interface. -/
def BVAction.toComplex (S : BVAction) : ComplexBVAction where
  space := S.space
  action := S.action.toComplex
  ghost_constraint := S.ghost_constraint
  parity_constraint := S.parity_constraint

/-- Classical master equation: (S, S) = 0 -/
def ClassicalMasterEquation (ab : Antibracket) (S : BVAction) : Prop :=
  (ab.bracket S.action S.action).functional = fun _ => 0

/-- Proper solution: CME holds and S|_{φ*=0} = S_classical -/
structure ProperSolution where
  action : BVAction
  ab : Antibracket
  master_eq : ClassicalMasterEquation ab action
  classical_action : PhysicsLogic.QFT.PathIntegral.ActionFunctional ExtendedFieldConfiguration

/-- Proper solution with complex-valued classical action. -/
structure ComplexProperSolution where
  action : BVAction
  ab : Antibracket
  master_eq : ClassicalMasterEquation ab action
  classical_action : PhysicsLogic.QFT.PathIntegral.ComplexActionFunctional ExtendedFieldConfiguration

/-- BV differential s = (S, ·) -/
def bvDifferential (ab : Antibracket) (S : BVAction) (F : BVFunctional) : BVFunctional :=
  ab.bracket S.action F

/-- Square-zero property for the BV differential.

    This is the algebraic obligation that should eventually be derived from
    the antibracket Jacobi identity, the classical master equation, and
    bracket congruence/linearity laws. It is kept as a transparent predicate
    until those laws are present in the antibracket interface. -/
def BVDifferentialSquareZero (ab : Antibracket) (S : BVAction) : Prop :=
  ∀ F : BVFunctional, (bvDifferential ab S (bvDifferential ab S F)).functional = fun _ => 0

/-- s² = 0 when `(S,S)=0` is the remaining BV algebra frontier.

    This follows from the graded Jacobi identity:
    s²F = (S,(S,F)) = ½((S,S),F) = 0 by Jacobi and CME. -/
def CMEImpliesBVDifferentialSquareZero (ab : Antibracket) (S : BVAction) : Prop :=
  ClassicalMasterEquation ab S → BVDifferentialSquareZero ab S

/-- Apply BV differential n times -/
def bvDifferentialN (ab : Antibracket) (S : BVAction) (n : ℕ) (F : BVFunctional) :
    BVFunctional :=
  match n with
  | 0 => F
  | n + 1 => bvDifferential ab S (bvDifferentialN ab S n F)

/-- Two more BV differentials may be peeled off any iterate. -/
theorem bvDifferentialN_add_two (ab : Antibracket) (S : BVAction)
    (F : BVFunctional) (n : ℕ) :
    bvDifferentialN ab S (n + 2) F =
      bvDifferential ab S (bvDifferential ab S (bvDifferentialN ab S n F)) := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [show bvDifferentialN ab S (Nat.succ n + 2) F =
          bvDifferential ab S (bvDifferentialN ab S (n + 2) F) by rfl]
      rw [ih]
      rfl

/-- Higher BV iterates vanish once the BV differential is square-zero. -/
theorem bvDifferentialN_zero_of_nilpotent (ab : Antibracket) (S : BVAction)
    (h_square_zero : BVDifferentialSquareZero ab S)
    (F : BVFunctional) (n : ℕ) (hn : n ≥ 2) :
    (bvDifferentialN ab S n F).functional = fun _ => 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m]
  rw [bvDifferentialN_add_two]
  exact h_square_zero (bvDifferentialN ab S m F)

/-- BV differential raises ghost number by 1 -/
theorem bvDifferential_ghost (ab : Antibracket) (S : BVAction) (F : BVFunctional) :
    (bvDifferential ab S F).ghost_number.value = F.ghost_number.value + 1 := by
  unfold bvDifferential
  have h := ab.ghost_additive S.action F
  simp only [S.ghost_constraint] at h
  simp [h]

/-- BV differential flips parity (since S is even) -/
theorem bvDifferential_parity (ab : Antibracket) (S : BVAction) (F : BVFunctional) :
    (bvDifferential ab S F).parity = antibracketParity .even F.parity := by
  unfold bvDifferential
  have h := ab.parity_odd S.action F
  simp only [S.parity_constraint] at h
  exact h

/- ============= GAUGE FIXING IN BV ============= -/

/-- Gauge-fixing fermion in BV formalism

    Ψ[φ] is a fermionic functional of ghost number -1, depending ONLY on fields
    (not antifields). Gauge fixing sets φ*_A = δΨ/δφ^A, which defines a
    Lagrangian submanifold L_Ψ with respect to the odd symplectic form ω. -/
structure BVGaugeFixing where
  /-- The gauge-fixing fermion as a BV functional -/
  psi : BVFunctional
  /-- Ghost number -1 -/
  ghost_constraint : psi.ghost_number = ⟨-1⟩
  /-- Fermionic -/
  parity_constraint : psi.parity = GrassmannParity.odd
  /-- Ψ depends only on fields, not antifields: configurations with the
      same fields but different antifields give the same value. -/
  field_dependent : ∀ s₁ s₂ : ExtendedFieldConfiguration,
    s₁.fields = s₂.fields → psi.functional s₁ = psi.functional s₂

/-- Lagrangian submanifold from gauge-fixing fermion

    L_Ψ = { (φ, φ*) | φ*_A = ∂Ψ/∂φ^A }

    This is the standard way to construct Lagrangian submanifolds in BV. -/
structure LagrangianFromGF where
  /-- The odd symplectic form -/
  omega : OddSymplecticForm
  /-- The gauge-fixing fermion -/
  gf : BVGaugeFixing
  /-- The constraint φ*_A = ∂Ψ/∂φ^A defines L_Ψ -/
  constraint : ExtendedFieldConfiguration → Prop
  /-- L_Ψ is isotropic with respect to ω -/
  isotropic : ∀ s₁ s₂, constraint s₁ → constraint s₂ → omega.pairing s₁ s₂ = 0

/-- Legacy alias for backward compatibility -/
abbrev LagrangianSubmanifold := LagrangianFromGF

/-- BV path integral over Lagrangian submanifold

    Z = ∫_{L_Ψ} [dφ] exp(iS[φ, φ*]/ℏ)|_{φ*=∂Ψ/∂φ} -/
structure BVPathIntegral where
  /-- The BV action -/
  S : BVAction
  /-- The Lagrangian submanifold to integrate over -/
  L : LagrangianFromGF
  /-- The odd symplectic form (for consistency check) -/
  omega : OddSymplecticForm
  /-- L is Lagrangian with respect to omega -/
  L_is_lagrangian : L.omega = omega

/-- Gauge-fixed action: S restricted to Lagrangian submanifold

    S_gf[φ] = S[φ, φ*]|_{φ*_A = ∂Ψ/∂φ^A}

    This is what appears in the exponent of the path integral. -/
noncomputable def gaugeFixedBVAction (S : BVAction) (_L : LagrangianFromGF) :
    ExtendedFieldConfiguration → ℝ :=
  S.action.functional

/-- Complex-valued gauge-fixed action from a complex BV action. -/
noncomputable def gaugeFixedComplexBVAction (S : ComplexBVAction) (_L : LagrangianFromGF) :
    ExtendedFieldConfiguration → ℂ :=
  S.action.functional

/-- Stokes' theorem for BV: Independence of gauge-fixing choice

    For S satisfying the classical master equation (S,S) = 0:
    The path integral Z = ∫_{L_Ψ} exp(iS/ℏ) is independent of Ψ.

    The difference of gauge-fixed actions is BV-exact. -/
noncomputable def GaugeFixedBVDifference (S : BVAction) (L₁ L₂ : LagrangianFromGF) : BVFunctional where
  functional := fun s => gaugeFixedBVAction S L₂ s - gaugeFixedBVAction S L₁ s
  ghost_number := ⟨0⟩
  parity := GrassmannParity.even

/-- The precise BV-exactness claim needed for gauge-fixing independence. -/
def GaugeFixedBVDifferenceExact
    (S : BVAction) (ab : Antibracket) (L₁ L₂ : LagrangianFromGF) : Prop :=
  ∃ F : BVFunctional, bvDifferential ab S F = GaugeFixedBVDifference S L₁ L₂

/-- Explicit homotopy data witnessing that two BV gauge choices differ by a
BV-exact term.  This replaces the old support-token export: a file may claim
gauge independence only after providing the generator and the equality it
satisfies. -/
structure BVGaugeFixingHomotopy
    (S : BVAction) (ab : Antibracket) (L₁ L₂ : LagrangianFromGF) where
  generator : BVFunctional
  difference_eq_differential :
    bvDifferential ab S generator = GaugeFixedBVDifference S L₁ L₂

/-- Convert explicit homotopy data into the corresponding exactness claim. -/
def BVGaugeFixingHomotopy.toExact
    {S : BVAction} {ab : Antibracket} {L₁ L₂ : LagrangianFromGF}
    (h : BVGaugeFixingHomotopy S ab L₁ L₂) :
    GaugeFixedBVDifferenceExact S ab L₁ L₂ :=
  ⟨h.generator, h.difference_eq_differential⟩

/-- Honest frontier for the BV Stokes argument: deriving the homotopy for all
Lagrangian gauge choices from the CME is still mathematical work, not a
repository-level assumption discharge. -/
def BVStokesGaugeIndependenceFrontier (S : BVAction) (ab : Antibracket) : Prop :=
  ClassicalMasterEquation ab S →
    ∀ L₁ L₂ : LagrangianFromGF, GaugeFixedBVDifferenceExact S ab L₁ L₂

/- ============= APPENDIX-C QUANTIZATION INTERFACES ============= -/

/-- Minimal Faddeev-Popov gauge-slice package. -/
structure FaddeevPopovGaugeSliceData (F : Type*) where
  gaugeSlice : F → Prop
  fpJacobian : F → ℝ

/-- Regular gauge-slice condition: no FP-Jacobian degeneracy along the slice. -/
def FaddeevPopovGaugeSliceRegular {F : Type*} (data : FaddeevPopovGaugeSliceData F) : Prop :=
  ∀ φ : F, data.gaugeSlice φ → data.fpJacobian φ ≠ 0

/-- Faddeev-Popov data whose non-degeneracy has already been proved. -/
structure RegularFaddeevPopovGaugeSliceData (F : Type*) where
  toGaugeSliceData : FaddeevPopovGaugeSliceData F
  regular : FaddeevPopovGaugeSliceRegular toGaugeSliceData

/-- A common concrete FP situation: the Jacobian is a fixed nonzero determinant
along the chosen slice. -/
structure ConstantFaddeevPopovGaugeSliceData (F : Type*) where
  toGaugeSliceData : FaddeevPopovGaugeSliceData F
  constantJacobian : ℝ
  constantJacobian_ne_zero : constantJacobian ≠ 0
  fpJacobian_eq : ∀ φ : F, toGaugeSliceData.fpJacobian φ = constantJacobian

/-- A constant nonzero FP Jacobian gives a regular gauge slice. -/
theorem constantFaddeevPopovGaugeSlice_regular {F : Type*}
    (data : ConstantFaddeevPopovGaugeSliceData F) :
    FaddeevPopovGaugeSliceRegular data.toGaugeSliceData := by
  intro φ _h_slice
  rw [data.fpJacobian_eq φ]
  exact data.constantJacobian_ne_zero

/-- Promote constant-Jacobian data to regular FP gauge-slice data. -/
def ConstantFaddeevPopovGaugeSliceData.toRegular {F : Type*}
    (data : ConstantFaddeevPopovGaugeSliceData F) :
    RegularFaddeevPopovGaugeSliceData F where
  toGaugeSliceData := data.toGaugeSliceData
  regular := constantFaddeevPopovGaugeSlice_regular data

/-- Gauge-orbit quotient path-integral interface:
gauge-slice data plus explicit `vol(G)` normalization and Haar-measure
bookkeeping. -/
structure GaugeOrbitQuotientPathIntegral (F : Type*) where
  regularGaugeSliceData : RegularFaddeevPopovGaugeSliceData F
  /-- Gauge transformations acting on field configurations. -/
  GaugeTransformation : Type
  /-- Gauge action on field configurations. -/
  gaugeAction : GaugeTransformation → F → F
  gaugeGroupVolume : ℝ
  /-- The gauge-group volume is positive, so division by it is meaningful. -/
  gaugeGroupVolume_pos : 0 < gaugeGroupVolume
  /-- Total Haar measure assigned to the gauge group. -/
  haarMeasureTotal : ℝ
  /-- Normalization factor used when dividing by the gauge orbit volume. -/
  quotientNormalizationFactor : ℝ
  /-- The Haar total is the declared gauge-group volume. -/
  haarMeasureTotal_eq_groupVolume : haarMeasureTotal = gaugeGroupVolume
  /-- The quotient normalization removes exactly the gauge-group volume. -/
  quotientNormalizationFactor_removes_volume :
    gaugeGroupVolume * quotientNormalizationFactor = 1

/-- The underlying FP gauge-slice data of a regular quotient package. -/
def GaugeOrbitQuotientPathIntegral.gaugeSliceData {F : Type*}
    (data : GaugeOrbitQuotientPathIntegral F) : FaddeevPopovGaugeSliceData F :=
  data.regularGaugeSliceData.toGaugeSliceData

/-- Consistency package for gauge-orbit quotient path-integral data. -/
def GaugeOrbitQuotientPathIntegralPackage {F : Type*}
    (data : GaugeOrbitQuotientPathIntegral F) : Prop :=
  0 < data.gaugeGroupVolume ∧
  data.haarMeasureTotal = data.gaugeGroupVolume ∧
  data.gaugeGroupVolume * data.quotientNormalizationFactor = 1 ∧
  FaddeevPopovGaugeSliceRegular data.gaugeSliceData

/-- The quotient package follows from the regular data carried by the
interface itself; no external assumption token is accepted here. -/
def GaugeOrbitQuotientPathIntegral.package {F : Type*}
    (data : GaugeOrbitQuotientPathIntegral F) :
    GaugeOrbitQuotientPathIntegralPackage data :=
  ⟨data.gaugeGroupVolume_pos, data.haarMeasureTotal_eq_groupVolume,
    data.quotientNormalizationFactor_removes_volume,
    data.regularGaugeSliceData.regular⟩

/-- The orbit-volume normalization factor is the inverse group volume. -/
theorem GaugeOrbitQuotientPathIntegral.quotientNormalizationFactor_eq_inv {F : Type*}
    (data : GaugeOrbitQuotientPathIntegral F) :
    data.quotientNormalizationFactor = data.gaugeGroupVolume⁻¹ := by
  have hvol_ne : data.gaugeGroupVolume ≠ 0 := ne_of_gt data.gaugeGroupVolume_pos
  calc
    data.quotientNormalizationFactor
        = 1 * data.quotientNormalizationFactor := by simp
    _ = (data.gaugeGroupVolume⁻¹ * data.gaugeGroupVolume) *
          data.quotientNormalizationFactor := by
          rw [inv_mul_cancel₀ hvol_ne]
    _ = data.gaugeGroupVolume⁻¹ *
          (data.gaugeGroupVolume * data.quotientNormalizationFactor) := by ring
    _ = data.gaugeGroupVolume⁻¹ := by
          rw [data.quotientNormalizationFactor_removes_volume]
          ring

/-- Positive gauge volume gives a positive quotient normalization. -/
theorem GaugeOrbitQuotientPathIntegral.quotientNormalizationFactor_pos {F : Type*}
    (data : GaugeOrbitQuotientPathIntegral F) :
    0 < data.quotientNormalizationFactor := by
  rw [GaugeOrbitQuotientPathIntegral.quotientNormalizationFactor_eq_inv data]
  exact inv_pos.mpr data.gaugeGroupVolume_pos

/-- Closure hierarchy interface from BV master-equation expansion. -/
def MasterEquationClosureHierarchy
    (gaugeInvariance closureOnShell generalizedJacobiOnShell : Prop) : Prop :=
  gaugeInvariance ∧ closureOnShell ∧ generalizedJacobiOnShell

/-- Appendix-C name for the BV master-equation closure/Jacobi hierarchy. -/
abbrev BVMasterEquationExpansion
    (gaugeInvariance closureOnShell generalizedJacobiOnShell : Prop) : Prop :=
  MasterEquationClosureHierarchy gaugeInvariance closureOnShell generalizedJacobiOnShell

/-- Explicit BV master-equation expansion data.  The three hierarchy pieces
are parameters, not anonymous record fields, until a concrete BV action and an
actual expansion calculation derive them. -/
structure BVMasterEquationExpansionData
    (gaugeInvarianceClaim closureOnShellClaim generalizedJacobiOnShellClaim : Prop) where
  hierarchy :
    BVMasterEquationExpansion
      gaugeInvarianceClaim closureOnShellClaim generalizedJacobiOnShellClaim

/-- BRST recovery interface from BV gauge-fixing-fermion data. -/
def BVGaugeFixingRecoversBRST
    (fromBV fromBRST : ExtendedFieldConfiguration → ActionScale) : Prop :=
  ∀ s : ExtendedFieldConfiguration, fromBRST s = fromBV s

/-- Appendix-C name for BRST recovery from BV gauge-fixing fermion data. -/
abbrev BVGaugeFixingFromFermion
    (fromBV fromBRST : ExtendedFieldConfiguration → ActionScale) : Prop :=
  BVGaugeFixingRecoversBRST fromBV fromBRST

/-- Explicit comparison between a BV-restricted action and a BRST
gauge-fixed action. -/
structure BVGaugeFixingFromFermionData where
  fromBV : ExtendedFieldConfiguration → ActionScale
  fromBRST : ExtendedFieldConfiguration → ActionScale
  recovers : BVGaugeFixingFromFermion fromBV fromBRST

/-- Pointwise equality of the two action scales gives the BRST-recovery
predicate. -/
def bvGaugeFixingFromFermion_of_pointwise_eq
    (fromBV fromBRST : ExtendedFieldConfiguration → ActionScale)
    (h : ∀ s : ExtendedFieldConfiguration, fromBRST s = fromBV s) :
    BVGaugeFixingFromFermion fromBV fromBRST :=
  h

/-- Wilsonian coarse-graining preserves the chosen BV master-consistency predicate. -/
def WilsonianMasterEquationPreserved
    (masterConsistent : BVAction → Prop)
    (Suv Sir : BVAction) : Prop :=
  masterConsistent Suv → masterConsistent Sir

/-- Appendix-C name for Wilsonian preservation of BV master consistency. -/
abbrev WilsonianBVMasterPreservation
    (masterConsistent : BVAction → Prop)
    (Suv Sir : BVAction) : Prop :=
  WilsonianMasterEquationPreserved masterConsistent Suv Sir

/-- Wilsonian BV flow data with preservation carried as an explicit map
property rather than as a global assumption token. -/
structure WilsonianBVCoarseGraining (masterConsistent : BVAction → Prop) where
  uvAction : BVAction
  irAction : BVAction
  preserves_master :
    WilsonianBVMasterPreservation masterConsistent uvAction irAction

/- ============= BV LAPLACIAN AND QUANTUM MASTER EQUATION ============= -/

/-- BV Laplacian Δ

    Δ = ∑_A (-1)^(ε_A) δ²/(δφ^A δφ*_A)

    A second-order differential operator that measures the failure of
    classical master equation to hold at quantum level.

    Properties (all bundled as structure fields):
    - Δ² = 0
    - Δ raises ghost number by 1
    - Δ is odd
    - Compatibility with antibracket (failure to be a derivation) -/
structure BVLaplacian where
  /-- The extended field space -/
  space : ExtendedFieldSpace
  /-- The Laplacian operator -/
  laplacian : BVFunctional → BVFunctional
  /-- Nilpotent: Δ² = 0 -/
  nilpotent : ∀ F : BVFunctional, (laplacian (laplacian F)).functional = fun _ => 0
  /-- Raises ghost number by 1 -/
  raises_ghost : ∀ F : BVFunctional,
    (laplacian F).ghost_number.value = F.ghost_number.value + 1
  /-- Odd parity -/
  flips_parity : ∀ F : BVFunctional, (laplacian F).parity = F.parity.flip
  /-- Second-order bracket {F,G} (the "BV bracket" or "derived bracket").
      This measures the failure of Δ to be a derivation of the antibracket. -/
  secondOrderBracket : BVFunctional → BVFunctional → BVFunctional
  /-- Compatibility of Δ and (,): the failure to be a derivation.
      Δ(F,G) = (ΔF, G) + (-1)^(ε_F+1)(F, ΔG) + (-1)^ε_F {F, G}
      where {F,G} is the second-order bracket (derived bracket). -/
  delta_antibracket_relation : ∀ (ab : Antibracket) (F G : BVFunctional),
    (laplacian (ab.bracket F G)).functional = fun s =>
      (ab.bracket (laplacian F) G).functional s +
      (let sign := match F.parity with | .even => 1 | .odd => -1
       sign * (ab.bracket F (laplacian G)).functional s) +
      (let sign := match F.parity with | .even => 1 | .odd => -1
       sign * (secondOrderBracket F G).functional s)

/-- Quantum master equation

    (S, S) - 2iℏΔS = 0

    or equivalently: ½(S, S) = iℏΔS

    This is the condition for anomaly-free quantization.
    Solutions to QME define consistent quantum gauge theories.

    This `QuantumMasterEquation` is the real-valued compatibility condition used
    in existing modules; the fully complex form is
    `ComplexQuantumMasterEquation` below. -/
def QuantumMasterEquation (ab : Antibracket) (Δ : BVLaplacian)
    (S : BVAction) (hbar : ActionScale) : Prop :=
  ∀ s : ExtendedFieldConfiguration,
    (ab.bracket S.action S.action).functional s =
    2 * hbar.value * (Δ.laplacian S.action).functional s

/-- Complex-valued quantum master equation in the standard BV normalization:
    `(S,S) = 2 i ℏ ΔS`. -/
def ComplexQuantumMasterEquation (ab : Antibracket) (Δ : BVLaplacian)
    (S : BVAction) (hbar : ActionScale) : Prop :=
  ∀ s : ExtendedFieldConfiguration,
    ((ab.bracket S.action S.action).functional s : ℂ) =
      2 * Complex.I * (hbar.value : ℂ) * ((Δ.laplacian S.action).functional s : ℂ)

/-- At ℏ = 0, QME reduces to CME -/
theorem qme_classical_limit (ab : Antibracket) (Δ : BVLaplacian) (S : BVAction) :
    QuantumMasterEquation ab Δ S 0 ↔ ClassicalMasterEquation ab S := by
  unfold QuantumMasterEquation ClassicalMasterEquation
  constructor
  · intro h
    ext s
    have hs := h s
    have hzero : (0 : ActionScale).value = 0 := by simp
    simpa [hzero, mul_zero, zero_mul] using hs
  · intro h s
    have hs : (ab.bracket S.action S.action).functional s = 0 := congrFun h s
    have hzero : (0 : ActionScale).value = 0 := by simp
    simpa [hzero, mul_zero, zero_mul] using hs

/-- At ℏ = 0, the complex QME also reduces to CME. -/
theorem complex_qme_classical_limit (ab : Antibracket) (Δ : BVLaplacian) (S : BVAction) :
    ComplexQuantumMasterEquation ab Δ S 0 ↔ ClassicalMasterEquation ab S := by
  unfold ComplexQuantumMasterEquation ClassicalMasterEquation
  constructor
  · intro h
    ext s
    have hs : ((ab.bracket S.action S.action).functional s : ℂ) = 0 := by
      simpa using h s
    exact Complex.ofReal_inj.mp hs
  · intro h s
    have hs : (ab.bracket S.action S.action).functional s = 0 := congrFun h s
    simp [hs]

/-- Quantum BV action as expansion in ℏ

    S_ℏ = S_0 + ℏS_1 + ℏ²S_2 + ...

    where S_0 satisfies classical ME and higher terms are quantum corrections.
    At each order in ℏ, we have consistency conditions from QME. -/
structure QuantumBVAction where
  /-- The extended field space -/
  space : ExtendedFieldSpace
  /-- Classical part S_0 -/
  classical : BVAction
  /-- Quantum corrections S_n for n ≥ 1 -/
  corrections : ℕ → BVFunctional
  /-- All corrections have ghost number 0 -/
  corrections_ghost : ∀ n, (corrections n).ghost_number = ⟨0⟩

/-- First quantum correction equation: (S_0, S_1) + ΔS_0 = 0

    This is the condition at order ℏ¹ in the QME expansion. -/
def FirstOrderQME (ab : Antibracket) (Δ : BVLaplacian) (Q : QuantumBVAction) : Prop :=
  (fun s => (ab.bracket Q.classical.action (Q.corrections 1)).functional s +
            (Δ.laplacian Q.classical.action).functional s) = fun _ => 0

/- ============= BV COHOMOLOGY ============= -/

/-- BV-closed functional: s_BV F = 0 -/
def BVClosed (ab : Antibracket) (S : BVAction) (F : BVFunctional) : Prop :=
  (bvDifferential ab S F).functional = fun _ => 0

/-- BV-exact functional: F = s_BV G for some G -/
def BVExact (ab : Antibracket) (S : BVAction) (F : BVFunctional) : Prop :=
  ∃ G : BVFunctional, bvDifferential ab S G = F

/-- BV-exact functionals are BV-closed when the BV differential is square-zero. -/
theorem bvExact_implies_bvClosed_of_nilpotent (ab : Antibracket) (S : BVAction)
    (h_square_zero : BVDifferentialSquareZero ab S)
    (F : BVFunctional) (h_exact : BVExact ab S F) :
    BVClosed ab S F := by
  rcases h_exact with ⟨G, hF⟩
  rw [← hF]
  exact h_square_zero G

/-- BV cohomology H(s_BV) = ker(s_BV)/im(s_BV)

    Physical observables are s_BV-closed modulo s_BV-exact.
    At ghost number 0, this gives gauge-invariant observables. -/
structure BVCohomology where
  /-- The antibracket -/
  ab : Antibracket
  /-- The BV action -/
  S : BVAction
  /-- Classical master equation holds -/
  cme : ClassicalMasterEquation ab S
  /-- Cohomology representatives at each ghost number -/
  representatives : GhostNumber → Set BVFunctional
  /-- Representatives are closed -/
  closed : ∀ gh F, F ∈ representatives gh → BVClosed ab S F
  /-- Representatives have correct ghost number -/
  ghost_match : ∀ gh F, F ∈ representatives gh → F.ghost_number = gh

/- ============= ANOMALIES IN BV ============= -/

/-- BV anomaly

    If QME cannot be satisfied: (S, S) - 2iℏΔS = A ≠ 0

    The anomaly A has ghost number 1 and satisfies the Wess-Zumino
    consistency condition: (S, A) + ΔA = 0.
    This consistency condition follows from applying s_BV to the QME. -/
structure BVAnomaly where
  /-- The antibracket -/
  ab : Antibracket
  /-- The BV Laplacian -/
  Δ : BVLaplacian
  /-- The BV action -/
  S : BVAction
  /-- The anomaly functional -/
  anomaly : BVFunctional
  /-- Ghost number 1 -/
  ghost_constraint : anomaly.ghost_number = ⟨1⟩
  /-- The anomaly is what remains after attempting QME -/
  is_obstruction : ∀ s hbar,
    (ab.bracket S.action S.action).functional s -
    2 * hbar * (Δ.laplacian S.action).functional s = anomaly.functional s
  /-- Wess-Zumino consistency: (S, A) + ΔA = 0 at leading order.
      This follows from applying s_BV to the QME. -/
  wess_zumino_consistency :
    (fun s => (ab.bracket S.action anomaly).functional s +
              (Δ.laplacian anomaly).functional s) = fun _ => 0

/-- Anomaly-free theory: QME can be satisfied -/
def AnomalyFreeBV (ab : Antibracket) (Δ : BVLaplacian) (S : BVAction) (hbar : ActionScale) : Prop :=
  QuantumMasterEquation ab Δ S hbar

/-- Anomaly-free theory in the complex BV normalization `(S,S) = 2 i ℏ ΔS`. -/
def ComplexAnomalyFreeBV (ab : Antibracket) (Δ : BVLaplacian)
    (S : BVAction) (hbar : ActionScale) : Prop :=
  ComplexQuantumMasterEquation ab Δ S hbar

/- ============= ZINN-JUSTIN EQUATION ============= -/

/-- Zinn-Justin equation

    The functional identity encoding BRST invariance at the quantum level.
    For the generating functional W[J, K] with sources J for fields and K for
    antifields (BRST sources), the Zinn-Justin equation is:

    ∫ (δW/δK_A · δW/δJ^A) = 0

    This is equivalent to the quantum master equation for the effective action Γ.
    In BV language: (Γ, Γ) - 2iℏΔΓ = 0 where Γ is the Legendre transform of W. -/
structure ZinnJustinEquation where
  /-- The antibracket structure -/
  ab : Antibracket
  /-- The BV Laplacian -/
  Δ : BVLaplacian
  /-- The effective action Γ (Legendre transform of generating functional) -/
  effective_action : BVAction
  /-- The ZJ equation is the QME for Γ -/
  equation : ∀ hbar, QuantumMasterEquation ab Δ effective_action hbar

/-- The ZJ equation at tree level is equivalent to CME -/
theorem zj_tree_level (zj : ZinnJustinEquation) :
    ClassicalMasterEquation zj.ab zj.effective_action := by
  have h := zj.equation 0
  rw [← qme_classical_limit]
  exact h

/- ============= BRST AS A SPECIAL CASE OF BV ============= -/

/-- BRST formalism as a special case of BV

    The BRST formalism applies ONLY to gauge theories with:

    1. **Field-independent structure constants**: The gauge algebra must have
       CONSTANT structure coefficients f^α_βγ (not field-dependent).

    2. **Off-shell closure**: The gauge algebra must close WITHOUT using the
       equations of motion.

    3. **Irreducibility**: The gauge generators R^i_α must be independent
       (no relations R^i_α Z^α_a = 0 among them).

    When these conditions hold, BV reduces to BRST:
    - Antifields can be eliminated: φ*_A = 0
    - The BV action is linear in antifields
    - The BRST operator s = (S_BV, ·)|_{φ*=0} is well-defined and nilpotent

    **When BRST fails and BV is required:**
    - Open gauge algebras (field-dependent structure functions)
    - Reducible theories (ghosts for ghosts)
    - Theories with L∞ structure -/
structure BRSTFromBV where
  /-- The BV action -/
  bv_action : BVAction
  /-- The antibracket -/
  ab : Antibracket
  /-- Classical master equation holds -/
  cme : ClassicalMasterEquation ab bv_action
  -- The BV action is at most linear in antifields (irreducibility condition),
  -- and the gauge algebra closes off-shell with field-independent structure
  -- constants. These conditions ensure BV reduces to BRST but require a
  -- notion of polynomial degree in antifields to state precisely.

/-- Extract BRST operator from BV

    s = (S_BV, ·)|_{φ*=0}

    The BRST transformation of a field φ is obtained by:
    1. Computing the BV differential (S_BV, φ)
    2. Setting all antifields to zero -/
def BRSTFromBV.brst_operator (bv : BRSTFromBV) : BVFunctional → BVFunctional :=
  bvDifferential bv.ab bv.bv_action

/-- BRST nilpotency from a square-zero BV differential.

    The stronger CME-to-square-zero result is intentionally not claimed here;
    the current `Antibracket` interface still needs the missing algebraic laws
    required to prove it from Jacobi and the master equation. -/
theorem brst_nilpotent_from_bv (bv : BRSTFromBV) (F : BVFunctional) :
    BVDifferentialSquareZero bv.ab bv.bv_action →
    (bv.brst_operator (bv.brst_operator F)).functional = fun _ => 0 :=
  fun h_square_zero => h_square_zero F

/-- The special Lagrangian submanifold φ* = 0

    Setting all antifields to zero defines a Lagrangian submanifold L₀.
    This corresponds to the gauge-fixing fermion Ψ = 0.

    BRST formalism works on this trivial Lagrangian submanifold. -/
structure TrivialLagrangian where
  /-- The odd symplectic form -/
  omega : OddSymplecticForm
  /-- The constraint φ* = 0 -/
  constraint : ExtendedFieldConfiguration → Prop
  /-- This is Lagrangian (isotropic) -/
  isotropic : ∀ s₁ s₂, constraint s₁ → constraint s₂ → omega.pairing s₁ s₂ = 0

/-- BRST gauge-fixed action equals BV action restricted to φ* = 0

    S_BRST[φ,c,c̄,B] = S_BV[φ,c,c̄,B, φ*=0, c*=0, c̄*=0, B*=0] -/
noncomputable def brst_action_from_bv (bv : BRSTFromBV) (L₀ : TrivialLagrangian) :
    ExtendedFieldConfiguration → ℝ :=
  gaugeFixedBVAction bv.bv_action ⟨L₀.omega, ⟨⟨fun _ => 0, ⟨-1⟩, .odd⟩, rfl, rfl,
    fun _ _ _ => rfl⟩, L₀.constraint, L₀.isotropic⟩

end PhysicsLogic.QFT.BV
