-- ModularPhysics/Core/QFT/PathIntegral/FieldRedefinitions.lean
-- Field redefinitions (change of integration variables in the path integral)
--
-- A field redefinition φ → φ'(φ) is a diffeomorphism of field space.
-- Under this change of variables, the path integral transforms as:
--   ∫ Dφ e^{iS[φ]} = ∫ Dφ' |J| e^{iS[φ(φ')]}
-- where J is the Jacobian (or Berezinian for fermions).
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure

namespace PhysicsLogic.QFT.PathIntegral


/- ============= FIELD REDEFINITIONS ============= -/

/-- Field redefinition φ → φ'(φ): a bijection of field space.
    This is the fundamental operation of changing integration variables. -/
structure FieldRedefinition (F₁ F₂ : Type*) where
  /-- Forward map: φ ↦ φ' -/
  map : F₁ → F₂
  /-- Inverse map: φ' ↦ φ -/
  inverse : F₂ → F₁
  /-- Left inverse property -/
  left_inv : ∀ φ, inverse (map φ) = φ
  /-- Right inverse property -/
  right_inv : ∀ φ', map (inverse φ') = φ'

/-- Bosonic field redefinition: ordinary Jacobian determinant.

`jacobian φ` is the determinant weight attached to the forward map
`φ ↦ φ'`. It is pointwise, because local field redefinitions and anomalous
transformations need not have constant Jacobian. -/
structure BosonicFieldRedefinition (F₁ F₂ : Type*) extends
  FieldRedefinition F₁ F₂ where
  /-- Jacobian determinant/Bosonic change-of-variables weight. -/
  jacobian : F₁ → ℂ

/-- Fermionic field redefinition with a properly typed Berezinian weight.

The Berezinian is an element of the even Grassmann subalgebra `Λ⁰`, not a
complex number.  A complex projection/augmentation is supplied only for legacy
interfaces whose measures integrate complex-valued observables. -/
structure FermionicFieldRedefinition
    (G : GrassmannAlgebra) (ops : BerezinianFormulaOps G)
    (projection : BerezinianWeightProjection G ops)
    (F₁ F₂ : Type*) extends
  FieldRedefinition F₁ F₂ where
  /-- Λ⁰-valued Berezinian of the transformation. -/
  berezinian : EvenSubalgebra G

/-- General field redefinition with mixed bosonic/fermionic variables.
    Uses the full Berezinian for the supermatrix of derivatives. -/
structure SuperFieldRedefinition
    (G : GrassmannAlgebra) (ops : BerezinianFormulaOps G)
    (projection : BerezinianWeightProjection G ops)
    (m n : ℕ) (F₁ F₂ : Type*) extends
  FieldRedefinition F₁ F₂ where
  /-- The block-graded super-Jacobian of the field redefinition. -/
  superJacobian : Supermatrix G m n
  /-- Block-`D` inverse data used by the Schur-complement Berezinian formula. -/
  blockDInverse : BlockDInverse ops superJacobian

namespace SuperFieldRedefinition

/-- Compute the Λ⁰-valued Berezinian of the super-Jacobian. -/
noncomputable def berezinian
    {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops}
    {m n : ℕ} {F₁ F₂ : Type*}
    (f : SuperFieldRedefinition G ops projection m n F₁ F₂) :
    EvenSubalgebra G :=
  Berezinian ops f.superJacobian f.blockDInverse

/-- Forget the explicit supermatrix while retaining the computed Λ⁰ Berezinian
for interfaces that only need the change-of-variables weight. -/
noncomputable def toFermionicFieldRedefinition
    {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops}
    {m n : ℕ} {F₁ F₂ : Type*}
    (f : SuperFieldRedefinition G ops projection m n F₁ F₂) :
    FermionicFieldRedefinition G ops projection F₁ F₂ where
  map := f.map
  inverse := f.inverse
  left_inv := f.left_inv
  right_inv := f.right_inv
  berezinian := f.berezinian

end SuperFieldRedefinition

/- ============= PULLBACK OF ACTION AND MEASURE ============= -/

/-- Action transforms under bosonic field redefinition by pullback:
    S'[φ'] = S[f⁻¹(φ')] -/
def action_bosonic_redef {F₁ F₂ : Type*}
    (S : ActionFunctional F₁) (f : BosonicFieldRedefinition F₁ F₂) :
    ActionFunctional F₂ where
  eval := S.eval ∘ f.inverse

/-- Action transforms under fermionic field redefinition by pullback -/
def action_fermionic_redef {F₁ F₂ : Type*}
    {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops}
    (S : ActionFunctional F₁)
    (f : FermionicFieldRedefinition G ops projection F₁ F₂) :
    ActionFunctional F₂ where
  eval := S.eval ∘ f.inverse

/-- Measure transforms under bosonic field redefinition.
    The transformed measure is the weighted pushforward:
    `∫ Dφ' O(φ') = ∫ Dφ J(φ) O(f φ)`.

    Invariance of a path integral is therefore not obtained by silently
    dropping the Jacobian; it requires either a unit Jacobian, cancellation by
    the transformed action, or an anomaly/counterterm account elsewhere. -/
def measure_bosonic_redef {F₁ F₂ : Type*}
    (μ : FieldMeasure F₁) (f : BosonicFieldRedefinition F₁ F₂) :
    FieldMeasure F₂ where
  integrate := fun obs => μ.integrate (fun φ => f.jacobian φ * obs (f.map φ))

/-- Fermionic measure transforms with the Berezinian weight. -/
def measure_fermionic_redef {F₁ F₂ : Type*}
    {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops}
    (μ : FieldMeasure F₁)
    (f : FermionicFieldRedefinition G ops projection F₁ F₂) :
    FieldMeasure F₂ where
  integrate := fun obs =>
    μ.integrate (fun φ => projection.toComplex f.berezinian * obs (f.map φ))

/-- Observable transforms under bosonic field redefinition by pullback:
    O'(φ') = O(f⁻¹(φ')) -/
def observable_bosonic_redef {F₁ F₂ : Type*}
    (O : F₁ → ℂ) (f : BosonicFieldRedefinition F₁ F₂) : F₂ → ℂ :=
  O ∘ f.inverse

/-- Observable transforms under fermionic field redefinition by pullback -/
def observable_fermionic_redef {F₁ F₂ : Type*}
    {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops}
    (O : F₁ → ℂ)
    (f : FermionicFieldRedefinition G ops projection F₁ F₂) : F₂ → ℂ :=
  O ∘ f.inverse

/-- Action evaluated on redefined field returns original value -/
theorem action_redef_eval_bosonic {F₁ F₂ : Type*}
    (S : ActionFunctional F₁) (f : BosonicFieldRedefinition F₁ F₂)
    (φ : F₁) :
    (action_bosonic_redef S f).eval (f.map φ) = S.eval φ := by
  simp [action_bosonic_redef, Function.comp, f.left_inv]

/-- Action evaluated on redefined field returns original value (fermionic) -/
theorem action_redef_eval_fermionic {F₁ F₂ : Type*}
    {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops}
    (S : ActionFunctional F₁)
    (f : FermionicFieldRedefinition G ops projection F₁ F₂)
    (φ : F₁) :
    (action_fermionic_redef S f).eval (f.map φ) = S.eval φ := by
  simp [action_fermionic_redef, Function.comp, f.left_inv]

/- ============= JACOBIAN EVALUATION ============= -/

/-- Evaluate bosonic Jacobian -/
def bosonicJacobianEval {F₁ F₂ : Type*}
    (f : BosonicFieldRedefinition F₁ F₂) (φ : F₁) : ℂ := f.jacobian φ

/-- Evaluate the fermionic Berezinian as a Λ⁰-valued object. -/
def fermionicBerezinianEval {F₁ F₂ : Type*}
    {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops}
    (f : FermionicFieldRedefinition G ops projection F₁ F₂) : EvenSubalgebra G :=
  f.berezinian

/-- Project the Λ⁰-valued fermionic Berezinian to a complex scalar weight.
This is the only place where the formal complex-valued measure interface sees
a scalar. -/
def fermionicBerezinianWeight {F₁ F₂ : Type*}
    {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops}
    (f : FermionicFieldRedefinition G ops projection F₁ F₂) : ℂ :=
  projection.toComplex f.berezinian

/- ============= COMPOSITION OF FIELD REDEFINITIONS ============= -/

/-- Compose two bosonic field redefinitions -/
def composeBosonic {F₁ F₂ F₃ : Type*}
    (f : BosonicFieldRedefinition F₁ F₂)
    (g : BosonicFieldRedefinition F₂ F₃) : BosonicFieldRedefinition F₁ F₃ where
  map := g.map ∘ f.map
  inverse := f.inverse ∘ g.inverse
  left_inv := fun φ => by simp [f.left_inv, g.left_inv]
  right_inv := fun φ' => by simp [f.right_inv, g.right_inv]
  jacobian := fun φ => f.jacobian φ * g.jacobian (f.map φ)

/-- Compose two fermionic field redefinitions -/
def composeFermionic {F₁ F₂ F₃ : Type*}
    {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops}
    (f : FermionicFieldRedefinition G ops projection F₁ F₂)
    (g : FermionicFieldRedefinition G ops projection F₂ F₃) :
    FermionicFieldRedefinition G ops projection F₁ F₃ where
  map := g.map ∘ f.map
  inverse := f.inverse ∘ g.inverse
  left_inv := fun φ => by
    simp only [Function.comp_apply]
    rw [g.left_inv, f.left_inv]
  right_inv := fun φ' => by
    simp only [Function.comp_apply]
    rw [f.right_inv, g.right_inv]
  berezinian := ops.evenMul f.berezinian g.berezinian

/-- Identity bosonic field redefinition -/
def idBosonic (F : Type*) : BosonicFieldRedefinition F F where
  map := id
  inverse := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  jacobian := fun _ => 1

/-- Identity fermionic field redefinition. -/
def idFermionic
    (G : GrassmannAlgebra) (ops : BerezinianFormulaOps G)
    (projection : BerezinianWeightProjection G ops)
    (F : Type*) : FermionicFieldRedefinition G ops projection F F where
  map := id
  inverse := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  berezinian := ops.evenOne

/-- Inverse of bosonic field redefinition -/
noncomputable def inverseBosonic {F₁ F₂ : Type*}
    (f : BosonicFieldRedefinition F₁ F₂) (_h : ∀ φ, f.jacobian φ ≠ 0) :
    BosonicFieldRedefinition F₂ F₁ where
  map := f.inverse
  inverse := f.map
  left_inv := f.right_inv
  right_inv := f.left_inv
  jacobian := fun φ' => (f.jacobian (f.inverse φ'))⁻¹

/-- Inverse of fermionic field redefinition. -/
noncomputable def inverseFermionic {F₁ F₂ : Type*}
    {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops}
    (f : FermionicFieldRedefinition G ops projection F₁ F₂)
    (_h : projection.toComplex f.berezinian ≠ 0) :
    FermionicFieldRedefinition G ops projection F₂ F₁ where
  map := f.inverse
  inverse := f.map
  left_inv := f.right_inv
  right_inv := f.left_inv
  berezinian := ops.evenInv f.berezinian

/- ============= JACOBIAN PROPERTIES ============= -/

/-- Bosonic Jacobian is multiplicative under composition -/
theorem jacobian_composition {F₁ F₂ F₃ : Type*}
    (f : BosonicFieldRedefinition F₁ F₂) (g : BosonicFieldRedefinition F₂ F₃)
    (φ : F₁) :
    bosonicJacobianEval (composeBosonic f g) φ =
    bosonicJacobianEval f φ * bosonicJacobianEval g (f.map φ) := rfl

/-- Fermionic Berezinian is multiplicative -/
theorem fermionic_berezinian_composition {F₁ F₂ F₃ : Type*}
    {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops}
    (f : FermionicFieldRedefinition G ops projection F₁ F₂)
    (g : FermionicFieldRedefinition G ops projection F₂ F₃) :
    fermionicBerezinianWeight (composeFermionic f g) =
    fermionicBerezinianWeight f * fermionicBerezinianWeight g :=
  projection.toComplex_mul f.berezinian g.berezinian

/-- Identity transformation has Jacobian 1 -/
theorem jacobian_identity_bosonic {F : Type*} :
    ∀ φ : F, bosonicJacobianEval (idBosonic F) φ = 1 := fun _ => rfl

theorem jacobian_identity_fermionic
    {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops} {F : Type*} :
    fermionicBerezinianWeight (idFermionic G ops projection F) = 1 :=
  projection.toComplex_one

/-- Inverse transformation has inverse Jacobian -/
theorem jacobian_inverse_bosonic {F₁ F₂ : Type*}
    (f : BosonicFieldRedefinition F₁ F₂) (h : ∀ φ, f.jacobian φ ≠ 0) :
    ∀ φ : F₁,
      bosonicJacobianEval f φ *
        bosonicJacobianEval (inverseBosonic f h) (f.map φ) = 1 := by
  intro φ
  simp only [bosonicJacobianEval, inverseBosonic]
  rw [f.left_inv]
  exact mul_inv_cancel₀ (h φ)

theorem jacobian_inverse_fermionic {F₁ F₂ : Type*}
    {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops}
    (f : FermionicFieldRedefinition G ops projection F₁ F₂)
    (h : projection.toComplex f.berezinian ≠ 0) :
    fermionicBerezinianWeight f *
      fermionicBerezinianWeight (inverseFermionic f h) = 1 := by
  simp [fermionicBerezinianWeight, inverseFermionic, projection.toComplex_inv]
  exact mul_inv_cancel₀ h

end PhysicsLogic.QFT.PathIntegral
