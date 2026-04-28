import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false
open scoped BigOperators

/-- Sigma-model background fields used by the worldsheet description of string propagation. -/
structure SigmaModelBackground (Target : Type*) where
  metric : Target → Target → ℝ
  bField : Target → Target → ℝ
  dilaton : Target → ℝ
  metricSymm : ∀ x y : Target, metric x y = metric y x
  bFieldAntiSymm : ∀ x y : Target, bField x y = -bField y x

/-- Beta-function data for background couplings in the sigma-model description. -/
structure SigmaModelBetaData (Target : Type*) where
  betaMetric : Target → Target → ℝ
  betaBField : Target → Target → ℝ
  betaDilaton : Target → ℝ

/-- Weyl invariance condition: all beta-function components vanish. -/
def WeylInvariantBackground {Target : Type*} (β : SigmaModelBetaData Target) : Prop :=
  (∀ x y : Target, β.betaMetric x y = 0) ∧
  (∀ x y : Target, β.betaBField x y = 0) ∧
  (∀ x : Target, β.betaDilaton x = 0)

/-- Spacetime effective-equation data for massless background fields. -/
structure SpacetimeEffectiveEOMData (Target : Type*) where
  einsteinLike : Target → Target → ℝ
  bFieldLike : Target → Target → ℝ
  dilatonLike : Target → ℝ

/-- Interface relation between worldsheet Weyl conditions and spacetime EOM constraints. -/
def WeylToSpacetimeEOM {Target : Type*}
    (β : SigmaModelBetaData Target) (eom : SpacetimeEffectiveEOMData Target) : Prop :=
  WeylInvariantBackground β →
    (∀ x y : Target, eom.einsteinLike x y = 0) ∧
    (∀ x y : Target, eom.bFieldLike x y = 0) ∧
    (∀ x : Target, eom.dilatonLike x = 0)

/-- Componentwise identification of worldsheet beta functions with spacetime
effective-equation residuals.  This is the reusable theorem boundary replacing
the old source-claim discharge: once the displayed equations are identified,
Weyl invariance entails the spacetime equations by ordinary rewriting. -/
structure BetaEOMIdentification {Target : Type*}
    (β : SigmaModelBetaData Target) (eom : SpacetimeEffectiveEOMData Target) where
  einstein_eq_betaMetric : ∀ x y : Target, eom.einsteinLike x y = β.betaMetric x y
  bField_eq_betaBField : ∀ x y : Target, eom.bFieldLike x y = β.betaBField x y
  dilaton_eq_betaDilaton : ∀ x : Target, eom.dilatonLike x = β.betaDilaton x

/-- If the spacetime residuals are identified componentwise with the worldsheet
beta functions, vanishing beta functions derive the spacetime equations. -/
theorem betaEOMIdentification_weylToSpacetimeEOM {Target : Type*}
    {β : SigmaModelBetaData Target} {eom : SpacetimeEffectiveEOMData Target}
    (identification : BetaEOMIdentification β eom) :
    WeylToSpacetimeEOM β eom := by
  intro h_weyl
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [identification.einstein_eq_betaMetric x y, h_weyl.1 x y]
  · intro x y
    rw [identification.bField_eq_betaBField x y, h_weyl.2.1 x y]
  · intro x
    rw [identification.dilaton_eq_betaDilaton x, h_weyl.2.2 x]

/-- c=1 background interface: the would-be tachyon mode satisfies a massless relation. -/
def COneTachyonMassless (k0 k1 : ℝ) : Prop :=
  k0 * k0 = k1 * k1

/-- Lightlike momentum condition for the `c=1` asymptotic scalar mode in the
two-dimensional conventions used by this interface. -/
def COneLightlikeMomentum (k0 k1 : ℝ) : Prop :=
  k0 = k1 ∨ k0 = -k1

/-- The mass-shell residual for the `c=1` asymptotic scalar mode. -/
def cOneMassShellResidual (k0 k1 : ℝ) : ℝ :=
  k0 * k0 - k1 * k1

/-- A lightlike `c=1` momentum derives the massless relation rather than
importing it as a source claim. -/
theorem cOneTachyonMassless_of_lightlike
    {k0 k1 : ℝ} (h_lightlike : COneLightlikeMomentum k0 k1) :
    COneTachyonMassless k0 k1 := by
  cases h_lightlike with
  | inl h_eq =>
      simp [COneTachyonMassless, h_eq]
  | inr h_neg =>
    change k0 * k0 = k1 * k1
    rw [h_neg]
    ring

/-- The same lightlike condition cancels the displayed mass-shell residual. -/
theorem cOneMassShellResidual_eq_zero_of_lightlike
    {k0 k1 : ℝ} (h_lightlike : COneLightlikeMomentum k0 k1) :
    cOneMassShellResidual k0 k1 = 0 := by
  have h_massless := cOneTachyonMassless_of_lightlike h_lightlike
  change k0 * k0 - k1 * k1 = 0
  exact sub_eq_zero.mpr h_massless

/-- Section-03 canonical interface bundling sigma-model backgrounds, beta-system,
and effective equations of motion data. -/
structure BackgroundBetaSystem (Target : Type*) where
  background : SigmaModelBackground Target
  beta : SigmaModelBetaData Target
  effectiveEom : SpacetimeEffectiveEOMData Target

/-- Section-03 canonical consistency relation:
vanishing worldsheet betas imply spacetime effective equations. -/
def BackgroundBetaSystemConsistency {Target : Type*}
    (system : BackgroundBetaSystem Target) : Prop :=
  WeylToSpacetimeEOM system.beta system.effectiveEom

/-- Background-system consistency derived from a componentwise beta/EOM
identification. -/
theorem backgroundBetaSystemConsistency_from_identification {Target : Type*}
    (system : BackgroundBetaSystem Target)
    (identification :
      BetaEOMIdentification system.beta system.effectiveEom) :
    BackgroundBetaSystemConsistency system :=
  betaEOMIdentification_weylToSpacetimeEOM identification

/-- Zero beta-functions for a displayed background. -/
def zeroSigmaModelBetaData (Target : Type*) : SigmaModelBetaData Target :=
  { betaMetric := fun _ _ => 0
    betaBField := fun _ _ => 0
    betaDilaton := fun _ => 0 }

/-- Zero spacetime residuals matching zero worldsheet beta functions. -/
def zeroSpacetimeEffectiveEOMData (Target : Type*) : SpacetimeEffectiveEOMData Target :=
  { einsteinLike := fun _ _ => 0
    bFieldLike := fun _ _ => 0
    dilatonLike := fun _ => 0 }

/-- The zero beta-data background is Weyl-invariant componentwise. -/
theorem zeroSigmaModelBetaData_weylInvariant (Target : Type*) :
    WeylInvariantBackground (zeroSigmaModelBetaData Target) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _
    rfl
  · intro _ _
    rfl
  · intro _
    rfl

/-- Zero residuals are componentwise identified with zero beta functions. -/
def zeroBetaEOMIdentification (Target : Type*) :
    BetaEOMIdentification
      (zeroSigmaModelBetaData Target)
      (zeroSpacetimeEffectiveEOMData Target) where
  einstein_eq_betaMetric := by intro _ _; rfl
  bField_eq_betaBField := by intro _ _; rfl
  dilaton_eq_betaDilaton := by intro _; rfl

/-- Euclidean coordinate metric on the finite coordinate target `Fin n -> ℝ`. -/
noncomputable def euclideanCoordinateMetric (n : ℕ)
    (v w : Fin n → ℝ) : ℝ :=
  ∑ i, v i * w i

/-- The displayed finite-coordinate Euclidean metric is symmetric. -/
theorem euclideanCoordinateMetric_symm (n : ℕ) (v w : Fin n → ℝ) :
    euclideanCoordinateMetric n v w = euclideanCoordinateMetric n w v := by
  change (∑ i, v i * w i) = ∑ i, w i * v i
  exact Finset.sum_congr rfl (by
    intro i _hi
    exact mul_comm (v i) (w i))

/-- Flat finite-coordinate background with zero `B`-field and constant dilaton. -/
noncomputable def flatCoordinateBackground (n : ℕ) :
    SigmaModelBackground (Fin n → ℝ) :=
  { metric := euclideanCoordinateMetric n
    bField := fun _ _ => 0
    dilaton := fun _ => 0
    metricSymm := euclideanCoordinateMetric_symm n
    bFieldAntiSymm := by intro _ _; simp }

/-- The flat finite-coordinate background with zero beta functions and zero
spacetime residuals. -/
noncomputable def flatCoordinateBackgroundBetaSystem (n : ℕ) :
    BackgroundBetaSystem (Fin n → ℝ) :=
  { background := flatCoordinateBackground n
    beta := zeroSigmaModelBetaData (Fin n → ℝ)
    effectiveEom := zeroSpacetimeEffectiveEOMData (Fin n → ℝ) }

/-- The flat finite-coordinate zero-beta system satisfies the beta-to-EOM
consistency relation by componentwise identification, not by source discharge. -/
theorem flatCoordinateBackgroundBetaSystem_consistency (n : ℕ) :
    BackgroundBetaSystemConsistency (flatCoordinateBackgroundBetaSystem n) :=
  backgroundBetaSystemConsistency_from_identification
    (flatCoordinateBackgroundBetaSystem n)
    (zeroBetaEOMIdentification (Fin n → ℝ))

end PhysicsLogic.StringTheory
