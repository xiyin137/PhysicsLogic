-- ModularPhysics/Core/QFT/PathIntegral/ActionAndMeasure.lean
-- Action functionals and path integral measures
--
-- The path integral Z = ∫ Dφ e^{iS[φ]/ℏ} has two ingredients:
-- 1. The action functional S[φ] (in general ℂ-valued; often ℝ-valued in Euclidean setups)
-- 2. The measure Dφ (formal integration over field space)
--
-- Together they define correlation functions ⟨O⟩ = (1/Z) ∫ Dφ O(φ) e^{iS[φ]/ℏ}
import PhysicsLogic.QFT.PathIntegral.FieldConfigurations
import PhysicsLogic.QFT.PathIntegral.Supergeometry
import PhysicsLogic.Units
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace PhysicsLogic.QFT.PathIntegral

open MeasureTheory
open PhysicsLogic.PaperLogic


/- ============= ACTION FUNCTIONAL ============= -/

/-- Real-action interface `S[φ]` on field configurations.

    This is the purely bosonic, or already body-projected, action interface.
    The codomain is `ActionScale` rather than raw `ℝ` to keep unit semantics
    explicit in path-integral formulas. Theories with fermionic field variables
    should use `GradedActionFunctional`, whose action is valued in the even
    sector of a Grassmann algebra before any projection to `ℂ`. -/
structure ActionFunctional (F : Type*) where
  /-- Evaluation: `S[φ]`. -/
  eval : F → ActionScale

/-- Backwards-compatible name for the bosonic action interface. -/
abbrev PurelyBosonicActionFunctional (F : Type*) := ActionFunctional F

/-- Grassmann-even action functional for theories with fermionic variables.

    In a path integral with fermionic fields the bare action is not naturally a
    scalar complex number. It is an even element of the Grassmann algebra. A
    complex action only appears after choosing an explicit body/augmentation
    projection. -/
structure GradedActionFunctional (G : GrassmannAlgebra) (F : Type*) where
  /-- Evaluation: `S[φ] ∈ Λ⁰`. -/
  eval : F → EvenSubalgebra G

/-- Complex-valued action functional.

    This interface captures the fully general path-integral setting, where the
    action may be complex (for instance in Lorentzian or complexified contours). -/
structure ComplexActionFunctional (F : Type*) where
  /-- Evaluation: S[φ] ∈ ℂ -/
  eval : F → ComplexActionValue

/-- Every real-valued action can be viewed canonically as a complex-valued action. -/
def ActionFunctional.toComplex {F : Type*} (S : ActionFunctional F) :
    ComplexActionFunctional F where
  eval φ := (S.eval φ : ℂ)

namespace GradedActionFunctional

/-- Project a Grassmann-even action to a complex-valued action using an
    explicitly supplied body/augmentation map. -/
noncomputable def toComplex {G : GrassmannAlgebra} {F : Type*}
    {ops : BerezinianFormulaOps G}
    (projection : BerezinianWeightProjection G ops)
    (S : GradedActionFunctional G F) : ComplexActionFunctional F where
  eval φ := projection.toComplex (S.eval φ)

/-- Two-configuration Grassmann-even action witness.

This is a small regression target for the fermionic-action boundary: even for a
minimal two-configuration theory, the action of a fermionic or mixed theory is
`Λ⁰`-valued before any projection to complex numbers. -/
def twoPointEvenWitness (G : GrassmannAlgebra) :
    GradedActionFunctional G (Fin 2) where
  eval i := if i = 0 then EvenSubalgebra.zero G else EvenSubalgebra.one G

theorem twoPointEvenWitness_eval_zero (G : GrassmannAlgebra) :
    (twoPointEvenWitness G).eval 0 = EvenSubalgebra.zero G := by
  simp [twoPointEvenWitness]

theorem twoPointEvenWitness_eval_one (G : GrassmannAlgebra) :
    (twoPointEvenWitness G).eval 1 = EvenSubalgebra.one G := by
  simp [twoPointEvenWitness]

theorem twoPointEvenWitness_nonconstant {G : GrassmannAlgebra}
    (h_nontrivial : EvenSubalgebra.zero G ≠ EvenSubalgebra.one G) :
    (twoPointEvenWitness G).eval 0 ≠ (twoPointEvenWitness G).eval 1 := by
  simpa [twoPointEvenWitness_eval_zero, twoPointEvenWitness_eval_one]
    using h_nontrivial

end GradedActionFunctional

/-- Two-configuration bosonic action witness with distinct action values.
This gives the audit suite a nonconstant `ActionFunctional` target rather than
only arbitrary variables supplied by tests. -/
def twoPointBosonicAction : ActionFunctional (Fin 2) where
  eval i := if i = 0 then (0 : ActionScale) else (1 : ActionScale)

theorem twoPointBosonicAction_eval_zero :
    twoPointBosonicAction.eval 0 = (0 : ActionScale) := by
  simp [twoPointBosonicAction]

theorem twoPointBosonicAction_eval_one :
    twoPointBosonicAction.eval 1 = (1 : ActionScale) := by
  simp [twoPointBosonicAction]

theorem twoPointBosonicAction_nonconstant :
    twoPointBosonicAction.eval 0 ≠ twoPointBosonicAction.eval 1 := by
  intro h
  have h_value := congrArg Units.Dimful.value h
  simp [twoPointBosonicAction_eval_zero, twoPointBosonicAction_eval_one] at h_value

/-- Audit witness for a fermionic or mixed theory's action boundary.

The faithful action remains `GradedActionFunctional`, hence `Λ⁰`-valued.
`projectedAction` is explicitly derived through the chosen body/augmentation
projection.  Downstream consumers can demand this record when they need to show
that a complex-valued action did not bypass the Grassmann-even layer. -/
structure FermionicActionBoundaryAudit
    (G : GrassmannAlgebra) (ops : BerezinianFormulaOps G)
    (projection : BerezinianWeightProjection G ops) (F : Type*) where
  action : GradedActionFunctional G F
  projectedAction : ComplexActionFunctional F
  projectedAction_eq : projectedAction = action.toComplex projection
  support : SupportId

namespace FermionicActionBoundaryAudit

theorem action_values_even
    {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops} {F : Type*}
    (audit : FermionicActionBoundaryAudit G ops projection F) (φ : F) :
    ∃ value : EvenSubalgebra G, audit.action.eval φ = value :=
  ⟨audit.action.eval φ, rfl⟩

theorem projected_eval_eq
    {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops} {F : Type*}
    (audit : FermionicActionBoundaryAudit G ops projection F) (φ : F) :
    audit.projectedAction.eval φ = projection.toComplex (audit.action.eval φ) := by
  rw [audit.projectedAction_eq]
  rfl

end FermionicActionBoundaryAudit

/-- Grassmann-even observable insertion. Fermionic correlators are obtained by
    inserting even composites, not by silently coercing Grassmann expressions to
    complex numbers. -/
structure GradedObservable (G : GrassmannAlgebra) (F : Type*) where
  /-- Observable evaluation in `Λ⁰`. -/
  eval : F → EvenSubalgebra G

/-- An action functional is local if it can be written as the integral of a
    Lagrangian density: S[φ] = ∫ d^d x L(φ, ∂φ, ..., x).
    Locality is a fundamental principle of relativistic QFT. -/
structure LocalAction (F : Type*) extends ActionFunctional F where
  /-- The Lagrangian density as a functional -/
  lagrangian_density : F → ActionScale
  /-- The action is the integral of the Lagrangian density -/
  action_from_lagrangian : ∀ (φ : F), eval φ = lagrangian_density φ

/-- Local Grassmann-even action for a theory with fermionic variables. -/
structure GradedLocalAction (G : GrassmannAlgebra) (F : Type*)
    extends GradedActionFunctional G F where
  /-- The Grassmann-even local functional after regularized spacetime
      integration has been represented at this abstraction level. -/
  lagrangian_density : F → EvenSubalgebra G
  /-- The action is represented by that even local functional. -/
  action_from_lagrangian : ∀ (φ : F), eval φ = lagrangian_density φ

/-- Euclidean action S_E (obtained by Wick rotation t → -iτ).
    The Euclidean action is bounded below, ensuring convergence of the
    path integral weight e^{-S_E[φ]}. -/
structure EuclideanAction (F : Type*) extends ActionFunctional F where
  /-- Euclidean action is bounded below: S_E[φ] ≥ c for some constant c -/
  bounded_below : ∃ (c : ActionScale), ∀ φ : F, eval φ ≥ c

/-- View a Euclidean action as a complex-valued action by scalar embedding. -/
def EuclideanAction.toComplex {F : Type*} (S : EuclideanAction F) :
    ComplexActionFunctional F :=
  ActionFunctional.toComplex S.toActionFunctional

/-- Wick rotation data: relates Minkowski and Euclidean actions.
    The Wick rotation t → -iτ transforms:
    - S_M[φ] → iS_E[φ] (Minkowski to Euclidean)
    - e^{iS_M/ℏ} → e^{-S_E/ℏ} (oscillatory → damped) -/
structure WickRotationData (F : Type*) where
  /-- Minkowski (Lorentzian) action, generally complex-valued in path-integral form. -/
  minkowski_action : ComplexActionFunctional F
  /-- Euclidean action -/
  euclidean_action : EuclideanAction F
  /-- Wick rotation relation: S_M = i·S_E on the appropriate analytic continuation. -/
  wick_relation : ∀ (φ : F),
    minkowski_action.eval φ = Complex.I * (euclidean_action.eval φ : ℂ)

/- ============= MEASURE ON FIELD SPACE ============= -/

/-- Formal measure Dφ on field space.

    The path integral measure is a fundamental but formally ill-defined concept.
    Different classes of theories admit different rigorous constructions:
    - Free theories: Gaussian measure (rigorous via Minlos/Bochner-Minlos)
    - Lattice theories: finite-dimensional product of Lebesgue measures
    - Interacting theories: typically defined as limit of regularized measures

    For Core, we capture the defining property: a measure assigns a complex number
    (the integral) to each observable functional O : F → ℂ. -/
structure FieldMeasure (F : Type*) where
  /-- Integration functional: ∫ Dφ f(φ) -/
  integrate : (F → ℂ) → ℂ

/-- Measure-theoretic field measure.

This is the preferred interface for regularized or otherwise rigorous path
integrals: the integration functional is explicitly identified with a Mathlib
Bochner integral against a measure on field configuration space. The older
`FieldMeasure` is retained as a lightweight formal interface for contexts where
the measure construction is only imported as physics/analysis support. -/
structure MeasureTheoreticFieldMeasure (F : Type*) where
  measurableSpace : MeasurableSpace F
  measure : @Measure F measurableSpace
  integralFunctional : (F → ℂ) → ℂ
  integral_eq_measure_integral :
    ∀ insertion,
      integralFunctional insertion =
        letI : MeasurableSpace F := measurableSpace
        ∫ φ, insertion φ ∂measure

/-- Forget the Mathlib measure while keeping the same integration functional.
Use this only at interfaces that have not yet been upgraded to the rigorous
measure-theoretic path-integral API. -/
def MeasureTheoreticFieldMeasure.toFieldMeasure {F : Type*}
    (μ : MeasureTheoreticFieldMeasure F) : FieldMeasure F where
  integrate := μ.integralFunctional

/-- Fermionic measure: uses Berezin integration.
    Key property: sign change under exchange of fermionic variables.
    ∫ Dψ Dχ F[ψ,χ] = -∫ Dχ Dψ F[ψ,χ]

    This antisymmetry is the mathematical origin of the Pauli exclusion principle:
    exchanging two identical fermions flips the sign of the amplitude. -/
structure FermionicMeasure (F : Type*) (G : GrassmannAlgebra) where
  /-- Underlying integration functional -/
  integrate : (F → ℂ) → ℂ
  /-- Berezin integration structure -/
  berezin : BerezinIntegral G

/-- Path-integral data for a theory whose action and insertions are
    Grassmann-even before projection.

    The regularized fermionic measure still integrates complex-valued
    functions, so this record makes the projection boundary explicit:
    `evenIntegrand` is the faithful `Λ⁰` object, while `projectedIntegrand` is
    what the current measure interface consumes. -/
structure GradedPathIntegralData
    (G : GrassmannAlgebra) (ops : BerezinianFormulaOps G)
    (projection : BerezinianWeightProjection G ops) (F : Type*) where
  /-- Grassmann-even bare action. -/
  action : GradedActionFunctional G F
  /-- Fermionic/Berezin integration data. -/
  measure : FermionicMeasure F G
  /-- Observable labels available in this regularized theory. -/
  observables : Type*
  /-- Grassmann-even observable insertion associated to each label. -/
  observable : observables → GradedObservable G F
  /-- Grassmann-even exponential or Boltzmann/Feynman weight associated to the
      action. The exponential map in the Grassmann algebra is theory-specific,
      so the weight is carried as data rather than faked by a complex
      exponential. -/
  actionWeight : F → EvenSubalgebra G

namespace GradedPathIntegralData

/-- The faithful Grassmann-even integrand before any body projection. -/
def evenIntegrand {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops} {F : Type*}
    (data : GradedPathIntegralData G ops projection F)
    (O : data.observables) (φ : F) : EvenSubalgebra G :=
  ops.evenMul ((data.observable O).eval φ) (data.actionWeight φ)

/-- The projected complex integrand consumed by the present measure interface. -/
noncomputable def projectedIntegrand {G : GrassmannAlgebra} {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops} {F : Type*}
    (data : GradedPathIntegralData G ops projection F)
    (O : data.observables) : F → ℂ :=
  fun φ => projection.toComplex (data.evenIntegrand O φ)

/-- Projected correlation functional for a Grassmann-even observable. -/
noncomputable def projectedCorrelation {G : GrassmannAlgebra}
    {ops : BerezinianFormulaOps G}
    {projection : BerezinianWeightProjection G ops} {F : Type*}
    (data : GradedPathIntegralData G ops projection F)
    (O : data.observables) : ℂ :=
  data.measure.integrate (data.projectedIntegrand O)

end GradedPathIntegralData

/-- Gaussian measure: the rigorous measure for free field theories.
    The Gaussian measure μ_C with covariance C satisfies:
    ∫ exp(iφ(f)) dμ_C(φ) = exp(-½⟨f, Cf⟩)

    This is the starting point for perturbative QFT: the free theory
    is exactly solvable, and interactions are treated as perturbations. -/
structure GaussianMeasure (F : Type*) extends FieldMeasure F where
  /-- The covariance (two-point function of the free theory) -/
  covariance : F → F → ℝ
  /-- Covariance is symmetric: C(f,g) = C(g,f) -/
  covariance_symmetric : ∀ (f g : F), covariance f g = covariance g f
  /-- Covariance is positive: C(f,f) ≥ 0 -/
  covariance_positive : ∀ (f : F), covariance f f ≥ 0

end PhysicsLogic.QFT.PathIntegral
