-- ModularPhysics/Core/QFT/PathIntegral/PathIntegrals.lean
-- Path integrals, correlation functions, and generating functionals
--
-- The path integral Z = ∫ Dφ e^{iS[φ]/ℏ} is the central object of QFT.
-- It defines all physical observables through correlation functions:
--   ⟨O⟩ = (1/Z) ∫ Dφ O(φ) e^{iS[φ]/ℏ}
--
-- Key logical content:
-- - Path integral is defined by action + measure
-- - Correlation functions are expectation values
-- - Field redefinition invariance (with Jacobian)
-- - Schwinger-Dyson equations (EOM inside correlators)
import PhysicsLogic.QFT.PathIntegral.FieldRedefinitions
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

namespace PhysicsLogic.QFT.PathIntegral


/- ============= PATH INTEGRAL ============= -/

/-- Path integral data for a bosonic field theory with real-valued action.
    For the fully general complex-action interface, use `ComplexPathIntegralData`. -/
structure PathIntegralData (F : Type*) where
  /-- Action functional S[φ] -/
  action : ActionFunctional F
  /-- Functional measure Dφ -/
  measure : FieldMeasure F

/-- Path-integral data with fully general complex-valued action. -/
structure ComplexPathIntegralData (F : Type*) where
  /-- Complex action functional S[φ] ∈ ℂ -/
  action : ComplexActionFunctional F
  /-- Functional measure Dφ -/
  measure : FieldMeasure F

/-- Canonical inclusion of real-action path-integral data into complex-action data. -/
def PathIntegralData.toComplex {F : Type*} (pid : PathIntegralData F) :
    ComplexPathIntegralData F where
  action := pid.action.toComplex
  measure := pid.measure

/-- The path integral Z = ∫ Dφ e^{iS[φ]/ℏ} (partition function).
    This is defined in terms of the measure's integration functional. -/
noncomputable def pathIntegral {F : Type*} (pid : PathIntegralData F) (ℏ : ActionScale) : ℂ :=
  pid.measure.integrate (fun φ =>
    Complex.exp (Complex.I * (((pid.action.eval φ).value / ℏ.value : ℝ) : ℂ)))

/-- Complex-action path integral Z = ∫ Dφ exp(i S[φ] / ℏ). -/
noncomputable def pathIntegralComplex {F : Type*} (pid : ComplexPathIntegralData F)
    (ℏ : ActionScale) : ℂ :=
  pid.measure.integrate (fun φ =>
    Complex.exp (Complex.I * (pid.action.eval φ / (ℏ.value : ℂ))))

/-- Unnormalized insertion integral
    `∫ Dφ O(φ) e^{iS[φ]/ℏ}`. This is not yet the physical expectation value;
    physical correlators require division by the partition function when that
    normalization is well-defined. -/
noncomputable def expectationValue {F : Type*}
    (pid : PathIntegralData F) (O : F → ℂ) (ℏ : ActionScale) : ℂ :=
  pid.measure.integrate (fun φ =>
    O φ * Complex.exp (Complex.I * (((pid.action.eval φ).value / ℏ.value : ℝ) : ℂ)))

/-- Explicit alias for the unnormalized insertion integral. -/
noncomputable def unnormalizedExpectationValue {F : Type*}
    (pid : PathIntegralData F) (O : F → ℂ) (ℏ : ActionScale) : ℂ :=
  expectationValue pid O ℏ

/-- Normalized expectation value, defined only with an explicit nonzero
partition-function witness. -/
noncomputable def normalizedExpectationValue {F : Type*}
    (pid : PathIntegralData F) (O : F → ℂ) (ℏ : ActionScale)
    (_hZ : pathIntegral pid ℏ ≠ 0) : ℂ :=
  expectationValue pid O ℏ / pathIntegral pid ℏ

/-- Complex-action insertion integral
    `∫ Dφ O(φ) exp(i S[φ]/ℏ)` before partition-function normalization. -/
noncomputable def expectationValueComplex {F : Type*}
    (pid : ComplexPathIntegralData F) (O : F → ℂ) (ℏ : ActionScale) : ℂ :=
  pid.measure.integrate (fun φ =>
    O φ * Complex.exp (Complex.I * (pid.action.eval φ / (ℏ.value : ℂ))))

/-- Normalized complex-action expectation value with an explicit nonzero
partition-function witness. -/
noncomputable def normalizedExpectationValueComplex {F : Type*}
    (pid : ComplexPathIntegralData F) (O : F → ℂ) (ℏ : ActionScale)
    (_hZ : pathIntegralComplex pid ℏ ≠ 0) : ℂ :=
  expectationValueComplex pid O ℏ / pathIntegralComplex pid ℏ

/-- Euclidean path integral Z_E = ∫ Dφ e^{-S_E[φ]}
    (better convergence due to damping instead of oscillation). -/
noncomputable def euclideanPathIntegral {F : Type*}
    (S_E : EuclideanAction F) (μ : FieldMeasure F) : ℂ :=
  μ.integrate (fun φ => Complex.exp (-(↑(S_E.eval φ) : ℂ)))

/- ============= CORRELATION FUNCTIONS ============= -/

/-- n-point correlation function data.
    In a field theory on spacetime M with field space F:
    ⟨φ(x₁)...φ(xₙ)⟩ = (1/Z) ∫ Dφ φ(x₁)...φ(xₙ) e^{iS[φ]/ℏ}

    Correlation functions are the primary observable quantities in QFT. -/
structure CorrelationFunctionData (F : Type*) (M : Type*) where
  /-- Path integral data -/
  pid : PathIntegralData F
  /-- Field evaluation map: extract value at a spacetime point -/
  field_eval : F → M → ℂ

/-- n-point correlation function -/
noncomputable def unnormalizedCorrelationFunction {F M : Type*}
    (cfd : CorrelationFunctionData F M)
    (n : ℕ) (points : Fin n → M) (ℏ : ActionScale) : ℂ :=
  expectationValue cfd.pid
    (fun φ => ∏ i : Fin n, cfd.field_eval φ (points i)) ℏ

/-- Normalized n-point correlation function with an explicit nonzero
partition-function witness. -/
noncomputable def correlationFunction {F M : Type*}
    (cfd : CorrelationFunctionData F M)
    (n : ℕ) (points : Fin n → M) (ℏ : ActionScale)
    (hZ : pathIntegral cfd.pid ℏ ≠ 0) : ℂ :=
  normalizedExpectationValue cfd.pid
    (fun φ => ∏ i : Fin n, cfd.field_eval φ (points i)) ℏ hZ

/- ============= GENERATING FUNCTIONALS ============= -/

/-- Generating functional Z[J] = ∫ Dφ e^{iS[φ] + i∫J·φ}.
    Derivatives with respect to J give correlation functions:
    ⟨φ(x₁)...φ(xₙ)⟩ = (-i)ⁿ (δⁿ/δJ(x₁)...δJ(xₙ)) Z[J] |_{J=0} / Z[0]

    This is the fundamental tool for extracting correlation functions. -/
structure GeneratingFunctionalData (F : Type*) (M : Type*) where
  /-- Path integral data -/
  pid : PathIntegralData F
  /-- Source-field coupling: J · φ = ∫ d^dx J(x)φ(x) -/
  source_coupling : (M → ℂ) → F → ℂ

/-- Connected generating functional W[J] = -iℏ log Z[J].
    Generates connected correlation functions:
    ⟨φ(x₁)...φ(xₙ)⟩_connected = (-i)ⁿ⁻¹ (δⁿ/δJ(x₁)...δJ(xₙ)) W[J] |_{J=0}

    Disconnected diagrams are automatically removed. -/
noncomputable def connectedGenerating {F M : Type*}
    (gfd : GeneratingFunctionalData F M)
    (J : M → ℂ) (ℏ : ActionScale) : ℂ :=
  -Complex.I * (ℏ.value : ℂ) * Complex.log (
    gfd.pid.measure.integrate
      (fun φ =>
        Complex.exp
          (Complex.I * (((gfd.pid.action.eval φ).value / ℏ.value : ℝ) : ℂ) +
            gfd.source_coupling J φ)))

/-- Effective action Γ[φ_cl] (Legendre transform of W[J]).
    Generates one-particle-irreducible (1PI) correlation functions.

    Γ[φ_cl] = W[J] - ∫ J · φ_cl  where  φ_cl = δW/δJ

    Physical significance:
    - δΓ/δφ_cl = 0 gives exact (quantum-corrected) equations of motion
    - Γ = S_classical at tree level, with loop corrections added perturbatively -/
structure EffectiveActionData (F : Type*) where
  /-- The effective action functional -/
  effective_action : ComplexActionFunctional F
  /-- The classical action it's derived from -/
  classical_action : ActionFunctional F
  /-- At tree level, Γ reduces to the classical action -/
  classical_limit : ∀ (φ : F),
    effective_action.eval φ = ((classical_action.eval φ).value : ℂ)

/- ============= FIELD REDEFINITION INVARIANCE ============= -/

/-- Path integral under a bosonic field redefinition with unit Jacobian.

The transformed measure already contains the Jacobian weight. Therefore a
literal equality with the original integral follows only after assuming the
weight is identically one (or after adding a separate compensation/anomaly
argument elsewhere). -/
theorem path_integral_bosonic_redef {F₁ F₂ : Type*}
    (pid : PathIntegralData F₁)
    (f : BosonicFieldRedefinition F₁ F₂)
    (ℏ : ActionScale)
    (h_jacobian : ∀ φ, f.jacobian φ = 1) :
    pathIntegral pid ℏ =
      pathIntegral ⟨action_bosonic_redef pid.action f,
                    measure_bosonic_redef pid.measure f⟩ ℏ := by
  unfold pathIntegral measure_bosonic_redef action_bosonic_redef
  refine congrArg pid.measure.integrate ?_
  funext φ
  simp [Function.comp, f.left_inv, h_jacobian φ]

/- ============= SCHWINGER-DYSON EQUATIONS ============= -/

/-- Schwinger-Dyson equations: the equations of motion hold inside correlators.

    ⟨(δS/δφ(x)) O[φ]⟩ = -iℏ ⟨δO/δφ(x)⟩

    This is a THEOREM derivable from the path integral by integration by parts.
    It is the quantum analog of the classical equations of motion:
    - Classically: δS/δφ = 0
    - Quantum: δS/δφ = 0 on average, with corrections from quantum fluctuations -/
structure SchwingerDysonData (F : Type*) where
  /-- Path integral data -/
  pid : PathIntegralData F
  /-- Functional derivative of the action -/
  action_variation : F → F → ActionScale
  /-- Functional derivative of an observable -/
  observable_variation : (F → ℂ) → F → (F → ℂ)
  /-- Schwinger-Dyson equation holds -/
  schwinger_dyson : ∀ (O : F → ℂ) (φ₀ : F) (ℏ : ActionScale),
    expectationValue pid (fun φ => ((action_variation φ φ₀).value : ℂ) * O φ) ℏ =
    -Complex.I * (ℏ.value : ℂ) * expectationValue pid (observable_variation O φ₀) ℏ

end PhysicsLogic.QFT.PathIntegral
