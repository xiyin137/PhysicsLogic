import PhysicsLogic.QFT.Wightman.WightmanFunctions
import PhysicsLogic.SpaceTime.Causality
import PhysicsLogic.SpaceTime.Metrics
import PhysicsLogic.SpaceTime.Minkowski
import PhysicsLogic.Units

namespace PhysicsLogic.QFT.Wightman

open SpaceTime Quantum

/-- Momentum lies in forward lightcone: p⁰ ≥ 0 and p² = (p⁰)² - |p⃗|² ≥ 0 -/
structure inForwardLightcone {d : ℕ} [NeZero d] (p : Fin d → ℝ) : Prop where
  energy_nonnegative : p 0 ≥ 0
  minkowski_norm_nonnegative :
    (p 0)^2 ≥ ∑ i : Fin d, if i = 0 then 0 else (p i)^2

/-- Momentum is on mass shell: (p⁰)² - |p⃗|² = m² -/
structure onMassShell {d : ℕ} [NeZero d] (p : Fin d → ℝ)
    (m : InvariantMass) : Prop where
  mass_shell_eq :
    (p 0)^2 - (∑ i : Fin d, if i = 0 then 0 else (p i)^2) =
      m.value ^ (2 : ℕ)

/-- On-shell condition: a momentum p is on shell for mass m if E² - |p⃗|² = m².
    This is a DEFINITION of what "on-shell" means, not a claim about all momenta. -/
structure isOnShell {d : ℕ} [NeZero d] (p : Fin d → ℝ)
    (m : InvariantMass) : Prop where
  mass_shell : onMassShell p m
  energy_nonnegative : p 0 ≥ 0

/-- Two regions are spacelike separated: for all x in R₁, y in R₂, (x-y)² < 0 (spacelike) -/
structure spacelikeSeparated {d : ℕ} [NeZero d] (R₁ R₂ : Set (Fin d → ℝ)) :
    Prop where
  separation_sq_negative :
    ∀ x ∈ R₁, ∀ y ∈ R₂,
      (x 0 - y 0)^2 < ∑ i : Fin d, if i = 0 then 0 else (x i - y i)^2

/-- Structure for test function support operations -/
structure TestFunctionSupportOps (d : ℕ) where
  /-- Test function support is contained in a region -/
  testFunctionSupport : SchwartzFunction d → Set (Fin d → ℝ)
  /-- The support operation is compatible with the nonzero locus of the test function. -/
  support_contains_nonzero : ∀ (f : SchwartzFunction d) (x : Fin d → ℝ),
    f.eval x ≠ 0 → x ∈ testFunctionSupport f

/-- Shared dimension-generic Poincaré transformation alias. -/
abbrev PoincareTransformGen := SpaceTime.PoincareTransformGen

/-- Shared proper-orthochronous Lorentz marker alias. -/
abbrev RestrictedLorentzTransformGen := SpaceTime.RestrictedLorentzTransformGen

/-- Transformations of Schwartz test functions induced by spacetime symmetries.
The output is again a Mathlib-backed `SchwartzFunction`; the pointwise formula
records the pullback representative used by covariance statements. -/
structure TestFunctionTransformOps (d : ℕ) [NeZero d] where
  /-- Pull back a test function along the affine Poincare action. -/
  poincarePullback :
    LorentzTransformGen d → (Fin d → ℝ) → SchwartzFunction d → SchwartzFunction d
  /-- Pointwise pullback formula for the chosen representative. -/
  poincarePullback_eval : ∀ (Lambda : LorentzTransformGen d)
    (a : Fin d → ℝ) (f : SchwartzFunction d) (x : Fin d → ℝ),
    (poincarePullback Lambda a f).eval x =
      f.eval (fun μ => ∑ ν, Lambda.matrix μ ν * x ν + a μ)

/-- Distribution-level W1 covariance.  This is the preferred Wightman
covariance interface because Wightman objects are tempered distributions, not
ordinary point-valued functions. -/
structure SmearedRelativisticCovariance
    (H : Type _) [QuantumStateSpace H] (d : ℕ) [NeZero d]
    (wft : WightmanFunctionTheory H d)
    (transformOps : TestFunctionTransformOps d) where
  /-- Wightman distributions are invariant under Poincare pullback of every
  Schwartz test-function argument. -/
  relativistic_covariance : ∀ (phi : FieldDistribution H d)
    (Lambda : LorentzTransformGen d) (a : Fin d → ℝ),
    ∀ (n : ℕ) (testFunctions : Fin n → SchwartzFunction d),
      wft.wightmanFunctional phi n
        (fun i => transformOps.poincarePullback Lambda a (testFunctions i)) =
      wft.wightmanFunctional phi n testFunctions

/-- Wightman Axiom W1: Relativistic covariance (Poincaré invariance).
    The Wightman functions are Poincaré invariant:
    W_n(Λx₁+a,...,Λxₙ+a) = W_n(x₁,...,xₙ)

    The existence of the unitary representation U(Λ,a) implementing this symmetry
    is part of the vacuum axiom (W4), which provides a specific Poincaré representation.
    Here we state the consequence for Wightman functions directly. -/
structure RelativisticCovariance (H : Type _) [QuantumStateSpace H] (d : ℕ) [NeZero d]
    (wft : WightmanFunctionTheory H d) where
  /-- Wightman functions are Poincaré invariant -/
  relativistic_covariance : ∀ (phi : FieldDistribution H d)
    (Lambda : LorentzTransformGen d) (a : Fin d → ℝ),
    ∀ (n : ℕ) (points : Fin n → (Fin d → ℝ)),
      wft.pointwiseBoundaryValue phi n (fun i μ => ∑ ν, Lambda.matrix μ ν * points i ν + a μ) =
      wft.pointwiseBoundaryValue phi n points

/-- Covariance phrased on bundled Poincaré elements `(Λ,a)`. -/
theorem RelativisticCovariance.poincare_covariance
    {H : Type _} [QuantumStateSpace H] {d : ℕ} [NeZero d]
    {wft : WightmanFunctionTheory H d}
    (h_cov : RelativisticCovariance H d wft)
    (phi : FieldDistribution H d)
    (g : PoincareTransformGen d)
    (n : ℕ)
    (points : Fin n → (Fin d → ℝ)) :
    wft.pointwiseBoundaryValue phi n (fun i => g.apply (points i)) =
    wft.pointwiseBoundaryValue phi n points := by
  have h_cov_raw :
      wft.pointwiseBoundaryValue phi n
        (fun i μ => ∑ ν, g.lorentz.matrix μ ν * points i ν + g.translation μ) =
      wft.pointwiseBoundaryValue phi n points :=
    h_cov.relativistic_covariance phi g.lorentz g.translation n points
  have h_rewrite :
      wft.pointwiseBoundaryValue phi n (fun i => g.apply (points i)) =
      wft.pointwiseBoundaryValue phi n
        (fun i μ => ∑ ν, g.lorentz.matrix μ ν * points i ν + g.translation μ) := by
    rfl
  exact h_rewrite.trans h_cov_raw

/-- Translation covariance (Lorentz part set to identity):
`W_n(x_i + a) = W_n(x_i)`. -/
theorem RelativisticCovariance.translation_covariance
    {H : Type _} [QuantumStateSpace H] {d : ℕ} [NeZero d]
    {wft : WightmanFunctionTheory H d}
    (h_cov : RelativisticCovariance H d wft)
    (phi : FieldDistribution H d)
    (a : Fin d → ℝ)
    (n : ℕ)
    (points : Fin n → (Fin d → ℝ)) :
    wft.pointwiseBoundaryValue phi n (fun i μ => points i μ + a μ) =
    wft.pointwiseBoundaryValue phi n points := by
  have h_raw :
      wft.pointwiseBoundaryValue phi n
        (fun i μ => ∑ ν, (LorentzTransformGen.id d).matrix μ ν * points i ν + a μ) =
      wft.pointwiseBoundaryValue phi n points :=
    h_cov.relativistic_covariance phi (LorentzTransformGen.id d) a n points
  simpa [LorentzTransformGen.id] using h_raw

/-- Lorentz covariance at zero translation:
`W_n(Λ x_i) = W_n(x_i)`. -/
theorem RelativisticCovariance.lorentz_covariance_zero_translation
    {H : Type _} [QuantumStateSpace H] {d : ℕ} [NeZero d]
    {wft : WightmanFunctionTheory H d}
    (h_cov : RelativisticCovariance H d wft)
    (phi : FieldDistribution H d)
    (Lambda : LorentzTransformGen d)
    (n : ℕ)
    (points : Fin n → (Fin d → ℝ)) :
    wft.pointwiseBoundaryValue phi n (fun i μ => ∑ ν, Lambda.matrix μ ν * points i ν) =
    wft.pointwiseBoundaryValue phi n points := by
  simpa using h_cov.relativistic_covariance phi Lambda (fun _ => 0) n points

/-- W1 covariance restricted to proper-orthochronous Lorentz transformations.
This matches the standard physical statement before adding discrete symmetries. -/
structure RestrictedRelativisticCovariance
    (H : Type _) [QuantumStateSpace H] (d : ℕ) [NeZero d]
    (wft : WightmanFunctionTheory H d) where
  relativistic_covariance : ∀ (phi : FieldDistribution H d)
    (Lambda : RestrictedLorentzTransformGen d) (a : Fin d → ℝ),
    ∀ (n : ℕ) (points : Fin n → (Fin d → ℝ)),
      wft.pointwiseBoundaryValue phi n
        (fun i μ => ∑ ν, Lambda.toLorentz.matrix μ ν * points i ν + a μ) =
      wft.pointwiseBoundaryValue phi n points

/-- Full Lorentz covariance implies the restricted proper-orthochronous version. -/
def restricted_relativistic_covariance_of_relativistic_covariance
    {H : Type _} [QuantumStateSpace H] {d : ℕ} [NeZero d]
    {wft : WightmanFunctionTheory H d}
    (h_cov : RelativisticCovariance H d wft) :
    RestrictedRelativisticCovariance H d wft := by
  refine
    { relativistic_covariance := ?_ }
  intro phi Lambda a n points
  exact h_cov.relativistic_covariance phi Lambda.toLorentz a n points

/-- Appendix-D local-field Poincaré-covariance interface.
This records an explicit point action together with covariance of Wightman
functions under that action. -/
structure LocalFieldPoincareCovariance
    (H : Type _) [QuantumStateSpace H] (d : ℕ) [NeZero d]
    (wft : WightmanFunctionTheory H d) where
  poincarePointAction :
    LorentzTransformGen d → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)
  action_formula : ∀ (Lambda : LorentzTransformGen d)
    (a x : Fin d → ℝ) (μ : Fin d),
    poincarePointAction Lambda a x μ = ∑ ν, Lambda.matrix μ ν * x ν + a μ
  covariance : ∀ (phi : FieldDistribution H d)
    (Lambda : LorentzTransformGen d) (a : Fin d → ℝ),
    ∀ (n : ℕ) (points : Fin n → (Fin d → ℝ)),
      wft.pointwiseBoundaryValue phi n (fun i => poincarePointAction Lambda a (points i)) =
      wft.pointwiseBoundaryValue phi n points

/-- Repackage local-field covariance on bundled Poincaré elements `(Λ,a)`. -/
theorem LocalFieldPoincareCovariance.poincare_covariance
    {H : Type _} [QuantumStateSpace H] {d : ℕ} [NeZero d]
    {wft : WightmanFunctionTheory H d}
    (h_cov : LocalFieldPoincareCovariance H d wft)
    (phi : FieldDistribution H d)
    (g : PoincareTransformGen d)
    (n : ℕ)
    (points : Fin n → (Fin d → ℝ)) :
    wft.pointwiseBoundaryValue phi n
      (fun i => h_cov.poincarePointAction g.lorentz g.translation (points i)) =
    wft.pointwiseBoundaryValue phi n points := by
  exact h_cov.covariance phi g.lorentz g.translation n points

/-- Build the Appendix-D local-field Poincaré-covariance interface from the
core relativistic-covariance axiom. -/
def local_field_poincare_covariance_of_relativistic_covariance
    {H : Type _} [QuantumStateSpace H] {d : ℕ} [NeZero d]
    {wft : WightmanFunctionTheory H d}
    (h_cov : RelativisticCovariance H d wft) :
    LocalFieldPoincareCovariance H d wft := by
  refine
    { poincarePointAction := fun Lambda a x μ => ∑ ν, Lambda.matrix μ ν * x ν + a μ
      action_formula := ?_
      covariance := ?_ }
  · intro Lambda a x μ
    rfl
  · intro phi Lambda a n points
    exact h_cov.relativistic_covariance phi Lambda a n points

/-- Wightman Axiom W2: Spectrum condition (positivity of energy-momentum).
    The joint spectrum of the energy-momentum operators (P⁰, P¹,...) lies in the
    closed forward lightcone V⁺ = {p | p⁰ ≥ 0, p² ≥ 0} where p² = (p⁰)² - ∑ᵢ(pⁱ)².

    Physical meaning: energy is bounded from below (stable vacuum). -/
structure SpectrumCondition (H : Type _) [QuantumStateSpace H] (d : ℕ) [NeZero d] where
  /-- The spectrum of the energy-momentum operators -/
  spectrum : Set (Fin d → ℝ)
  /-- All momenta in forward cone -/
  in_forward_cone : ∀ p ∈ spectrum, inForwardLightcone p
  /-- Vacuum has zero momentum -/
  vacuum_zero_momentum : (fun _ => 0) ∈ spectrum

/-- Wightman Axiom W3: Locality (microcausality).
    For smeared field operators with spacelike separated supports:
    [φ(f), ψ(g)] = 0 when supp(f) and supp(g) are spacelike separated.

    This is the mathematical expression of Einstein causality: measurements at
    spacelike separation cannot influence each other.

    The commutator relation holds on a dense invariant domain D ⊂ H, since
    field operators are generally unbounded. -/
structure Locality (H : Type _) [QuantumStateSpace H] (d : ℕ) [NeZero d]
    (ops : FieldOperatorOps H d) (supportOps : TestFunctionSupportOps d) where
  /-- The dense domain on which field operators are well-defined -/
  domain : Set H
  /-- Domain is nonempty -/
  domain_nonempty : domain.Nonempty
  /-- The common locality domain is dense. -/
  domain_dense : closure domain = Set.univ
  /-- The common locality domain is closed under complex-linear combinations. -/
  domain_smul_add :
    ∀ (a : ℂ) (ψ χ : H), ψ ∈ domain -> χ ∈ domain -> a • ψ + χ ∈ domain
  /-- Fields at spacelike separation commute on the domain -/
  locality : ∀ (phi psi : FieldDistribution H d)
    (f g : SchwartzFunction d)
    (_h_spacelike : spacelikeSeparated (supportOps.testFunctionSupport f)
                                      (supportOps.testFunctionSupport g))
    (state : H) (_h_domain : state ∈ domain),
    (phi.toSmeared f).apply ((psi.toSmeared g).apply state) =
    (psi.toSmeared g).apply ((phi.toSmeared f).apply state)

/-- Appendix-D microcausality commutator interface:
spacelike-separated smeared fields commute on a specified dense domain. -/
structure MicrocausalityCommutator
    (H : Type _) [QuantumStateSpace H] (d : ℕ) [NeZero d]
    (ops : FieldOperatorOps H d) (supportOps : TestFunctionSupportOps d) where
  domain : Set H
  domain_nonempty : domain.Nonempty
  domain_dense : closure domain = Set.univ
  domain_smul_add :
    ∀ (a : ℂ) (ψ χ : H), ψ ∈ domain -> χ ∈ domain -> a • ψ + χ ∈ domain
  commutator_vanishes : ∀ (phi psi : FieldDistribution H d)
    (f g : SchwartzFunction d)
    (_h_spacelike : spacelikeSeparated (supportOps.testFunctionSupport f)
                                      (supportOps.testFunctionSupport g))
    (state : H) (_h_domain : state ∈ domain),
    (phi.toSmeared f).apply ((psi.toSmeared g).apply state) =
    (psi.toSmeared g).apply ((phi.toSmeared f).apply state)

/-- Build the Appendix-D microcausality commutator interface from the core
locality axiom. -/
def microcausality_commutator_of_locality
    {H : Type _} [QuantumStateSpace H] {d : ℕ} [NeZero d]
    {ops : FieldOperatorOps H d} {supportOps : TestFunctionSupportOps d}
    (h_loc : Locality H d ops supportOps) :
    MicrocausalityCommutator H d ops supportOps := by
  exact
    { domain := h_loc.domain
      domain_nonempty := h_loc.domain_nonempty
      domain_dense := h_loc.domain_dense
      domain_smul_add := h_loc.domain_smul_add
      commutator_vanishes := h_loc.locality }

/-- Structure for applying fields to vacuum -/
structure VacuumFieldOps (H : Type _) [QuantumStateSpace H] (d : ℕ) where
  /-- The vacuum state -/
  vacuum : H
  /-- Apply a sequence of smeared field operators to the vacuum:
      φ(f₁) φ(f₂) ... φ(fₙ) |0⟩ -/
  applyFieldsToVacuum : FieldDistribution H d → (n : ℕ) → (Fin n → SchwartzFunction d) → H

/-- Wightman Axiom W4: Vacuum properties.
    - There is a unitary representation of the Poincaré group
    - |0⟩ is invariant under this representation
    - |0⟩ is the unique time-translation-invariant state (up to phase)
    - {φ(f₁)...φ(fₙ)|0⟩ : n ∈ ℕ, fᵢ ∈ S(ℝᵈ)} is dense in H

    This ensures the vacuum is the "ground state" and that all states can be
    created by applying field operators to the vacuum. -/
structure VacuumPropertiesAxiom (H : Type _) [QuantumStateSpace H] (d : ℕ) [NeZero d]
    (vfo : VacuumFieldOps H d) where
  /-- Poincaré representation: unitaries assigned to bundled group elements `(Λ,a)`. -/
  poincareUnitary : PoincareTransformGen d → Quantum.UnitaryOp H
  /-- Identity element acts trivially. -/
  poincare_identity : ∀ ψ : H,
    (poincareUnitary (PoincareTransformGen.id d)).op ψ = ψ
  /-- Representation law: `U(g₁)U(g₂)=U(g₁∘g₂)`. -/
  poincare_compose : ∀ (g₁ g₂ : PoincareTransformGen d) (ψ : H),
    (poincareUnitary g₁).op ((poincareUnitary g₂).op ψ) =
      (poincareUnitary (PoincareTransformGen.compose g₁ g₂)).op ψ
  /-- Vacuum is normalized -/
  vacuum_normalized : ‖vfo.vacuum‖ = 1
  /-- Vacuum is invariant under the Poincaré representation -/
  vacuum_poincare_invariant : ∀ (g : PoincareTransformGen d),
    (poincareUnitary g).op vfo.vacuum = vfo.vacuum
  /-- Uniqueness: any time-translation-invariant state is proportional to the vacuum.
      This ensures the vacuum is unique up to a phase. -/
  vacuum_unique : ∀ (ψ : H),
    (∀ (t : ℝ), (poincareUnitary
      { lorentz := LorentzTransformGen.id d
        translation := fun μ => if μ = 0 then t else 0 }).op ψ = ψ) →
    ∃ (c : ℂ), ψ = c • vfo.vacuum
  /-- Cyclicity: there exists a field whose polynomial algebra on vacuum is dense in H.
      The span of {φ(f₁)...φ(fₙ)|0⟩ : n ∈ ℕ, fᵢ ∈ S(ℝᵈ)} is dense in H. -/
  vacuum_cyclicity : ∃ (phi : FieldDistribution H d),
    ∀ (state : H) (ε : ℝ), ε > 0 →
    ∃ (n : ℕ) (test_funcs : Fin n → SchwartzFunction d),
      ‖state - vfo.applyFieldsToVacuum phi n test_funcs‖ < ε

/-- Complete Wightman QFT structure combining all axioms -/
structure WightmanQFT (H : Type _) [QuantumStateSpace H] (d : ℕ) [NeZero d] where
  /-- Wightman function theory -/
  wft : WightmanFunctionTheory H d
  /-- Field operator operations -/
  ops : FieldOperatorOps H d
  /-- Test function support operations -/
  supportOps : TestFunctionSupportOps d
  /-- Test function transformations induced by spacetime symmetries. -/
  transformOps : TestFunctionTransformOps d
  /-- Vacuum field operations -/
  vacuumFieldOps : VacuumFieldOps H d
  /-- Distribution to smeared operations -/
  distOps : DistributionToSmearedOps H d
  /-- W1: Relativistic covariance -/
  covariance : RelativisticCovariance H d wft
  /-- W1 at the distributional/smeared level. -/
  smearedCovariance : SmearedRelativisticCovariance H d wft transformOps
  /-- W2: Spectrum condition -/
  spectrum : SpectrumCondition H d
  /-- W3: Locality -/
  locality : Locality H d ops supportOps
  /-- W4: Vacuum properties (includes Poincaré representation) -/
  vacuumProps : VacuumPropertiesAxiom H d vacuumFieldOps
  /-- Wightman positivity -/
  positivity : WightmanPositivity H d wft ops.testOps
  /-- Cluster decomposition -/
  cluster : ClusterDecomposition H d wft

/-- Reeh-Schlieder region-cyclicity conclusion for Wightman fields.
The theorem still has to be proved from covariance, spectrum, locality,
positivity, and the vacuum domain data of a concrete or sufficiently developed
Wightman model; this definition only fixes the exact Lean target. -/
structure ReehSchliederRegionCyclicity {H : Type _} [QuantumStateSpace H]
    {d : ℕ} [NeZero d]
    (qft : WightmanQFT H d)
    (phi : FieldDistribution H d)
    (O : Set (Fin d → ℝ)) : Prop where
  region_cyclicity :
    ∀ (state : H) (ε : ℝ), ε > 0 →
      ∃ (n : ℕ) (test_funcs : Fin n → SchwartzFunction d),
        (∀ i, qft.supportOps.testFunctionSupport (test_funcs i) ⊆ O) ∧
        ‖state - qft.vacuumFieldOps.applyFieldsToVacuum phi n test_funcs‖ < ε

/-- Polynomial growth certificate for Wightman boundary values.
The certificate names the bound constant and polynomial degree explicitly, so
temperedness is represented by displayed growth data rather than by an
existential theorem-shaped predicate. -/
structure WightmanTemperedGrowthBound {H : Type _} [QuantumStateSpace H]
    {d : ℕ} [NeZero d]
    (qft : WightmanQFT H d)
    (phi : FieldDistribution H d)
    (n : ℕ) where
  /-- Nonnegative polynomial bound constant. -/
  boundConstant : ℝ
  /-- The bound constant is nonnegative. -/
  boundConstant_nonneg : 0 ≤ boundConstant
  /-- Natural polynomial degree controlling growth at infinity. -/
  polynomialDegree : ℕ
  /-- Displayed polynomial growth law for the selected Wightman boundary value. -/
  polynomial_growth : ∀ (points : Fin n → (Fin d → ℝ)),
    ‖qft.wft.pointwiseBoundaryValue phi n points‖ ≤
      boundConstant * (1 + ∑ i, ‖points i‖) ^ polynomialDegree

end PhysicsLogic.QFT.Wightman
