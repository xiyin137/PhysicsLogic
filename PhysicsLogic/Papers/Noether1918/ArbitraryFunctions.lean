import PhysicsLogic.Papers.Noether1918.FiniteCurrents
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Noether's Arbitrary-Function Argument

Journal pp. 242-243, equations (14)-(16). The coefficients of corrected
variations are finite differential operators on arbitrary smooth functions.
Integration by parts and Gauss's formula are explicit mathematical inputs.
The fundamental lemma is imported from Mathlib, not supplied as the desired
Euler identity. Compactly supported tests implement the source's boundary
conditions, without imposing the Euler equations on the selected history.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Noether1918.ArbitraryFunctions

open FiniteCurrents MeasureTheory
open scoped BigOperators Topology ContDiff

variable {n m r : ℕ}

/-- Ordered coordinate derivatives; the adjoint reverses the word. No
commutation of mixed derivatives is assumed. -/
noncomputable def jet : List (Fin n) → (Point n → ℝ) → Point n → ℝ
  | [], field => field
  | axis :: tail, field => fun point => coordinateDerivative (jet tail field) point axis

structure Operator (dimension outputs inputs : ℕ) where
  termCount : ℕ
  word : Fin termCount → List (Fin dimension)
  coefficient : Fin outputs → Fin inputs → Fin termCount → Point dimension → ℝ

namespace Operator

noncomputable def apply (operator : Operator n m r)
    (test : Fin r → Point n → ℝ) (field : Fin m) (point : Point n) : ℝ :=
  ∑ function, ∑ term, operator.coefficient field function term point *
    jet (operator.word term) (test function) point

def AtMostOrder (operator : Operator n m r) (order : ℕ) : Prop :=
  ∀ term, (operator.word term).length ≤ order

noncomputable def adjoint (operator : Operator n m r)
    (euler : Fin m → Point n → ℝ) (function : Fin r) (point : Point n) : ℝ :=
  ∑ field, ∑ term, (-1 : ℝ) ^ (operator.word term).length *
    jet (operator.word term).reverse
      (fun location => operator.coefficient field function term location * euler field location) point

/-- Independence here is constant-coefficient independence of differential
operators on trial Euler fields, not of their identically zero evaluations
on a particular variational problem. Stronger differential irreducibility
is not asserted. -/
def Independent (operator : Operator n m r) (domain : Set (Point n)) : Prop :=
  ∀ weights : Fin r → ℝ,
    (∀ trial : Fin m → Point n → ℝ, (∀ field, ContDiff ℝ ∞ (trial field)) →
      ∀ point ∈ domain, ∑ function, weights function * operator.adjoint trial function point = 0) →
    ∀ function, weights function = 0

end Operator

def ScalarTest (domain : Set (Point n)) (test : Point n → ℝ) : Prop :=
  ContDiff ℝ ∞ test ∧ HasCompactSupport test ∧ tsupport test ⊆ domain

def Admissible (domain : Set (Point n)) (test : Fin r → Point n → ℝ) : Prop :=
  ∀ function, ScalarTest domain (test function)

theorem coordinate_derivative_support (field : Point n → ℝ) (axis : Fin n) :
    tsupport (fun point => coordinateDerivative field point axis) ⊆ tsupport field := by
  apply closure_minimal ?_ isClosed_closure
  intro point nonzero
  by_contra outside
  have localZero := (notMem_tsupport_iff_eventuallyEq.mp outside)
  have path : ContinuousAt (fun value : ℝ => Function.update point axis value) (point axis) := by
    fun_prop
  have along : (fun value : ℝ => field (Function.update point axis value)) =ᶠ[𝓝 (point axis)]
      (fun _ => 0) := by
    simpa using localZero.comp_tendsto (by simpa using path.tendsto)
  have zero : coordinateDerivative field point axis = 0 := by
    simpa [coordinateDerivative] using along.deriv_eq
  exact nonzero zero

theorem jet_support (word : List (Fin n)) (field : Point n → ℝ) :
    tsupport (jet word field) ⊆ tsupport field := by
  induction word with
  | nil => exact Set.Subset.rfl
  | cons axis tail ih => exact (coordinate_derivative_support (jet tail field) axis).trans ih

theorem operator_vanishes_off_test_support (operator : Operator n m r)
    (domain : Set (Point n)) (test : Fin r → Point n → ℝ)
    (admissible : Admissible domain test) (point : Point n) (outside : point ∉ domain)
    (field : Fin m) : operator.apply test field point = 0 := by
  apply Finset.sum_eq_zero
  intro function _
  apply Finset.sum_eq_zero
  intro term _
  have zero : jet (operator.word term) (test function) point = 0 :=
    image_eq_zero_of_notMem_tsupport (fun inside =>
      outside ((admissible function).2.2 (jet_support _ _ inside)))
  exact mul_eq_zero_of_right _ zero

/-- Data for the same history throughout the argument. The two boundary
operators encode B and Gamma, each linear in finitely many test-function
jets. Their relation to the actual variational current is an input below. -/
structure Family (dimension fields functions : ℕ) where
  variation : Operator dimension fields functions
  current : Operator dimension dimension functions
  gamma : Operator dimension dimension functions
  generator : (Fin functions → Point dimension → ℝ) → Generator dimension fields
  surfaceMeasure : Measure (Point dimension)
  normal : Current dimension

namespace Family

noncomputable def residual (family : Family n m r) (test : Fin r → Point n → ℝ) : Current n :=
  fun point axis => family.current.apply test axis point - family.gamma.apply test axis point

noncomputable def weighted (family : Family n m r) (system : System n m)
    (test : Fin r → Point n → ℝ) (point : Point n) : ℝ :=
  ∑ function, family.variation.adjoint system.euler function point * test function point

def EquationFifteen (family : Family n m r) (system : System n m) : Prop :=
  ∀ test, Admissible system.domain test → ∀ point ∈ system.domain,
    family.weighted system test point = divergence (family.residual test) point

def EquationSixteen (family : Family n m r) (system : System n m) : Prop :=
  ∀ function, ∀ point ∈ system.domain, family.variation.adjoint system.euler function point = 0

/-- Equation (14), including its divergence remainder. The pairing uses the
corrected variation of the selected configuration, not an assigned scalar. -/
def IntegrationByParts (family : Family n m r) (system : System n m) : Prop :=
  ∀ test, Admissible system.domain test → ∀ point ∈ system.domain,
    (∑ field, system.euler field point * family.variation.apply test field point) =
      family.weighted system test point +
        divergence (fun location axis => family.gamma.apply test axis location) point

def VariationExpansion (family : Family n m r) (system : System n m) : Prop :=
  ∀ test, Admissible system.domain test → ∀ point ∈ system.domain, ∀ field,
    (family.generator test).verticalVariation system field point = family.variation.apply test field point

def CurrentExpansion (family : Family n m r) (system : System n m) : Prop :=
  ∀ test, Admissible system.domain test →
    (family.generator test).current system = fun point axis => family.current.apply test axis point

noncomputable def surfaceFlux (family : Family n m r) (test : Fin r → Point n → ℝ) : ℝ :=
  ∫ point, ∑ axis, family.residual test point axis * family.normal point axis ∂family.surfaceMeasure

def GaussCalculation (family : Family n m r) (system : System n m) : Prop :=
  ∀ test, Admissible system.domain test →
    IntegrableOn (divergence (family.residual test)) system.domain ∧
      (∫ point in system.domain, divergence (family.residual test) point) = family.surfaceFlux test

/-- Exact intermediate mathematical inputs, not equations (15) or (16).
The variational identities hold off shell and for every admissible test. -/
def DerivationInputs (family : Family n m r) (system : System n m) (order : ℕ) : Prop :=
  IsOpen system.domain ∧ family.variation.AtMostOrder order ∧
    ((∀ field function term, ContDiffOn ℝ ∞
      (fun point => family.variation.coefficient field function term point * system.euler field point)
      system.domain) ∧
      ∀ function, ContinuousOn (family.variation.adjoint system.euler function) system.domain) ∧
    (∀ᵐ point ∂family.surfaceMeasure, point ∈ frontier system.domain) ∧
    family.VariationExpansion system ∧ family.CurrentExpansion system ∧
    (∀ test, Admissible system.domain test →
      (family.generator test).RegularOn system ∧
      (family.generator test).EquationThree system ∧
      (family.generator test).InfinitesimalInvariance system ∧
      ∀ point ∈ system.domain,
        RegularAt (fun location axis => family.gamma.apply test axis location) point) ∧
    family.IntegrationByParts system ∧ family.GaussCalculation system

theorem equation_fifteen_from_variation (family : Family n m r) (system : System n m)
    (order : ℕ) (inputs : family.DerivationInputs system order) : family.EquationFifteen system := by
  intro test admissible point inside
  obtain ⟨_, _, _, _, variationExpansion, expansion, variations, parts, _⟩ := inputs
  obtain ⟨regular, variation, invariant, gammaRegular⟩ := variations test admissible
  have identity := (family.generator test).variation_and_invariance_give_equation_thirteen
    system regular variation invariant point inside
  have currentRegular := (family.generator test).current_is_regular system regular point inside
  rw [expansion test admissible] at identity currentRegular
  have subtract := PhysicsLogic.Framework.CoordinateCurrent.divergence_sub
    (fun location axis => family.current.apply test axis location)
    (fun location axis => family.gamma.apply test axis location) point
    currentRegular (gammaRegular point inside)
  have integrated := parts test admissible point inside
  have matching : (family.generator test).pairing system system.euler point =
      ∑ field, system.euler field point * family.variation.apply test field point := by
    unfold Generator.pairing
    simp only [variationExpansion test admissible point inside]
  change family.weighted system test point = divergence
    (fun location axis => family.current.apply test axis location - family.gamma.apply test axis location) point
  rw [subtract]
  linarith

theorem boundary_flux_vanishes (family : Family n m r) (system : System n m)
    (openDomain : IsOpen system.domain)
    (supported : ∀ᵐ point ∂family.surfaceMeasure, point ∈ frontier system.domain)
    (test : Fin r → Point n → ℝ) (admissible : Admissible system.domain test) :
    family.surfaceFlux test = 0 := by
  unfold surfaceFlux
  apply integral_eq_zero_of_ae
  filter_upwards [supported] with point boundary
  have outside : point ∉ system.domain := by
    simpa [openDomain.interior_eq] using boundary.2
  apply Finset.sum_eq_zero
  intro axis _
  simp only [residual, operator_vanishes_off_test_support _ _ test admissible point outside,
    sub_self, zero_mul]

theorem weighted_integral_vanishes (family : Family n m r) (system : System n m)
    (order : ℕ) (inputs : family.DerivationInputs system order)
    (test : Fin r → Point n → ℝ) (admissible : Admissible system.domain test) :
    (∫ point in system.domain, family.weighted system test point) = 0 := by
  have equality := family.equation_fifteen_from_variation system order inputs test admissible
  calc
    _ = ∫ point in system.domain, divergence (family.residual test) point :=
      setIntegral_congr_fun inputs.1.measurableSet equality
    _ = family.surfaceFlux test := (inputs.2.2.2.2.2.2.2.2 test admissible).2
    _ = 0 := family.boundary_flux_vanishes system inputs.1 inputs.2.2.2.1 test admissible

theorem equation_sixteen_from_arbitrary_tests (family : Family n m r) (system : System n m)
    (order : ℕ) (inputs : family.DerivationInputs system order) : family.EquationSixteen system := by
  classical
  intro function
  have continuous := inputs.2.2.1.2 function
  have weak : ∀ᵐ point, point ∈ system.domain →
      family.variation.adjoint system.euler function point = 0 := by
    apply inputs.1.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (continuous.locallyIntegrableOn inputs.1.measurableSet)
    intro test smooth compact support
    let isolated : Fin r → Point n → ℝ := fun index => if index = function then test else 0
    have admissible : Admissible system.domain isolated := by
      intro index
      by_cases equal : index = function
      · simpa [isolated, equal] using (show ScalarTest system.domain test from ⟨smooth, compact, support⟩)
      · change ScalarTest system.domain (if index = function then test else 0)
        rw [if_neg equal]
        exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
    have weighted := family.weighted_integral_vanishes system order inputs isolated admissible
    have full : (∫ point in system.domain, test point * family.variation.adjoint system.euler function point) =
        ∫ point, test point * family.variation.adjoint system.euler function point := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro point outside
      rw [image_eq_zero_of_notMem_tsupport (fun inside => outside (support inside)), zero_mul]
    have reduced : (∫ point in system.domain,
        test point * family.variation.adjoint system.euler function point) = 0 := by
      simpa [Family.weighted, isolated, ite_apply, mul_comm] using weighted
    simpa only [smul_eq_mul, full] using reduced
  have restricted : (family.variation.adjoint system.euler function) =ᵐ[volume.restrict system.domain]
      (fun _ => 0) := (ae_restrict_iff' inputs.1.measurableSet).2 weak
  exact Measure.eqOn_open_of_ae_eq restricted inputs.1 continuous continuousOn_const

theorem residual_current_is_conserved (family : Family n m r) (system : System n m)
    (order : ℕ) (inputs : family.DerivationInputs system order)
    (test : Fin r → Point n → ℝ) (admissible : Admissible system.domain test) :
    PhysicsLogic.Framework.CoordinateCurrent.LocalBalanceOn (family.residual test) system.domain := by
  intro point inside
  have variations := inputs.2.2.2.2.2.2.1 test admissible
  have regular := (family.generator test).current_is_regular system variations.1 point inside
  rw [inputs.2.2.2.2.2.1 test admissible] at regular
  refine ⟨PhysicsLogic.Framework.CoordinateCurrent.regular_sub _ _ point regular
    (variations.2.2.2 point inside), ?_⟩
  rw [← family.equation_fifteen_from_variation system order inputs test admissible point inside]
  simp [weighted, family.equation_sixteen_from_arbitrary_tests system order inputs _ point inside]

end Family

namespace Countermodels

/-- L=(u'-v)^2/2, delta u=p, delta v=p'. The coefficient operator is
nontrivial even when its adjoint annihilates the actual Euler expressions. -/
def gaugeVariation : Operator 1 2 1 where
  termCount := 2
  word := ![[], [0]]
  coefficient := fun field _ term _ => if field = term then 1 else 0

noncomputable def accelerated : System 1 2 where
  domain := Set.univ
  configuration := ![fun point => (point 0)^2, fun _ => 0]
  density := fun point => 2 * (point 0)^2
  euler := ![fun _ => -2, fun point => -2 * point 0]

theorem accelerated_regular : accelerated.RegularDomain := by
  refine ⟨by decide, by decide, Set.univ_nonempty, ?_⟩
  intro point _ field axis
  fin_cases field <;> fin_cases axis <;> simp [accelerated]

theorem accelerated_euler_is_from_gauge_kinetic_density (time : ℝ) :
    accelerated.density ![time] = (deriv (fun t : ℝ => t^2) time)^2 / 2 ∧
    accelerated.euler 0 ![time] = -deriv (fun t : ℝ => 2*t) time ∧
    accelerated.euler 1 ![time] = -deriv (fun t : ℝ => t^2) time := by
  have linear : deriv (fun t : ℝ => 2*t) time = 2 := by
    simpa using ((hasDerivAt_id time).const_mul 2).deriv
  simp [accelerated, linear]
  ring

theorem gauge_adjoint (euler : Fin 2 → Point 1 → ℝ) (point : Point 1) :
    gaugeVariation.adjoint euler 0 point =
      euler 0 point - coordinateDerivative (euler 1) point 0 := by
  unfold Operator.adjoint
  change (∑ field : Fin 2, ∑ term : Fin 2, _) = _
  simp [gaugeVariation, Fin.sum_univ_two, jet, coordinateDerivative, sub_eq_add_neg]

theorem off_shell_gauge_identity :
    (∀ point, gaugeVariation.adjoint accelerated.euler 0 point = 0) ∧ ¬accelerated.OnShell := by
  constructor
  · intro point
    rw [gauge_adjoint]
    have linear : deriv (HMul.hMul (2 : ℝ)) (point 0) = 2 := by
      simpa using ((hasDerivAt_id (point 0)).const_mul 2).deriv
    simp [accelerated, coordinateDerivative, linear]
  · intro onShell
    have zero := onShell.2 ![0] (Set.mem_univ _) 0
    norm_num [accelerated] at zero

theorem adjoint_minus_sign_is_essential :
    gaugeVariation.adjoint accelerated.euler 0 ![0] = 0 ∧
      accelerated.euler 0 ![0] + coordinateDerivative (accelerated.euler 1) ![0] 0 ≠ 0 := by
  refine ⟨off_shell_gauge_identity.1 _, ?_⟩
  have linear : deriv (HMul.hMul (2 : ℝ)) 0 = 2 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).deriv
  norm_num [accelerated, coordinateDerivative, linear]

theorem constant_residual_does_not_solve_both_equations :
    (∀ point, gaugeVariation.adjoint ![fun _ => 0, fun _ => -1] 0 point = 0) ∧
    ((![fun _ : Point 1 => 0, fun _ => -1] : Fin 2 → Point 1 → ℝ) 0 ![0] = 0) ∧
    ((![fun _ : Point 1 => 0, fun _ => -1] : Fin 2 → Point 1 → ℝ) 1 ![0] ≠ 0) := by
  refine ⟨?_, rfl, by norm_num⟩
  intro point
  rw [gauge_adjoint]
  norm_num [coordinateDerivative]

end Countermodels

end PhysicsLogic.Papers.Noether1918.ArbitraryFunctions
