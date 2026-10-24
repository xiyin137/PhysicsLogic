import PhysicsLogic.Framework.Conservation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Noether's Finite-Generator Currents

Original equations (9), (12), and (13) refer to the same history and
coordinate-dependent fields. The corrected variation is delta u minus
the change induced by delta x; the current is B = A - f delta x.
The variational identity and infinitesimal invariance remain explicit
inputs. Their local consequence is not a global boundary-independent charge.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Noether1918.FiniteCurrents

open scoped BigOperators

abbrev Point := PhysicsLogic.Framework.CoordinateCurrent.Point
abbrev Current := PhysicsLogic.Framework.CoordinateCurrent.Current

export PhysicsLogic.Framework.CoordinateCurrent (coordinateDerivative RegularAt divergence)

structure System (dimension fields : ℕ) where
  domain : Set (Point dimension)
  configuration : Fin fields → Point dimension → ℝ
  density : Point dimension → ℝ
  euler : Fin fields → Point dimension → ℝ

structure Generator (dimension fields : ℕ) where
  deltaX : Current dimension
  deltaU : Fin fields → Point dimension → ℝ
  boundaryTerm : Current dimension
  densityVariation : Point dimension → ℝ

namespace System

variable {n m : ℕ}

def RegularDomain (system : System n m) : Prop :=
  0 < n ∧ 0 < m ∧ system.domain.Nonempty ∧
    ∀ point ∈ system.domain, ∀ field axis, DifferentiableAt ℝ
      (fun value => system.configuration field (Function.update point axis value)) (point axis)

def OnShell (system : System n m) : Prop :=
  system.RegularDomain ∧ ∀ point ∈ system.domain, ∀ field, system.euler field point = 0

def FieldEquations (system : System n m) (source : Fin m → Point n → ℝ) : Prop :=
  system.RegularDomain ∧ ∀ point ∈ system.domain, ∀ field,
    system.euler field point = source field point

def LocalConservation (system : System n m) (current : Current n) : Prop :=
  system.RegularDomain ∧ PhysicsLogic.Framework.CoordinateCurrent.LocalBalanceOn current system.domain

def SourceBalance (system : System n m) (current : Current n) (sourcePairing : Point n → ℝ) : Prop :=
  system.RegularDomain ∧ PhysicsLogic.Framework.CoordinateCurrent.SourceBalanceOn current sourcePairing system.domain

end System

namespace Generator

variable {n m : ℕ}

noncomputable def verticalVariation (generator : Generator n m) (system : System n m)
    (field : Fin m) (point : Point n) : ℝ :=
  generator.deltaU field point - ∑ axis,
    coordinateDerivative (system.configuration field) point axis * generator.deltaX point axis

def transport (generator : Generator n m) (system : System n m) : Current n :=
  fun point axis => system.density point * generator.deltaX point axis

def current (generator : Generator n m) (system : System n m) : Current n :=
  fun point axis => generator.boundaryTerm point axis - generator.transport system point axis

def RegularOn (generator : Generator n m) (system : System n m) : Prop :=
  ∀ point ∈ system.domain, RegularAt generator.boundaryTerm point ∧
    RegularAt (generator.transport system) point

noncomputable def pairing (generator : Generator n m) (system : System n m)
    (source : Fin m → Point n → ℝ) (point : Point n) : ℝ :=
  ∑ field, source field point * generator.verticalVariation system field point

def EquationThree (generator : Generator n m) (system : System n m) : Prop :=
  ∀ point ∈ system.domain, generator.pairing system system.euler point =
    generator.densityVariation point + divergence generator.boundaryTerm point

def InfinitesimalInvariance (generator : Generator n m) (system : System n m) : Prop :=
  ∀ point ∈ system.domain, generator.densityVariation point +
    divergence (generator.transport system) point = 0

def EquationThirteen (generator : Generator n m) (system : System n m) : Prop :=
  ∀ point ∈ system.domain, generator.pairing system system.euler point =
    divergence (generator.current system) point

theorem current_is_regular (generator : Generator n m) (system : System n m)
    (regular : generator.RegularOn system) (point : Point n) (inside : point ∈ system.domain) :
    RegularAt (generator.current system) point := by
  exact PhysicsLogic.Framework.CoordinateCurrent.regular_sub _ _ point
    (regular point inside).1 (regular point inside).2

theorem divergence_of_current_is_boundary_minus_transport
    (generator : Generator n m) (system : System n m)
    (regular : generator.RegularOn system) (point : Point n) (inside : point ∈ system.domain) :
    divergence (generator.current system) point = divergence generator.boundaryTerm point -
      divergence (generator.transport system) point := by
  exact PhysicsLogic.Framework.CoordinateCurrent.divergence_sub _ _ point
    (regular point inside).1 (regular point inside).2

theorem variation_and_invariance_give_equation_thirteen
    (generator : Generator n m) (system : System n m)
    (regular : generator.RegularOn system)
    (variation : generator.EquationThree system)
    (invariance : generator.InfinitesimalInvariance system) :
    generator.EquationThirteen system := by
  intro point inside
  rw [generator.divergence_of_current_is_boundary_minus_transport system regular point inside]
  have first := variation point inside
  have invariant := invariance point inside
  linarith

theorem on_shell_equation_thirteen_gives_local_conservation
    (generator : Generator n m) (system : System n m)
    (formula : generator.EquationThirteen system)
    (regular : generator.RegularOn system) (onShell : system.OnShell) :
    system.LocalConservation (generator.current system) := by
  have sourceBalance : PhysicsLogic.Framework.CoordinateCurrent.SourceBalanceOn
      (generator.current system) (generator.pairing system system.euler) system.domain := by
    intro point inside
    exact ⟨generator.current_is_regular system regular point inside, (formula point inside).symm⟩
  have zeroSource : ∀ point ∈ system.domain, generator.pairing system system.euler point = 0 := by
    intro point inside
    unfold pairing
    simp only [onShell.2 point inside, zero_mul, Finset.sum_const_zero]
  have balance := PhysicsLogic.Framework.CoordinateCurrent.nonvacuous_balance_of_vanishing_source
    (generator.current system) (generator.pairing system system.euler) system.domain
    onShell.1.1 onShell.1.2.2.1 sourceBalance zeroSource
  exact ⟨onShell.1, balance.2.2⟩

theorem identified_field_equations_give_source_balance
    (generator : Generator n m) (system : System n m)
    (source : Fin m → Point n → ℝ)
    (formula : generator.EquationThirteen system)
    (regular : generator.RegularOn system) (identified : system.FieldEquations source) :
    system.SourceBalance (generator.current system) (generator.pairing system source) := by
  refine ⟨identified.1, fun point inside => ⟨generator.current_is_regular system regular point inside, ?_⟩⟩
  rw [← formula point inside]
  unfold pairing
  simp only [identified.2 point inside]

end Generator

namespace Countermodels

/-- A free kinetic variational problem evaluated on the off-shell history u=t^2. -/
noncomputable def accelerated : System 1 1 where
  domain := Set.univ
  configuration := fun _ point => (point 0) ^ 2
  density := fun point => 2 * (point 0) ^ 2
  euler := fun _ _ => -2

noncomputable def timeTranslation : Generator 1 1 where
  deltaX := fun _ _ => 1
  deltaU := fun _ _ => 0
  boundaryTerm := fun point _ => 4 * (point 0) ^ 2
  densityVariation := fun point => -4 * point 0

theorem accelerated_history_has_regular_domain : accelerated.RegularDomain := by
  refine ⟨by decide, by decide, Set.univ_nonempty, ?_⟩
  intro point _ field axis
  fin_cases field
  fin_cases axis
  change DifferentiableAt ℝ (fun value : ℝ => value ^ 2) (point 0)
  fun_prop

theorem accelerated_density_and_euler_are_kinetic (time : ℝ) :
    accelerated.density ![time] = (deriv (fun value : ℝ => value ^ 2) time) ^ 2 / 2 ∧
      accelerated.euler 0 ![time] = -deriv (deriv (fun value : ℝ => value ^ 2)) time := by
  have first : deriv (fun value : ℝ => value ^ 2) = fun value => 2 * value := by
    funext value
    simp
  constructor
  · rw [first]
    dsimp [accelerated]
    ring
  · rw [first]
    have second : deriv (fun value : ℝ => 2 * value) time = 2 := by
      simpa using ((hasDerivAt_id time).const_mul 2).deriv
    norm_num [accelerated, second]

theorem translation_is_regular : timeTranslation.RegularOn accelerated := by
  intro point _
  constructor <;> intro axis <;> fin_cases axis
  · change DifferentiableAt ℝ (fun value : ℝ => 4 * value ^ 2) (point 0)
    fun_prop
  · change DifferentiableAt ℝ (fun value : ℝ => (2 * value ^ 2) * 1) (point 0)
    fun_prop

theorem corrected_translation_variation (point : Point 1) :
    timeTranslation.verticalVariation accelerated 0 point = -2 * point 0 := by
  simp [Generator.verticalVariation, timeTranslation, accelerated, coordinateDerivative,
    Function.update]

theorem boundary_divergence (point : Point 1) :
    divergence timeTranslation.boundaryTerm point = 8 * point 0 := by
  simp only [divergence, Fin.sum_univ_one]
  change deriv (fun value : ℝ => 4 * value ^ 2) (point 0) = 8 * point 0
  simp
  ring

theorem transport_divergence (point : Point 1) :
    divergence (timeTranslation.transport accelerated) point = 4 * point 0 := by
  simp only [divergence, Fin.sum_univ_one]
  change deriv (fun value : ℝ => 2 * value ^ 2 * 1) (point 0) = 4 * point 0
  simp
  ring

theorem translation_variation_and_invariance_are_realized :
    timeTranslation.EquationThree accelerated ∧ timeTranslation.InfinitesimalInvariance accelerated := by
  constructor
  · intro point _
    unfold Generator.pairing
    simp only [Fin.sum_univ_one, corrected_translation_variation, boundary_divergence]
    dsimp [accelerated, timeTranslation]
    ring
  · intro point _
    rw [transport_divergence]
    dsimp [timeTranslation]
    ring

theorem translation_has_equation_thirteen : timeTranslation.EquationThirteen accelerated :=
  timeTranslation.variation_and_invariance_give_equation_thirteen accelerated translation_is_regular
    translation_variation_and_invariance_are_realized.1 translation_variation_and_invariance_are_realized.2

theorem translation_current_divergence (point : Point 1) :
    divergence (timeTranslation.current accelerated) point = 4 * point 0 := by
  rw [timeTranslation.divergence_of_current_is_boundary_minus_transport accelerated
    translation_is_regular point (Set.mem_univ _), boundary_divergence, transport_divergence]
  ring

theorem off_shell_variational_identity_does_not_give_conservation :
    accelerated.RegularDomain ∧ timeTranslation.EquationThirteen accelerated ∧
      divergence (timeTranslation.current accelerated) ![1] = 4 ∧
      ¬accelerated.LocalConservation (timeTranslation.current accelerated) := by
  refine ⟨accelerated_history_has_regular_domain, translation_has_equation_thirteen, ?_, ?_⟩
  · norm_num [translation_current_divergence]
  · intro conserved
    have impossible := (conserved.2 ![1] (Set.mem_univ _)).2
    norm_num [translation_current_divergence] at impossible

theorem uncorrected_field_variation_does_not_retain_the_current_identity :
    timeTranslation.EquationThirteen accelerated ∧
      ¬((∑ field, accelerated.euler field ![1] * timeTranslation.deltaU field ![1]) =
        divergence (timeTranslation.current accelerated) ![1]) := by
  refine ⟨translation_has_equation_thirteen, ?_⟩
  rw [translation_current_divergence]
  norm_num [accelerated, timeTranslation]

theorem reversed_transport_sign_changes_the_actual_divergence :
    timeTranslation.EquationThirteen accelerated ∧
      divergence (fun point axis => timeTranslation.boundaryTerm point axis +
        timeTranslation.transport accelerated point axis) ![1] ≠
      divergence (timeTranslation.current accelerated) ![1] := by
  refine ⟨translation_has_equation_thirteen, ?_⟩
  rw [translation_current_divergence]
  simp only [divergence, Fin.sum_univ_one]
  change deriv (fun value : ℝ => 4 * value ^ 2 + 2 * value ^ 2 * 1) 1 ≠ 4 * 1
  have derivative : HasDerivAt (fun value : ℝ => 4 * value ^ 2 + 2 * value ^ 2 * 1) 12 1 := by
    convert (((hasDerivAt_id (1 : ℝ)).pow 2).const_mul 4).add
      ((((hasDerivAt_id (1 : ℝ)).pow 2).const_mul 2).mul_const 1) using 1
    norm_num
  rw [derivative.deriv]
  norm_num

/-- The first coordinate moves uniformly, while the second is accelerated. -/
noncomputable def twoCoordinates : System 1 2 where
  domain := Set.univ
  configuration := ![fun point => 3 * point 0, fun point => (point 0) ^ 2]
  density := fun point => 9 / 2 + 2 * (point 0) ^ 2
  euler := ![fun _ => 0, fun _ => -2]

def firstCoordinateShift : Generator 1 2 where
  deltaX := fun _ _ => 0
  deltaU := ![fun _ => 1, fun _ => 0]
  boundaryTerm := fun _ _ => -3
  densityVariation := fun _ => 0

theorem a_conserved_nonzero_current_does_not_put_all_fields_on_shell :
    twoCoordinates.LocalConservation (firstCoordinateShift.current twoCoordinates) ∧
      (firstCoordinateShift.current twoCoordinates) ![0] 0 = -3 ∧
      ¬twoCoordinates.OnShell := by
  refine ⟨⟨?_, ?_⟩, by norm_num [Generator.current, Generator.transport, firstCoordinateShift], ?_⟩
  · refine ⟨by decide, by decide, Set.univ_nonempty, ?_⟩
    intro point _ field axis
    fin_cases axis
    fin_cases field
    · change DifferentiableAt ℝ (fun value : ℝ => 3 * value) (point 0)
      fun_prop
    · change DifferentiableAt ℝ (fun value : ℝ => value ^ 2) (point 0)
      fun_prop
  · intro point _
    constructor
    · intro axis
      simp [Generator.current, Generator.transport, firstCoordinateShift]
    · simp [divergence, coordinateDerivative, Generator.current, Generator.transport, firstCoordinateShift]
  · intro onShell
    have impossible := onShell.2 ![0] (Set.mem_univ _) 1
    norm_num [twoCoordinates] at impossible

end Countermodels

end PhysicsLogic.Papers.Noether1918.FiniteCurrents
