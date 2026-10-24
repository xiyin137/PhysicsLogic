import PhysicsLogic.Papers.Noether1918.ArbitraryFunctions

/-!
# Euler Identities and Equation Elimination

Noether's journal p. 239 describes dependence among field equations.
An identity involving derivatives does not, by itself, set a selected
Euler expression to zero. This interface separates the identity, the
remaining equations, a universal reconstruction calculation, and any
initial or boundary jets needed to remove the reconstruction kernel.

The recovery maps are mathematical data. Their zero-preservation and
reconstruction properties are explicit hypotheses, not stored proofs or
the desired equations evaluated on the actual history.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Noether1918.EulerDependence

open FiniteCurrents ArbitraryFunctions
open scoped BigOperators Topology ContDiff

abbrev Fields (dimension count : ℕ) := Fin count → Point dimension → ℝ

variable {n m r : ℕ}

def ZeroOn (field : Fields n m) (domain : Set (Point n)) : Prop :=
  ∀ component, ∀ point ∈ domain, field component point = 0

def SmoothOn (field : Fields n m) (domain : Set (Point n)) : Prop :=
  ∀ component, ContDiffOn ℝ ∞ (field component) domain

/-- Recovery may be pointwise, differential, or integral. Initial data
are actual selected Euler-expression jets at specified sites, not an
uninterpreted flag saying a constraint is satisfied. -/
structure Recovery (dimension fields selected : ℕ) where
  select : Fin selected → Fin fields
  fromIdentities : Fields dimension selected → Fields dimension selected
  fromRemaining : Fields dimension fields → Fields dimension selected
  initialCount : ℕ
  initialWord : Fin initialCount → List (Fin dimension)
  initialPoint : Fin initialCount → Point dimension → Point dimension
  initialCoefficient : Fin selected → Fin selected → Fin initialCount → Point dimension → ℝ

namespace Recovery

noncomputable def remainingField (recovery : Recovery n m r) (trial : Fields n m) : Fields n m :=
  fun field point => if field ∈ Set.range recovery.select then 0 else trial field point

noncomputable def initialContribution (recovery : Recovery n m r) (trial : Fields n m) : Fields n r :=
  fun selected point => ∑ other, ∑ datum,
    recovery.initialCoefficient selected other datum point *
      jet (recovery.initialWord datum) (trial (recovery.select other)) (recovery.initialPoint datum point)

def RemainingEquations (recovery : Recovery n m r) (system : System n m) : Prop :=
  system.RegularDomain ∧ ∀ field, field ∉ Set.range recovery.select →
    ∀ point ∈ system.domain, system.euler field point = 0

def SelectedEquations (recovery : Recovery n m r) (system : System n m) : Prop :=
  system.RegularDomain ∧ 0 < r ∧ Function.Injective recovery.select ∧
    ∀ selected, ∀ point ∈ system.domain, system.euler (recovery.select selected) point = 0

def InitialConstraints (recovery : Recovery n m r) (system : System n m) : Prop :=
  ∀ selected datum, ∀ point ∈ system.domain,
    jet (recovery.initialWord datum) (system.euler (recovery.select selected))
      (recovery.initialPoint datum point) = 0

/-- This is an operator identity on all smooth trial Euler fields, not
an assumption of the final zero equation on the chosen physical history. -/
def ReconstructionCalculation (recovery : Recovery n m r) (operator : Operator n m r)
    (domain : Set (Point n)) : Prop :=
  ∀ trial : Fields n m, SmoothOn trial domain → ∀ selected, ∀ point ∈ domain,
    trial (recovery.select selected) point =
      recovery.fromIdentities (operator.adjoint trial) selected point +
      recovery.fromRemaining (recovery.remainingField trial) selected point +
      recovery.initialContribution trial selected point

def Inputs (recovery : Recovery n m r) (system : System n m) (operator : Operator n m r) : Prop :=
  IsOpen system.domain ∧ Function.Injective recovery.select ∧ SmoothOn system.euler system.domain ∧
    (∀ datum, ∀ point ∈ system.domain, recovery.initialPoint datum point ∈ closure system.domain) ∧
    (∀ residual, ZeroOn residual system.domain → ZeroOn (recovery.fromIdentities residual) system.domain) ∧
    (∀ residual, ZeroOn residual system.domain → ZeroOn (recovery.fromRemaining residual) system.domain) ∧
    recovery.ReconstructionCalculation operator system.domain ∧ recovery.InitialConstraints system

theorem remaining_equations_annihilate_remaining_field (recovery : Recovery n m r)
    (system : System n m) (remaining : recovery.RemainingEquations system) :
    ZeroOn (recovery.remainingField system.euler) system.domain := by
  intro field point inside
  unfold remainingField
  split_ifs with selected
  · rfl
  · exact remaining.2 field selected point inside

theorem initial_constraints_annihilate_initial_contribution (recovery : Recovery n m r)
    (system : System n m) (initial : recovery.InitialConstraints system) :
    ZeroOn (recovery.initialContribution system.euler) system.domain := by
  intro selected point inside
  unfold initialContribution
  apply Finset.sum_eq_zero
  intro other _
  apply Finset.sum_eq_zero
  intro datum _
  rw [initial other datum point inside, mul_zero]

theorem identities_and_recovery_give_selected_equations (recovery : Recovery n m r)
    (system : System n m) (family : Family n m r) (positive : 0 < r)
    (identities : family.EquationSixteen system)
    (remaining : recovery.RemainingEquations system)
    (inputs : recovery.Inputs system family.variation) : recovery.SelectedEquations system := by
  obtain ⟨_, injective, smooth, _, identityZero, remainingZero, reconstruction, initial⟩ := inputs
  refine ⟨remaining.1, positive, injective, ?_⟩
  intro selected point inside
  have relationTerm := identityZero (family.variation.adjoint system.euler) identities selected point inside
  have remainingTerm := remainingZero (recovery.remainingField system.euler)
    (recovery.remaining_equations_annihilate_remaining_field system remaining) selected point inside
  have initialTerm := recovery.initial_constraints_annihilate_initial_contribution system initial selected point inside
  have equation := reconstruction system.euler smooth selected point inside
  rw [relationTerm, remainingTerm, initialTerm] at equation
  simpa using equation

theorem remaining_and_selected_equations_put_history_on_shell (recovery : Recovery n m r)
    (system : System n m) (remaining : recovery.RemainingEquations system)
    (selected : recovery.SelectedEquations system) : system.OnShell := by
  classical
  refine ⟨remaining.1, ?_⟩
  intro point inside field
  by_cases belongs : field ∈ Set.range recovery.select
  · obtain ⟨index, rfl⟩ := belongs
    exact selected.2.2.2 index point inside
  · exact remaining.2 field belongs point inside

end Recovery

/-- Locality of differentiation supplies the zero-preservation needed by
differential recovery operators. Values must vanish throughout an open
region, not just at the evaluation point. -/
theorem coordinate_derivative_zero_on_open (field : Point n → ℝ) (domain : Set (Point n))
    (openDomain : IsOpen domain) (zero : ∀ point ∈ domain, field point = 0)
    (point : Point n) (inside : point ∈ domain) (axis : Fin n) :
    coordinateDerivative field point axis = 0 := by
  have localZero : field =ᶠ[𝓝 point] (fun _ => 0) := by
    filter_upwards [openDomain.mem_nhds inside] with location member
    exact zero location member
  have path : ContinuousAt (fun value : ℝ => Function.update point axis value) (point axis) := by
    fun_prop
  have along : (fun value : ℝ => field (Function.update point axis value)) =ᶠ[𝓝 (point axis)]
      (fun _ => 0) := by
    simpa using localZero.comp_tendsto (by simpa using path.tendsto)
  simpa [coordinateDerivative] using along.deriv_eq

theorem jets_zero_on_open (word : List (Fin n)) (field : Point n → ℝ) (domain : Set (Point n))
    (openDomain : IsOpen domain) (zero : ∀ point ∈ domain, field point = 0) :
    ∀ point ∈ domain, jet word field point = 0 := by
  induction word with
  | nil => exact zero
  | cons axis tail ih => exact fun point inside =>
      coordinate_derivative_zero_on_open (jet tail field) domain openDomain ih point inside axis

theorem differential_recovery_preserves_zero (operator : Operator n r m)
    (domain : Set (Point n)) (openDomain : IsOpen domain)
    (field : Fields n m) (zero : ZeroOn field domain) :
    ZeroOn (operator.apply field) domain := by
  intro component point inside
  unfold Operator.apply
  apply Finset.sum_eq_zero
  intro input _
  apply Finset.sum_eq_zero
  intro term _
  rw [jets_zero_on_open (operator.word term) (field input) domain openDomain (zero input) point inside,
    mul_zero]

/-- A one-dimensional differential identity propagates the second
equation on the connected real line only after its initial value is fixed.
The opposite elimination uses differentiation and needs no such value. -/
theorem derivative_identity_and_initial_value_put_both_equations_on_shell
    (euler : Fields 1 2) (smooth : SmoothOn euler Set.univ)
    (identity : ∀ point, euler 0 point - coordinateDerivative (euler 1) point 0 = 0)
    (remaining : ∀ point, euler 0 point = 0)
    (initialTime : ℝ) (initial : euler 1 ![initialTime] = 0) :
    ZeroOn euler Set.univ := by
  have lineSmooth : ContDiff ℝ ∞ (fun time : ℝ => (![time] : Point 1)) := by
    apply contDiff_pi.mpr
    intro index
    fin_cases index
    exact contDiff_id
  have curveSmooth : ContDiff ℝ ∞ (fun time : ℝ => euler 1 ![time]) :=
    (contDiffOn_univ.mp (smooth 1)).comp lineSmooth
  have derivativeZero : ∀ time : ℝ, deriv (fun t : ℝ => euler 1 ![t]) time = 0 := by
    intro time
    have relation := identity ![time]
    rw [remaining ![time]] at relation
    have updated (value : ℝ) : Function.update (![time] : Point 1) 0 value = ![value] := by
      ext index
      fin_cases index
      simp
    simpa [coordinateDerivative, updated] using relation
  have constant := is_const_of_deriv_eq_zero
    (curveSmooth.differentiable (by simp)) derivativeZero
  intro field point _
  fin_cases field
  · exact remaining point
  · have coordinate : ![point 0] = point := by ext index; fin_cases index; rfl
    have value := constant (point 0) initialTime
    simpa [coordinate, initial] using value

namespace Countermodels

open ArbitraryFunctions.Countermodels

/-- This is a regular history of the gauge-invariant kinetic density,
not a pair of uninterpreted equation truth values. -/
noncomputable def constantResidual : System 1 2 where
  domain := Set.univ
  configuration := ![fun point => point 0, fun _ => 0]
  density := fun _ => 1/2
  euler := ![fun _ => 0, fun _ => -1]

theorem constant_residual_regular : constantResidual.RegularDomain := by
  refine ⟨by decide, by decide, Set.univ_nonempty, ?_⟩
  intro point _ field axis
  fin_cases field <;> fin_cases axis <;> simp [constantResidual]

theorem constant_residual_is_from_gauge_kinetic_density (time : ℝ) :
    constantResidual.density ![time] = (deriv (fun t : ℝ => t) time)^2 / 2 ∧
    constantResidual.euler 0 ![time] = -deriv (fun _ : ℝ => 1) time ∧
    constantResidual.euler 1 ![time] = -(deriv (fun t : ℝ => t) time) := by
  simp [constantResidual]

theorem differential_identity_does_not_remove_initial_constraint :
    constantResidual.RegularDomain ∧
    (∀ point, gaugeVariation.adjoint constantResidual.euler 0 point = 0) ∧
    (∀ point, constantResidual.euler 0 point = 0) ∧
    constantResidual.euler 1 ![0] ≠ 0 := by
  refine ⟨constant_residual_regular, ?_, fun _ => rfl, by norm_num [constantResidual]⟩
  intro point
  rw [gauge_adjoint]
  simp [constantResidual, coordinateDerivative]

theorem equation_at_one_point_does_not_supply_differential_elimination :
    accelerated.RegularDomain ∧
    (∀ point, gaugeVariation.adjoint accelerated.euler 0 point = 0) ∧
    accelerated.euler 1 ![0] = 0 ∧ accelerated.euler 0 ![0] ≠ 0 :=
  ⟨accelerated_regular, off_shell_gauge_identity.1,
    by norm_num [accelerated], by norm_num [accelerated]⟩

end Countermodels

end PhysicsLogic.Papers.Noether1918.EulerDependence
