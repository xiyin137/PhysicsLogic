import PhysicsLogic.Papers.Noether1918.FiniteCurrents

/-!
# One-Dimensional Noether First Integrals

Journal pp. 239 and 245 pass from Div B = 0 to B = constant in one
independent variable. Constancy is on a connected history domain, not a
common value across disconnected domains or across different solutions.
The resulting family need not be functionally independent. That possibility
is demonstrated by actual momentum and energy currents, not a proof-valued
flag imposed on every physical system.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Noether1918.FirstIntegrals

open FiniteCurrents
open scoped Topology BigOperators

variable {n m r : ℕ}

def DomainInputs (domain : Set (Point n)) : Prop :=
  IsOpen domain ∧ IsPreconnected domain

def FamilyResult (system : System n m) (currents : Fin r → Current n) : Prop :=
  n = 1 ∧ 0 < r ∧ system.RegularDomain ∧
    ∀ relation, ∃ value : ℝ, ∀ point ∈ system.domain, ∀ axis, currents relation point axis = value

def line (time : ℝ) : Point 1 := fun _ => time

theorem line_of_coordinate (point : Point 1) : line (point 0) = point := by
  ext index
  fin_cases index
  rfl

theorem update_on_line (point : Point 1) (axis : Fin 1) (value : ℝ) :
    Function.update point axis value = line value := by
  ext index
  fin_cases index
  fin_cases axis
  simp [line]

theorem local_balance_on_connected_line_has_constant_value (current : Current 1)
    (domain : Set (Point 1)) (inputs : DomainInputs domain)
    (balance : PhysicsLogic.Framework.CoordinateCurrent.LocalBalanceOn current domain) :
    ∃ value : ℝ, ∀ point ∈ domain, ∀ axis, current point axis = value := by
  let times : Set ℝ := line ⁻¹' domain
  have openTimes : IsOpen times := inputs.1.preimage (by unfold line; fun_prop)
  have timesImage : times = (fun point : Point 1 => point 0) '' domain := by
    ext time
    constructor
    · intro inside
      exact ⟨line time, inside, rfl⟩
    · rintro ⟨point, inside, rfl⟩
      simpa only [times, Set.mem_preimage, line_of_coordinate] using inside
  have connectedTimes : IsPreconnected times := by
    rw [timesImage]
    exact inputs.2.image _ (continuous_apply 0).continuousOn
  have differentiable : DifferentiableOn ℝ (fun time => current (line time) 0) times := by
    intro time inside
    have regular := (balance (line time) inside).1 0
    have along : DifferentiableAt ℝ (fun value => current (line value) 0) time := by
      simpa only [update_on_line, line] using regular
    exact along.differentiableWithinAt
  have zero : times.EqOn (deriv (fun time => current (line time) 0)) 0 := by
    intro time inside
    have divergenceZero := (balance (line time) inside).2
    simpa [divergence, coordinateDerivative, update_on_line, line] using divergenceZero
  obtain ⟨value, constant⟩ := openTimes.exists_is_const_of_deriv_eq_zero connectedTimes differentiable zero
  refine ⟨value, ?_⟩
  intro point inside axis
  fin_cases axis
  have member : point 0 ∈ times := by
    simpa only [times, Set.mem_preimage, line_of_coordinate] using inside
  simpa only [line_of_coordinate] using constant (point 0) member

theorem local_conservation_gives_first_integrals (system : System n m)
    (currents : Fin r → Current n) (dimension : n = 1) (positive : 0 < r)
    (inputs : DomainInputs system.domain)
    (conserved : ∀ relation, system.LocalConservation (currents relation)) :
    FamilyResult system currents := by
  subst n
  refine ⟨rfl, positive, (conserved ⟨0, positive⟩).1, ?_⟩
  intro relation
  exact local_balance_on_connected_line_has_constant_value (currents relation) system.domain
    inputs (conserved relation).2

theorem first_integrals_retain_values_at_two_times (system : System n m)
    (currents : Fin r → Current n) (result : FamilyResult system currents)
    (relation : Fin r) (first second : Point n)
    (firstInside : first ∈ system.domain) (secondInside : second ∈ system.domain) (axis : Fin n) :
    currents relation first axis = currents relation second axis := by
  obtain ⟨value, constant⟩ := result.2.2.2 relation
  exact (constant first firstInside axis).trans (constant second secondInside axis).symm

namespace Countermodels

noncomputable def freeParticle (position velocity : ℝ) : System 1 1 where
  domain := Set.univ
  configuration := fun _ point => position + velocity * point 0
  density := fun _ => velocity^2 / 2
  euler := fun _ _ => 0

noncomputable def translation (velocity : ℝ) (relation : Fin 2) : Generator 1 1 where
  deltaX := fun _ _ => if relation = 0 then 0 else 1
  deltaU := fun _ _ => if relation = 0 then 1 else 0
  boundaryTerm := fun _ _ => if relation = 0 then -velocity else velocity^2
  densityVariation := fun _ => 0

noncomputable def particleCurrents (position velocity : ℝ) : Fin 2 → Current 1 :=
  fun relation => (translation velocity relation).current (freeParticle position velocity)

theorem free_particle_kinetic_density_and_euler (position velocity time : ℝ) :
    (freeParticle position velocity).density (line time) =
      (deriv (fun t => position + velocity * t) time)^2 / 2 ∧
    (freeParticle position velocity).euler 0 (line time) = -deriv (fun _ : ℝ => velocity) time := by
  have derivative : deriv (fun t : ℝ => position + velocity * t) time = velocity := by
    simpa using (((hasDerivAt_id time).const_mul velocity).const_add position).deriv
  simp [freeParticle, derivative]

/-- With B=A-f delta x, the spatial-translation current is the negative
canonical momentum; the time-translation current is the energy. -/
theorem particle_currents_are_momentum_and_energy (position velocity : ℝ) (point : Point 1) :
    particleCurrents position velocity 0 point 0 = -velocity ∧
    particleCurrents position velocity 1 point 0 = velocity^2 / 2 := by
  simp [particleCurrents, translation, Generator.current, Generator.transport, freeParticle]
  ring

theorem independent_space_and_time_translations (velocity : ℝ) (point : Point 1)
    (spaceWeight timeWeight : ℝ)
    (coordinate : spaceWeight * (translation velocity 0).deltaX point 0 +
      timeWeight * (translation velocity 1).deltaX point 0 = 0)
    (field : spaceWeight * (translation velocity 0).deltaU 0 point +
      timeWeight * (translation velocity 1).deltaU 0 point = 0) :
    spaceWeight = 0 ∧ timeWeight = 0 := by
  simpa [translation] using And.intro field coordinate

theorem free_particle_has_first_integrals (position velocity : ℝ) :
    FamilyResult (freeParticle position velocity) (particleCurrents position velocity) := by
  apply local_conservation_gives_first_integrals _ _ rfl (by decide)
    ⟨isOpen_univ, isPreconnected_univ⟩
  intro relation
  refine ⟨⟨by decide, by decide, Set.univ_nonempty, ?_⟩, ?_⟩
  · intro point _ field axis
    fin_cases field
    fin_cases axis
    simp [freeParticle]
    fun_prop
  · intro point _
    constructor
    · intro axis
      simp [particleCurrents, translation, Generator.current, Generator.transport, freeParticle]
    · simp [particleCurrents, translation, Generator.current, Generator.transport, freeParticle,
        divergence, coordinateDerivative]

theorem momentum_and_energy_have_a_nonlinear_relation :
    (∀ position velocity, FamilyResult (freeParticle position velocity) (particleCurrents position velocity)) ∧
    (∀ position velocity point,
      2 * particleCurrents position velocity 1 point 0 =
        (particleCurrents position velocity 0 point 0)^2) ∧
    particleCurrents 0 1 0 (line 0) 0 ≠ particleCurrents 0 2 0 (line 0) 0 := by
  refine ⟨free_particle_has_first_integrals, ?_, ?_⟩
  · intro position velocity point
    rw [(particle_currents_are_momentum_and_energy position velocity point).1,
      (particle_currents_are_momentum_and_energy position velocity point).2]
    ring
  · rw [(particle_currents_are_momentum_and_energy 0 1 (line 0)).1,
      (particle_currents_are_momentum_and_energy 0 2 (line 0)).1]
    norm_num

theorem first_integrals_do_not_set_the_current_to_zero :
    FamilyResult (freeParticle 0 2) (particleCurrents 0 2) ∧
    particleCurrents 0 2 0 (line 0) 0 ≠ 0 := by
  refine ⟨free_particle_has_first_integrals 0 2, ?_⟩
  rw [(particle_currents_are_momentum_and_energy 0 2 (line 0)).1]
  norm_num

def disconnectedDomain : Set (Point 1) := {point | point 0 ≠ 0}

noncomputable def splitCurrent : Current 1 := fun point _ => if point 0 < 0 then 2 else 3

theorem split_current_derivative (time : ℝ) (nonzero : time ≠ 0) :
    HasDerivAt (fun value : ℝ => if value < 0 then (2 : ℝ) else 3) 0 time := by
  apply (hasDerivAt_const time (if time < 0 then (2 : ℝ) else 3)).congr_of_eventuallyEq
  by_cases negative : time < 0
  · filter_upwards [eventually_lt_nhds negative] with value below
    simp [negative, below]
  · have positive : 0 < time := lt_of_le_of_ne (le_of_not_gt negative) (Ne.symm nonzero)
    filter_upwards [eventually_gt_nhds positive] with value above
    simp [negative, not_lt.mpr above.le]

theorem disconnected_local_balance_does_not_give_a_single_constant :
    IsOpen disconnectedDomain ∧
    PhysicsLogic.Framework.CoordinateCurrent.NonvacuousLocalBalance splitCurrent disconnectedDomain ∧
    ¬(∃ value : ℝ, ∀ point ∈ disconnectedDomain, splitCurrent point 0 = value) := by
  refine ⟨isOpen_ne_fun (continuous_apply 0) continuous_const,
    ⟨by decide, ⟨line 1, by norm_num [disconnectedDomain, line]⟩, ?_⟩, ?_⟩
  · intro point inside
    have derivative := split_current_derivative (point 0) inside
    constructor
    · intro axis
      fin_cases axis
      simpa [splitCurrent] using derivative.differentiableAt
    · simpa [divergence, coordinateDerivative, splitCurrent] using derivative.deriv
  · rintro ⟨value, constant⟩
    have left := constant (line (-1)) (by norm_num [disconnectedDomain, line])
    have right := constant (line 1) (by norm_num [disconnectedDomain, line])
    norm_num [splitCurrent, line] at left right
    linarith

theorem empty_history_domain_does_not_realize_first_integrals :
    PhysicsLogic.Framework.CoordinateCurrent.LocalBalanceOn (particleCurrents 0 1 0) ∅ ∧
    ¬FamilyResult {freeParticle 0 1 with domain := ∅} (particleCurrents 0 1) := by
  refine ⟨fun _ inside => False.elim (Set.notMem_empty _ inside), ?_⟩
  intro result
  exact Set.not_nonempty_empty result.2.2.1.2.2.1

end Countermodels

end PhysicsLogic.Papers.Noether1918.FirstIntegrals
