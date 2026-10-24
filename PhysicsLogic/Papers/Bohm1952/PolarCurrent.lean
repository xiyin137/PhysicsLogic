import PhysicsLogic.Framework.Conservation
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Actual Polar Probability Current

Part I, p. 170, equations (5) and (7): density and phase are coordinate
fields, not freely assigned derivative readouts. The polar chart is open
and node-free. Local continuity does not supply an actual particle,
normalization, boundary conditions, a global flow, or relaxation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bohm1952.PolarCurrent

open PhysicsLogic.Framework
open scoped BigOperators

abbrev Point := CoordinateCurrent.Point 4
abbrev Space := Fin 3 → ℝ

def atTime (time : ℝ) (position : Space) : Point :=
  ![position 0, position 1, position 2, time]

def space (point : Point) : Space := fun axis => point axis.castSucc

theorem space_at_time (time : ℝ) (position : Space) : space (atTime time position) = position := by
  ext axis
  fin_cases axis <;> rfl

noncomputable def phaseGradient (phase : Point → ℝ) (point : Point) (axis : Fin 3) : ℝ :=
  CoordinateCurrent.coordinateDerivative phase point axis.castSucc

noncomputable def current (mass : ℝ) (density phase : Point → ℝ) : CoordinateCurrent.Current 4 :=
  fun point => ![density point * phaseGradient phase point 0 / mass,
    density point * phaseGradient phase point 1 / mass,
    density point * phaseGradient phase point 2 / mass, density point]

noncomputable def spatialDivergence (mass : ℝ) (density phase : Point → ℝ) (point : Point) : ℝ :=
  ∑ axis : Fin 3, CoordinateCurrent.coordinateDerivative
    (fun location => current mass density phase location axis.castSucc) point axis.castSucc

noncomputable def spatialLaplacian (amplitude : Point → ℝ) (point : Point) : ℝ :=
  ∑ axis : Fin 3, CoordinateCurrent.coordinateDerivative
    (fun location => CoordinateCurrent.coordinateDerivative amplitude location axis.castSucc)
    point axis.castSucc

structure Model where
  mass : ℝ
  hbar : ℝ
  density : Point → ℝ
  amplitude : Point → ℝ
  phase : Point → ℝ
  wave : Point → ℂ
  domain : Set Point

namespace Model

noncomputable def probabilityCurrent (model : Model) : CoordinateCurrent.Current 4 :=
  current model.mass model.density model.phase

noncomputable def velocity (model : Model) (point : Point) (axis : Fin 3) : ℝ :=
  phaseGradient model.phase point axis / model.mass

def RegularAt (model : Model) (point : Point) : Prop :=
  (∀ axis : Fin 4,
    DifferentiableAt ℝ (fun value => model.amplitude (Function.update point axis value)) (point axis) ∧
    DifferentiableAt ℝ (fun value => model.phase (Function.update point axis value)) (point axis) ∧
    DifferentiableAt ℝ (fun value => model.density (Function.update point axis value)) (point axis)) ∧
  (∀ axis : Fin 3, DifferentiableAt ℝ
    (fun value => CoordinateCurrent.coordinateDerivative model.amplitude
      (Function.update point axis.castSucc value) axis.castSucc) (point axis.castSucc)) ∧
  CoordinateCurrent.RegularAt model.probabilityCurrent point

def RegularDomain (model : Model) : Prop :=
  IsOpen model.domain ∧ model.domain.Nonempty ∧ ∀ point ∈ model.domain, model.RegularAt point

def NodeFree (model : Model) : Prop := ∀ point ∈ model.domain, model.amplitude point ≠ 0

def PolarRepresentation (model : Model) : Prop :=
  ∀ point ∈ model.domain, 0 ≤ model.amplitude point ∧
    model.wave point = (model.amplitude point : ℂ) *
      Complex.exp (((model.phase point / model.hbar : ℝ) : ℂ) * Complex.I)

def DensityAmplitudeIdentity (model : Model) : Prop :=
  ∀ point ∈ model.domain, model.density point = model.amplitude point ^ 2

def EquationFive (model : Model) : Prop :=
  ∀ point ∈ model.domain, CoordinateCurrent.coordinateDerivative model.density point 3 +
    spatialDivergence model.mass model.density model.phase point = 0

/-- A local Born-current result. It does not assert total probability one. -/
def BornCurrentResult (model : Model) : Prop :=
  0 < model.mass ∧ 0 < model.hbar ∧ model.RegularDomain ∧ model.NodeFree ∧
    model.DensityAmplitudeIdentity ∧ model.PolarRepresentation ∧
    (∀ point ∈ model.domain, model.density point = Complex.normSq (model.wave point)) ∧
    CoordinateCurrent.NonvacuousLocalBalance model.probabilityCurrent model.domain

theorem polar_representation_identifies_born_density (model : Model)
    (polar : model.PolarRepresentation) (density : model.DensityAmplitudeIdentity) :
    ∀ point ∈ model.domain, model.density point = Complex.normSq (model.wave point) := by
  intro point inside
  rw [density point inside, (polar point inside).2, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  ring

theorem equation_five_gives_actual_local_balance (model : Model)
    (regular : model.RegularDomain) (equation : model.EquationFive) :
    CoordinateCurrent.NonvacuousLocalBalance model.probabilityCurrent model.domain := by
  refine ⟨by norm_num, regular.2.1, fun point inside => ⟨(regular.2.2 point inside).2.2, ?_⟩⟩
  have split : CoordinateCurrent.divergence model.probabilityCurrent point =
      spatialDivergence model.mass model.density model.phase point +
        CoordinateCurrent.coordinateDerivative model.density point 3 := by
    simp only [CoordinateCurrent.divergence, spatialDivergence, Fin.sum_univ_four, Fin.sum_univ_three]
    rfl
  rw [split, add_comm]
  exact equation point inside

theorem polar_equations_give_born_current (model : Model)
    (mass : 0 < model.mass) (hbar : 0 < model.hbar)
    (regular : model.RegularDomain) (nodeFree : model.NodeFree)
    (polar : model.PolarRepresentation) (density : model.DensityAmplitudeIdentity)
    (equation : model.EquationFive) : model.BornCurrentResult :=
  ⟨mass, hbar, regular, nodeFree, density, polar, model.polar_representation_identifies_born_density polar density,
    model.equation_five_gives_actual_local_balance regular equation⟩

theorem current_is_density_times_guidance_velocity (model : Model) (point : Point) (axis : Fin 3) :
    model.probabilityCurrent point axis.castSucc = model.density point * model.velocity point axis := by
  fin_cases axis <;> simp [probabilityCurrent, current, velocity, mul_div_assoc]

theorem born_current_has_positive_density (model : Model) (result : model.BornCurrentResult)
    (point : Point) (inside : point ∈ model.domain) : 0 < model.density point := by
  rw [result.2.2.2.2.1 point inside]
  exact sq_pos_of_ne_zero (result.2.2.2.1 point inside)

end Model

namespace Countermodels

/-- A smooth stationary wave with a nodal plane; no global normalization is claimed. -/
noncomputable def nodeProfile : Model where
  mass := 1
  hbar := 1
  density := fun point => point 0 ^ 4
  amplitude := fun point => point 0 ^ 2
  phase := fun _ => 0
  wave := fun point => (point 0 ^ 2 : ℝ)
  domain := Set.univ

theorem node_profile_current (point : Point) :
    nodeProfile.probabilityCurrent point = ![0, 0, 0, point 0 ^ 4] := by
  simp [Model.probabilityCurrent, current, nodeProfile, phaseGradient, CoordinateCurrent.coordinateDerivative]

theorem smooth_conserved_born_density_does_not_remove_nodes :
    (∀ point, nodeProfile.density point = Complex.normSq (nodeProfile.wave point)) ∧
      CoordinateCurrent.NonvacuousLocalBalance nodeProfile.probabilityCurrent nodeProfile.domain ∧
      ¬nodeProfile.BornCurrentResult := by
  refine ⟨?_, ⟨by norm_num, Set.univ_nonempty, ?_⟩, ?_⟩
  · intro point
    simp [nodeProfile, Complex.normSq_ofReal]
    ring
  · intro point _
    constructor
    · intro axis
      simp_rw [node_profile_current]
      fin_cases axis <;> simp [Function.update]
    · unfold CoordinateCurrent.divergence CoordinateCurrent.coordinateDerivative
      simp_rw [node_profile_current]
      simp [Fin.sum_univ_four, Function.update]
  · intro result
    exact (result.2.2.2.1 0 (Set.mem_univ _)) (by simp [nodeProfile])

end Countermodels
end PhysicsLogic.Papers.Bohm1952.PolarCurrent
