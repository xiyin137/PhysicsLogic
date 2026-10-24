import PhysicsLogic.Framework.Conservation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Coordinate Current And Integral Balance

Einstein's equations (52a), (55), and (56) use ordinary coordinate
derivatives of the matter-plus-gravity complex, not a covariant divergence
of matter alone. Equation (49a), reused after (56), integrates the same
current over a fixed spatial volume and uses inward boundary normals.

The metric identity and the differentiated field equation remain named
mathematical inputs. So do differentiation under the volume integral and
the application of Gauss's theorem. No tensor transformation law, boundary
independence, or constancy of the enclosed charge is inferred from a name.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Einstein1916.CoordinateBalance

open MeasureTheory
open scoped BigOperators

abbrev Point := PhysicsLogic.Framework.CoordinateCurrent.Point 4
abbrev Space := Fin 3 → ℝ
abbrev Current := PhysicsLogic.Framework.CoordinateCurrent.Current 4

export PhysicsLogic.Framework.CoordinateCurrent
  (coordinateDerivative RegularAt divergence LocalBalanceOn)

def NonvacuousLocalBalance (current : Current) (domain : Set Point) : Prop :=
  domain.Nonempty ∧ LocalBalanceOn current domain

/-- One selected lower energy-momentum index of equation (52a). -/
structure DifferentialSource where
  coupling : ℝ
  matter : Current
  gravity : Current
  potential : Fin 4 → Fin 4 → Point → ℝ
  domain : Set Point

namespace DifferentialSource

def total (source : DifferentialSource) : Current :=
  fun point axis => source.gravity point axis + source.matter point axis

noncomputable def potentialDivergence (source : DifferentialSource)
    (component : Fin 4) (point : Point) : ℝ :=
  ∑ axis, coordinateDerivative (source.potential axis component) point axis

noncomputable def doubleDivergence (source : DifferentialSource) (point : Point) : ℝ :=
  ∑ component, coordinateDerivative (source.potentialDivergence component) point component

/-- The selected differentiated equation (52a), not its conservation conclusion. -/
def DifferentiatedFieldEquation (source : DifferentialSource) : Prop :=
  ∀ point ∈ source.domain,
    source.doubleDivergence point = -source.coupling * divergence source.total point

/-- Equation (55) is the separate metric identity in the selected coordinates. -/
def MetricIdentity (source : DifferentialSource) : Prop :=
  ∀ point ∈ source.domain, source.doubleDivergence point = 0

def PotentialRegularOn (source : DifferentialSource) : Prop :=
  ∀ point ∈ source.domain,
    (∀ axis component, DifferentiableAt ℝ
      (fun value => source.potential axis component (Function.update point axis value)) (point axis)) ∧
    (∀ component, DifferentiableAt ℝ
      (fun value => source.potentialDivergence component (Function.update point component value))
        (point component))

def DifferentialInput (source : DifferentialSource) : Prop :=
  source.domain.Nonempty ∧ source.coupling ≠ 0 ∧
    (∀ point ∈ source.domain, RegularAt source.total point) ∧
    source.PotentialRegularOn ∧ source.DifferentiatedFieldEquation ∧ source.MetricIdentity

theorem field_equation_and_metric_identity_give_local_balance
    (source : DifferentialSource) (input : source.DifferentialInput) :
    NonvacuousLocalBalance source.total source.domain := by
  obtain ⟨inhabited, nonzero, regular, _potentialRegular, equation, identity⟩ := input
  have balance := PhysicsLogic.Framework.CoordinateCurrent.nonvacuous_balance_of_scaled_divergence
    source.total source.domain (-source.coupling) (by decide) inhabited regular (neg_ne_zero.mpr nonzero)
    (fun point selected => (equation point selected).symm.trans (identity point selected))
  exact ⟨balance.2.1, balance.2.2⟩

end DifferentialSource

def atTime (time : ℝ) (position : Space) : Point :=
  ![position 0, position 1, position 2, time]

noncomputable def spatialDivergence (current : Current) (time : ℝ) (position : Space) : ℝ :=
  ∑ axis : Fin 3, coordinateDerivative (fun point => current point axis.castSucc)
    (atTime time position) axis.castSucc

theorem divergence_splits_into_space_and_time (current : Current) (time : ℝ)
    (position : Space) :
    divergence current (atTime time position) = spatialDivergence current time position +
      coordinateDerivative (fun point => current point 3) (atTime time position) 3 := by
  simp only [divergence, spatialDivergence, Fin.sum_univ_four, Fin.sum_univ_three]
  rfl

/-- Surface measure and normal belong to a selected fixed spatial region.
Their geometric validity and Gauss formula are not consequences of this data. -/
structure Region where
  interior : Set Space
  surfaceMeasure : Measure Space
  inwardNormal : Space → Fin 3 → ℝ

namespace Region

def VolumeDomain (region : Region) : Prop :=
  MeasurableSet region.interior ∧ 0 < volume region.interior ∧ volume region.interior ≠ ⊤

noncomputable def charge (region : Region) (current : Current) (time : ℝ) : ℝ :=
  ∫ position in region.interior, current (atTime time position) 3

noncomputable def inwardFlux (region : Region) (current : Current) (time : ℝ) : ℝ :=
  ∫ position, (∑ axis : Fin 3,
    current (atTime time position) axis.castSucc * region.inwardNormal position axis)
      ∂region.surfaceMeasure

noncomputable def outwardFlux (region : Region) (current : Current) (time : ℝ) : ℝ :=
  ∫ position, (∑ axis : Fin 3,
    current (atTime time position) axis.castSucc * -region.inwardNormal position axis)
      ∂region.surfaceMeasure

/-- The analytic input identifies the derivative of the same volume charge. -/
def VolumeDifferentiation (region : Region) (current : Current) (time : ℝ) : Prop :=
  HasDerivAt (region.charge current)
    (∫ position in region.interior,
      coordinateDerivative (fun point => current point 3) (atTime time position) 3) time

/-- Gauss's theorem for this current and region, with the original inward sign. -/
def GaussCalculation (region : Region) (current : Current) (time : ℝ) : Prop :=
  (∫ position in region.interior, spatialDivergence current time position) =
    -region.inwardFlux current time

def IntegralInput (region : Region) (current : Current) (domain : Set Point)
    (time : ℝ) : Prop :=
  region.VolumeDomain ∧
    (∀ position ∈ region.interior, atTime time position ∈ domain) ∧
    IntegrableOn (fun position => current (atTime time position) 3) region.interior ∧
    IntegrableOn (fun position => coordinateDerivative (fun point => current point 3)
      (atTime time position) 3) region.interior ∧
    IntegrableOn (spatialDivergence current time) region.interior ∧
    Integrable (fun position => ∑ axis : Fin 3,
      current (atTime time position) axis.castSucc * region.inwardNormal position axis)
        region.surfaceMeasure ∧
    region.VolumeDifferentiation current time ∧ region.GaussCalculation current time

/-- Equation (49a) is a balance equation, not an assertion of zero boundary flux. -/
def IntegralBalance (region : Region) (current : Current) (time : ℝ) : Prop :=
  region.VolumeDomain ∧
    HasDerivAt (region.charge current) (region.inwardFlux current time) time

theorem local_balance_and_integral_inputs_give_equation_49a
    (region : Region) (current : Current) (domain : Set Point) (time : ℝ)
    (localBalance : LocalBalanceOn current domain)
    (input : region.IntegralInput current domain time) :
    region.IntegralBalance current time := by
  have pointwise : ∀ position ∈ region.interior,
      coordinateDerivative (fun point => current point 3) (atTime time position) 3 =
        -spatialDivergence current time position := by
    intro position inside
    have balance := (localBalance _ (input.2.1 position inside)).2
    rw [divergence_splits_into_space_and_time] at balance
    linarith
  have integrated : (∫ position in region.interior,
      coordinateDerivative (fun point => current point 3) (atTime time position) 3) =
        region.inwardFlux current time := by
    calc
      _ = ∫ position in region.interior, -spatialDivergence current time position :=
        setIntegral_congr_fun input.1.1 pointwise
      _ = -(∫ position in region.interior, spatialDivergence current time position) := integral_neg _
      _ = _ := by rw [input.2.2.2.2.2.2.2, neg_neg]
  exact ⟨input.1, integrated ▸ input.2.2.2.2.2.2.1⟩

theorem reversing_normals_reverses_flux (region : Region) (current : Current) (time : ℝ) :
    region.outwardFlux current time = -region.inwardFlux current time := by
  unfold outwardFlux inwardFlux
  simp_rw [mul_neg, Finset.sum_neg_distrib]
  exact integral_neg _

theorem integral_balance_has_outward_sign (region : Region) (current : Current) (time : ℝ)
    (balance : region.IntegralBalance current time) :
    deriv (region.charge current) time = -region.outwardFlux current time := by
  rw [balance.2.deriv, region.reversing_normals_reverses_flux, neg_neg]

theorem zero_charge_derivative_iff_zero_flux (region : Region) (current : Current) (time : ℝ)
    (balance : region.IntegralBalance current time) :
    deriv (region.charge current) time = 0 ↔ region.inwardFlux current time = 0 := by
  rw [balance.2.deriv]

/-- Accumulated inward transport over an oriented time interval. This is a
calculus consequence of (49a), not a separate formula printed by Einstein. -/
noncomputable def netInwardTransport (region : Region) (current : Current)
    (start finish : ℝ) : ℝ :=
  ∫ time in start..finish, region.inwardFlux current time

theorem integral_balance_gives_finite_time_budget
    (region : Region) (current : Current) (start finish : ℝ)
    (balance : ∀ time ∈ Set.uIcc start finish, region.IntegralBalance current time)
    (integrableFlux : IntervalIntegrable (region.inwardFlux current) volume start finish) :
    region.charge current finish - region.charge current start =
      region.netInwardTransport current start finish := by
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun time inside => (balance time inside).2) integrableFlux).symm

theorem zero_net_transport_iff_equal_endpoint_charges
    (region : Region) (current : Current) (start finish : ℝ)
    (balance : ∀ time ∈ Set.uIcc start finish, region.IntegralBalance current time)
    (integrableFlux : IntervalIntegrable (region.inwardFlux current) volume start finish) :
    region.netInwardTransport current start finish = 0 ↔
      region.charge current finish = region.charge current start := by
  rw [← region.integral_balance_gives_finite_time_budget current start finish balance integrableFlux]
  exact sub_eq_zero

theorem reversing_time_reverses_net_transport
    (region : Region) (current : Current) (start finish : ℝ) :
    region.netInwardTransport current finish start =
      -region.netInwardTransport current start finish :=
  intervalIntegral.integral_symm _ _

theorem zero_flux_throughout_interval_makes_charge_constant
    (region : Region) (current : Current) (start finish : ℝ)
    (balance : ∀ time ∈ Set.Icc start finish, region.IntegralBalance current time)
    (noFlux : ∀ time ∈ Set.Icc start finish, region.inwardFlux current time = 0) :
    ∀ time ∈ Set.Icc start finish, region.charge current time = region.charge current start := by
  apply constant_of_has_deriv_right_zero
  · intro time inside
    exact (balance time inside).2.continuousAt.continuousWithinAt
  · intro time inside
    have closed : time ∈ Set.Icc start finish := ⟨inside.1, inside.2.le⟩
    have derivative := (balance time closed).2
    rw [noFlux time closed] at derivative
    exact derivative.hasDerivWithinAt

end Region

namespace Countermodels

/-- A growing density without spatial transport has nonzero divergence. -/
def accumulatingCurrent : Current := fun point => ![0, 0, 0, point 3]

theorem accumulating_current_is_regular (point : Point) : RegularAt accumulatingCurrent point := by
  intro axis
  fin_cases axis <;> simp [accumulatingCurrent, Function.update]

theorem accumulating_current_has_unit_divergence (point : Point) :
    divergence accumulatingCurrent point = 1 := by
  simp only [divergence, Fin.sum_univ_four]
  change deriv (fun _ : ℝ => (0 : ℝ)) (point 0) +
    deriv (fun _ : ℝ => (0 : ℝ)) (point 1) +
    deriv (fun _ : ℝ => (0 : ℝ)) (point 2) + deriv (fun value : ℝ => value) (point 3) = 1
  simp

def zeroCoupling : DifferentialSource where
  coupling := 0
  matter := accumulatingCurrent
  gravity := fun _ _ => 0
  potential := fun _ _ _ => 0
  domain := Set.univ

theorem zero_coupling_does_not_determine_current_balance :
    zeroCoupling.domain.Nonempty ∧
      (∀ point ∈ zeroCoupling.domain, RegularAt zeroCoupling.total point) ∧
      zeroCoupling.DifferentiatedFieldEquation ∧ zeroCoupling.MetricIdentity ∧
      ¬LocalBalanceOn zeroCoupling.total zeroCoupling.domain := by
  have current : zeroCoupling.total = accumulatingCurrent := by
    funext point axis
    simp [DifferentialSource.total, zeroCoupling]
  refine ⟨Set.univ_nonempty, ?_, ?_, ?_, ?_⟩
  · simpa only [current] using fun point (_ : point ∈ zeroCoupling.domain) =>
      accumulating_current_is_regular point
  · intro point _
    simp [DifferentialSource.doubleDivergence, DifferentialSource.potentialDivergence,
      coordinateDerivative, zeroCoupling]
  · intro point _
    simp [DifferentialSource.doubleDivergence, DifferentialSource.potentialDivergence,
      coordinateDerivative, zeroCoupling]
  · intro balanced
    have impossible := (balanced 0 (Set.mem_univ _)).2
    rw [current, accumulating_current_has_unit_divergence] at impossible
    norm_num at impossible

/-- An arbitrary potential may obey the differentiated source equation but
fail the metric identity. This is not asserted to arise from a metric. -/
noncomputable def missingIdentity : DifferentialSource where
  coupling := 1
  matter := accumulatingCurrent
  gravity := fun _ _ => 0
  potential := fun _ _ point => -(point 3) ^ 2 / 2
  domain := Set.univ

theorem arbitrary_potential_has_computed_first_divergence (component : Fin 4) (point : Point) :
    missingIdentity.potentialDivergence component point = -point 3 := by
  simp only [DifferentialSource.potentialDivergence, Fin.sum_univ_four]
  change deriv (fun _ : ℝ => -(point 3) ^ 2 / 2) (point 0) +
    deriv (fun _ : ℝ => -(point 3) ^ 2 / 2) (point 1) +
    deriv (fun _ : ℝ => -(point 3) ^ 2 / 2) (point 2) +
    deriv (fun value : ℝ => -value ^ 2 / 2) (point 3) = -point 3
  simp [deriv_div_const]
  ring

theorem arbitrary_potential_has_nonzero_double_divergence (point : Point) :
    missingIdentity.doubleDivergence point = -1 := by
  unfold DifferentialSource.doubleDivergence coordinateDerivative
  simp_rw [arbitrary_potential_has_computed_first_divergence]
  simp only [Fin.sum_univ_four]
  change deriv (fun _ : ℝ => -point 3) (point 0) +
    deriv (fun _ : ℝ => -point 3) (point 1) +
    deriv (fun _ : ℝ => -point 3) (point 2) +
    deriv (fun value : ℝ => -value) (point 3) = -1
  simp

theorem differentiated_equation_does_not_supply_metric_identity_or_balance :
    missingIdentity.domain.Nonempty ∧ missingIdentity.coupling ≠ 0 ∧
      (∀ point ∈ missingIdentity.domain, RegularAt missingIdentity.total point) ∧
      missingIdentity.DifferentiatedFieldEquation ∧
      ¬missingIdentity.MetricIdentity ∧
      ¬LocalBalanceOn missingIdentity.total missingIdentity.domain := by
  have current : missingIdentity.total = accumulatingCurrent := by
    funext point axis
    simp [DifferentialSource.total, missingIdentity]
  refine ⟨Set.univ_nonempty, by norm_num [missingIdentity], ?_, ?_, ?_, ?_⟩
  · simpa only [current] using fun point (_ : point ∈ missingIdentity.domain) =>
      accumulating_current_is_regular point
  · intro point _
    rw [arbitrary_potential_has_nonzero_double_divergence, current,
      accumulating_current_has_unit_divergence]
    norm_num [missingIdentity]
  · intro identity
    have impossible := identity 0 (Set.mem_univ _)
    rw [arbitrary_potential_has_nonzero_double_divergence] at impossible
    norm_num at impossible
  · intro balanced
    have impossible := (balanced 0 (Set.mem_univ _)).2
    rw [current, accumulating_current_has_unit_divergence] at impossible
    norm_num at impossible

/-- An affine, spatially uniform density with a compensating linear current. -/
noncomputable def fillingCurrent : Current := fun point =>
  ![-point 0 / 3, -point 1 / 3, -point 2 / 3, 2 + point 3]

theorem filling_current_is_regular (point : Point) : RegularAt fillingCurrent point := by
  intro axis
  fin_cases axis <;> simp [fillingCurrent, Function.update] <;> fun_prop

theorem filling_current_has_local_balance : NonvacuousLocalBalance fillingCurrent Set.univ := by
  refine ⟨Set.univ_nonempty, fun point _ => ⟨filling_current_is_regular point, ?_⟩⟩
  have timeDerivative : deriv (fun value : ℝ => 2 + value) (point 3) = 1 :=
    ((hasDerivAt_id (point 3)).const_add 2).deriv
  simp only [divergence, Fin.sum_univ_four]
  change deriv (fun value : ℝ => -value / 3) (point 0) +
    deriv (fun value : ℝ => -value / 3) (point 1) +
    deriv (fun value : ℝ => -value / 3) (point 2) +
    deriv (fun value : ℝ => 2 + value) (point 3) = 0
  norm_num [deriv_div_const, timeDerivative]

theorem filling_current_spatial_divergence (time : ℝ) (position : Space) :
    spatialDivergence fillingCurrent time position = -1 := by
  simp only [spatialDivergence, Fin.sum_univ_three]
  change deriv (fun value : ℝ => -value / 3) (position 0) +
    deriv (fun value : ℝ => -value / 3) (position 1) +
    deriv (fun value : ℝ => -value / 3) (position 2) = -1
  norm_num [deriv_div_const]

noncomputable def unitBox : Region where
  interior := Set.Icc (0 : Space) 1
  surfaceMeasure := 0
  inwardNormal := fun _ _ => 0

theorem unit_box_has_positive_finite_volume : unitBox.VolumeDomain := by
  refine ⟨measurableSet_Icc, ?_, ?_⟩ <;>
    simp [unitBox, Real.volume_Icc_pi]

theorem filling_current_charge_is_computed (time : ℝ) :
    unitBox.charge fillingCurrent time = 2 + time := by
  simp [Region.charge, unitBox, fillingCurrent, atTime, Measure.real, Real.volume_Icc_pi]

/-- The volume alone is used here. No Gauss claim is made for the unassigned
surface data; supplying a zero surface measure would fail that analytic input. -/
theorem local_balance_does_not_make_the_enclosed_charge_constant :
    NonvacuousLocalBalance fillingCurrent Set.univ ∧ unitBox.VolumeDomain ∧
      unitBox.charge fillingCurrent 0 ≠ unitBox.charge fillingCurrent 1 := by
  refine ⟨filling_current_has_local_balance, unit_box_has_positive_finite_volume, ?_⟩
  rw [filling_current_charge_is_computed, filling_current_charge_is_computed]
  norm_num

theorem zero_surface_readout_does_not_supply_gauss :
    NonvacuousLocalBalance fillingCurrent Set.univ ∧
      unitBox.inwardFlux fillingCurrent 0 = 0 ∧
      ¬unitBox.GaussCalculation fillingCurrent 0 := by
  refine ⟨filling_current_has_local_balance, by simp [Region.inwardFlux, unitBox], ?_⟩
  unfold Region.GaussCalculation
  simp_rw [filling_current_spatial_divergence]
  norm_num [Region.inwardFlux, unitBox, Measure.real, Real.volume_Icc_pi]

end Countermodels

end PhysicsLogic.Papers.Einstein1916.CoordinateBalance
