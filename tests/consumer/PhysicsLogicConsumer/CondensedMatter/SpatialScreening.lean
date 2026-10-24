import PhysicsLogic.Framework.TransverseMeissnerScreening
import PhysicsLogic.Philosophy.SymmetryAndGauge
import Mathlib.Tactic.FunProp

/-!
Independent finite-wavevector response tests motivated by Nambu 1960, pp. 657-658.
The tensors, direction and probes below are constructed diagnostics, not a
microscopic material calculation or an identification of gauge-related vacua.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogicConsumer.CondensedMatter

open PhysicsLogic.Framework

namespace SpatialScreening

open Filter Topology SpatialCurrentResponse

noncomputable section

attribute [local simp] Matrix.cons_val_two

/-- A constructed anisotropic static response, not a microscopic material calculation. -/
def kernel : Kernel := !![(-3 / 2 : Complex), 3 / 2, 0; 3 / 2, -3 / 2, 0; 0, 0, -5]

def direction : Wavevector := ![1, 1, 0]

def probe : Amplitude := ![1 + Complex.I, -(1 + Complex.I), 0]

def otherProbe : Amplitude := ![0, 0, 2 * Complex.I]

theorem direction_is_nonzero : direction ≠ 0 := by
  intro zero
  have component := congrFun zero 0
  norm_num [direction] at component

theorem probe_is_nonzero : probe ≠ 0 := by
  intro zero
  have component := congrArg Complex.re (congrFun zero 0)
  norm_num [probe] at component

theorem other_probe_is_nonzero : otherProbe ≠ 0 := by
  intro zero
  have component := congrArg Complex.im (congrFun zero 2)
  norm_num [otherProbe] at component

theorem both_probes_are_transverse :
    Transverse direction probe ∧ Transverse direction otherProbe := by
  norm_num [Transverse, direction, probe, otherProbe, complexWavevector,
    dotProduct, Fin.sum_univ_three]

theorem tensor_contraction_at_actual_wavevectors (radius : Real) :
    WardContractionAt kernel (radius • direction) := by
  unfold WardContractionAt
  funext index
  fin_cases index <;>
    simp [kernel, direction, complexWavevector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

theorem current_is_gauge_invariant (radius : Real) :
    GaugeInvariantAt kernel (radius • direction) :=
  ward_contraction_implies_gauge_invariance _ _
    (tensor_contraction_at_actual_wavevectors radius)

theorem pure_gauge_modes_produce_no_current (radius : Real) :
    PureGaugeResponseVanishesAt kernel (radius • direction) :=
  ward_contraction_implies_vanishing_pure_gauge_response _ _
    (tensor_contraction_at_actual_wavevectors radius)

theorem transverse_currents_are_computed :
    kernel.mulVec probe = (-3 : Complex) • probe ∧
      kernel.mulVec otherProbe = (-5 : Complex) • otherProbe := by
  constructor <;> funext index <;> fin_cases index <;>
    norm_num [kernel, probe, otherProbe, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

def responseFamily (amplitude : Amplitude) : RadialFamily where
  direction := direction
  probe := amplitude
  kernelAt := fun _ => kernel

theorem nonaxis_aligned_probe_has_nonzero_london_response :
    (responseFamily probe).NonvacuousTransverseLondonLimitAt 3 := by
  apply RadialFamily.transverse_setup_and_actual_limit_realize_london_response
    _ _ direction_is_nonzero probe_is_nonzero both_probes_are_transverse.1 (by norm_num)
  change Tendsto (fun _ : Real => kernel.mulVec probe)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds ((-3 : Complex) • probe))
  rw [transverse_currents_are_computed.1]
  exact tendsto_const_nhds

theorem orthogonal_transverse_probe_has_different_london_stiffness :
    (responseFamily otherProbe).NonvacuousTransverseLondonLimitAt 5 := by
  apply RadialFamily.transverse_setup_and_actual_limit_realize_london_response
    _ _ direction_is_nonzero other_probe_is_nonzero both_probes_are_transverse.2 (by norm_num)
  change Tendsto (fun _ : Real => kernel.mulVec otherProbe)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds ((-5 : Complex) • otherProbe))
  rw [transverse_currents_are_computed.2]
  exact tendsto_const_nhds

theorem actual_london_current_is_nonzero : (-3 : Complex) • probe ≠ 0 :=
  RadialFamily.nonvacuous_london_response_has_nonzero_limiting_current _ _
    nonaxis_aligned_probe_has_nonzero_london_response

theorem one_selected_london_stiffness_does_not_imply_isotropy :
    (responseFamily probe).NonvacuousTransverseLondonLimitAt 3 ∧
      ¬TransverseLondonActionAt kernel direction 3 := by
  refine ⟨nonaxis_aligned_probe_has_nonzero_london_response, ?_⟩
  intro isotropic
  have current := isotropic otherProbe both_probes_are_transverse.2
  rw [transverse_currents_are_computed.2] at current
  have component := congrArg Complex.im (congrFun current 2)
  norm_num [otherProbe] at component

def normalFamily : RadialFamily where
  direction := direction
  probe := probe
  kernelAt := fun radius => ((radius ^ 2 : Real) : Complex) • kernel

theorem finite_wavevector_normal_response_is_gauge_invariant (radius : Real) :
    GaugeInvariantAt (normalFamily.kernelAt radius) (radius • direction) := by
  apply ward_contraction_implies_gauge_invariance
  change (((radius ^ 2 : Real) : Complex) • kernel).mulVec
    (complexWavevector (radius • direction)) = 0
  rw [Matrix.smul_mulVec, tensor_contraction_at_actual_wavevectors, smul_zero]

theorem normal_current_is_computed (radius : Real) :
    normalFamily.currentAt radius = ((-(3 * radius ^ 2) : Real) : Complex) • probe := by
  change (((radius ^ 2 : Real) : Complex) • kernel).mulVec probe = _
  rw [Matrix.smul_mulVec, transverse_currents_are_computed.1, smul_smul]
  congr 1
  push_cast
  ring

theorem normal_current_opposes_the_probe (radius : Real) (positive : 0 < radius) :
    (normalFamily.modeAt radius).NonvacuousTransverseResponseAt := by
  have nonzeroWavevector : radius • direction ≠ 0 := by
    intro zero
    have component := congrFun zero 0
    norm_num [direction] at component
    exact (ne_of_gt positive) component
  have transverseProbe : Transverse (radius • direction) probe := by
    norm_num [Transverse, complexWavevector, direction, probe, dotProduct,
      Fin.sum_univ_three]
    ring
  refine ⟨nonzeroWavevector, probe_is_nonzero, transverseProbe, ?_, ?_⟩
  · change Transverse (radius • direction) (normalFamily.currentAt radius)
    rw [normal_current_is_computed]
    unfold Transverse at *
    rw [dotProduct_smul, transverseProbe, smul_zero]
  · change responsePairing probe (normalFamily.currentAt radius) < 0
    rw [normal_current_is_computed, response_pairing_real_multiple]
    exact mul_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos positive])
      (squared_amplitude_positive probe probe_is_nonzero)

theorem normal_current_has_zero_long_wavelength_limit :
    Tendsto normalFamily.currentAt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have continuous : Continuous (fun radius : Real =>
      ((-(3 * radius ^ 2) : Real) : Complex) • probe) := by fun_prop
  have limit : Tendsto
      (fun radius : Real => ((-(3 * radius ^ 2) : Real) : Complex) • probe)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((-(3 * (0 : Real) ^ 2) : Real) : Complex) • probe)) :=
    (continuous.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have currents : normalFamily.currentAt =
      (fun radius : Real => ((-(3 * radius ^ 2) : Real) : Complex) • probe) :=
    funext normal_current_is_computed
  rw [currents]
  simpa using limit

theorem finite_wavevector_normal_response_does_not_supply_london_screening :
    (∀ radius : Real, 0 < radius ->
      (normalFamily.modeAt radius).NonvacuousTransverseResponseAt) ∧
      ∀ coefficient : Real, ¬normalFamily.NonvacuousTransverseLondonLimitAt coefficient := by
  refine ⟨normal_current_opposes_the_probe, ?_⟩
  intro coefficient
  exact RadialFamily.vanishing_current_limit_excludes_london_response _ _
    normal_current_has_zero_long_wavelength_limit

def zeroExtendedFamily : RadialFamily where
  direction := direction
  probe := probe
  kernelAt := fun radius => if radius = 0 then 0 else kernel

theorem positive_wavevector_limit_ignores_the_zero_extension :
    zeroExtendedFamily.LondonLimitAt 3 := by
  have currents : (fun _ : Real => (-3 : Complex) • probe) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      zeroExtendedFamily.currentAt := by
    filter_upwards [self_mem_nhdsWithin] with radius positive
    simp only [RadialFamily.currentAt, zeroExtendedFamily,
      if_neg (ne_of_gt (show (0 : Real) < radius from positive))]
    exact transverse_currents_are_computed.1.symm
  exact Filter.Tendsto.congr' currents tendsto_const_nhds

theorem zero_value_at_zero_momentum_does_not_erase_the_london_limit :
    zeroExtendedFamily.kernelAt 0 = 0 ∧
      zeroExtendedFamily.NonvacuousTransverseLondonLimitAt 3 := by
  refine ⟨by simp [zeroExtendedFamily], ?_⟩
  exact RadialFamily.transverse_setup_and_actual_limit_realize_london_response _ _
    direction_is_nonzero probe_is_nonzero both_probes_are_transverse.1 (by norm_num)
    positive_wavevector_limit_ignores_the_zero_extension

end
end SpatialScreening

namespace SpatialScreening.GaugeValues

open SpatialCurrentResponse PhysicsLogic.Philosophy.SymmetryAndGauge

noncomputable section

attribute [local simp] Matrix.cons_val_two

/- Static Fourier modes at q=(1,1,0), with B=i q cross A. The arbitrary
complex gauge amplitude absorbs the Fourier factor i in A -> A + c q.
These constructed response tensors are not Nambu's microscopic kernel. -/
def magneticAmplitude (potential : Amplitude) : Amplitude :=
  ![Complex.I * potential 2, -Complex.I * potential 2,
    Complex.I * (potential 1 - potential 0)]

def representation (response : Kernel) :
    RepresentationContext Amplitude Amplitude Unit Amplitude where
  represents := fun potential field => magneticAmplitude potential = field
  relatedByRedundancy := fun first second =>
    ∃ gaugeAmplitude : Complex, second = first + gaugeAmplitude • complexWavevector direction
  valueAt := fun _ potential => response.mulVec potential

theorem magnetic_amplitude_is_gauge_invariant (potential : Amplitude) (gaugeAmplitude : Complex) :
    magneticAmplitude (potential + gaugeAmplitude • complexWavevector direction) =
      magneticAmplitude potential := by
  funext index
  fin_cases index <;> simp [magneticAmplitude, complexWavevector, direction]

theorem equal_magnetic_fields_iff_gauge_related (first second : Amplitude) :
    magneticAmplitude first = magneticAmplitude second ↔
      ∃ gaugeAmplitude : Complex, second = first + gaugeAmplitude • complexWavevector direction := by
  constructor
  · intro same
    have third : first 2 = second 2 := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      simpa [magneticAmplitude] using congrFun same 0
    have difference : first 1 - first 0 = second 1 - second 0 := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      simpa [magneticAmplitude] using congrFun same 2
    refine ⟨second 0 - first 0, ?_⟩
    funext index
    fin_cases index
    · simp [complexWavevector, direction]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change second 1 = first 1 + (second 0 - first 0) * (1 : Complex)
      rw [mul_one]
      calc
        second 1 = second 0 + (second 1 - second 0) := by ring
        _ = second 0 + (first 1 - first 0) := by rw [difference]
        _ = first 1 + (second 0 - first 0) := by ring
    · simpa [complexWavevector, direction] using third.symm
  · rintro ⟨gaugeAmplitude, rfl⟩
    exact (magnetic_amplitude_is_gauge_invariant first gaugeAmplitude).symm

theorem represented_fields_are_exactly_transverse (response : Kernel) (field : Amplitude) :
    (representation response).HasRepresentativeAt field ↔ Transverse direction field := by
  constructor
  · rintro ⟨potential, rfl⟩
    simp [Transverse, complexWavevector, direction, magneticAmplitude, dotProduct,
      Fin.sum_univ_three]
  · intro transverse
    have sum : field 0 + field 1 = 0 := by
      simpa [Transverse, complexWavevector, direction, dotProduct, Fin.sum_univ_three] using transverse
    refine ⟨![0, -Complex.I * field 2, -Complex.I * field 0], ?_⟩
    change magneticAmplitude _ = field
    funext index
    fin_cases index <;> simp [magneticAmplitude, ← mul_assoc, Complex.I_mul_I]
    exact neg_eq_iff_add_eq_zero.mpr sum

theorem gauge_orbits_preserve_and_exhaust_the_selected_field_representations (response : Kernel) :
    (representation response).RedundancyIdentifiesPhysicalState ∧
      (representation response).RepresentativesShareRedundancyOrbit := by
  constructor
  · rintro first second field ⟨gaugeAmplitude, rfl⟩ represented
    exact (magnetic_amplitude_is_gauge_invariant first gaugeAmplitude).trans represented
  · intro first second field firstRepresents secondRepresents
    exact (equal_magnetic_fields_iff_gauge_related first second).mp
      (firstRepresents.trans secondRepresents.symm)

theorem ward_response_is_an_invariant_quantity (response : Kernel)
    (ward : WardContractionAt response direction) :
    (representation response).InvariantQuantity () := by
  rintro first second ⟨gaugeAmplitude, rfl⟩
  exact (ward_contraction_implies_gauge_invariance response direction ward first gaugeAmplitude).symm

theorem physical_current_value_iff_the_field_is_transverse (response : Kernel)
    (ward : WardContractionAt response direction) (field : Amplitude) :
    (representation response).ValueIsPhysicalAt () field ↔ Transverse direction field := by
  constructor
  · intro physical
    exact (represented_fields_are_exactly_transverse response field).mp physical.1
  · intro transverse
    apply invariant_quantity_is_representation_independent_at
    · exact (represented_fields_are_exactly_transverse response field).mpr transverse
    · exact ward_response_is_an_invariant_quantity response ward
    · intro first second
      exact (gauge_orbits_preserve_and_exhaust_the_selected_field_representations response).2
        first second field

theorem every_transverse_field_has_one_attained_current (response : Kernel)
    (ward : WardContractionAt response direction) (field : Amplitude)
    (transverse : Transverse direction field) :
    ∃ current,
      (∃ potential, magneticAmplitude potential = field ∧ response.mulVec potential = current) ∧
      ∀ potential, magneticAmplitude potential = field → response.mulVec potential = current :=
  (physical_value_at_iff_one_attained_value (representation response) () field).mp
    ((physical_current_value_iff_the_field_is_transverse response ward field).mpr transverse)

/-- A nonzero response blind to one transverse polarization. -/
def partialKernel : Kernel := !![0, 0, 0; 0, 0, 0; 0, 0, (-5 : Complex)]

theorem a_longitudinal_field_has_no_representative_or_physical_current (response : Kernel) :
    ¬(representation response).HasRepresentativeAt (complexWavevector direction) ∧
      ¬(representation response).ValueIsPhysicalAt () (complexWavevector direction) := by
  have excluded : ¬Transverse direction (complexWavevector direction) := by
    norm_num [Transverse, complexWavevector, direction, dotProduct, Fin.sum_univ_three]
  have absent := mt (represented_fields_are_exactly_transverse response (complexWavevector direction)).mp excluded
  exact ⟨absent, fun physical => absent physical.1⟩

theorem the_full_response_distinguishes_exactly_the_magnetic_fields (first second : Amplitude) :
    kernel.mulVec first = kernel.mulVec second ↔ magneticAmplitude first = magneticAmplitude second := by
  constructor
  · intro same
    have third : first 2 = second 2 := by
      apply mul_left_cancel₀ (show (-5 : Complex) ≠ 0 by norm_num)
      simpa [kernel, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun same 2
    have component (potential : Amplitude) :
        (kernel.mulVec potential) 0 = (3 / 2 : Complex) * (potential 1 - potential 0) := by
      norm_num [kernel, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    have difference : first 1 - first 0 = second 1 - second 0 := by
      apply mul_left_cancel₀ (show (3 / 2 : Complex) ≠ 0 by norm_num)
      rw [← component first, ← component second]
      exact congrFun same 0
    funext index
    fin_cases index <;> simp [magneticAmplitude, third, difference]
  · intro same
    have ward : WardContractionAt kernel direction := by
      simpa using tensor_contraction_at_actual_wavevectors 1
    exact ward_response_is_an_invariant_quantity kernel ward first second
      ((equal_magnetic_fields_iff_gauge_related first second).mp same)

theorem partial_kernel_retains_the_ward_identity : WardContractionAt partialKernel direction := by
  unfold WardContractionAt
  funext index
  fin_cases index <;> norm_num [partialKernel, complexWavevector, direction, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]

theorem a_gauge_independent_nonzero_response_need_not_distinguish_magnetic_fields :
    (representation partialKernel).InvariantQuantity () ∧
      magneticAmplitude probe ≠ magneticAmplitude 0 ∧
      partialKernel.mulVec probe = partialKernel.mulVec 0 ∧
      partialKernel.mulVec otherProbe ≠ 0 := by
  refine ⟨ward_response_is_an_invariant_quantity _ partial_kernel_retains_the_ward_identity, ?_, ?_, ?_⟩
  · intro same
    have component := congrArg Complex.re (congrFun same 2)
    norm_num [magneticAmplitude, probe] at component
  · funext index
    fin_cases index <;> norm_num [partialKernel, probe, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro zero
    have component := congrArg Complex.im (congrFun zero 2)
    norm_num [partialKernel, otherProbe, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at component

end
end SpatialScreening.GaugeValues

end PhysicsLogicConsumer.CondensedMatter
