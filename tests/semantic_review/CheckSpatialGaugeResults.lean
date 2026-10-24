import PhysicsLogicConsumer.CondensedMatter.SpatialScreening

open PhysicsLogic.Framework.SpatialCurrentResponse
open PhysicsLogic.Philosophy.SymmetryAndGauge
open PhysicsLogicConsumer.CondensedMatter.SpatialScreening
open PhysicsLogicConsumer.CondensedMatter.SpatialScreening.GaugeValues

example : direction ≠ 0 := direction_is_nonzero
example : ∀ (potential : Amplitude) (gaugeAmplitude : Complex),
    magneticAmplitude (potential + gaugeAmplitude • complexWavevector direction) =
      magneticAmplitude potential := magnetic_amplitude_is_gauge_invariant
example : ∀ first second : Amplitude,
    magneticAmplitude first = magneticAmplitude second ↔
      ∃ gaugeAmplitude : Complex, second = first + gaugeAmplitude • complexWavevector direction :=
  equal_magnetic_fields_iff_gauge_related
example : ∀ (response : Kernel) (field : Amplitude),
    (representation response).HasRepresentativeAt field ↔ Transverse direction field :=
  represented_fields_are_exactly_transverse
example : ∀ response : Kernel,
    (representation response).RedundancyIdentifiesPhysicalState ∧
      (representation response).RepresentativesShareRedundancyOrbit :=
  gauge_orbits_preserve_and_exhaust_the_selected_field_representations
example : ∀ response : Kernel, WardContractionAt response direction →
    (representation response).InvariantQuantity () := ward_response_is_an_invariant_quantity
example : ∀ response : Kernel, WardContractionAt response direction → ∀ field : Amplitude,
    (representation response).ValueIsPhysicalAt () field ↔ Transverse direction field :=
  physical_current_value_iff_the_field_is_transverse
example : ∀ response : Kernel, WardContractionAt response direction → ∀ field : Amplitude,
    Transverse direction field →
      ∃ current,
        (∃ potential, magneticAmplitude potential = field ∧ response.mulVec potential = current) ∧
        ∀ potential, magneticAmplitude potential = field → response.mulVec potential = current :=
  every_transverse_field_has_one_attained_current
example : ∀ response : Kernel,
    ¬(representation response).HasRepresentativeAt (complexWavevector direction) ∧
      ¬(representation response).ValueIsPhysicalAt () (complexWavevector direction) :=
  a_longitudinal_field_has_no_representative_or_physical_current
example : ∀ first second : Amplitude,
    kernel.mulVec first = kernel.mulVec second ↔ magneticAmplitude first = magneticAmplitude second :=
  the_full_response_distinguishes_exactly_the_magnetic_fields
example : WardContractionAt partialKernel direction := partial_kernel_retains_the_ward_identity
example :
    (representation partialKernel).InvariantQuantity () ∧
      magneticAmplitude probe ≠ magneticAmplitude 0 ∧
      partialKernel.mulVec probe = partialKernel.mulVec 0 ∧
      partialKernel.mulVec otherProbe ≠ 0 :=
  a_gauge_independent_nonzero_response_need_not_distinguish_magnetic_fields
example : kernel.mulVec probe = (-3 : Complex) • probe ∧
    kernel.mulVec otherProbe = (-5 : Complex) • otherProbe := transverse_currents_are_computed

#print axioms every_transverse_field_has_one_attained_current
#print axioms a_gauge_independent_nonzero_response_need_not_distinguish_magnetic_fields
#print axioms the_full_response_distinguishes_exactly_the_magnetic_fields
