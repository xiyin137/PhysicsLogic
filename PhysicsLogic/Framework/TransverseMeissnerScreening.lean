import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Framework.SelfConsistentSpectralGap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transverse Meissner Screening

Bardeen-Cooper-Schrieffer 1957 and Nambu 1960 independently use the same
narrow transverse-response route. A superconducting description is selected
in a controlled linear-response regime, a static transverse field is applied,
and a paper-local calculation produces an induced current that opposes the
field in the long-wavelength limit. A separate physical bridge identifies
that screening current with bulk magnetic-field exclusion.

The proof-free shared model retains the six selected physical objects and all
six relation families used by this route. Paper adapters must certify those
exact semantics before either route applicability or theory/world grounding
can be used.

In both papers the response setup is downstream of an established
self-consistent spectral-gap route. That upstream result supplies the
response setup only through an explicit paper-local admissibility
proposition. BCS uses the finite gapped spectrum to calculate coherence
factors; Nambu uses the nonperturbative self-energy solution to establish the
Ward-identity route. A spectral gap alone does not calculate a current or
imply field exclusion.

The papers reach the shared route differently. BCS directly evaluates the
paramagnetic and diamagnetic response. Nambu adds collective vertex
corrections that cancel an unphysical longitudinal response while retaining
the transverse BCS result. The Ward identity, longitudinal cancellation,
Pippard kernel, penetration depth, pairing model, and microscopic response
integrals remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

/- Keep the public response algebra before source controls so generated
numeral proofs are not shared from a countermodel into the public API. -/
namespace SpatialCurrentResponse

open Filter Topology

abbrev Wavevector := Fin 3 -> Real
abbrev Amplitude := Fin 3 -> Complex
abbrev Kernel := Matrix (Fin 3) (Fin 3) Complex

noncomputable section

def complexWavevector (wavevector : Wavevector) : Amplitude :=
  fun index => (wavevector index : Complex)

def Transverse (wavevector : Wavevector) (amplitude : Amplitude) : Prop :=
  dotProduct (complexWavevector wavevector) amplitude = 0

def squaredAmplitude (amplitude : Amplitude) : Real :=
  Finset.univ.sum (fun index => Complex.normSq (amplitude index))

/-- The real in-phase response paired with the selected complex Fourier probe. -/
def responsePairing (probe current : Amplitude) : Real :=
  Finset.univ.sum (fun index => (star (probe index) * current index).re)

def WardContractionAt (kernel : Kernel) (wavevector : Wavevector) : Prop :=
  kernel.mulVec (complexWavevector wavevector) = 0

/-- The conventional Fourier factor `i` is absorbed in the arbitrary complex
gauge amplitude. This concerns external potentials, not vacuum representatives. -/
def GaugeInvariantAt (kernel : Kernel) (wavevector : Wavevector) : Prop :=
  forall (probe : Amplitude) (gaugeAmplitude : Complex),
    kernel.mulVec (probe + gaugeAmplitude • complexWavevector wavevector) =
      kernel.mulVec probe

def PureGaugeResponseVanishesAt (kernel : Kernel)
    (wavevector : Wavevector) : Prop :=
  forall gaugeAmplitude : Complex,
    kernel.mulVec (gaugeAmplitude • complexWavevector wavevector) = 0

theorem ward_contraction_implies_gauge_invariance
    (kernel : Kernel) (wavevector : Wavevector)
    (ward : WardContractionAt kernel wavevector) :
    GaugeInvariantAt kernel wavevector := by
  intro probe gaugeAmplitude
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, ward, smul_zero, add_zero]

theorem gauge_invariance_implies_ward_contraction
    (kernel : Kernel) (wavevector : Wavevector)
    (invariant : GaugeInvariantAt kernel wavevector) :
    WardContractionAt kernel wavevector := by
  simpa [WardContractionAt] using invariant 0 1

theorem ward_contraction_iff_gauge_invariance
    (kernel : Kernel) (wavevector : Wavevector) :
    WardContractionAt kernel wavevector <-> GaugeInvariantAt kernel wavevector :=
  ⟨ward_contraction_implies_gauge_invariance kernel wavevector,
    gauge_invariance_implies_ward_contraction kernel wavevector⟩

theorem ward_contraction_implies_vanishing_pure_gauge_response
    (kernel : Kernel) (wavevector : Wavevector)
    (ward : WardContractionAt kernel wavevector) :
    PureGaugeResponseVanishesAt kernel wavevector := by
  intro gaugeAmplitude
  rw [Matrix.mulVec_smul, ward, smul_zero]

theorem vanishing_pure_gauge_response_implies_gauge_invariance
    (kernel : Kernel) (wavevector : Wavevector)
    (vanishing : PureGaugeResponseVanishesAt kernel wavevector) :
    GaugeInvariantAt kernel wavevector := by
  intro probe gaugeAmplitude
  rw [Matrix.mulVec_add, vanishing gaugeAmplitude, add_zero]

theorem ward_contraction_add
    (first second : Kernel) (wavevector : Wavevector)
    (firstWard : WardContractionAt first wavevector)
    (secondWard : WardContractionAt second wavevector) :
    WardContractionAt (first + second) wavevector := by
  unfold WardContractionAt at *
  rw [Matrix.add_mulVec, firstWard, secondWard, add_zero]

theorem zero_kernel_has_ward_contraction (wavevector : Wavevector) :
    WardContractionAt 0 wavevector := by
  simp [WardContractionAt]

theorem squared_amplitude_nonnegative (amplitude : Amplitude) :
    0 <= squaredAmplitude amplitude :=
  Finset.sum_nonneg (fun index _ => Complex.normSq_nonneg (amplitude index))

theorem squared_amplitude_zero_iff (amplitude : Amplitude) :
    squaredAmplitude amplitude = 0 <-> amplitude = 0 := by
  constructor
  · intro zero
    have each := (Finset.sum_eq_zero_iff_of_nonneg
      (fun index (_ : index ∈ Finset.univ) =>
        Complex.normSq_nonneg (amplitude index))).mp zero
    funext index
    exact Complex.normSq_eq_zero.mp (each index (Finset.mem_univ index))
  · rintro rfl
    simp [squaredAmplitude]

theorem squared_amplitude_positive (amplitude : Amplitude)
    (nonzero : amplitude ≠ 0) : 0 < squaredAmplitude amplitude := by
  have nonnegative := squared_amplitude_nonnegative amplitude
  have notZero : squaredAmplitude amplitude ≠ 0 :=
    fun zero => nonzero ((squared_amplitude_zero_iff amplitude).mp zero)
  exact lt_of_le_of_ne nonnegative (Ne.symm notZero)

theorem response_pairing_real_multiple (coefficient : Real)
    (probe : Amplitude) :
    responsePairing probe ((coefficient : Complex) • probe) =
      coefficient * squaredAmplitude probe := by
  simp [responsePairing, squaredAmplitude, Fin.sum_univ_three,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

def scalarKernel (coefficient : Real) : Kernel :=
  (coefficient : Complex) • (1 : Kernel)

theorem scalar_kernel_current (coefficient : Real) (probe : Amplitude) :
    (scalarKernel coefficient).mulVec probe =
      (coefficient : Complex) • probe := by
  unfold scalarKernel
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Actual selected Fourier-mode data; the current is computed, not stored. -/
structure Mode where
  wavevector : Wavevector
  kernel : Kernel
  probe : Amplitude

namespace Mode

def current (mode : Mode) : Amplitude := mode.kernel.mulVec mode.probe

def NonvacuousTransverseResponseAt (mode : Mode) : Prop :=
  mode.wavevector ≠ 0 ∧ mode.probe ≠ 0 ∧
    Transverse mode.wavevector mode.probe ∧
      Transverse mode.wavevector mode.current ∧
        responsePairing mode.probe mode.current < 0

end Mode

/-- A positive stiffness specifies the action on transverse probes only.
It makes no assertion about the response to a pure-gauge potential. -/
def TransverseLondonActionAt (kernel : Kernel) (wavevector : Wavevector)
    (stiffness : Real) : Prop :=
  forall probe : Amplitude, Transverse wavevector probe ->
    kernel.mulVec probe = (-stiffness : Complex) • probe

theorem positive_london_action_realizes_transverse_response
    (mode : Mode) (stiffness : Real)
    (wavevectorNonzero : mode.wavevector ≠ 0)
    (probeNonzero : mode.probe ≠ 0)
    (transverse : Transverse mode.wavevector mode.probe)
    (positive : 0 < stiffness)
    (action : TransverseLondonActionAt mode.kernel mode.wavevector stiffness) :
    mode.NonvacuousTransverseResponseAt := by
  have current : mode.current = (-stiffness : Complex) • mode.probe :=
    action mode.probe transverse
  refine ⟨wavevectorNonzero, probeNonzero, transverse, ?_, ?_⟩
  · unfold Transverse at *
    rw [current, dotProduct_smul, transverse, smul_zero]
  · rw [current]
    have pairing := response_pairing_real_multiple (-stiffness) mode.probe
    simp only [Complex.ofReal_neg] at pairing
    rw [pairing]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos positive)
      (squared_amplitude_positive mode.probe probeNonzero)

/-- One fixed spatial direction and probe, with an actual radial wave-number
family. The positive-side limit never substitutes the value at zero momentum. -/
structure RadialFamily where
  direction : Wavevector
  probe : Amplitude
  kernelAt : Real -> Kernel

namespace RadialFamily

def modeAt (family : RadialFamily) (radius : Real) : Mode where
  wavevector := radius • family.direction
  kernel := family.kernelAt radius
  probe := family.probe

def currentAt (family : RadialFamily) (radius : Real) : Amplitude :=
  (family.kernelAt radius).mulVec family.probe

def LondonLimitAt (family : RadialFamily) (stiffness : Real) : Prop :=
  Tendsto family.currentAt (nhdsWithin 0 (Set.Ioi 0))
    (nhds ((-stiffness : Complex) • family.probe))

def NonvacuousTransverseLondonLimitAt (family : RadialFamily)
    (stiffness : Real) : Prop :=
  family.direction ≠ 0 ∧ family.probe ≠ 0 ∧
    Transverse family.direction family.probe ∧
      0 < stiffness ∧ family.LondonLimitAt stiffness

theorem transverse_setup_and_actual_limit_realize_london_response
    (family : RadialFamily) (stiffness : Real)
    (directionNonzero : family.direction ≠ 0)
    (probeNonzero : family.probe ≠ 0)
    (transverse : Transverse family.direction family.probe)
    (positive : 0 < stiffness)
    (limit : family.LondonLimitAt stiffness) :
    family.NonvacuousTransverseLondonLimitAt stiffness :=
  ⟨directionNonzero, probeNonzero, transverse, positive, limit⟩

theorem nonvacuous_london_response_has_nonzero_limiting_current
    (family : RadialFamily) (stiffness : Real)
    (response : family.NonvacuousTransverseLondonLimitAt stiffness) :
    (-stiffness : Complex) • family.probe ≠ 0 := by
  intro zero
  have coefficient : (-stiffness : Complex) ≠ 0 := by
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt response.2.2.2.1))
  exact response.2.1 ((smul_eq_zero.mp zero).resolve_left coefficient)

theorem vanishing_current_limit_excludes_london_response
    (family : RadialFamily) (stiffness : Real)
    (vanishing : Tendsto family.currentAt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ¬family.NonvacuousTransverseLondonLimitAt stiffness := by
  intro response
  exact family.nonvacuous_london_response_has_nonzero_limiting_current stiffness
    response (tendsto_nhds_unique response.2.2.2.2 vanishing)

end RadialFamily

end

end SpatialCurrentResponse

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uSystem uResponse uCurrent uField uRegime uTheory uWorld
  uGapDescription uGapRegime uGap uExcitation uSpectrum uDerivation

/-- The selected superconducting system, current channel, and applied field. -/
structure TransverseScreeningCurrentComponent
    (System : Type uSystem) (Current : Type uCurrent) (Field : Type uField) where
  system : System
  current : Current
  field : Field

/-- The calculated induced-current response to the selected transverse field. -/
structure InducedOpposingCurrentActivity
    (Response : Type uResponse) (Current : Type uCurrent) (Field : Type uField) where
  response : Response
  current : Current
  field : Field

/-!
The source-sensitive activity pairs the repeated induced-current response with
one typed paper-local derivation. It stores no proof of current calculation,
screening sign, field exclusion, or source realization.
-/
structure TransverseScreeningDerivationSourceActivity
    (Response : Type uResponse) (Current : Type uCurrent)
    (Field : Type uField) (Derivation : Type uDerivation) where
  responseActivity : InducedOpposingCurrentActivity Response Current Field
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/-- The static linear-response organization in which screening is calculated. -/
structure StaticTransverseScreeningOrganization
    (Description : Type uDescription) (System : Type uSystem)
    (Response : Type uResponse) (Current : Type uCurrent)
    (Field : Type uField) where
  description : Description
  system : System
  response : Response
  current : Current
  field : Field

/-- Bulk exclusion of the selected field from the selected system. -/
structure BulkFieldExclusionPhenomenon
    (System : Type uSystem) (Field : Type uField) where
  system : System
  field : Field

/--
Proof-free semantics selected from one transverse-screening calculation. No
field stores a setup proof, calculation, interpretation, or conclusion.
-/
structure TransverseMeissnerScreeningModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (Response : Type uResponse)
    (Current : Type uCurrent)
    (Field : Type uField)
    (Regime : Type uRegime) where
  description : Description
  system : System
  response : Response
  current : Current
  field : Field
  regime : Regime
  validity : ValidityContext Description Regime
  staticTransverseFieldAt : Field → Regime → Prop
  linearResponseSetupAt :
    Description → System → Response → Current → Field → Regime → Prop
  inducedCurrentCalculatedAt :
    Response → Current → Field → Regime → Prop
  longWavelengthCurrentOpposesFieldAt :
    Current → Field → Regime → Prop
  bulkFieldExcludedAt : System → Field → Regime → Prop

namespace TransverseMeissnerScreeningModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Response : Type uResponse}
  {Current : Type uCurrent}
  {Field : Type uField}
  {Regime : Type uRegime}
  (model :
    TransverseMeissnerScreeningModel
      Description System Response Current Field Regime)

/--
The model-native response setup. It keeps the selected validity regime,
static transverse field, and linear-response data together without requiring
equality to a context-selected record.
-/
def TransverseResponseSetup : Prop :=
  model.validity.validAt model.description model.regime ∧
    model.staticTransverseFieldAt model.field model.regime ∧
      model.linearResponseSetupAt
        model.description model.system model.response model.current
          model.field model.regime

/--
The model-native current calculation. It stays implication-valued because a
paper must still supply the calculation, while the direct endpoint below
also requires the antecedent and both outputs.
-/
def InducedCurrentCalculation : Prop :=
  model.TransverseResponseSetup →
    model.inducedCurrentCalculatedAt
        model.response model.current model.field model.regime ∧
      model.longWavelengthCurrentOpposesFieldAt
        model.current model.field model.regime

/--
The model-native physical bridge from long-wavelength opposition to bulk
field exclusion. The bridge is separate from the response calculation.
-/
def FieldExclusionBridge : Prop :=
  model.longWavelengthCurrentOpposesFieldAt
      model.current model.field model.regime →
    model.bulkFieldExcludedAt model.system model.field model.regime

/--
Direct physical content of one completed transverse-screening calculation.
This model-native endpoint drops exact record equality while retaining an
actual setup and the calculated current, screening sign, and bulk field
exclusion on one model. It stores neither the implication-valued calculation
nor the field-exclusion bridge.
-/
def NonvacuousTransverseMeissnerScreeningAt : Prop :=
  model.TransverseResponseSetup ∧
    model.inducedCurrentCalculatedAt
        model.response model.current model.field model.regime ∧
      model.longWavelengthCurrentOpposesFieldAt
          model.current model.field model.regime ∧
        model.bulkFieldExcludedAt model.system model.field model.regime

/-- The current-bearing component selected by the screening model. -/
def selectedTransverseScreeningCurrentComponent :
    TransverseScreeningCurrentComponent System Current Field where
  system := model.system
  current := model.current
  field := model.field

/-- The induced and long-wavelength-opposing current activity. -/
def selectedInducedOpposingCurrentActivity :
    InducedOpposingCurrentActivity Response Current Field where
  response := model.response
  current := model.current
  field := model.field

def selectedTransverseScreeningDerivationSourceActivity
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    TransverseScreeningDerivationSourceActivity
      Response Current Field Derivation where
  responseActivity := model.selectedInducedOpposingCurrentActivity
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected static transverse linear-response organization. -/
def selectedStaticTransverseScreeningOrganization :
    StaticTransverseScreeningOrganization
      Description System Response Current Field where
  description := model.description
  system := model.system
  response := model.response
  current := model.current
  field := model.field

/-- The selected bulk field-exclusion phenomenon. -/
def selectedBulkFieldExclusionPhenomenon :
    BulkFieldExclusionPhenomenon System Field where
  system := model.system
  field := model.field

/-!
The mechanistic projection retains only the response pattern repeated by BCS
and Nambu. The system-current-field triple is the component, the calculated
induced and opposing current is the activity, and the valid static transverse
linear-response setup is the organization. That organized activity produces
and predicts bulk field exclusion. The self-consistent gap, coherence factors,
Ward identity, collective mode, microscopic kernel, and penetration-depth
calculation remain upstream or paper-local rather than being identified with
the shared screening mechanism.
-/
def toMechanisticExplanationContext :
    MechanisticExplanationContext
      (TransverseScreeningCurrentComponent System Current Field)
      (InducedOpposingCurrentActivity Response Current Field)
      (StaticTransverseScreeningOrganization
        Description System Response Current Field)
      (BulkFieldExclusionPhenomenon System Field) Regime where
  componentIn := fun component organization regime =>
    component = model.selectedTransverseScreeningCurrentComponent ∧
      organization = model.selectedStaticTransverseScreeningOrganization ∧
        regime = model.regime ∧
          component.system = organization.system ∧
            component.current = organization.current ∧
              component.field = organization.field
  activityOf := fun activity component regime =>
    activity = model.selectedInducedOpposingCurrentActivity ∧
      component = model.selectedTransverseScreeningCurrentComponent ∧
        regime = model.regime ∧
          activity.current = component.current ∧
            activity.field = component.field ∧
              model.inducedCurrentCalculatedAt
                  activity.response activity.current activity.field regime ∧
                model.longWavelengthCurrentOpposesFieldAt
                  activity.current activity.field regime
  organizedAs := fun organization regime =>
    organization = model.selectedStaticTransverseScreeningOrganization ∧
      regime = model.regime ∧
        model.validity.validAt organization.description regime ∧
          model.staticTransverseFieldAt organization.field regime ∧
            model.linearResponseSetupAt
              organization.description organization.system
                organization.response organization.current organization.field
                  regime
  organizationProduces := fun organization phenomenon regime =>
    organization = model.selectedStaticTransverseScreeningOrganization ∧
      phenomenon = model.selectedBulkFieldExclusionPhenomenon ∧
        regime = model.regime ∧
          phenomenon.system = organization.system ∧
            phenomenon.field = organization.field ∧
              model.bulkFieldExcludedAt
                phenomenon.system phenomenon.field regime
  predictsPhenomenon := fun phenomenon regime =>
    phenomenon = model.selectedBulkFieldExclusionPhenomenon ∧
      regime = model.regime ∧
        model.bulkFieldExcludedAt phenomenon.system phenomenon.field regime

/-!
Source-sensitive mechanistic semantics. The selected component, static
transverse organization, induced-current response, and field-exclusion
phenomenon are unchanged. Activity realization additionally requires an
independent typed paper-local derivation, so BCS's direct response calculation
is not identified with Nambu's Ward-vertex and collective-state correction.
-/
def toSourceSensitiveMechanisticExplanationContext
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    MechanisticExplanationContext
      (TransverseScreeningCurrentComponent System Current Field)
      (TransverseScreeningDerivationSourceActivity
        Response Current Field Derivation)
      (StaticTransverseScreeningOrganization
        Description System Response Current Field)
      (BulkFieldExclusionPhenomenon System Field) Regime where
  componentIn := fun component organization regime =>
    component = model.selectedTransverseScreeningCurrentComponent ∧
      organization = model.selectedStaticTransverseScreeningOrganization ∧
        regime = model.regime ∧
          component.system = organization.system ∧
            component.current = organization.current ∧
              component.field = organization.field
  activityOf := fun activity component regime =>
    activity =
        model.selectedTransverseScreeningDerivationSourceActivity
          sourceDerivation derivationObtains ∧
      component = model.selectedTransverseScreeningCurrentComponent ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            activity.responseActivity.current = component.current ∧
              activity.responseActivity.field = component.field ∧
                model.inducedCurrentCalculatedAt
                    activity.responseActivity.response
                      activity.responseActivity.current
                        activity.responseActivity.field regime ∧
                  model.longWavelengthCurrentOpposesFieldAt
                    activity.responseActivity.current
                      activity.responseActivity.field regime
  organizedAs := fun organization regime =>
    organization = model.selectedStaticTransverseScreeningOrganization ∧
      regime = model.regime ∧
        model.validity.validAt organization.description regime ∧
          model.staticTransverseFieldAt organization.field regime ∧
            model.linearResponseSetupAt
              organization.description organization.system
                organization.response organization.current organization.field
                  regime
  organizationProduces := fun organization phenomenon regime =>
    organization = model.selectedStaticTransverseScreeningOrganization ∧
      phenomenon = model.selectedBulkFieldExclusionPhenomenon ∧
        regime = model.regime ∧
          phenomenon.system = organization.system ∧
            phenomenon.field = organization.field ∧
              model.bulkFieldExcludedAt
                phenomenon.system phenomenon.field regime
  predictsPhenomenon := fun phenomenon regime =>
    phenomenon = model.selectedBulkFieldExclusionPhenomenon ∧
      regime = model.regime ∧
        model.bulkFieldExcludedAt phenomenon.system phenomenon.field regime

/-- The complete transverse-response route mechanistically explains screening. -/
def DirectMechanisticTransverseMeissnerScreeningExplanationAt : Prop :=
  model.toMechanisticExplanationContext.MechanisticallyExplains
    model.selectedBulkFieldExclusionPhenomenon model.regime

def DirectSourceMechanisticTransverseMeissnerScreeningExplanationAt
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (model.toSourceSensitiveMechanisticExplanationContext
      sourceDerivation derivationObtains).MechanisticallyExplains
    model.selectedBulkFieldExclusionPhenomenon model.regime

theorem nonvacuous_transverse_meissner_screening_realizes_mechanistic_explanation
    (result : model.NonvacuousTransverseMeissnerScreeningAt) :
    model.DirectMechanisticTransverseMeissnerScreeningExplanationAt := by
  rcases result with
    ⟨⟨valid, staticField, linearResponse⟩, inducedCurrent, opposingCurrent,
      fieldExcluded⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨model.selectedTransverseScreeningCurrentComponent,
        model.selectedInducedOpposingCurrentActivity,
        model.selectedStaticTransverseScreeningOrganization, ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact
        ⟨rfl, rfl, rfl, rfl, rfl, inducedCurrent, opposingCurrent⟩
    · exact ⟨rfl, rfl, valid, staticField, linearResponse⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fieldExcluded⟩
  · exact ⟨rfl, rfl, fieldExcluded⟩

/-!
A realized paper-local derivation and inhabited shared screening endpoint
realize the source-sensitive mechanism without consuming the ordinary
mechanistic explanation or an established framework result.
-/
theorem
    source_derivation_and_nonvacuous_screening_realize_source_mechanistic_explanation
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (result : model.NonvacuousTransverseMeissnerScreeningAt) :
    model.DirectSourceMechanisticTransverseMeissnerScreeningExplanationAt
      sourceDerivation derivationObtains := by
  rcases result with
    ⟨⟨valid, staticField, linearResponse⟩, inducedCurrent, opposingCurrent,
      fieldExcluded⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨model.selectedTransverseScreeningCurrentComponent,
        model.selectedTransverseScreeningDerivationSourceActivity
          sourceDerivation derivationObtains,
        model.selectedStaticTransverseScreeningOrganization, ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact
        ⟨rfl, rfl, rfl, sourceRealized, rfl, rfl,
          inducedCurrent, opposingCurrent⟩
    · exact ⟨rfl, rfl, valid, staticField, linearResponse⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fieldExcluded⟩
  · exact ⟨rfl, rfl, fieldExcluded⟩

theorem source_mechanistic_transverse_screening_explanation_exposes_derivation
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      model.DirectSourceMechanisticTransverseMeissnerScreeningExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with
    ⟨⟨_component, _activity, _organization, _componentIn, activity,
      _organized, _produces⟩, _prediction⟩
  exact activity.2.2.2.1

theorem
    source_mechanistic_transverse_screening_explanation_entails_ordinary_explanation
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      model.DirectSourceMechanisticTransverseMeissnerScreeningExplanationAt
        sourceDerivation derivationObtains) :
    model.DirectMechanisticTransverseMeissnerScreeningExplanationAt := by
  rcases explanation with
    ⟨⟨_component, _activity, _organization, _componentIn, activity,
      organized, produces⟩, _prediction⟩
  rcases activity with
    ⟨rfl, _component, _regime, _source, _current, _field,
      induced, opposing⟩
  rcases organized with
    ⟨rfl, _organizationRegime, valid, staticField, linearResponse⟩
  rcases produces with
    ⟨_organization, _phenomenon, _productionRegime, _system,
      _phenomenonField, fieldExcluded⟩
  apply model.nonvacuous_transverse_meissner_screening_realizes_mechanistic_explanation
  exact
    ⟨⟨valid, staticField, linearResponse⟩,
      induced, opposing, fieldExcluded⟩

end TransverseMeissnerScreeningModel

structure TransverseMeissnerScreeningTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Response : Type uResponse)
    (Current : Type uCurrent)
    (Field : Type uField)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    TransverseMeissnerScreeningModel
      Description System Response Current Field Regime

structure TransverseMeissnerScreeningWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Response : Type uResponse)
    (Current : Type uCurrent)
    (Field : Type uField)
    (Regime : Type uRegime) where
  world : World
  model :
    TransverseMeissnerScreeningModel
      Description System Response Current Field Regime

inductive TransverseMeissnerScreeningClaim where
  | selectedTransverseMeissnerScreeningSemantics
  | selectedTransverseResponseSetup
  | descriptionValid
  | staticTransverseField
  | linearResponseSetup
  | inducedCurrentCalculation
  | inducedCurrentCalculated
  | longWavelengthCurrentOpposesField
  | fieldExclusionBridge
  | bulkFieldExcluded
  | routeApplicable
  | establishedScreening
  | nonvacuousTransverseMeissnerScreening
deriving DecidableEq, Repr

/--
Paper-local interpretation of the selected response model. Theory use,
world representation, and transferred claims are explicit propositions.
-/
structure TransverseMeissnerScreeningInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Response : Type uResponse)
    (Current : Type uCurrent)
    (Field : Type uField)
    (Regime : Type uRegime) where
  theoryUsesScreeningModel :
    Theory →
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime →
      Prop
  screeningModelRepresentsWorld :
    TransverseMeissnerScreeningModel
        Description System Response Current Field Regime →
      World → Prop
  theoryClaim :
    Theory →
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime →
      TransverseMeissnerScreeningClaim → Prop
  physicalClaim :
    World →
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime →
      TransverseMeissnerScreeningClaim → Prop

/--
The repeated response vocabulary. The microscopic meaning of each predicate
is supplied by a paper adapter.
-/
structure TransverseMeissnerScreeningContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (Response : Type uResponse)
    (Current : Type uCurrent)
    (Field : Type uField)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedResponse : Response
  selectedCurrent : Current
  selectedField : Field
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  staticTransverseFieldAt : Field → Regime → Prop
  linearResponseSetupAt :
    Description → System → Response → Current → Field → Regime → Prop
  inducedCurrentCalculatedAt :
    Response → Current → Field → Regime → Prop
  longWavelengthCurrentOpposesFieldAt :
    Current → Field → Regime → Prop
  bulkFieldExcludedAt : System → Field → Regime → Prop

namespace TransverseMeissnerScreeningContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Response : Type uResponse}
  {Current : Type uCurrent}
  {Field : Type uField}
  {Regime : Type uRegime}
  (context :
    TransverseMeissnerScreeningContext
      Description System Response Current Field Regime)

/-- The exact proof-free response model selected by this context. -/
def calculationModelAt
    (description : Description)
    (system : System)
    (response : Response)
    (current : Current)
    (field : Field)
    (regime : Regime) :
    TransverseMeissnerScreeningModel
      Description System Response Current Field Regime where
  description := description
  system := system
  response := response
  current := current
  field := field
  regime := regime
  validity := context.validity
  staticTransverseFieldAt := context.staticTransverseFieldAt
  linearResponseSetupAt := context.linearResponseSetupAt
  inducedCurrentCalculatedAt := context.inducedCurrentCalculatedAt
  longWavelengthCurrentOpposesFieldAt :=
    context.longWavelengthCurrentOpposesFieldAt
  bulkFieldExcludedAt := context.bulkFieldExcludedAt

/-- Compatibility name for the context-selected response model. -/
def modelAt
    (description : Description)
    (system : System)
    (response : Response)
    (current : Current)
    (field : Field)
    (regime : Regime) :
    TransverseMeissnerScreeningModel
      Description System Response Current Field Regime :=
  context.calculationModelAt
    description system response current field regime

/-- The unique model fixed by the context's six selected physical objects. -/
def selectedModel :
    TransverseMeissnerScreeningModel
      Description System Response Current Field Regime :=
  context.calculationModelAt context.selectedDescription context.selectedSystem
    context.selectedResponse context.selectedCurrent context.selectedField
      context.selectedRegime

/--
The selected model retains all six physical indices and all six semantic
families exactly. This certificate supplies no setup, calculation, route, or
physical conclusion.
-/
def SelectedTransverseMeissnerScreeningSemanticsAt
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime) : Prop :=
  model = context.selectedModel

def TransverseResponseSetupAt
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime) : Prop :=
  context.SelectedTransverseMeissnerScreeningSemanticsAt model ∧
    model.TransverseResponseSetup

/--
The selected established self-consistent gap is admissible as an upstream
input to one paper's transverse-response setup.

The bridge receives the complete established gap route and every retained
output separately. This permits BCS to use the excitation and gapped-spectrum
content while Nambu uses the nonperturbative solution. The bridge remains
paper-local because neither use follows from the shared meaning of a spectral
gap.
-/
def EstablishedGapAdmissibleForTransverseResponseSetupAt
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    (gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum)
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime) : Prop :=
  gapContext.GapRouteApplicableAt gapModel →
    gapModel.nontrivialSolutionAt
        gapModel.description gapModel.gap gapModel.regime →
      gapModel.excitationInSpectrum gapModel.excitation gapModel.spectrum →
        gapModel.finiteGap gapModel.gap →
          gapModel.spectrumGappedBy gapModel.spectrum gapModel.gap →
            context.TransverseResponseSetupAt model

/--
Direct physical content of the composed gap-supported screening route.

The generic transverse-screening endpoint remains gap-agnostic, since a
different paper could earn that route without a self-consistent gap.  The BCS
and Nambu source-order routes are stronger: their exact established gap route,
the direct nonvacuous gap content, the paper-local admissibility bridge, the
selected response setup, and the direct screening endpoint must all hold
together.  Requiring the direct child endpoint prevents an implication-valued
gap route from being remembered only in the theorem's ancestry.
-/
def NonvacuousGapSupportedTransverseMeissnerScreeningAt
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    (gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum)
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime) : Prop :=
  gapModel.NonvacuousSelfConsistentSpectralGapAt ∧
    gapContext.EstablishedSelfConsistentSpectralGapAt gapModel ∧
      context.EstablishedGapAdmissibleForTransverseResponseSetupAt
        gapContext gapModel model ∧
        context.TransverseResponseSetupAt model ∧
          model.NonvacuousTransverseMeissnerScreeningAt

/--
The paper-local response calculation. It must produce both an induced current
and the long-wavelength screening sign; neither follows from merely selecting
a transverse field.
-/
def InducedCurrentCalculationAt
    (_context :
      TransverseMeissnerScreeningContext
        Description System Response Current Field Regime)
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime) : Prop :=
  model.InducedCurrentCalculation

/--
The physical interpretation of the calculated opposing current. This bridge
is separate because an opposing-current relation is not definitionally bulk
field exclusion.
-/
def FieldExclusionBridgeAt
    (_context :
      TransverseMeissnerScreeningContext
        Description System Response Current Field Regime)
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime) : Prop :=
  model.FieldExclusionBridge

def TransverseMeissnerScreeningRouteApplicableAt
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime) : Prop :=
  context.TransverseResponseSetupAt model ∧
    context.InducedCurrentCalculationAt model ∧
      context.FieldExclusionBridgeAt model

def EstablishedTransverseMeissnerScreeningAt
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime) : Prop :=
  context.SelectedTransverseMeissnerScreeningSemanticsAt model ∧
    model.NonvacuousTransverseMeissnerScreeningAt

def claimHoldsAt
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime) :
    TransverseMeissnerScreeningClaim → Prop
  | .selectedTransverseMeissnerScreeningSemantics =>
      context.SelectedTransverseMeissnerScreeningSemanticsAt model
  | .selectedTransverseResponseSetup =>
      context.TransverseResponseSetupAt model
  | .descriptionValid =>
      model.validity.validAt model.description model.regime
  | .staticTransverseField =>
      model.staticTransverseFieldAt model.field model.regime
  | .linearResponseSetup =>
      model.linearResponseSetupAt
        model.description model.system model.response model.current
          model.field model.regime
  | .inducedCurrentCalculation =>
      context.InducedCurrentCalculationAt model
  | .inducedCurrentCalculated =>
      model.inducedCurrentCalculatedAt
        model.response model.current model.field model.regime
  | .longWavelengthCurrentOpposesField =>
      model.longWavelengthCurrentOpposesFieldAt
        model.current model.field model.regime
  | .fieldExclusionBridge =>
      context.FieldExclusionBridgeAt model
  | .bulkFieldExcluded =>
      model.bulkFieldExcludedAt model.system model.field model.regime
  | .routeApplicable =>
      context.TransverseMeissnerScreeningRouteApplicableAt model
  | .establishedScreening =>
      context.EstablishedTransverseMeissnerScreeningAt model
  | .nonvacuousTransverseMeissnerScreening =>
      model.NonvacuousTransverseMeissnerScreeningAt

/-- Compatibility name retained for existing paper adapters and audits. -/
def TransverseMeissnerScreeningClaimHoldsAt
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime)
    (claim : TransverseMeissnerScreeningClaim) : Prop :=
  context.claimHoldsAt model claim

def screeningTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime) :
    TransverseMeissnerScreeningTheory
      Theory Description System Response Current Field Regime :=
  ⟨theory, model⟩

def screeningWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime) :
    TransverseMeissnerScreeningWorld
      World Description System Response Current Field Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TransverseMeissnerScreeningInterpretation
        Theory World Description System Response Current Field Regime) :
    TheoryModelContext
      (TransverseMeissnerScreeningWorld
        World Description System Response Current Field Regime)
      (TransverseMeissnerScreeningTheory
        Theory Description System Response Current Field Regime)
      (TransverseMeissnerScreeningModel
        Description System Response Current Field Regime)
      TransverseMeissnerScreeningClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.TransverseResponseSetupAt model ∧
        interpretation.theoryUsesScreeningModel theory.theory model
  represents model world _scope :=
    model = world.model ∧
      context.TransverseResponseSetupAt model ∧
        interpretation.screeningModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedTransverseMeissnerScreeningSemanticsAt model ∧
      context.claimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesScreeningModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.screeningModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TransverseMeissnerScreeningInterpretation
        Theory World Description System Response Current Field Regime)
    (theory : Theory)
    (world : World)
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (screeningTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (screeningWorldAt world model) ()

/--
Ground the exact selected model and its physical transverse-response setup
using only theory use, world representation, and conditional claim transfer.
No current calculation, field-exclusion bridge, route, or screening result is
assumed.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TransverseMeissnerScreeningInterpretation
        Theory World Description System Response Current Field Regime)
    {theory : Theory}
    {world : World}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (setup : context.TransverseResponseSetupAt model)
    (theoryUse :
      interpretation.theoryUsesScreeningModel theory model)
    (worldRepresentation :
      interpretation.screeningModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (screeningTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (screeningWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

/-- Grounding exposes the exact selected physical response setup. -/
theorem theory_model_grounding_exposes_transverse_response_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      TransverseMeissnerScreeningInterpretation
        Theory World Description System Response Current Field Regime}
    {theory : Theory}
    {world : World}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TransverseResponseSetupAt model :=
  grounding.1.1.2.1

def TheoryModelGroundedTransverseMeissnerScreeningAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TransverseMeissnerScreeningInterpretation
        Theory World Description System Response Current Field Regime)
    (theory : Theory)
    (world : World)
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime) : Prop :=
  context.EstablishedTransverseMeissnerScreeningAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem established_gap_and_admissibility_supply_transverse_response_setup
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    {gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (establishedGap :
      gapContext.EstablishedSelfConsistentSpectralGapAt gapModel)
    (admissibility :
      context.EstablishedGapAdmissibleForTransverseResponseSetupAt
        gapContext gapModel model) :
    context.TransverseResponseSetupAt model := by
  have spectral :=
    gapContext.established_gap_exposes_spectral_content establishedGap
  exact
    admissibility
      (gapContext.established_gap_exposes_complete_route establishedGap)
      (gapContext.established_gap_exposes_nontrivial_solution establishedGap)
      spectral.1 spectral.2.1 spectral.2.2

theorem compatible_gap_and_screening_calculations_make_route_applicable
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    {gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (establishedGap :
      gapContext.EstablishedSelfConsistentSpectralGapAt gapModel)
    (admissibility :
      context.EstablishedGapAdmissibleForTransverseResponseSetupAt
        gapContext gapModel model)
    (calculation :
      context.InducedCurrentCalculationAt model)
    (bridge :
      context.FieldExclusionBridgeAt model) :
    context.TransverseMeissnerScreeningRouteApplicableAt model :=
  ⟨context.established_gap_and_admissibility_supply_transverse_response_setup
      gapContext establishedGap admissibility,
    calculation, bridge⟩

theorem setup_calculation_and_bridge_make_screening_route_applicable
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (setup :
      context.TransverseResponseSetupAt model)
    (calculation :
      context.InducedCurrentCalculationAt model)
    (bridge :
      context.FieldExclusionBridgeAt model) :
    context.TransverseMeissnerScreeningRouteApplicableAt model :=
  ⟨setup, calculation, bridge⟩

theorem applicable_route_establishes_transverse_meissner_screening
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (applicable :
      context.TransverseMeissnerScreeningRouteApplicableAt model) :
    context.EstablishedTransverseMeissnerScreeningAt model := by
  have calculated := applicable.2.1 applicable.1.2
  exact
    ⟨applicable.1.1, applicable.1.2, calculated.1, calculated.2,
      applicable.2.2 calculated.2⟩

/--
The applicable calculation route directly realizes the screening mechanism.
This source-facing projection executes the calculation and field-exclusion
bridge without requiring a caller to package an established shared endpoint.
-/
theorem
    applicable_route_realizes_mechanistic_transverse_meissner_screening_explanation
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (applicable :
      context.TransverseMeissnerScreeningRouteApplicableAt model) :
    model.DirectMechanisticTransverseMeissnerScreeningExplanationAt := by
  have calculated := applicable.2.1 applicable.1.2
  have fieldExcluded := applicable.2.2 calculated.2
  exact
    model.nonvacuous_transverse_meissner_screening_realizes_mechanistic_explanation
      ⟨applicable.1.2, calculated.1, calculated.2, fieldExcluded⟩

/-!
A realized source derivation and complete applicable route yield the
source-sensitive mechanism directly, without consuming an established
screening result or the ordinary mechanism.
-/
theorem
    source_derivation_and_applicable_route_realize_source_mechanistic_transverse_screening_explanation
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.TransverseMeissnerScreeningRouteApplicableAt model) :
    model.DirectSourceMechanisticTransverseMeissnerScreeningExplanationAt
      sourceDerivation derivationObtains := by
  have calculated := applicable.2.1 applicable.1.2
  have fieldExcluded := applicable.2.2 calculated.2
  exact
    model
      |>.source_derivation_and_nonvacuous_screening_realize_source_mechanistic_explanation
        sourceDerivation derivationObtains sourceRealized
          ⟨applicable.1.2, calculated.1, calculated.2, fieldExcluded⟩

/-- The established endpoint is definitionally exact and output-led. -/
theorem established_screening_iff_selected_semantics_and_direct_outputs
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime} :
    context.EstablishedTransverseMeissnerScreeningAt model ↔
      context.SelectedTransverseMeissnerScreeningSemanticsAt model ∧
        model.NonvacuousTransverseMeissnerScreeningAt :=
  Iff.rfl

/-- Direct screening outputs reconstruct the calculation and bridge. -/
theorem established_screening_reconstructs_complete_route
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (established :
      context.EstablishedTransverseMeissnerScreeningAt model) :
    context.TransverseMeissnerScreeningRouteApplicableAt model :=
  ⟨⟨established.1, established.2.1⟩,
    fun _setup => ⟨established.2.2.1, established.2.2.2.1⟩,
    fun _opposing => established.2.2.2.2⟩

/--
After the implication-valued calculation and bridge have been consumed, an
established screening result exposes the complete direct model-native route.
-/
theorem
    established_screening_exhibits_nonvacuous_transverse_meissner_screening
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (established :
      context.EstablishedTransverseMeissnerScreeningAt model) :
    model.NonvacuousTransverseMeissnerScreeningAt :=
  established.2

/-- Compatibility projection from an already established screening endpoint. -/
theorem established_screening_realizes_mechanistic_explanation
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (established :
      context.EstablishedTransverseMeissnerScreeningAt model) :
    model.DirectMechanisticTransverseMeissnerScreeningExplanationAt :=
  model.nonvacuous_transverse_meissner_screening_realizes_mechanistic_explanation
    established.2

theorem compatible_gap_and_screening_calculations_establish_screening
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    {gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (establishedGap :
      gapContext.EstablishedSelfConsistentSpectralGapAt gapModel)
    (admissibility :
      context.EstablishedGapAdmissibleForTransverseResponseSetupAt
        gapContext gapModel model)
    (calculation :
      context.InducedCurrentCalculationAt model)
    (bridge :
      context.FieldExclusionBridgeAt model) :
    context.EstablishedTransverseMeissnerScreeningAt model :=
  context.applicable_route_establishes_transverse_meissner_screening
    (context.compatible_gap_and_screening_calculations_make_route_applicable
      gapContext establishedGap admissibility calculation bridge)

/--
The source-order BCS/Nambu composition exposes a direct endpoint containing
both the self-consistent gap and the transverse-screening result.  The
generic screening endpoint alone is deliberately weaker.
-/
theorem
    compatible_gap_and_screening_calculations_exhibit_nonvacuous_gap_supported_screening
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    {gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (establishedGap :
      gapContext.EstablishedSelfConsistentSpectralGapAt gapModel)
    (admissibility :
      context.EstablishedGapAdmissibleForTransverseResponseSetupAt
        gapContext gapModel model)
    (calculation :
      context.InducedCurrentCalculationAt model)
    (bridge :
      context.FieldExclusionBridgeAt model) :
    context.NonvacuousGapSupportedTransverseMeissnerScreeningAt
      gapContext gapModel model := by
  have establishedScreening :=
    context.compatible_gap_and_screening_calculations_establish_screening
      gapContext establishedGap admissibility calculation bridge
  have responseSetup :=
    context.established_gap_and_admissibility_supply_transverse_response_setup
      gapContext establishedGap admissibility
  exact
    ⟨gapContext
        |>.established_gap_exhibits_nonvacuous_self_consistent_spectral_route
          establishedGap,
      establishedGap, admissibility, responseSetup,
      context
        |>.established_screening_exhibits_nonvacuous_transverse_meissner_screening
          establishedScreening⟩

theorem established_screening_and_grounding_establish_grounded_screening
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TransverseMeissnerScreeningInterpretation
        Theory World Description System Response Current Field Regime)
    (theory : Theory)
    (world : World)
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime)
    (established :
      context.EstablishedTransverseMeissnerScreeningAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedTransverseMeissnerScreeningAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem established_screening_exposes_selected_semantics
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (established :
      context.EstablishedTransverseMeissnerScreeningAt model) :
    context.SelectedTransverseMeissnerScreeningSemanticsAt model :=
  established.1

theorem established_screening_exposes_complete_route
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (established :
      context.EstablishedTransverseMeissnerScreeningAt model) :
    context.TransverseMeissnerScreeningRouteApplicableAt model :=
  context.established_screening_reconstructs_complete_route established

theorem established_screening_exposes_complete_setup
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (established :
      context.EstablishedTransverseMeissnerScreeningAt model) :
    context.TransverseResponseSetupAt model :=
  ⟨established.1, established.2.1⟩

theorem established_screening_exposes_response_and_field_exclusion
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (established :
      context.EstablishedTransverseMeissnerScreeningAt model) :
    model.inducedCurrentCalculatedAt
        model.response model.current model.field model.regime ∧
      model.longWavelengthCurrentOpposesFieldAt
          model.current model.field model.regime ∧
        model.bulkFieldExcludedAt model.system model.field model.regime :=
  established.2.2

theorem established_screening_realizes_every_shared_claim
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime)
    (established :
      context.EstablishedTransverseMeissnerScreeningAt model) :
    ∀ claim,
      context.claimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedTransverseMeissnerScreeningSemantics =>
      exact established.1
  | selectedTransverseResponseSetup =>
      exact ⟨established.1, established.2.1⟩
  | descriptionValid =>
      exact established.2.1.1
  | staticTransverseField =>
      exact established.2.1.2.1
  | linearResponseSetup =>
      exact established.2.1.2.2
  | inducedCurrentCalculation =>
      exact fun _setup => ⟨established.2.2.1, established.2.2.2.1⟩
  | inducedCurrentCalculated =>
      exact established.2.2.1
  | longWavelengthCurrentOpposesField =>
      exact established.2.2.2.1
  | fieldExclusionBridge =>
      exact fun _opposing => established.2.2.2.2
  | bulkFieldExcluded =>
      exact established.2.2.2.2
  | routeApplicable =>
      exact context.established_screening_reconstructs_complete_route established
  | establishedScreening =>
      exact established
  | nonvacuousTransverseMeissnerScreening =>
      exact established.2

theorem grounded_screening_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      TransverseMeissnerScreeningInterpretation
        Theory World Description System Response Current Field Regime}
    {theory : Theory}
    {world : World}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (grounded :
      context.TheoryModelGroundedTransverseMeissnerScreeningAt
        interpretation theory world model) :
    context.TransverseMeissnerScreeningRouteApplicableAt model :=
  context.established_screening_reconstructs_complete_route grounded.1

theorem grounded_screening_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      TransverseMeissnerScreeningInterpretation
        Theory World Description System Response Current Field Regime}
    {theory : Theory}
    {world : World}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (grounded :
      context.TheoryModelGroundedTransverseMeissnerScreeningAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_screening_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      TransverseMeissnerScreeningInterpretation
        Theory World Description System Response Current Field Regime}
    {theory : Theory}
    {world : World}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (grounded :
      context.TheoryModelGroundedTransverseMeissnerScreeningAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (screeningTheoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (screeningWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_screening_realizes_every_shared_claim
        model grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (screeningTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (screeningWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

theorem grounded_screening_transfers_established_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      TransverseMeissnerScreeningInterpretation
        Theory World Description System Response Current Field Regime}
    {theory : Theory}
    {world : World}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (grounded :
      context.TheoryModelGroundedTransverseMeissnerScreeningAt
        interpretation theory world model) :
    interpretation.theoryClaim
        theory model .establishedScreening ∧
      interpretation.physicalClaim
        world model .establishedScreening := by
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model .establishedScreening () :=
    ⟨grounded.1.1, grounded.1⟩
  have theoryConclusion :=
    model_conclusion_transfers_to_theory_through_soundness_bridge
      (context.toTheoryModelContext interpretation)
      model (screeningTheoryAt theory model)
      .establishedScreening () modelConclusion grounded.2.1
  have worldConclusion :=
    model_conclusion_transfers_to_world_through_representation_bridge
      (context.toTheoryModelContext interpretation)
      model (screeningWorldAt world model)
      .establishedScreening () modelConclusion grounded.2.2
  exact ⟨theoryConclusion.2, worldConclusion.2⟩

namespace Countermodels

def gapEstablishedButResponseRejected :
    TransverseMeissnerScreeningContext Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedResponse := ()
  selectedCurrent := ()
  selectedField := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  staticTransverseFieldAt := fun _ _ => False
  linearResponseSetupAt := fun _ _ _ _ _ _ => False
  inducedCurrentCalculatedAt := fun _ _ _ _ => False
  longWavelengthCurrentOpposesFieldAt := fun _ _ _ => False
  bulkFieldExcludedAt := fun _ _ _ => False

def gapRejectedModel :=
  gapEstablishedButResponseRejected.selectedModel

theorem established_gap_without_admissibility_does_not_supply_transverse_response_setup :
    let gapContext :=
      SelfConsistentSpectralGapContext.Countermodels.completeGapRoute
    gapContext.EstablishedSelfConsistentSpectralGapAt
        SelfConsistentSpectralGapContext.Countermodels.completeGapModel ∧
      ¬(gapEstablishedButResponseRejected
        |>.EstablishedGapAdmissibleForTransverseResponseSetupAt
          gapContext
            SelfConsistentSpectralGapContext.Countermodels.completeGapModel
              gapRejectedModel) ∧
        ¬gapEstablishedButResponseRejected.TransverseResponseSetupAt
          gapRejectedModel := by
  dsimp only
  have established :
      SelfConsistentSpectralGapContext.Countermodels.completeGapRoute
        |>.EstablishedSelfConsistentSpectralGapAt
          SelfConsistentSpectralGapContext.Countermodels.completeGapModel :=
    (SelfConsistentSpectralGapContext.Countermodels.established_technical_gap_does_not_supply_theory_model_grounding).1
  refine ⟨established, ?_, ?_⟩
  · intro admissibility
    have setup :=
      gapEstablishedButResponseRejected
        |>.established_gap_and_admissibility_supply_transverse_response_setup
          SelfConsistentSpectralGapContext.Countermodels.completeGapRoute
          established admissibility
    exact setup.2.1
  · intro setup
    exact setup.2.1

structure ReducedScreeningCurrentReadout where
  appliedField : Int
  inducedCurrent : Int
  residualBulkField : Int

def nonscreeningCalculatedCurrent : ReducedScreeningCurrentReadout where
  appliedField := 1
  inducedCurrent := 1
  residualBulkField := 1

def opposingCurrentWithResidualBulkField : ReducedScreeningCurrentReadout where
  appliedField := 1
  inducedCurrent := -1
  residualBulkField := 1

def calculatedCurrentWithoutScreening :
    TransverseMeissnerScreeningContext Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedResponse := ()
  selectedCurrent := ()
  selectedField := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  staticTransverseFieldAt := fun _ _ => True
  linearResponseSetupAt := fun _ _ _ _ _ _ => True
  inducedCurrentCalculatedAt := fun _ _ _ _ =>
    nonscreeningCalculatedCurrent.inducedCurrent = 1
  longWavelengthCurrentOpposesFieldAt := fun _ _ _ =>
    nonscreeningCalculatedCurrent.inducedCurrent =
      -nonscreeningCalculatedCurrent.appliedField
  bulkFieldExcludedAt := fun _ _ _ =>
    nonscreeningCalculatedCurrent.residualBulkField = 0

def calculatedCurrentWithoutScreeningModel :=
  calculatedCurrentWithoutScreening.selectedModel

theorem calculated_induced_current_does_not_imply_screening_sign :
    calculatedCurrentWithoutScreeningModel.inducedCurrentCalculatedAt
        () () () () ∧
      ¬(calculatedCurrentWithoutScreeningModel
        |>.longWavelengthCurrentOpposesFieldAt () () ()) := by
  constructor
  · change (1 : Int) = 1
    rfl
  · intro opposing
    have impossible : (1 : Int) = -1 := opposing
    cases impossible

def opposingCurrentWithoutFieldExclusion :
    TransverseMeissnerScreeningContext Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedResponse := ()
  selectedCurrent := ()
  selectedField := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  staticTransverseFieldAt := fun _ _ => True
  linearResponseSetupAt := fun _ _ _ _ _ _ => True
  inducedCurrentCalculatedAt := fun _ _ _ _ =>
    opposingCurrentWithResidualBulkField.inducedCurrent = -1
  longWavelengthCurrentOpposesFieldAt := fun _ _ _ =>
    opposingCurrentWithResidualBulkField.inducedCurrent =
      -opposingCurrentWithResidualBulkField.appliedField
  bulkFieldExcludedAt := fun _ _ _ =>
    opposingCurrentWithResidualBulkField.residualBulkField = 0

def opposingCurrentWithoutFieldExclusionModel :=
  opposingCurrentWithoutFieldExclusion.selectedModel

theorem opposing_current_does_not_identify_bulk_field_exclusion :
    (opposingCurrentWithoutFieldExclusionModel
        |>.longWavelengthCurrentOpposesFieldAt () () ()) ∧
      ¬(opposingCurrentWithoutFieldExclusionModel
        |>.bulkFieldExcludedAt () () ()) ∧
      ¬(opposingCurrentWithoutFieldExclusion.FieldExclusionBridgeAt
        opposingCurrentWithoutFieldExclusionModel) := by
  refine ⟨?_, ?_, ?_⟩
  · change (-1 : Int) = -1
    rfl
  · intro excluded
    have impossible : (1 : Int) = 0 := excluded
    cases impossible
  intro bridge
  have opposing :
      opposingCurrentWithoutFieldExclusionModel
        |>.longWavelengthCurrentOpposesFieldAt () () () := by
    change (-1 : Int) = -1
    rfl
  have impossible : (1 : Int) = 0 := bridge opposing
  cases impossible

def vacuousCalculationAndBridgeWithoutSetup :
    TransverseMeissnerScreeningContext Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedResponse := ()
  selectedCurrent := ()
  selectedField := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  staticTransverseFieldAt := fun _ _ => False
  linearResponseSetupAt := fun _ _ _ _ _ _ => False
  inducedCurrentCalculatedAt := fun _ _ _ _ => False
  longWavelengthCurrentOpposesFieldAt := fun _ _ _ => False
  bulkFieldExcludedAt := fun _ _ _ => False

def vacuousScreeningModel :=
  vacuousCalculationAndBridgeWithoutSetup.selectedModel

theorem vacuous_implication_bridges_do_not_make_screening_route_applicable :
    vacuousCalculationAndBridgeWithoutSetup.InducedCurrentCalculationAt
        vacuousScreeningModel ∧
      vacuousCalculationAndBridgeWithoutSetup.FieldExclusionBridgeAt
        vacuousScreeningModel ∧
      ¬(vacuousCalculationAndBridgeWithoutSetup.TransverseResponseSetupAt
        vacuousScreeningModel) ∧
      ¬(vacuousCalculationAndBridgeWithoutSetup
        |>.TransverseMeissnerScreeningRouteApplicableAt
          vacuousScreeningModel) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro opposing
    exact False.elim opposing
  · intro setup
    exact setup.2.1
  · intro route
    exact route.1.2.1

theorem
    implication_valued_calculation_and_bridge_without_setup_are_not_directly_nonvacuous :
    vacuousCalculationAndBridgeWithoutSetup.InducedCurrentCalculationAt
        vacuousScreeningModel ∧
      vacuousCalculationAndBridgeWithoutSetup.FieldExclusionBridgeAt
        vacuousScreeningModel ∧
      ¬vacuousScreeningModel.NonvacuousTransverseMeissnerScreeningAt := by
  refine ⟨?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro opposing
    exact False.elim opposing
  · intro direct
    exact direct.1.1

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def completeScreeningRoute :
    TransverseMeissnerScreeningContext Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedResponse := ()
  selectedCurrent := ()
  selectedField := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  staticTransverseFieldAt := fun _ _ => True
  linearResponseSetupAt := fun _ _ _ _ _ _ => True
  inducedCurrentCalculatedAt := fun _ _ _ _ => True
  longWavelengthCurrentOpposesFieldAt := fun _ _ _ => True
  bulkFieldExcludedAt := fun _ _ _ => True

def completeScreeningModel :=
  completeScreeningRoute.selectedModel

def completeScreeningIsEstablished :
    completeScreeningRoute.EstablishedTransverseMeissnerScreeningAt
      completeScreeningModel := by
  have setup :
      completeScreeningRoute.TransverseResponseSetupAt
        completeScreeningModel :=
    ⟨rfl, trivial, trivial, trivial⟩
  have applicable :
      completeScreeningRoute
        |>.TransverseMeissnerScreeningRouteApplicableAt
          completeScreeningModel :=
    ⟨setup, fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  exact
    completeScreeningRoute
      |>.applicable_route_establishes_transverse_meissner_screening
        applicable

inductive ScreeningDescription where
  | superconductingCondensate
  | controlCondensate

inductive ScreeningSystem where
  | superconductor
  | controlSystem
  | normalMetal

inductive ScreeningResponse where
  | transverseKernel
  | controlKernel

inductive ScreeningCurrent where
  | opposing
  | aligned
  | control

inductive ScreeningField where
  | appliedTransverse
  | residualBulk
  | control

inductive ScreeningRegime where
  | longWavelength
  | control

def physicalMeissnerScreeningContext :
    TransverseMeissnerScreeningContext
      ScreeningDescription ScreeningSystem ScreeningResponse ScreeningCurrent
        ScreeningField ScreeningRegime where
  selectedDescription := .superconductingCondensate
  selectedSystem := .superconductor
  selectedResponse := .transverseKernel
  selectedCurrent := .opposing
  selectedField := .appliedTransverse
  selectedRegime := .longWavelength
  validity.validAt
    | .superconductingCondensate, .longWavelength => True
    | .controlCondensate, .control => True
    | _, _ => False
  staticTransverseFieldAt
    | .appliedTransverse, .longWavelength => True
    | .control, .control => True
    | _, _ => False
  linearResponseSetupAt
    | .superconductingCondensate, .superconductor, .transverseKernel,
        .opposing, .appliedTransverse, .longWavelength => True
    | .superconductingCondensate, .superconductor, .transverseKernel,
        .aligned, .appliedTransverse, .longWavelength => True
    | .controlCondensate, .controlSystem, .controlKernel,
        .control, .control, .control => True
    | _, _, _, _, _, _ => False
  inducedCurrentCalculatedAt
    | .transverseKernel, .opposing, .appliedTransverse, .longWavelength => True
    | .transverseKernel, .aligned, .appliedTransverse, .longWavelength => True
    | .controlKernel, .control, .control, .control => True
    | _, _, _, _ => False
  longWavelengthCurrentOpposesFieldAt
    | .opposing, .appliedTransverse, .longWavelength => True
    | .control, .control, .control => True
    | _, _, _ => False
  bulkFieldExcludedAt
    | .superconductor, .appliedTransverse, .longWavelength => True
    | .controlSystem, .control, .control => True
    | _, _, _ => False

def physicalMeissnerScreeningModel :=
  physicalMeissnerScreeningContext.selectedModel

def physicalAlignedNonscreeningContext :
    TransverseMeissnerScreeningContext
      ScreeningDescription ScreeningSystem ScreeningResponse ScreeningCurrent
        ScreeningField ScreeningRegime :=
  { physicalMeissnerScreeningContext with selectedCurrent := .aligned }

def physicalAlignedNonscreeningModel :=
  physicalAlignedNonscreeningContext.selectedModel

def physicalOpposingWithoutBulkExclusionContext :=
  { physicalMeissnerScreeningContext with
      bulkFieldExcludedAt :=
        fun
          | .controlSystem, .control, .control => True
          | _, _, _ => False }

def physicalOpposingWithoutBulkExclusionModel :=
  physicalOpposingWithoutBulkExclusionContext.selectedModel

def controlMeissnerScreeningContext :
    TransverseMeissnerScreeningContext
      ScreeningDescription ScreeningSystem ScreeningResponse ScreeningCurrent
        ScreeningField ScreeningRegime :=
  { physicalMeissnerScreeningContext with
      selectedDescription := .controlCondensate
      selectedSystem := .controlSystem
      selectedResponse := .controlKernel
      selectedCurrent := .control
      selectedField := .control
      selectedRegime := .control }

def controlMeissnerScreeningModel :=
  controlMeissnerScreeningContext.selectedModel

theorem meissner_screening_distinguishes_fields_currents_systems_and_controls :
    physicalMeissnerScreeningModel.field = .appliedTransverse ∧
      physicalMeissnerScreeningModel.field ≠ .residualBulk ∧
        physicalMeissnerScreeningModel.current = .opposing ∧
          physicalMeissnerScreeningModel.current ≠ .aligned ∧
            physicalMeissnerScreeningModel.system ≠
                controlMeissnerScreeningModel.system ∧
              physicalAlignedNonscreeningModel.inducedCurrentCalculatedAt
                  .transverseKernel .aligned .appliedTransverse .longWavelength ∧
                ¬physicalAlignedNonscreeningModel.longWavelengthCurrentOpposesFieldAt
                      .aligned .appliedTransverse .longWavelength ∧
                  physicalOpposingWithoutBulkExclusionModel.longWavelengthCurrentOpposesFieldAt
                        .opposing .appliedTransverse .longWavelength ∧
                    ¬physicalOpposingWithoutBulkExclusionModel.bulkFieldExcludedAt
                        .superconductor .appliedTransverse .longWavelength ∧
                      physicalMeissnerScreeningContext.EstablishedTransverseMeissnerScreeningAt
                            physicalMeissnerScreeningModel ∧
                        controlMeissnerScreeningContext.EstablishedTransverseMeissnerScreeningAt
                              controlMeissnerScreeningModel := by
  simp [physicalMeissnerScreeningModel, physicalMeissnerScreeningContext,
    physicalAlignedNonscreeningModel, physicalAlignedNonscreeningContext,
    physicalOpposingWithoutBulkExclusionModel,
    physicalOpposingWithoutBulkExclusionContext,
    controlMeissnerScreeningModel, controlMeissnerScreeningContext,
    TransverseMeissnerScreeningContext.EstablishedTransverseMeissnerScreeningAt,
    TransverseMeissnerScreeningContext.SelectedTransverseMeissnerScreeningSemanticsAt,
    TransverseMeissnerScreeningModel.NonvacuousTransverseMeissnerScreeningAt,
    TransverseMeissnerScreeningModel.TransverseResponseSetup,
    selectedModel, calculationModelAt]

theorem
    completed_screening_and_ordinary_mechanism_without_source_derivation_have_no_source_mechanistic_explanation :
    completeScreeningRoute.EstablishedTransverseMeissnerScreeningAt
        completeScreeningModel ∧
      completeScreeningModel.DirectMechanisticTransverseMeissnerScreeningExplanationAt ∧
        ¬completeScreeningModel.DirectSourceMechanisticTransverseMeissnerScreeningExplanationAt
          false (fun derivation : Bool => derivation = true) := by
  have route :=
    completeScreeningRoute.established_screening_reconstructs_complete_route
      completeScreeningIsEstablished
  refine
    ⟨completeScreeningIsEstablished,
      completeScreeningRoute
        |>.applicable_route_realizes_mechanistic_transverse_meissner_screening_explanation
          route,
      ?_⟩
  intro sourceExplanation
  have sourceRealized :=
    completeScreeningModel
      |>.source_mechanistic_transverse_screening_explanation_exposes_derivation
        sourceExplanation
  exact Bool.noConfusion sourceRealized

def completeGapAdmissibleForCompleteScreening :
    completeScreeningRoute
      |>.EstablishedGapAdmissibleForTransverseResponseSetupAt
        SelfConsistentSpectralGapContext.Countermodels.completeGapRoute
          SelfConsistentSpectralGapContext.Countermodels.completeGapModel
            completeScreeningModel := by
  intro _route _solution _excitation _finite _gapped
  exact
    completeScreeningRoute.established_screening_exposes_complete_setup
      completeScreeningIsEstablished

theorem complete_gap_and_screening_route_realizes_nonvacuous_gap_supported_screening :
    completeScreeningRoute
      |>.NonvacuousGapSupportedTransverseMeissnerScreeningAt
        SelfConsistentSpectralGapContext.Countermodels.completeGapRoute
          SelfConsistentSpectralGapContext.Countermodels.completeGapModel
            completeScreeningModel := by
  apply
    completeScreeningRoute
      |>.compatible_gap_and_screening_calculations_exhibit_nonvacuous_gap_supported_screening
        SelfConsistentSpectralGapContext.Countermodels.completeGapRoute
  · exact SelfConsistentSpectralGapContext.Countermodels.completeGapResult
  · exact completeGapAdmissibleForCompleteScreening
  · exact
      (completeScreeningRoute
        |>.established_screening_reconstructs_complete_route
          completeScreeningIsEstablished).2.1
  · exact
      (completeScreeningRoute
        |>.established_screening_reconstructs_complete_route
          completeScreeningIsEstablished).2.2

/--
A complete generic screening calculation does not retroactively manufacture a
self-consistent gap route.  The gap-supported endpoint must retain its direct
child gap content.
-/
theorem nonvacuous_screening_without_nonvacuous_gap_is_not_gap_supported :
    completeScreeningModel.NonvacuousTransverseMeissnerScreeningAt ∧
      ¬(completeScreeningRoute
        |>.NonvacuousGapSupportedTransverseMeissnerScreeningAt
          SelfConsistentSpectralGapContext.Countermodels.setupWithoutSolution
            SelfConsistentSpectralGapContext.Countermodels.setupWithoutSolutionModel
              completeScreeningModel) := by
  refine
    ⟨completeScreeningRoute
        |>.established_screening_exhibits_nonvacuous_transverse_meissner_screening
          completeScreeningIsEstablished,
      ?_⟩
  intro composite
  exact composite.1.2.2.1

def theoryRejectsScreening :
    TransverseMeissnerScreeningInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit where
  theoryUsesScreeningModel := fun _ _ => True
  screeningModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .establishedScreening => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem established_technical_screening_does_not_supply_grounding :
    completeScreeningRoute.EstablishedTransverseMeissnerScreeningAt
        completeScreeningModel ∧
      ¬completeScreeningRoute.TheoryModelGroundingAt
        theoryRejectsScreening .selected .selected
          completeScreeningModel := by
  refine ⟨completeScreeningIsEstablished, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2 .establishedScreening
      ⟨rfl, completeScreeningIsEstablished⟩
  exact transferred.2

def declaredPhysicalScreeningWithoutRoute :
    TransverseMeissnerScreeningContext Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedResponse := ()
  selectedCurrent := ()
  selectedField := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  staticTransverseFieldAt := fun _ _ => False
  linearResponseSetupAt := fun _ _ _ _ _ _ => False
  inducedCurrentCalculatedAt := fun _ _ _ _ => False
  longWavelengthCurrentOpposesFieldAt := fun _ _ _ => False
  bulkFieldExcludedAt := fun _ _ _ => True

def declaredPhysicalScreeningModel :=
  declaredPhysicalScreeningWithoutRoute.selectedModel

def physicalScreeningInterpretation :
    TransverseMeissnerScreeningInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit where
  theoryUsesScreeningModel := fun _ _ => False
  screeningModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem physical_field_exclusion_does_not_reconstruct_response_route :
    (declaredPhysicalScreeningWithoutRoute.toTheoryModelContext
        physicalScreeningInterpretation).trueIn
        (screeningWorldAt TestWorld.selected
          declaredPhysicalScreeningModel)
        .establishedScreening () ∧
      ¬(declaredPhysicalScreeningWithoutRoute
        |>.TransverseMeissnerScreeningRouteApplicableAt
          declaredPhysicalScreeningModel) := by
  exact ⟨⟨trivial, trivial⟩, fun route => route.1.2.1⟩

/--
Bulk field exclusion alone does not supply the calculated induced and opposing
current activity required by the shared mechanistic explanation.
-/
theorem
    field_exclusion_without_induced_opposing_current_is_not_mechanistic_explanation :
    declaredPhysicalScreeningModel.bulkFieldExcludedAt () () () ∧
      ¬(declaredPhysicalScreeningModel
        |>.DirectMechanisticTransverseMeissnerScreeningExplanationAt) := by
  constructor
  · trivial
  · intro explanation
    rcases explanation.1 with
      ⟨_component, _activity, _organization, _componentIn, activityOf,
        _organized, _produces⟩
    rcases activityOf with
      ⟨_selectedActivity, _selectedComponent, _selectedRegime, _current,
        _field, inducedCurrent, _opposingCurrent⟩
    exact inducedCurrent

def declaredScreeningClaimsInterpretation :
    TransverseMeissnerScreeningInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit where
  theoryUsesScreeningModel := fun _ _ => True
  screeningModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def groundingWithoutScreeningRoute :
    TransverseMeissnerScreeningContext Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedResponse := ()
  selectedCurrent := ()
  selectedField := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  staticTransverseFieldAt := fun _ _ => True
  linearResponseSetupAt := fun _ _ _ _ _ _ => True
  inducedCurrentCalculatedAt := fun _ _ _ _ => False
  longWavelengthCurrentOpposesFieldAt := fun _ _ _ => False
  bulkFieldExcludedAt := fun _ _ _ => False

def groundingWithoutScreeningModel :=
  groundingWithoutScreeningRoute.selectedModel

def selectedGroundingWithoutScreeningRoute :
    groundingWithoutScreeningRoute.TheoryModelGroundingAt
      declaredScreeningClaimsInterpretation .selected .selected
        groundingWithoutScreeningModel := by
  apply
    groundingWithoutScreeningRoute
      |>.theory_model_inputs_establish_grounding
        declaredScreeningClaimsInterpretation
  · exact ⟨rfl, trivial, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem absent_response_setup_cannot_supply_theory_model_grounding :
    ¬vacuousCalculationAndBridgeWithoutSetup.TheoryModelGroundingAt
      declaredScreeningClaimsInterpretation .selected .selected
        vacuousScreeningModel := by
  intro grounding
  have setup :
      vacuousCalculationAndBridgeWithoutSetup.TransverseResponseSetupAt
        vacuousScreeningModel :=
    vacuousCalculationAndBridgeWithoutSetup
      |>.theory_model_grounding_exposes_transverse_response_setup grounding
  exact setup.2.1

def screeningOutputsWithoutSelectedSetupContext :
    TransverseMeissnerScreeningContext Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedResponse := false
  selectedCurrent := false
  selectedField := false
  selectedRegime := false
  validity := { validAt := fun _ _ => True }
  staticTransverseFieldAt := fun _ _ => True
  linearResponseSetupAt := fun _ _ _ _ _ _ => True
  inducedCurrentCalculatedAt := fun _ _ _ _ => True
  longWavelengthCurrentOpposesFieldAt := fun _ _ _ => True
  bulkFieldExcludedAt := fun _ _ _ => True

def screeningOutputsWithoutSelectedSetupModel :=
  { screeningOutputsWithoutSelectedSetupContext.selectedModel with
      description := true }

def allBoolScreeningClaimsDeclaredTrue :
    TransverseMeissnerScreeningInterpretation
      Unit Unit Bool Bool Bool Bool Bool Bool where
  theoryUsesScreeningModel := fun _ _ => True
  screeningModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem screening_outputs_without_selected_response_setup_cannot_ground :
    (screeningOutputsWithoutSelectedSetupModel
        |>.NonvacuousTransverseMeissnerScreeningAt) ∧
      ¬screeningOutputsWithoutSelectedSetupContext.TransverseResponseSetupAt
        screeningOutputsWithoutSelectedSetupModel ∧
      ¬screeningOutputsWithoutSelectedSetupContext.TheoryModelGroundingAt
        allBoolScreeningClaimsDeclaredTrue () ()
          screeningOutputsWithoutSelectedSetupModel := by
  have direct :
      screeningOutputsWithoutSelectedSetupModel
        |>.NonvacuousTransverseMeissnerScreeningAt := by
    simp [TransverseMeissnerScreeningModel.NonvacuousTransverseMeissnerScreeningAt,
      TransverseMeissnerScreeningModel.TransverseResponseSetup,
      screeningOutputsWithoutSelectedSetupContext,
      screeningOutputsWithoutSelectedSetupModel, selectedModel,
      calculationModelAt]
  have notSetup :
      ¬screeningOutputsWithoutSelectedSetupContext.TransverseResponseSetupAt
        screeningOutputsWithoutSelectedSetupModel := by
    intro setup
    have selected := setup.1
    unfold SelectedTransverseMeissnerScreeningSemanticsAt at selected
    have changed := congrArg (fun model => model.description) selected
    simp [screeningOutputsWithoutSelectedSetupContext,
      screeningOutputsWithoutSelectedSetupModel, selectedModel,
      calculationModelAt] at changed
  refine ⟨direct, notSetup, ?_⟩
  intro grounding
  exact notSetup
    (screeningOutputsWithoutSelectedSetupContext
      |>.theory_model_grounding_exposes_transverse_response_setup grounding)

theorem theory_model_grounding_does_not_supply_screening_route :
    groundingWithoutScreeningRoute.TheoryModelGroundingAt
        declaredScreeningClaimsInterpretation .selected .selected
          groundingWithoutScreeningModel ∧
      ¬(groundingWithoutScreeningRoute
        |>.TransverseMeissnerScreeningRouteApplicableAt
          groundingWithoutScreeningModel) := by
  refine ⟨selectedGroundingWithoutScreeningRoute, ?_⟩
  intro route
  exact (route.2.1 route.1.2).1

theorem theory_and_world_screening_claims_do_not_reconstruct_route :
    (∀ claim,
      (vacuousCalculationAndBridgeWithoutSetup.toTheoryModelContext
        declaredScreeningClaimsInterpretation
        |>.theoryEntails
          (screeningTheoryAt TestTheory.selected vacuousScreeningModel)
            claim ()) ∧
        (vacuousCalculationAndBridgeWithoutSetup.toTheoryModelContext
          declaredScreeningClaimsInterpretation
          |>.trueIn
            (screeningWorldAt TestWorld.selected vacuousScreeningModel)
              claim ())) ∧
      ¬(vacuousCalculationAndBridgeWithoutSetup
        |>.TransverseMeissnerScreeningRouteApplicableAt
          vacuousScreeningModel) := by
  constructor
  · intro _claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro route
    exact route.1.2.1

/--
A finite static transverse-response model realizing the complete screening
route. Every selected object participates in a satisfied route predicate, and
each relation family has a true selected instance before mutation.
-/
def selectedScreeningSemanticsContext :
    TransverseMeissnerScreeningContext Bool Bool Bool Bool Bool Bool where
  selectedDescription := true
  selectedSystem := true
  selectedResponse := true
  selectedCurrent := true
  selectedField := true
  selectedRegime := true
  validity :=
    { validAt := fun description regime =>
        description = true ∧ regime = true }
  staticTransverseFieldAt := fun field regime =>
    field = true ∧ regime = true
  linearResponseSetupAt :=
    fun description system response current field regime =>
      description = true ∧ system = true ∧ response = true ∧
        current = true ∧ field = true ∧ regime = true
  inducedCurrentCalculatedAt := fun response current field regime =>
    response = true ∧ current = true ∧ field = true ∧ regime = true
  longWavelengthCurrentOpposesFieldAt := fun current field regime =>
    current = true ∧ field = true ∧ regime = true
  bulkFieldExcludedAt := fun system field regime =>
    system = true ∧ field = true ∧ regime = true

def selectedScreeningSemanticsModel :=
  selectedScreeningSemanticsContext.selectedModel

def changedDescriptionModel :=
  { selectedScreeningSemanticsModel with description := false }

def changedSystemModel :=
  { selectedScreeningSemanticsModel with system := false }

def changedResponseModel :=
  { selectedScreeningSemanticsModel with response := false }

def changedCurrentModel :=
  { selectedScreeningSemanticsModel with current := false }

def changedFieldModel :=
  { selectedScreeningSemanticsModel with field := false }

def changedRegimeModel :=
  { selectedScreeningSemanticsModel with regime := false }

def changedValidityModel :=
  { selectedScreeningSemanticsModel with
      validity := { validAt := fun _ _ => False } }

def changedStaticTransverseFieldModel :=
  { selectedScreeningSemanticsModel with
      staticTransverseFieldAt := fun _ _ => False }

def changedLinearResponseSetupModel :=
  { selectedScreeningSemanticsModel with
      linearResponseSetupAt := fun _ _ _ _ _ _ => False }

def changedInducedCurrentCalculationModel :=
  { selectedScreeningSemanticsModel with
      inducedCurrentCalculatedAt := fun _ _ _ _ => False }

def changedOpposingCurrentModel :=
  { selectedScreeningSemanticsModel with
      longWavelengthCurrentOpposesFieldAt := fun _ _ _ => False }

def changedBulkFieldExclusionModel :=
  { selectedScreeningSemanticsModel with
      bulkFieldExcludedAt := fun _ _ _ => False }

theorem selected_semantics_model_has_nonvacuous_transverse_screening_route :
    selectedScreeningSemanticsContext
      |>.EstablishedTransverseMeissnerScreeningAt
        selectedScreeningSemanticsModel := by
  apply applicable_route_establishes_transverse_meissner_screening
  apply setup_calculation_and_bridge_make_screening_route_applicable
  · simp [TransverseResponseSetupAt, selectedScreeningSemanticsModel,
      selectedScreeningSemanticsContext, selectedModel, calculationModelAt,
      SelectedTransverseMeissnerScreeningSemanticsAt,
      TransverseMeissnerScreeningModel.TransverseResponseSetup]
  · intro _setup
    simp [selectedScreeningSemanticsModel,
      selectedScreeningSemanticsContext, selectedModel, calculationModelAt]
  · intro _opposingCurrent
    simp [selectedScreeningSemanticsModel,
      selectedScreeningSemanticsContext, selectedModel, calculationModelAt]

theorem selected_semantics_model_realizes_nonvacuous_transverse_screening :
    selectedScreeningSemanticsModel
      |>.NonvacuousTransverseMeissnerScreeningAt :=
  selectedScreeningSemanticsContext
    |>.established_screening_exhibits_nonvacuous_transverse_meissner_screening
      selected_semantics_model_has_nonvacuous_transverse_screening_route

theorem all_six_selected_screening_indices_are_semantically_active :
    let selected := selectedScreeningSemanticsModel
    selected.validity.validAt selected.description selected.regime ∧
      ¬changedDescriptionModel.validity.validAt
        changedDescriptionModel.description changedDescriptionModel.regime ∧
      selected.linearResponseSetupAt
        selected.description selected.system selected.response selected.current
          selected.field selected.regime ∧
      ¬changedSystemModel.linearResponseSetupAt
        changedSystemModel.description changedSystemModel.system
          changedSystemModel.response changedSystemModel.current
            changedSystemModel.field changedSystemModel.regime ∧
      selected.inducedCurrentCalculatedAt
        selected.response selected.current selected.field selected.regime ∧
      ¬changedResponseModel.inducedCurrentCalculatedAt
        changedResponseModel.response changedResponseModel.current
          changedResponseModel.field changedResponseModel.regime ∧
      selected.longWavelengthCurrentOpposesFieldAt
        selected.current selected.field selected.regime ∧
      ¬changedCurrentModel.longWavelengthCurrentOpposesFieldAt
        changedCurrentModel.current changedCurrentModel.field
          changedCurrentModel.regime ∧
      selected.staticTransverseFieldAt selected.field selected.regime ∧
      ¬changedFieldModel.staticTransverseFieldAt
        changedFieldModel.field changedFieldModel.regime ∧
      selected.bulkFieldExcludedAt
        selected.system selected.field selected.regime ∧
      ¬changedRegimeModel.bulkFieldExcludedAt
        changedRegimeModel.system changedRegimeModel.field
          changedRegimeModel.regime := by
  dsimp
  simp [selectedScreeningSemanticsModel, changedDescriptionModel,
    changedSystemModel, changedResponseModel, changedCurrentModel,
    changedFieldModel, changedRegimeModel,
    selectedScreeningSemanticsContext, selectedModel, calculationModelAt]

theorem all_six_screening_relation_families_change_selected_route_semantics :
    let selected := selectedScreeningSemanticsModel
    selected.validity.validAt true true ∧
      ¬changedValidityModel.validity.validAt true true ∧
      selected.staticTransverseFieldAt true true ∧
      ¬changedStaticTransverseFieldModel.staticTransverseFieldAt true true ∧
      selected.linearResponseSetupAt true true true true true true ∧
      ¬changedLinearResponseSetupModel.linearResponseSetupAt
        true true true true true true ∧
      selected.inducedCurrentCalculatedAt true true true true ∧
      ¬changedInducedCurrentCalculationModel.inducedCurrentCalculatedAt
        true true true true ∧
      selected.longWavelengthCurrentOpposesFieldAt true true true ∧
      ¬changedOpposingCurrentModel.longWavelengthCurrentOpposesFieldAt
        true true true ∧
      selected.bulkFieldExcludedAt true true true ∧
      ¬changedBulkFieldExclusionModel.bulkFieldExcludedAt true true true := by
  dsimp
  simp [selectedScreeningSemanticsModel, changedValidityModel,
    changedStaticTransverseFieldModel, changedLinearResponseSetupModel,
    changedInducedCurrentCalculationModel, changedOpposingCurrentModel,
    changedBulkFieldExclusionModel, selectedScreeningSemanticsContext,
    selectedModel, calculationModelAt]

theorem all_six_selected_screening_indices_directly_change_nonvacuous_screening :
    let selected := selectedScreeningSemanticsModel
    selected.NonvacuousTransverseMeissnerScreeningAt ∧
      ¬changedDescriptionModel.NonvacuousTransverseMeissnerScreeningAt ∧
      ¬changedSystemModel.NonvacuousTransverseMeissnerScreeningAt ∧
      ¬changedResponseModel.NonvacuousTransverseMeissnerScreeningAt ∧
      ¬changedCurrentModel.NonvacuousTransverseMeissnerScreeningAt ∧
      ¬changedFieldModel.NonvacuousTransverseMeissnerScreeningAt ∧
      ¬changedRegimeModel.NonvacuousTransverseMeissnerScreeningAt := by
  dsimp
  simp [TransverseMeissnerScreeningModel.NonvacuousTransverseMeissnerScreeningAt,
    TransverseMeissnerScreeningModel.TransverseResponseSetup,
    selectedScreeningSemanticsModel, changedDescriptionModel,
    changedSystemModel, changedResponseModel, changedCurrentModel,
    changedFieldModel, changedRegimeModel,
    selectedScreeningSemanticsContext, selectedModel, calculationModelAt]

theorem all_six_screening_relation_families_directly_change_nonvacuous_screening :
    let selected := selectedScreeningSemanticsModel
    selected.NonvacuousTransverseMeissnerScreeningAt ∧
      ¬changedValidityModel.NonvacuousTransverseMeissnerScreeningAt ∧
      ¬changedStaticTransverseFieldModel.NonvacuousTransverseMeissnerScreeningAt ∧
      ¬changedLinearResponseSetupModel.NonvacuousTransverseMeissnerScreeningAt ∧
      ¬changedInducedCurrentCalculationModel.NonvacuousTransverseMeissnerScreeningAt ∧
      ¬changedOpposingCurrentModel.NonvacuousTransverseMeissnerScreeningAt ∧
      ¬changedBulkFieldExclusionModel.NonvacuousTransverseMeissnerScreeningAt := by
  dsimp
  simp [TransverseMeissnerScreeningModel.NonvacuousTransverseMeissnerScreeningAt,
    TransverseMeissnerScreeningModel.TransverseResponseSetup,
    selectedScreeningSemanticsModel, changedValidityModel,
    changedStaticTransverseFieldModel, changedLinearResponseSetupModel,
    changedInducedCurrentCalculationModel, changedOpposingCurrentModel,
    changedBulkFieldExclusionModel, selectedScreeningSemanticsContext,
    selectedModel, calculationModelAt]

theorem selected_screening_indices_and_relations_are_not_semantically_inert :
    ((selectedScreeningSemanticsContext
        |>.SelectedTransverseMeissnerScreeningSemanticsAt
          selectedScreeningSemanticsModel) ∧
      ¬(selectedScreeningSemanticsContext
        |>.SelectedTransverseMeissnerScreeningSemanticsAt
          changedDescriptionModel) ∧
      ¬(selectedScreeningSemanticsContext
        |>.SelectedTransverseMeissnerScreeningSemanticsAt
          changedSystemModel) ∧
      ¬(selectedScreeningSemanticsContext
        |>.SelectedTransverseMeissnerScreeningSemanticsAt
          changedResponseModel) ∧
      ¬(selectedScreeningSemanticsContext
        |>.SelectedTransverseMeissnerScreeningSemanticsAt
          changedCurrentModel) ∧
      ¬(selectedScreeningSemanticsContext
        |>.SelectedTransverseMeissnerScreeningSemanticsAt
          changedFieldModel) ∧
      ¬(selectedScreeningSemanticsContext
        |>.SelectedTransverseMeissnerScreeningSemanticsAt
          changedRegimeModel)) ∧
    (¬(selectedScreeningSemanticsContext
        |>.SelectedTransverseMeissnerScreeningSemanticsAt
          changedValidityModel) ∧
      ¬(selectedScreeningSemanticsContext
        |>.SelectedTransverseMeissnerScreeningSemanticsAt
          changedStaticTransverseFieldModel) ∧
      ¬(selectedScreeningSemanticsContext
        |>.SelectedTransverseMeissnerScreeningSemanticsAt
          changedLinearResponseSetupModel) ∧
      ¬(selectedScreeningSemanticsContext
        |>.SelectedTransverseMeissnerScreeningSemanticsAt
          changedInducedCurrentCalculationModel) ∧
      ¬(selectedScreeningSemanticsContext
        |>.SelectedTransverseMeissnerScreeningSemanticsAt
          changedOpposingCurrentModel) ∧
      ¬(selectedScreeningSemanticsContext
        |>.SelectedTransverseMeissnerScreeningSemanticsAt
          changedBulkFieldExclusionModel)) := by
  constructor
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro retained
      have changed := congrArg (fun model => model.description) retained
      simp [changedDescriptionModel, selectedScreeningSemanticsModel,
        selectedScreeningSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.system) retained
      simp [changedSystemModel, selectedScreeningSemanticsModel,
        selectedScreeningSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.response) retained
      simp [changedResponseModel, selectedScreeningSemanticsModel,
        selectedScreeningSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.current) retained
      simp [changedCurrentModel, selectedScreeningSemanticsModel,
        selectedScreeningSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.field) retained
      simp [changedFieldModel, selectedScreeningSemanticsModel,
        selectedScreeningSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      have changed := congrArg (fun model => model.regime) retained
      simp [changedRegimeModel, selectedScreeningSemanticsModel,
        selectedScreeningSemanticsContext, selectedModel,
        calculationModelAt] at changed
  · constructor
    · intro retained
      unfold SelectedTransverseMeissnerScreeningSemanticsAt at retained
      have fieldEquality :=
        congrArg
          (fun model => model.validity.validAt true true) retained
      simp [selectedScreeningSemanticsModel, changedValidityModel,
        selectedScreeningSemanticsContext, selectedModel,
        calculationModelAt]
        at fieldEquality
    · constructor
      · intro retained
        unfold SelectedTransverseMeissnerScreeningSemanticsAt at retained
        have fieldEquality :=
          congrArg
            (fun model =>
              model.staticTransverseFieldAt true true) retained
        simp [selectedScreeningSemanticsModel,
          changedStaticTransverseFieldModel,
          selectedScreeningSemanticsContext, selectedModel,
          calculationModelAt]
          at fieldEquality
      · constructor
        · intro retained
          unfold SelectedTransverseMeissnerScreeningSemanticsAt at retained
          have fieldEquality :=
            congrArg
              (fun model =>
                model.linearResponseSetupAt
                  true true true true true true) retained
          simp [selectedScreeningSemanticsModel,
            changedLinearResponseSetupModel,
            selectedScreeningSemanticsContext, selectedModel,
            calculationModelAt]
            at fieldEquality
        · constructor
          · intro retained
            unfold SelectedTransverseMeissnerScreeningSemanticsAt at retained
            have fieldEquality :=
              congrArg
                (fun model =>
                  model.inducedCurrentCalculatedAt
                    true true true true) retained
            simp [selectedScreeningSemanticsModel,
              changedInducedCurrentCalculationModel,
              selectedScreeningSemanticsContext, selectedModel,
              calculationModelAt]
              at fieldEquality
          · constructor
            · intro retained
              unfold SelectedTransverseMeissnerScreeningSemanticsAt at retained
              have fieldEquality :=
                congrArg
                  (fun model =>
                    model.longWavelengthCurrentOpposesFieldAt
                      true true true) retained
              simp [selectedScreeningSemanticsModel,
                changedOpposingCurrentModel,
                selectedScreeningSemanticsContext, selectedModel,
                calculationModelAt] at fieldEquality
            · intro retained
              unfold SelectedTransverseMeissnerScreeningSemanticsAt at retained
              have fieldEquality :=
                congrArg
                  (fun model =>
                    model.bulkFieldExcludedAt
                      true true true) retained
              simp [selectedScreeningSemanticsModel,
                changedBulkFieldExclusionModel,
                selectedScreeningSemanticsContext, selectedModel,
                calculationModelAt] at fieldEquality

inductive PhysicalMeissnerSource where
  | bardeenCooperSchrieffer1957
  | nambu1960
deriving DecidableEq, Repr

inductive PhysicalMeissnerDerivation where
  | caseIICoherenceParamagneticDiamagneticCurrent
  | gaplessNormalParamagneticCancellation
  | matchedWardVertexCollectiveLongitudinalCancellation
  | coulombPolarizationOfGaugeRestoredPair
deriving DecidableEq, Repr

inductive PhysicalMeissnerBranch where
  | bcsFiniteGapTransverseLondonResponse
  | bcsGaplessNormalResponse
  | nambuNeutralGaugeRestoredResponse
  | nambuCoulombConvertedResponse
deriving DecidableEq, Repr

inductive PhysicalMeissnerScopeClaim where
  | sourceQualifiedStaticTransverseScreening
  | bcsOriginalCalculationEstablishesLongitudinalGaugeInvariance
  | bcsOpposingCurrentAloneExcludesBulkField
  | bcsFiniteGapGapsEveryCollectiveExcitation
  | bcsEquilibriumResponseDerivesCompleteTransport
  | bcsWeakCouplingFormulaIsExactAtStrongCoupling
  | nambuBareLongitudinalResponseIsAlreadyGaugeInvariant
  | nambuCollectiveCorrectionErasesTransverseScreening
  | nambuNeutralGaplessPairRemainsInCoulombSpectrum
  | nambuWardIdentityEstablishesAllExternalFieldOrders
  | gaugeRelatedVacuaPhysicallyBreakLocalGaugeRedundancy
  | quasiparticleCoreChargeIsIndependentlyConserved
deriving DecidableEq, Repr

def physicalMeissnerMatrix
    (zeroZero zeroOne oneZero oneOne : Real) :
    Matrix (Fin 2) (Fin 2) Real :=
  fun row column =>
    if row = 0 then
      if column = 0 then zeroZero else zeroOne
    else if column = 0 then oneZero else oneOne

def physicalMeissnerTauThree : Matrix (Fin 2) (Fin 2) Real :=
  physicalMeissnerMatrix 1 0 0 (-1)

/-- Source-valued current, gauge, matrix-vertex, and collective-spectrum data. -/
structure PhysicalSourceMeissnerReadout where
  source : PhysicalMeissnerSource
  derivation : PhysicalMeissnerDerivation
  branch : PhysicalMeissnerBranch
  model :
    TransverseMeissnerScreeningModel
      ScreeningDescription ScreeningSystem ScreeningResponse
        ScreeningCurrent ScreeningField ScreeningRegime
  electronDensityValue : Real
  electronChargeValue : Real
  electronMassValue : Real
  lightSpeedValue : Real
  superconductingGapValue : Real
  inverseTemperatureValue : Real
  gapInverseTemperatureDerivativeValue : Real
  zeroTemperatureLondonConstantValue : Real
  finiteTemperatureLondonConstantValue : Real
  transverseVectorPotentialValue : Real
  longitudinalVectorPotentialValue : Real
  selectedWavevectorMagnitudeValue : Real
  coherenceLengthValue : Real
  penetrationDepthValue : Real
  nonlocalKernelWeightValue : Real
  paramagneticCurrentValue : Real
  diamagneticCurrentValue : Real
  totalTransverseCurrentValue : Real
  zeroTemperatureLondonRatioValue : Real
  criticalTemperatureLondonRatioValue : Real
  gaplessLimitGapValue : Real
  gaplessParamagneticCurrentValue : Real
  gaplessTotalCurrentValue : Real
  anomalousPairingAmplitudeValue : Real
  normalSelfEnergyValue : Real
  bareQuasiparticleDispersionValue : Real
  renormalizedQuasiparticleDispersionValue : Real
  quasiparticleEnergySquaredValue : Real
  quasiparticleGapValue : Real
  gaugePhaseCosineValue : Real
  gaugePhaseSineValue : Real
  rotatedPairingOneValue : Real
  rotatedPairingTwoValue : Real
  inverseFinalPropagatorMatrix : Matrix (Fin 2) (Fin 2) Real
  inverseInitialPropagatorMatrix : Matrix (Fin 2) (Fin 2) Real
  chargeWardVertexMatrix : Matrix (Fin 2) (Fin 2) Real
  longitudinalWavevectorValue : Real
  bareLongitudinalResponseValue : Real
  collectiveLongitudinalResponseValue : Real
  correctedLongitudinalResponseValue : Real
  bareTransverseResponseValue : Real
  correctedTransverseResponseValue : Real
  fermiMomentumValue : Real
  neutralCollectiveMomentumValue : Real
  neutralCollectiveFrequencySquaredValue : Real
  zeroMomentumPairFrequencySquaredValue : Real
  plasmaFrequencySquaredValue : Real
  quasiparticleCoreChargeBeforeValue : Real
  quasiparticleCoreChargeAfterValue : Real
  quasiparticleCloudChargeBeforeValue : Real
  quasiparticleCloudChargeAfterValue : Real
  totalQuasiparticleChargeBeforeValue : Real
  totalQuasiparticleChargeAfterValue : Real
  caseIICoherenceFactorUsed : Bool
  caseICoherenceFactorSubstituted : Bool
  paramagneticAndDiamagneticTermsSeparated : Bool
  transverseGaugeConditionRetained : Bool
  nonlocalPippardKernelRetained : Bool
  fieldExpulsionBridgeSupplied : Bool
  bulkFieldExclusionEstablished : Bool
  longitudinalGaugeRestorationEstablished : Bool
  gaugeRelatedQuasiparticleVacuaRetained : Bool
  representationStateGaugeInvariant : Bool
  physicalGaugeInvariancePreserved : Bool
  physicalLocalGaugeRedundancyBroken : Bool
  wardVertexUsesSameSelfEnergyKernel : Bool
  allChargedLineVertexInsertionsIncluded : Bool
  exactChargeWardIdentityEstablished : Bool
  correctedCurrentContinuityEstablished : Bool
  collectiveIntermediateStateIncluded : Bool
  longitudinalCollectiveCancellationEstablished : Bool
  transverseBCSResponseRetained : Bool
  linearExternalFieldApproximationOnly : Bool
  allOrdersExternalGaugeResponseEstablished : Bool
  neutralCollectiveModeEstablished : Bool
  longRangeCoulombAbsentFromNeutralSpectrum : Bool
  longRangeCoulombPresentInInteractingSpectrum : Bool
  polarizationBubblesResummed : Bool
  zeroModeBelongsToUncoupledSpectrum : Bool
  zeroModeBelongsToInteractingSpectrum : Bool
  physicalSpectrumContainsZeroFrequencyMode : Bool
  coreCloudChargeExchangeEstablished : Bool
  quasiparticleCoreChargeIndependentlyConserved : Bool
  totalCorePlusCloudChargeConserved : Bool
  completeTransportCalculationEstablished : Bool
  exactStrongCouplingFormulaEstablished : Bool

/-- BCS equations (5.22), (5.25), and (5.26), with a real transverse probe. -/
def PhysicalBCSLongWavelengthLondonCurrentAt
    (readout : PhysicalSourceMeissnerReadout) : Prop :=
  readout.source = .bardeenCooperSchrieffer1957 ∧
    readout.derivation =
        .caseIICoherenceParamagneticDiamagneticCurrent ∧
      readout.branch = .bcsFiniteGapTransverseLondonResponse ∧
        readout.model.NonvacuousTransverseMeissnerScreeningAt ∧
          0 < readout.electronDensityValue ∧
            readout.electronChargeValue ≠ 0 ∧
              0 < readout.electronMassValue ∧
                0 < readout.lightSpeedValue ∧
                  0 < readout.superconductingGapValue ∧
                    0 < readout.inverseTemperatureValue ∧
                      0 < readout.zeroTemperatureLondonConstantValue ∧
                        0 < readout.finiteTemperatureLondonConstantValue ∧
                          readout.transverseVectorPotentialValue ≠ 0 ∧
                            readout.longitudinalVectorPotentialValue = 0 ∧
                              readout.finiteTemperatureLondonConstantValue =
                                  readout.zeroTemperatureLondonConstantValue *
                                    (1 +
                                      readout.inverseTemperatureValue /
                                        readout.superconductingGapValue *
                                          readout.gapInverseTemperatureDerivativeValue) ∧
                                readout.paramagneticCurrentValue =
                                    (readout.electronDensityValue *
                                      readout.electronChargeValue ^ 2 /
                                        (readout.electronMassValue *
                                          readout.lightSpeedValue)) *
                                            (1 -
                                              readout.zeroTemperatureLondonConstantValue /
                                                readout.finiteTemperatureLondonConstantValue) *
                                                  readout.transverseVectorPotentialValue ∧
                                  readout.diamagneticCurrentValue =
                                      -(readout.electronDensityValue *
                                        readout.electronChargeValue ^ 2 /
                                          (readout.electronMassValue *
                                            readout.lightSpeedValue)) *
                                              readout.transverseVectorPotentialValue ∧
                                    readout.totalTransverseCurrentValue =
                                        readout.paramagneticCurrentValue +
                                          readout.diamagneticCurrentValue ∧
                                      readout.totalTransverseCurrentValue =
                                          -(readout.zeroTemperatureLondonConstantValue /
                                            readout.finiteTemperatureLondonConstantValue) *
                                              (readout.electronDensityValue *
                                                readout.electronChargeValue ^ 2 /
                                                  (readout.electronMassValue *
                                                    readout.lightSpeedValue)) *
                                                      readout.transverseVectorPotentialValue ∧
                                        readout.totalTransverseCurrentValue =
                                          -(1 /
                                            (readout.finiteTemperatureLondonConstantValue *
                                              readout.lightSpeedValue)) *
                                                readout.transverseVectorPotentialValue ∧
                                          readout.totalTransverseCurrentValue *
                                              readout.transverseVectorPotentialValue < 0 ∧
                                            readout.caseIICoherenceFactorUsed = true ∧
                                              readout.caseICoherenceFactorSubstituted =
                                                  false ∧
                                                readout.paramagneticAndDiamagneticTermsSeparated =
                                                    true ∧
                                                  readout.transverseGaugeConditionRetained =
                                                      true ∧
                                                    readout.fieldExpulsionBridgeSupplied =
                                                        true ∧
                                                      readout.bulkFieldExclusionEstablished =
                                                        true

/-- BCS equations (5.27)-(5.29) retain temperature endpoints and gapless cancellation. -/
def PhysicalBCSLondonEndpointsAndGaplessLimitAt
    (readout : PhysicalSourceMeissnerReadout) : Prop :=
  PhysicalBCSLongWavelengthLondonCurrentAt readout ∧
    readout.zeroTemperatureLondonRatioValue = 1 ∧
      readout.criticalTemperatureLondonRatioValue = 0 ∧
        readout.gaplessLimitGapValue = 0 ∧
          readout.gaplessParamagneticCurrentValue =
              (readout.electronDensityValue *
                readout.electronChargeValue ^ 2 /
                  (readout.electronMassValue * readout.lightSpeedValue)) *
                    readout.transverseVectorPotentialValue ∧
            readout.gaplessTotalCurrentValue = 0

/-- A nonlocal Pippard kernel and penetration scale are not a complete transport law. -/
def PhysicalBCSPippardPenetrationAndScopeAt
    (readout : PhysicalSourceMeissnerReadout) : Prop :=
  PhysicalBCSLondonEndpointsAndGaplessLimitAt readout ∧
    0 < readout.selectedWavevectorMagnitudeValue ∧
      0 < readout.coherenceLengthValue ∧
        readout.selectedWavevectorMagnitudeValue *
            readout.coherenceLengthValue < 1 ∧
          0 < readout.penetrationDepthValue ∧
            0 < readout.nonlocalKernelWeightValue ∧
              readout.nonlocalPippardKernelRetained = true ∧
                readout.longitudinalGaugeRestorationEstablished = false ∧
                  readout.completeTransportCalculationEstablished = false ∧
                    readout.exactStrongCouplingFormulaEstablished = false

/-- A truly normal, gapless cancellation has no nonvacuous Meissner endpoint. -/
def PhysicalBCSGaplessNormalCancellationAt
    (readout : PhysicalSourceMeissnerReadout) : Prop :=
  readout.source = .bardeenCooperSchrieffer1957 ∧
    readout.derivation = .gaplessNormalParamagneticCancellation ∧
      readout.branch = .bcsGaplessNormalResponse ∧
        readout.superconductingGapValue = 0 ∧
          readout.paramagneticCurrentValue =
              -readout.diamagneticCurrentValue ∧
            readout.totalTransverseCurrentValue = 0 ∧
              readout.bulkFieldExclusionEstablished = false ∧
                ¬readout.model.NonvacuousTransverseMeissnerScreeningAt

/-- Nambu's matched self-energy/vertex Ward identity is genuinely matrix valued. -/
def PhysicalNambuMatchedMatrixWardIdentityAt
    (readout : PhysicalSourceMeissnerReadout) : Prop :=
  readout.source = .nambu1960 ∧
    (readout.derivation =
        .matchedWardVertexCollectiveLongitudinalCancellation ∨
      readout.derivation = .coulombPolarizationOfGaugeRestoredPair) ∧
      readout.model.NonvacuousTransverseMeissnerScreeningAt ∧
        0 < readout.anomalousPairingAmplitudeValue ∧
          readout.renormalizedQuasiparticleDispersionValue =
              readout.bareQuasiparticleDispersionValue +
                readout.normalSelfEnergyValue ∧
            readout.quasiparticleEnergySquaredValue =
                readout.renormalizedQuasiparticleDispersionValue ^ 2 +
                  readout.anomalousPairingAmplitudeValue ^ 2 ∧
              readout.quasiparticleGapValue =
                  2 * readout.anomalousPairingAmplitudeValue ∧
                readout.rotatedPairingOneValue =
                    readout.anomalousPairingAmplitudeValue *
                      readout.gaugePhaseCosineValue ∧
                  readout.rotatedPairingTwoValue =
                      readout.anomalousPairingAmplitudeValue *
                        readout.gaugePhaseSineValue ∧
                    readout.chargeWardVertexMatrix =
                        readout.inverseFinalPropagatorMatrix *
                          physicalMeissnerTauThree -
                            physicalMeissnerTauThree *
                              readout.inverseInitialPropagatorMatrix ∧
                      readout.chargeWardVertexMatrix 0 1 ≠ 0 ∧
                        readout.gaugeRelatedQuasiparticleVacuaRetained = true ∧
                          readout.representationStateGaugeInvariant = false ∧
                            readout.physicalGaugeInvariancePreserved = true ∧
                              readout.physicalLocalGaugeRedundancyBroken = false ∧
                                readout.wardVertexUsesSameSelfEnergyKernel = true ∧
                                  readout.allChargedLineVertexInsertionsIncluded =
                                      true ∧
                                    readout.exactChargeWardIdentityEstablished =
                                        true ∧
                                      readout.correctedCurrentContinuityEstablished =
                                          true ∧
                                        readout.linearExternalFieldApproximationOnly =
                                            true ∧
                                          readout.allOrdersExternalGaugeResponseEstablished =
                                            false

/-- A fixed-renormalization control with exact longitudinal cancellation and
a transverse correction small enough to preserve a nonzero response.
The bound is a control-model condition, not a numerical estimate from Nambu. -/
def PhysicalNambuGaugeRestoredLongitudinalTransverseAt
    (readout : PhysicalSourceMeissnerReadout) : Prop :=
  PhysicalNambuMatchedMatrixWardIdentityAt readout ∧
    readout.longitudinalWavevectorValue ≠ 0 ∧
      readout.bareLongitudinalResponseValue ≠ 0 ∧
        readout.correctedLongitudinalResponseValue =
            readout.bareLongitudinalResponseValue +
              readout.collectiveLongitudinalResponseValue ∧
          readout.correctedLongitudinalResponseValue = 0 ∧
            readout.bareTransverseResponseValue ≠ 0 ∧
              abs (readout.correctedTransverseResponseValue -
                readout.bareTransverseResponseValue) <
                  abs readout.bareTransverseResponseValue ∧
                readout.collectiveIntermediateStateIncluded = true ∧
                  readout.longitudinalCollectiveCancellationEstablished =
                      true ∧
                    readout.transverseBCSResponseRetained = true ∧
                      readout.longitudinalGaugeRestorationEstablished = true ∧
                        readout.fieldExpulsionBridgeSupplied = true ∧
                          readout.bulkFieldExclusionEstablished = true

/-- Nambu's neutral pair is gapless only in the Coulomb-omitted spectrum. -/
def PhysicalNambuNeutralCollectiveScreeningAt
    (readout : PhysicalSourceMeissnerReadout) : Prop :=
  PhysicalNambuGaugeRestoredLongitudinalTransverseAt readout ∧
    readout.branch = .nambuNeutralGaugeRestoredResponse ∧
      0 < readout.electronMassValue ∧
        0 < readout.fermiMomentumValue ∧
          0 < readout.neutralCollectiveMomentumValue ∧
            readout.neutralCollectiveFrequencySquaredValue =
                (readout.fermiMomentumValue ^ 2 /
                  (3 * readout.electronMassValue ^ 2)) *
                    readout.neutralCollectiveMomentumValue ^ 2 ∧
              readout.zeroMomentumPairFrequencySquaredValue = 0 ∧
                readout.neutralCollectiveModeEstablished = true ∧
                  readout.longRangeCoulombAbsentFromNeutralSpectrum = true ∧
                    readout.longRangeCoulombPresentInInteractingSpectrum =
                        false ∧
                      readout.zeroModeBelongsToUncoupledSpectrum = true ∧
                        readout.polarizationBubblesResummed = false

/-- Coulomb polarization removes the neutral zero mode and creates a plasma gap. -/
def PhysicalNambuCoulombPlasmaScreeningAt
    (readout : PhysicalSourceMeissnerReadout) : Prop :=
  PhysicalNambuGaugeRestoredLongitudinalTransverseAt readout ∧
    readout.branch = .nambuCoulombConvertedResponse ∧
      0 < readout.electronDensityValue ∧
        readout.electronChargeValue ≠ 0 ∧
          0 < readout.electronMassValue ∧
            readout.plasmaFrequencySquaredValue =
                readout.electronChargeValue ^ 2 *
                  readout.electronDensityValue /
                    readout.electronMassValue ∧
              0 < readout.plasmaFrequencySquaredValue ∧
                readout.zeroMomentumPairFrequencySquaredValue = 0 ∧
                  readout.longRangeCoulombAbsentFromNeutralSpectrum = true ∧
                    readout.longRangeCoulombPresentInInteractingSpectrum =
                        true ∧
                      readout.polarizationBubblesResummed = true ∧
                        readout.zeroModeBelongsToUncoupledSpectrum = true ∧
                          readout.zeroModeBelongsToInteractingSpectrum =
                              false ∧
                            readout.physicalSpectrumContainsZeroFrequencyMode =
                              false

/-- The dressed core and collective cloud exchange charge while their sum persists. -/
def PhysicalNambuQuasiparticleCoreCloudChargeAt
    (readout : PhysicalSourceMeissnerReadout) : Prop :=
  PhysicalNambuGaugeRestoredLongitudinalTransverseAt readout ∧
    readout.totalQuasiparticleChargeBeforeValue =
        readout.quasiparticleCoreChargeBeforeValue +
          readout.quasiparticleCloudChargeBeforeValue ∧
      readout.totalQuasiparticleChargeAfterValue =
          readout.quasiparticleCoreChargeAfterValue +
            readout.quasiparticleCloudChargeAfterValue ∧
        readout.quasiparticleCoreChargeBeforeValue ≠
            readout.quasiparticleCoreChargeAfterValue ∧
          readout.totalQuasiparticleChargeBeforeValue =
              readout.totalQuasiparticleChargeAfterValue ∧
            readout.coreCloudChargeExchangeEstablished = true ∧
              readout.quasiparticleCoreChargeIndependentlyConserved =
                  false ∧
                readout.totalCorePlusCloudChargeConserved = true

def physicalBCSGaplessNormalScreeningContext :=
  { physicalMeissnerScreeningContext with
    selectedSystem := ScreeningSystem.normalMetal }

def physicalBCSGaplessNormalScreeningModel :=
  physicalBCSGaplessNormalScreeningContext.selectedModel

noncomputable def physicalBCS1957LondonScreeningReadout :
    PhysicalSourceMeissnerReadout where
  source := .bardeenCooperSchrieffer1957
  derivation := .caseIICoherenceParamagneticDiamagneticCurrent
  branch := .bcsFiniteGapTransverseLondonResponse
  model := physicalMeissnerScreeningModel
  electronDensityValue := 1
  electronChargeValue := 1
  electronMassValue := 1
  lightSpeedValue := 1
  superconductingGapValue := 1
  inverseTemperatureValue := 1
  gapInverseTemperatureDerivativeValue := 1
  zeroTemperatureLondonConstantValue := 1
  finiteTemperatureLondonConstantValue := 2
  transverseVectorPotentialValue := 2
  longitudinalVectorPotentialValue := 0
  selectedWavevectorMagnitudeValue := 1 / 4
  coherenceLengthValue := 2
  penetrationDepthValue := 2
  nonlocalKernelWeightValue := 1 / 2
  paramagneticCurrentValue := 1
  diamagneticCurrentValue := -2
  totalTransverseCurrentValue := -1
  zeroTemperatureLondonRatioValue := 1
  criticalTemperatureLondonRatioValue := 0
  gaplessLimitGapValue := 0
  gaplessParamagneticCurrentValue := 2
  gaplessTotalCurrentValue := 0
  anomalousPairingAmplitudeValue := 0
  normalSelfEnergyValue := 0
  bareQuasiparticleDispersionValue := 0
  renormalizedQuasiparticleDispersionValue := 0
  quasiparticleEnergySquaredValue := 0
  quasiparticleGapValue := 0
  gaugePhaseCosineValue := 1
  gaugePhaseSineValue := 0
  rotatedPairingOneValue := 0
  rotatedPairingTwoValue := 0
  inverseFinalPropagatorMatrix := physicalMeissnerMatrix 0 0 0 0
  inverseInitialPropagatorMatrix := physicalMeissnerMatrix 0 0 0 0
  chargeWardVertexMatrix := physicalMeissnerMatrix 0 0 0 0
  longitudinalWavevectorValue := 0
  bareLongitudinalResponseValue := 0
  collectiveLongitudinalResponseValue := 0
  correctedLongitudinalResponseValue := 0
  bareTransverseResponseValue := -1
  correctedTransverseResponseValue := -1
  fermiMomentumValue := 0
  neutralCollectiveMomentumValue := 0
  neutralCollectiveFrequencySquaredValue := 0
  zeroMomentumPairFrequencySquaredValue := 0
  plasmaFrequencySquaredValue := 0
  quasiparticleCoreChargeBeforeValue := 0
  quasiparticleCoreChargeAfterValue := 0
  quasiparticleCloudChargeBeforeValue := 0
  quasiparticleCloudChargeAfterValue := 0
  totalQuasiparticleChargeBeforeValue := 0
  totalQuasiparticleChargeAfterValue := 0
  caseIICoherenceFactorUsed := true
  caseICoherenceFactorSubstituted := false
  paramagneticAndDiamagneticTermsSeparated := true
  transverseGaugeConditionRetained := true
  nonlocalPippardKernelRetained := true
  fieldExpulsionBridgeSupplied := true
  bulkFieldExclusionEstablished := true
  longitudinalGaugeRestorationEstablished := false
  gaugeRelatedQuasiparticleVacuaRetained := false
  representationStateGaugeInvariant := false
  physicalGaugeInvariancePreserved := false
  physicalLocalGaugeRedundancyBroken := false
  wardVertexUsesSameSelfEnergyKernel := false
  allChargedLineVertexInsertionsIncluded := false
  exactChargeWardIdentityEstablished := false
  correctedCurrentContinuityEstablished := false
  collectiveIntermediateStateIncluded := false
  longitudinalCollectiveCancellationEstablished := false
  transverseBCSResponseRetained := true
  linearExternalFieldApproximationOnly := true
  allOrdersExternalGaugeResponseEstablished := false
  neutralCollectiveModeEstablished := false
  longRangeCoulombAbsentFromNeutralSpectrum := false
  longRangeCoulombPresentInInteractingSpectrum := false
  polarizationBubblesResummed := false
  zeroModeBelongsToUncoupledSpectrum := false
  zeroModeBelongsToInteractingSpectrum := false
  physicalSpectrumContainsZeroFrequencyMode := false
  coreCloudChargeExchangeEstablished := false
  quasiparticleCoreChargeIndependentlyConserved := false
  totalCorePlusCloudChargeConserved := false
  completeTransportCalculationEstablished := false
  exactStrongCouplingFormulaEstablished := false

noncomputable def physicalBCS1957GaplessNormalReadout :=
  { physicalBCS1957LondonScreeningReadout with
    derivation := .gaplessNormalParamagneticCancellation
    branch := .bcsGaplessNormalResponse
    model := physicalBCSGaplessNormalScreeningModel
    superconductingGapValue := 0
    paramagneticCurrentValue := 2
    totalTransverseCurrentValue := 0
    caseIICoherenceFactorUsed := false
    bulkFieldExclusionEstablished := false }

noncomputable def physicalNambu1960NeutralScreeningReadout :=
  { physicalBCS1957LondonScreeningReadout with
    source := .nambu1960
    derivation := .matchedWardVertexCollectiveLongitudinalCancellation
    branch := .nambuNeutralGaugeRestoredResponse
    electronChargeValue := 2
    superconductingGapValue := 4
    anomalousPairingAmplitudeValue := 2
    normalSelfEnergyValue := 1
    bareQuasiparticleDispersionValue := 2
    renormalizedQuasiparticleDispersionValue := 3
    quasiparticleEnergySquaredValue := 13
    quasiparticleGapValue := 4
    gaugePhaseCosineValue := 0
    gaugePhaseSineValue := 1
    rotatedPairingOneValue := 0
    rotatedPairingTwoValue := 2
    inverseFinalPropagatorMatrix := physicalMeissnerMatrix 5 2 2 (-3)
    inverseInitialPropagatorMatrix := physicalMeissnerMatrix 3 2 2 (-1)
    chargeWardVertexMatrix := physicalMeissnerMatrix 2 (-4) 4 2
    longitudinalWavevectorValue := 2
    bareLongitudinalResponseValue := 5
    collectiveLongitudinalResponseValue := -5
    correctedLongitudinalResponseValue := 0
    bareTransverseResponseValue := -1
    correctedTransverseResponseValue := -1
    fermiMomentumValue := 3
    neutralCollectiveMomentumValue := 2
    neutralCollectiveFrequencySquaredValue := 12
    plasmaFrequencySquaredValue := 0
    quasiparticleCoreChargeBeforeValue := 1
    quasiparticleCoreChargeAfterValue := 1 / 2
    quasiparticleCloudChargeBeforeValue := 0
    quasiparticleCloudChargeAfterValue := 1 / 2
    totalQuasiparticleChargeBeforeValue := 1
    totalQuasiparticleChargeAfterValue := 1
    caseIICoherenceFactorUsed := false
    longitudinalGaugeRestorationEstablished := true
    gaugeRelatedQuasiparticleVacuaRetained := true
    physicalGaugeInvariancePreserved := true
    wardVertexUsesSameSelfEnergyKernel := true
    allChargedLineVertexInsertionsIncluded := true
    exactChargeWardIdentityEstablished := true
    correctedCurrentContinuityEstablished := true
    collectiveIntermediateStateIncluded := true
    longitudinalCollectiveCancellationEstablished := true
    neutralCollectiveModeEstablished := true
    longRangeCoulombAbsentFromNeutralSpectrum := true
    zeroModeBelongsToUncoupledSpectrum := true
    physicalSpectrumContainsZeroFrequencyMode := true
    coreCloudChargeExchangeEstablished := true
    totalCorePlusCloudChargeConserved := true }

noncomputable def physicalNambu1960CoulombScreeningReadout :=
  { physicalNambu1960NeutralScreeningReadout with
    derivation := .coulombPolarizationOfGaugeRestoredPair
    branch := .nambuCoulombConvertedResponse
    plasmaFrequencySquaredValue := 4
    longRangeCoulombPresentInInteractingSpectrum := true
    polarizationBubblesResummed := true
    zeroModeBelongsToInteractingSpectrum := false
    physicalSpectrumContainsZeroFrequencyMode := false }

theorem physical_bcs_finite_gap_paramagnetic_diamagnetic_london_current_is_nonvacuous :
    PhysicalBCSLongWavelengthLondonCurrentAt
      physicalBCS1957LondonScreeningReadout := by
  have screening :
      physicalMeissnerScreeningModel.NonvacuousTransverseMeissnerScreeningAt := by
    simp [physicalMeissnerScreeningModel,
      physicalMeissnerScreeningContext,
      TransverseMeissnerScreeningModel.NonvacuousTransverseMeissnerScreeningAt,
      TransverseMeissnerScreeningModel.TransverseResponseSetup,
      selectedModel, calculationModelAt]
  refine ⟨rfl, rfl, rfl, screening, ?_⟩
  norm_num [physicalBCS1957LondonScreeningReadout]

theorem physical_bcs_london_endpoints_and_gapless_current_cancellation_are_nonvacuous :
    PhysicalBCSLondonEndpointsAndGaplessLimitAt
      physicalBCS1957LondonScreeningReadout := by
  refine ⟨
    physical_bcs_finite_gap_paramagnetic_diamagnetic_london_current_is_nonvacuous,
    ?_⟩
  norm_num [physicalBCS1957LondonScreeningReadout]

theorem physical_bcs_nonlocal_penetration_and_unresolved_scope_are_nonvacuous :
    PhysicalBCSPippardPenetrationAndScopeAt
      physicalBCS1957LondonScreeningReadout := by
  refine ⟨
    physical_bcs_london_endpoints_and_gapless_current_cancellation_are_nonvacuous,
    ?_⟩
  norm_num [physicalBCS1957LondonScreeningReadout]

theorem physical_bcs_gapless_normal_response_does_not_screen :
    PhysicalBCSGaplessNormalCancellationAt
      physicalBCS1957GaplessNormalReadout := by
  norm_num [PhysicalBCSGaplessNormalCancellationAt,
    physicalBCS1957GaplessNormalReadout,
    physicalBCS1957LondonScreeningReadout,
    physicalBCSGaplessNormalScreeningModel,
    physicalBCSGaplessNormalScreeningContext,
    physicalMeissnerScreeningContext,
    TransverseMeissnerScreeningModel.NonvacuousTransverseMeissnerScreeningAt,
    TransverseMeissnerScreeningModel.TransverseResponseSetup,
    selectedModel, calculationModelAt]

theorem physical_nambu_charge_vertex_satisfies_the_noncommuting_matrix_ward_identity :
    physicalNambu1960NeutralScreeningReadout.chargeWardVertexMatrix =
      physicalNambu1960NeutralScreeningReadout.inverseFinalPropagatorMatrix *
        physicalMeissnerTauThree -
          physicalMeissnerTauThree *
            physicalNambu1960NeutralScreeningReadout.inverseInitialPropagatorMatrix := by
  ext row column
  fin_cases row <;> fin_cases column <;>
    norm_num [physicalNambu1960NeutralScreeningReadout,
      physicalBCS1957LondonScreeningReadout,
      physicalMeissnerTauThree, physicalMeissnerMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]
    <;> rfl

theorem physical_nambu_matched_ward_vertex_and_anomalous_gap_are_nonvacuous :
    PhysicalNambuMatchedMatrixWardIdentityAt
      physicalNambu1960NeutralScreeningReadout := by
  have screening :
      physicalMeissnerScreeningModel.NonvacuousTransverseMeissnerScreeningAt := by
    simp [physicalMeissnerScreeningModel,
      physicalMeissnerScreeningContext,
      TransverseMeissnerScreeningModel.NonvacuousTransverseMeissnerScreeningAt,
      TransverseMeissnerScreeningModel.TransverseResponseSetup,
      selectedModel, calculationModelAt]
  refine ⟨rfl, Or.inl rfl, screening, ?_⟩
  have ward :=
    physical_nambu_charge_vertex_satisfies_the_noncommuting_matrix_ward_identity
  norm_num [physicalNambu1960NeutralScreeningReadout,
    physicalBCS1957LondonScreeningReadout,
    physicalMeissnerMatrix, ward]
  simpa [physicalNambu1960NeutralScreeningReadout,
    physicalBCS1957LondonScreeningReadout] using ward

theorem physical_nambu_collective_longitudinal_cancellation_preserves_transverse_screening :
    PhysicalNambuGaugeRestoredLongitudinalTransverseAt
      physicalNambu1960NeutralScreeningReadout := by
  refine ⟨physical_nambu_matched_ward_vertex_and_anomalous_gap_are_nonvacuous,
    ?_⟩
  norm_num [physicalNambu1960NeutralScreeningReadout,
    physicalBCS1957LondonScreeningReadout]

theorem physical_nambu_neutral_pair_is_gapless_only_without_coulomb :
    PhysicalNambuNeutralCollectiveScreeningAt
      physicalNambu1960NeutralScreeningReadout := by
  refine ⟨
    physical_nambu_collective_longitudinal_cancellation_preserves_transverse_screening,
    ?_⟩
  norm_num [physicalNambu1960NeutralScreeningReadout,
    physicalBCS1957LondonScreeningReadout]
  change (12 : Real) = 3 * 4
  norm_num

theorem physical_nambu_coulomb_restored_screening_has_a_finite_plasma_frequency :
    PhysicalNambuCoulombPlasmaScreeningAt
      physicalNambu1960CoulombScreeningReadout := by
  have ward :
      PhysicalNambuMatchedMatrixWardIdentityAt
        physicalNambu1960CoulombScreeningReadout := by
    simpa [PhysicalNambuMatchedMatrixWardIdentityAt,
      physicalNambu1960CoulombScreeningReadout,
      physicalNambu1960NeutralScreeningReadout,
      physicalBCS1957LondonScreeningReadout] using
      physical_nambu_matched_ward_vertex_and_anomalous_gap_are_nonvacuous
  have response :
      PhysicalNambuGaugeRestoredLongitudinalTransverseAt
        physicalNambu1960CoulombScreeningReadout := by
    refine ⟨ward, ?_⟩
    norm_num [physicalNambu1960CoulombScreeningReadout,
      physicalNambu1960NeutralScreeningReadout,
      physicalBCS1957LondonScreeningReadout]
  refine ⟨response, ?_⟩
  norm_num [physicalNambu1960CoulombScreeningReadout,
    physicalNambu1960NeutralScreeningReadout,
    physicalBCS1957LondonScreeningReadout]

theorem physical_nambu_quasiparticle_core_charge_changes_while_total_charge_is_conserved :
    PhysicalNambuQuasiparticleCoreCloudChargeAt
      physicalNambu1960NeutralScreeningReadout := by
  refine ⟨
    physical_nambu_collective_longitudinal_cancellation_preserves_transverse_screening,
    ?_⟩
  norm_num [physicalNambu1960NeutralScreeningReadout,
    physicalBCS1957LondonScreeningReadout]

noncomputable def physicalBCSWrongLondonConstantControl :=
  { physicalBCS1957LondonScreeningReadout with
    finiteTemperatureLondonConstantValue := 3 }

noncomputable def physicalBCSWrongParamagneticCurrentControl :=
  { physicalBCS1957LondonScreeningReadout with
    paramagneticCurrentValue := 0 }

noncomputable def physicalBCSWrongDiamagneticCurrentControl :=
  { physicalBCS1957LondonScreeningReadout with
    diamagneticCurrentValue := -1 }

noncomputable def physicalBCSCaseICoherenceControl :=
  { physicalBCS1957LondonScreeningReadout with
    caseIICoherenceFactorUsed := false
    caseICoherenceFactorSubstituted := true }

noncomputable def physicalBCSLongitudinalProbeControl :=
  { physicalBCS1957LondonScreeningReadout with
    longitudinalVectorPotentialValue := 1 }

noncomputable def physicalBCSMissingExpulsionBridgeControl :=
  { physicalBCS1957LondonScreeningReadout with
    fieldExpulsionBridgeSupplied := false }

noncomputable def physicalBCSWrongZeroTemperatureEndpointControl :=
  { physicalBCS1957LondonScreeningReadout with
    zeroTemperatureLondonRatioValue := 0 }

noncomputable def physicalBCSWrongCriticalTemperatureEndpointControl :=
  { physicalBCS1957LondonScreeningReadout with
    criticalTemperatureLondonRatioValue := 1 }

noncomputable def physicalBCSFailedGaplessCancellationControl :=
  { physicalBCS1957LondonScreeningReadout with
    gaplessTotalCurrentValue := 1 }

noncomputable def physicalBCSMissingPippardKernelControl :=
  { physicalBCS1957LondonScreeningReadout with
    nonlocalPippardKernelRetained := false }

noncomputable def physicalBCSClaimedLongitudinalRestorationControl :=
  { physicalBCS1957LondonScreeningReadout with
    longitudinalGaugeRestorationEstablished := true }

noncomputable def physicalBCSClaimedCompleteTransportControl :=
  { physicalBCS1957LondonScreeningReadout with
    completeTransportCalculationEstablished := true }

noncomputable def physicalBCSClaimedStrongCouplingExactnessControl :=
  { physicalBCS1957LondonScreeningReadout with
    exactStrongCouplingFormulaEstablished := true }

noncomputable def physicalBCSGaplessClaimedScreeningControl :=
  { physicalBCS1957GaplessNormalReadout with
    bulkFieldExclusionEstablished := true }

noncomputable def physicalNambuWrongWardMatrixControl :=
  { physicalNambu1960NeutralScreeningReadout with
    chargeWardVertexMatrix := physicalMeissnerMatrix 2 0 4 2 }

noncomputable def physicalNambuMismatchedSelfEnergyKernelControl :=
  { physicalNambu1960NeutralScreeningReadout with
    wardVertexUsesSameSelfEnergyKernel := false }

noncomputable def physicalNambuOmittedChargedLineInsertionControl :=
  { physicalNambu1960NeutralScreeningReadout with
    allChargedLineVertexInsertionsIncluded := false }

noncomputable def physicalNambuClaimedGaugeInvariantVacuumControl :=
  { physicalNambu1960NeutralScreeningReadout with
    representationStateGaugeInvariant := true }

noncomputable def physicalNambuClaimedBrokenGaugeRedundancyControl :=
  { physicalNambu1960NeutralScreeningReadout with
    physicalLocalGaugeRedundancyBroken := true }

noncomputable def physicalNambuClaimedAllOrdersGaugeResponseControl :=
  { physicalNambu1960NeutralScreeningReadout with
    allOrdersExternalGaugeResponseEstablished := true }

noncomputable def physicalNambuMissingCollectiveIntermediateControl :=
  { physicalNambu1960NeutralScreeningReadout with
    collectiveIntermediateStateIncluded := false }

noncomputable def physicalNambuFailedLongitudinalCancellationControl :=
  { physicalNambu1960NeutralScreeningReadout with
    collectiveLongitudinalResponseValue := -4 }

noncomputable def physicalNambuErasedTransverseResponseControl :=
  { physicalNambu1960NeutralScreeningReadout with
    correctedTransverseResponseValue := 0 }

noncomputable def physicalNambuWrongNeutralDispersionControl :=
  { physicalNambu1960NeutralScreeningReadout with
    neutralCollectiveFrequencySquaredValue := 11 }

noncomputable def physicalNambuNeutralCoulombIncludedControl :=
  { physicalNambu1960NeutralScreeningReadout with
    longRangeCoulombPresentInInteractingSpectrum := true }

noncomputable def physicalNambuWrongPlasmaFrequencyControl :=
  { physicalNambu1960CoulombScreeningReadout with
    plasmaFrequencySquaredValue := 5 }

noncomputable def physicalNambuMissingPolarizationResummationControl :=
  { physicalNambu1960CoulombScreeningReadout with
    polarizationBubblesResummed := false }

noncomputable def physicalNambuZeroModeRetainedInCoulombSpectrumControl :=
  { physicalNambu1960CoulombScreeningReadout with
    zeroModeBelongsToInteractingSpectrum := true }

noncomputable def physicalNambuClaimedMasslessCoulombModeControl :=
  { physicalNambu1960CoulombScreeningReadout with
    physicalSpectrumContainsZeroFrequencyMode := true }

noncomputable def physicalNambuIndependentlyConservedCoreControl :=
  { physicalNambu1960NeutralScreeningReadout with
    quasiparticleCoreChargeIndependentlyConserved := true }

noncomputable def physicalNambuUnchangedCoreChargeControl :=
  { physicalNambu1960NeutralScreeningReadout with
    quasiparticleCoreChargeAfterValue := 1 }

theorem bcs_london_terms_coherence_channel_and_expulsion_bridge_are_independent :
    PhysicalBCSLongWavelengthLondonCurrentAt
        physicalBCS1957LondonScreeningReadout ∧
      ¬PhysicalBCSLongWavelengthLondonCurrentAt
          physicalBCSWrongLondonConstantControl ∧
        ¬PhysicalBCSLongWavelengthLondonCurrentAt
            physicalBCSWrongParamagneticCurrentControl ∧
          ¬PhysicalBCSLongWavelengthLondonCurrentAt
              physicalBCSWrongDiamagneticCurrentControl ∧
            ¬PhysicalBCSLongWavelengthLondonCurrentAt
                physicalBCSCaseICoherenceControl ∧
              ¬PhysicalBCSLongWavelengthLondonCurrentAt
                  physicalBCSLongitudinalProbeControl ∧
                ¬PhysicalBCSLongWavelengthLondonCurrentAt
                    physicalBCSMissingExpulsionBridgeControl := by
  refine ⟨
    physical_bcs_finite_gap_paramagnetic_diamagnetic_london_current_is_nonvacuous,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalBCSLongWavelengthLondonCurrentAt,
      physicalBCSWrongLondonConstantControl,
      physicalBCSWrongParamagneticCurrentControl,
      physicalBCSWrongDiamagneticCurrentControl,
      physicalBCSCaseICoherenceControl,
      physicalBCSLongitudinalProbeControl,
      physicalBCSMissingExpulsionBridgeControl,
      physicalBCS1957LondonScreeningReadout]

theorem bcs_london_endpoints_gapless_limit_and_nonlocal_scope_are_independent :
    PhysicalBCSLondonEndpointsAndGaplessLimitAt
        physicalBCS1957LondonScreeningReadout ∧
      ¬PhysicalBCSLondonEndpointsAndGaplessLimitAt
          physicalBCSWrongZeroTemperatureEndpointControl ∧
        ¬PhysicalBCSLondonEndpointsAndGaplessLimitAt
            physicalBCSWrongCriticalTemperatureEndpointControl ∧
          ¬PhysicalBCSLondonEndpointsAndGaplessLimitAt
              physicalBCSFailedGaplessCancellationControl ∧
            PhysicalBCSPippardPenetrationAndScopeAt
                physicalBCS1957LondonScreeningReadout ∧
              ¬PhysicalBCSPippardPenetrationAndScopeAt
                  physicalBCSMissingPippardKernelControl ∧
                ¬PhysicalBCSPippardPenetrationAndScopeAt
                    physicalBCSClaimedLongitudinalRestorationControl ∧
                  ¬PhysicalBCSPippardPenetrationAndScopeAt
                      physicalBCSClaimedCompleteTransportControl ∧
                    ¬PhysicalBCSPippardPenetrationAndScopeAt
                        physicalBCSClaimedStrongCouplingExactnessControl := by
  refine ⟨
    physical_bcs_london_endpoints_and_gapless_current_cancellation_are_nonvacuous,
    ?_, ?_, ?_,
    physical_bcs_nonlocal_penetration_and_unresolved_scope_are_nonvacuous,
    ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalBCSLondonEndpointsAndGaplessLimitAt,
      PhysicalBCSPippardPenetrationAndScopeAt,
      physicalBCSWrongZeroTemperatureEndpointControl,
      physicalBCSWrongCriticalTemperatureEndpointControl,
      physicalBCSFailedGaplessCancellationControl,
      physicalBCSMissingPippardKernelControl,
      physicalBCSClaimedLongitudinalRestorationControl,
      physicalBCSClaimedCompleteTransportControl,
      physicalBCSClaimedStrongCouplingExactnessControl,
      physicalBCS1957LondonScreeningReadout]

theorem bcs_finite_gap_and_gapless_normal_response_have_opposite_screening_status :
    PhysicalBCSLongWavelengthLondonCurrentAt
        physicalBCS1957LondonScreeningReadout ∧
      PhysicalBCSGaplessNormalCancellationAt
          physicalBCS1957GaplessNormalReadout ∧
        ¬PhysicalBCSGaplessNormalCancellationAt
            physicalBCSGaplessClaimedScreeningControl := by
  refine ⟨
    physical_bcs_finite_gap_paramagnetic_diamagnetic_london_current_is_nonvacuous,
    physical_bcs_gapless_normal_response_does_not_screen,
    ?_⟩
  norm_num [PhysicalBCSGaplessNormalCancellationAt,
    physicalBCSGaplessClaimedScreeningControl,
    physicalBCS1957GaplessNormalReadout,
    physicalBCS1957LondonScreeningReadout]

theorem nambu_matrix_ward_identity_requires_the_actual_off_diagonal_vertex :
    PhysicalNambuMatchedMatrixWardIdentityAt
        physicalNambu1960NeutralScreeningReadout ∧
      ¬PhysicalNambuMatchedMatrixWardIdentityAt
          physicalNambuWrongWardMatrixControl := by
  refine ⟨physical_nambu_matched_ward_vertex_and_anomalous_gap_are_nonvacuous,
    ?_⟩
  intro identity
  rcases identity with
    ⟨_source, _derivation, _screening, _pairing,
      _dispersion, _energy, _gap, _phaseOne, _phaseTwo,
      ward, _remaining⟩
  have offDiagonal := congrFun (congrFun ward (0 : Fin 2)) (1 : Fin 2)
  norm_num [physicalNambuWrongWardMatrixControl,
    physicalNambu1960NeutralScreeningReadout,
    physicalBCS1957LondonScreeningReadout,
    physicalMeissnerTauThree, physicalMeissnerMatrix,
    Matrix.mul_apply, Fin.sum_univ_two] at offDiagonal

theorem nambu_ward_kernel_gauge_representative_and_linear_scope_are_independent :
    PhysicalNambuMatchedMatrixWardIdentityAt
        physicalNambu1960NeutralScreeningReadout ∧
      ¬PhysicalNambuMatchedMatrixWardIdentityAt
          physicalNambuMismatchedSelfEnergyKernelControl ∧
        ¬PhysicalNambuMatchedMatrixWardIdentityAt
            physicalNambuOmittedChargedLineInsertionControl ∧
          ¬PhysicalNambuMatchedMatrixWardIdentityAt
              physicalNambuClaimedGaugeInvariantVacuumControl ∧
            ¬PhysicalNambuMatchedMatrixWardIdentityAt
                physicalNambuClaimedBrokenGaugeRedundancyControl ∧
              ¬PhysicalNambuMatchedMatrixWardIdentityAt
                  physicalNambuClaimedAllOrdersGaugeResponseControl := by
  refine ⟨physical_nambu_matched_ward_vertex_and_anomalous_gap_are_nonvacuous,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalNambuMatchedMatrixWardIdentityAt,
      physicalNambuMismatchedSelfEnergyKernelControl,
      physicalNambuOmittedChargedLineInsertionControl,
      physicalNambuClaimedGaugeInvariantVacuumControl,
      physicalNambuClaimedBrokenGaugeRedundancyControl,
      physicalNambuClaimedAllOrdersGaugeResponseControl,
      physicalNambu1960NeutralScreeningReadout,
      physicalBCS1957LondonScreeningReadout]

theorem nambu_collective_longitudinal_repair_cannot_erase_the_transverse_response :
    PhysicalNambuGaugeRestoredLongitudinalTransverseAt
        physicalNambu1960NeutralScreeningReadout ∧
      ¬PhysicalNambuGaugeRestoredLongitudinalTransverseAt
          physicalNambuMissingCollectiveIntermediateControl ∧
        ¬PhysicalNambuGaugeRestoredLongitudinalTransverseAt
            physicalNambuFailedLongitudinalCancellationControl ∧
          ¬PhysicalNambuGaugeRestoredLongitudinalTransverseAt
              physicalNambuErasedTransverseResponseControl := by
  refine ⟨
    physical_nambu_collective_longitudinal_cancellation_preserves_transverse_screening,
    ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalNambuGaugeRestoredLongitudinalTransverseAt,
      physicalNambuMissingCollectiveIntermediateControl,
      physicalNambuFailedLongitudinalCancellationControl,
      physicalNambuErasedTransverseResponseControl,
      physicalNambu1960NeutralScreeningReadout,
      physicalBCS1957LondonScreeningReadout]
  intro _ equality
  have unequal : (0 : Real) ≠ 1 := by norm_num
  exact unequal equality

theorem nambu_neutral_collective_pair_and_coulomb_plasma_have_distinct_spectra :
    PhysicalNambuNeutralCollectiveScreeningAt
        physicalNambu1960NeutralScreeningReadout ∧
      ¬PhysicalNambuNeutralCollectiveScreeningAt
          physicalNambuWrongNeutralDispersionControl ∧
        ¬PhysicalNambuNeutralCollectiveScreeningAt
            physicalNambuNeutralCoulombIncludedControl ∧
          PhysicalNambuCoulombPlasmaScreeningAt
              physicalNambu1960CoulombScreeningReadout ∧
            ¬PhysicalNambuCoulombPlasmaScreeningAt
                physicalNambuWrongPlasmaFrequencyControl ∧
              ¬PhysicalNambuCoulombPlasmaScreeningAt
                  physicalNambuMissingPolarizationResummationControl ∧
                ¬PhysicalNambuCoulombPlasmaScreeningAt
                    physicalNambuZeroModeRetainedInCoulombSpectrumControl ∧
                  ¬PhysicalNambuCoulombPlasmaScreeningAt
                      physicalNambuClaimedMasslessCoulombModeControl := by
  refine ⟨physical_nambu_neutral_pair_is_gapless_only_without_coulomb,
    ?_, ?_,
    physical_nambu_coulomb_restored_screening_has_a_finite_plasma_frequency,
    ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalNambuNeutralCollectiveScreeningAt,
      PhysicalNambuCoulombPlasmaScreeningAt,
      physicalNambuWrongNeutralDispersionControl,
      physicalNambuNeutralCoulombIncludedControl,
      physicalNambuWrongPlasmaFrequencyControl,
      physicalNambuMissingPolarizationResummationControl,
      physicalNambuZeroModeRetainedInCoulombSpectrumControl,
      physicalNambuClaimedMasslessCoulombModeControl,
      physicalNambu1960CoulombScreeningReadout,
      physicalNambu1960NeutralScreeningReadout,
      physicalBCS1957LondonScreeningReadout]
  intro _ equality
  have unequal : (11 : Real) ≠ 3 * 4 := by norm_num
  exact unequal equality

theorem nambu_charge_conservation_requires_the_collective_cloud :
    PhysicalNambuQuasiparticleCoreCloudChargeAt
        physicalNambu1960NeutralScreeningReadout ∧
      ¬PhysicalNambuQuasiparticleCoreCloudChargeAt
          physicalNambuIndependentlyConservedCoreControl ∧
        ¬PhysicalNambuQuasiparticleCoreCloudChargeAt
            physicalNambuUnchangedCoreChargeControl := by
  refine ⟨
    physical_nambu_quasiparticle_core_charge_changes_while_total_charge_is_conserved,
    ?_, ?_⟩
  all_goals
    norm_num [PhysicalNambuQuasiparticleCoreCloudChargeAt,
      physicalNambuIndependentlyConservedCoreControl,
      physicalNambuUnchangedCoreChargeControl,
      physicalNambu1960NeutralScreeningReadout,
      physicalBCS1957LondonScreeningReadout]

theorem bcs_and_nambu_screening_mechanisms_are_physically_distinct :
    physicalBCS1957LondonScreeningReadout.source ≠
        physicalNambu1960NeutralScreeningReadout.source ∧
      physicalBCS1957LondonScreeningReadout.derivation ≠
          physicalNambu1960NeutralScreeningReadout.derivation ∧
        physicalBCS1957LondonScreeningReadout.caseIICoherenceFactorUsed =
            true ∧
          physicalNambu1960NeutralScreeningReadout.caseIICoherenceFactorUsed =
              false ∧
            physicalBCS1957LondonScreeningReadout.longitudinalGaugeRestorationEstablished =
                false ∧
              physicalNambu1960NeutralScreeningReadout.longitudinalGaugeRestorationEstablished =
                  true ∧
                physicalNambu1960NeutralScreeningReadout.correctedTransverseResponseValue =
                    physicalNambu1960NeutralScreeningReadout.bareTransverseResponseValue ∧
                  physicalBCS1957LondonScreeningReadout.model =
                    physicalNambu1960NeutralScreeningReadout.model := by
  simp [physicalBCS1957LondonScreeningReadout,
    physicalNambu1960NeutralScreeningReadout]

def physicalMeissnerScopePossibility :
    PossibilityStatusContext PhysicalMeissnerScopeClaim PhysicalMeissnerSource where
  consideredPossibleAt := fun claim source =>
    (source = .bardeenCooperSchrieffer1957 ∧
      (claim = .bcsOriginalCalculationEstablishesLongitudinalGaugeInvariance ∨
        claim = .bcsOpposingCurrentAloneExcludesBulkField ∨
        claim = .bcsFiniteGapGapsEveryCollectiveExcitation ∨
        claim = .bcsEquilibriumResponseDerivesCompleteTransport ∨
        claim = .bcsWeakCouplingFormulaIsExactAtStrongCoupling)) ∨
      (source = .nambu1960 ∧
        (claim = .nambuBareLongitudinalResponseIsAlreadyGaugeInvariant ∨
          claim = .nambuCollectiveCorrectionErasesTransverseScreening ∨
          claim = .nambuNeutralGaplessPairRemainsInCoulombSpectrum ∨
          claim = .nambuWardIdentityEstablishesAllExternalFieldOrders ∨
          claim = .gaugeRelatedVacuaPhysicallyBreakLocalGaugeRedundancy ∨
          claim = .quasiparticleCoreChargeIsIndependentlyConserved))

def physicalMeissnerScopeEstablishment :
    EstablishmentStatusContext PhysicalMeissnerScopeClaim PhysicalMeissnerSource where
  establishedAt := fun claim _ =>
    claim = .sourceQualifiedStaticTransverseScreening

theorem meissner_source_overclaims_remain_epistemically_open :
    physicalMeissnerScopePossibility.TentativeAt
        physicalMeissnerScopeEstablishment
          .bcsOriginalCalculationEstablishesLongitudinalGaugeInvariance
            .bardeenCooperSchrieffer1957 ∧
      physicalMeissnerScopePossibility.TentativeAt
          physicalMeissnerScopeEstablishment
            .bcsEquilibriumResponseDerivesCompleteTransport
              .bardeenCooperSchrieffer1957 ∧
        physicalMeissnerScopePossibility.TentativeAt
            physicalMeissnerScopeEstablishment
              .bcsWeakCouplingFormulaIsExactAtStrongCoupling
                .bardeenCooperSchrieffer1957 ∧
          physicalMeissnerScopePossibility.TentativeAt
              physicalMeissnerScopeEstablishment
                .nambuBareLongitudinalResponseIsAlreadyGaugeInvariant
                  .nambu1960 ∧
            physicalMeissnerScopePossibility.TentativeAt
                physicalMeissnerScopeEstablishment
                  .nambuCollectiveCorrectionErasesTransverseScreening
                    .nambu1960 ∧
              physicalMeissnerScopePossibility.TentativeAt
                  physicalMeissnerScopeEstablishment
                    .nambuNeutralGaplessPairRemainsInCoulombSpectrum
                      .nambu1960 ∧
                physicalMeissnerScopePossibility.TentativeAt
                    physicalMeissnerScopeEstablishment
                      .nambuWardIdentityEstablishesAllExternalFieldOrders
                        .nambu1960 ∧
                  physicalMeissnerScopePossibility.TentativeAt
                      physicalMeissnerScopeEstablishment
                        .gaugeRelatedVacuaPhysicallyBreakLocalGaugeRedundancy
                          .nambu1960 ∧
                    physicalMeissnerScopePossibility.TentativeAt
                        physicalMeissnerScopeEstablishment
                          .quasiparticleCoreChargeIsIndependentlyConserved
                            .nambu1960 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalMeissnerScopePossibility,
    physicalMeissnerScopeEstablishment]

theorem
    meissner_sources_distinguish_london_coherence_ward_collective_gauge_plasma_and_scope :
    PhysicalBCSPippardPenetrationAndScopeAt
        physicalBCS1957LondonScreeningReadout ∧
      PhysicalBCSGaplessNormalCancellationAt
          physicalBCS1957GaplessNormalReadout ∧
        PhysicalNambuNeutralCollectiveScreeningAt
            physicalNambu1960NeutralScreeningReadout ∧
          PhysicalNambuCoulombPlasmaScreeningAt
              physicalNambu1960CoulombScreeningReadout ∧
            PhysicalNambuQuasiparticleCoreCloudChargeAt
                physicalNambu1960NeutralScreeningReadout ∧
              physicalBCS1957LondonScreeningReadout.source ≠
                  physicalNambu1960NeutralScreeningReadout.source ∧
                physicalBCS1957LondonScreeningReadout.derivation ≠
                    physicalNambu1960NeutralScreeningReadout.derivation ∧
                  ¬PhysicalBCSLongWavelengthLondonCurrentAt
                      physicalBCSCaseICoherenceControl ∧
                    ¬PhysicalNambuMatchedMatrixWardIdentityAt
                        physicalNambuWrongWardMatrixControl ∧
                      ¬PhysicalNambuGaugeRestoredLongitudinalTransverseAt
                          physicalNambuErasedTransverseResponseControl ∧
                        ¬PhysicalNambuCoulombPlasmaScreeningAt
                            physicalNambuZeroModeRetainedInCoulombSpectrumControl := by
  refine ⟨physical_bcs_nonlocal_penetration_and_unresolved_scope_are_nonvacuous,
    physical_bcs_gapless_normal_response_does_not_screen,
    physical_nambu_neutral_pair_is_gapless_only_without_coulomb,
    physical_nambu_coulomb_restored_screening_has_a_finite_plasma_frequency,
    physical_nambu_quasiparticle_core_charge_changes_while_total_charge_is_conserved,
    bcs_and_nambu_screening_mechanisms_are_physically_distinct.1,
    bcs_and_nambu_screening_mechanisms_are_physically_distinct.2.1,
    bcs_london_terms_coherence_channel_and_expulsion_bridge_are_independent.2.2.2.2.1,
    nambu_matrix_ward_identity_requires_the_actual_off_diagonal_vertex.2,
    nambu_collective_longitudinal_repair_cannot_erase_the_transverse_response.2.2.2,
    nambu_neutral_collective_pair_and_coulomb_plasma_have_distinct_spectra.2.2.2.2.2.2.1⟩

end Countermodels

/--
The actual gap-to-response calculation retains the selected quasiparticle
spectrum and finite gap, the paper-local admissibility bridge, and the
independently calculated transverse current, opposing sign, and bulk-field
exclusion. A gapped quasiparticle spectrum is not identified with a gapless
collective spectrum or with electromagnetic screening by itself.
-/
def SelectedGapTransverseScreeningCalculationHandoffAt
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    (gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum)
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime) : Prop :=
  gapContext.SelectedSelfConsistentSpectralGapSemanticsAt gapModel ∧
    gapModel.nontrivialSolutionAt
        gapModel.description gapModel.gap gapModel.regime ∧
      gapModel.excitationInSpectrum
          gapModel.excitation gapModel.spectrum ∧
        gapModel.finiteGap gapModel.gap ∧
          gapModel.spectrumGappedBy gapModel.spectrum gapModel.gap ∧
            context.EstablishedGapAdmissibleForTransverseResponseSetupAt
                gapContext gapModel model ∧
              context.TransverseResponseSetupAt model ∧
                model.inducedCurrentCalculatedAt
                    model.response model.current model.field model.regime ∧
                  model.longWavelengthCurrentOpposesFieldAt
                      model.current model.field model.regime ∧
                    model.bulkFieldExcludedAt
                      model.system model.field model.regime

/--
The gap explanation, screening mechanism, and their paper-local joining
calculation have separately typed, independently realized derivations.
Both exact selected models and the physical cross-framework handoff remain
present in the conclusion.
-/
def SourceSensitiveGapTransverseScreeningHandoffAt
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    (gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum)
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime)
    {GapDerivation ScreeningDerivation HandoffDerivation : Type uDerivation}
    (gapSource : GapDerivation)
    (gapObtains : GapDerivation -> Prop)
    (screeningSource : ScreeningDerivation)
    (screeningObtains : ScreeningDerivation -> Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation -> Prop) : Prop :=
  context.SelectedGapTransverseScreeningCalculationHandoffAt
      gapContext gapModel model ∧
    gapContext.SourceStructuralSelfConsistentSpectralGapExplanationAt
        gapModel gapSource gapObtains ∧
      model.DirectSourceMechanisticTransverseMeissnerScreeningExplanationAt
          screeningSource screeningObtains ∧
        handoffObtains handoffSource

/-- Completed gap-supported screening with all three historical sources. -/
def SourceSensitiveGapSupportedTransverseMeissnerScreeningAt
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    (gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum)
    (model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime)
    {GapDerivation ScreeningDerivation HandoffDerivation : Type uDerivation}
    (gapSource : GapDerivation)
    (gapObtains : GapDerivation -> Prop)
    (screeningSource : ScreeningDerivation)
    (screeningObtains : ScreeningDerivation -> Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation -> Prop) : Prop :=
  context.NonvacuousGapSupportedTransverseMeissnerScreeningAt
      gapContext gapModel model ∧
    context.SourceSensitiveGapTransverseScreeningHandoffAt
      gapContext gapModel model gapSource gapObtains
        screeningSource screeningObtains handoffSource handoffObtains

/-- The ordinary completed composition retains the full physical handoff. -/
theorem
    gap_supported_screening_realizes_selected_gap_transverse_calculation_handoff
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    {gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    (composition :
      context.NonvacuousGapSupportedTransverseMeissnerScreeningAt
        gapContext gapModel model) :
    context.SelectedGapTransverseScreeningCalculationHandoffAt
      gapContext gapModel model := by
  rcases composition with
    ⟨gap, establishedGap, admissibility, responseSetup, screening⟩
  exact
    ⟨establishedGap.1, gap.2.2.1, gap.2.2.2.1, gap.2.2.2.2.1,
      gap.2.2.2.2.2, admissibility, responseSetup,
      screening.2.1, screening.2.2.1, screening.2.2.2⟩

/-- Both child sources still require an independently realized joining source. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_gap_screening_handoff
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    {gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    {GapDerivation ScreeningDerivation HandoffDerivation : Type uDerivation}
    (gapSource : GapDerivation)
    (gapObtains : GapDerivation -> Prop)
    (screeningSource : ScreeningDerivation)
    (screeningObtains : ScreeningDerivation -> Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation -> Prop)
    (composition :
      context.NonvacuousGapSupportedTransverseMeissnerScreeningAt
        gapContext gapModel model)
    (gapExplanation :
      gapContext.SourceStructuralSelfConsistentSpectralGapExplanationAt
        gapModel gapSource gapObtains)
    (screeningExplanation :
      model.DirectSourceMechanisticTransverseMeissnerScreeningExplanationAt
        screeningSource screeningObtains)
    (handoffRealized : handoffObtains handoffSource) :
    context.SourceSensitiveGapTransverseScreeningHandoffAt
      gapContext gapModel model gapSource gapObtains
        screeningSource screeningObtains handoffSource handoffObtains :=
  ⟨context
      |>.gap_supported_screening_realizes_selected_gap_transverse_calculation_handoff
        gapContext composition,
    gapExplanation, screeningExplanation, handoffRealized⟩

/-- Compose the ordinary physical endpoint with all three source derivations. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_gap_screening_composition
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    {gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    {GapDerivation ScreeningDerivation HandoffDerivation : Type uDerivation}
    (gapSource : GapDerivation)
    (gapObtains : GapDerivation -> Prop)
    (screeningSource : ScreeningDerivation)
    (screeningObtains : ScreeningDerivation -> Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation -> Prop)
    (composition :
      context.NonvacuousGapSupportedTransverseMeissnerScreeningAt
        gapContext gapModel model)
    (gapExplanation :
      gapContext.SourceStructuralSelfConsistentSpectralGapExplanationAt
        gapModel gapSource gapObtains)
    (screeningExplanation :
      model.DirectSourceMechanisticTransverseMeissnerScreeningExplanationAt
        screeningSource screeningObtains)
    (handoffRealized : handoffObtains handoffSource) :
    context.SourceSensitiveGapSupportedTransverseMeissnerScreeningAt
      gapContext gapModel model gapSource gapObtains
        screeningSource screeningObtains handoffSource handoffObtains :=
  ⟨composition,
    context
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_gap_screening_handoff
        gapContext gapSource gapObtains screeningSource screeningObtains
          handoffSource handoffObtains composition gapExplanation
            screeningExplanation handoffRealized⟩

/-- Forgetting provenance preserves both completed physical child endpoints. -/
theorem source_sensitive_gap_screening_entails_ordinary_composition
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    {gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    {GapDerivation ScreeningDerivation HandoffDerivation : Type uDerivation}
    {gapSource : GapDerivation}
    {gapObtains : GapDerivation -> Prop}
    {screeningSource : ScreeningDerivation}
    {screeningObtains : ScreeningDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveGapSupportedTransverseMeissnerScreeningAt
        gapContext gapModel model gapSource gapObtains
          screeningSource screeningObtains handoffSource handoffObtains) :
    context.NonvacuousGapSupportedTransverseMeissnerScreeningAt
      gapContext gapModel model :=
  composition.1

/-- The selected quasiparticle gap retains its own historical derivation. -/
theorem source_sensitive_gap_screening_handoff_exposes_gap_derivation
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    {gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    {GapDerivation ScreeningDerivation HandoffDerivation : Type uDerivation}
    {gapSource : GapDerivation}
    {gapObtains : GapDerivation -> Prop}
    {screeningSource : ScreeningDerivation}
    {screeningObtains : ScreeningDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (handoff :
      context.SourceSensitiveGapTransverseScreeningHandoffAt
        gapContext gapModel model gapSource gapObtains
          screeningSource screeningObtains handoffSource handoffObtains) :
    gapObtains gapSource :=
  gapContext
    |>.source_structural_self_consistent_spectral_gap_explanation_exposes_derivation
      handoff.2.1

/-- The electromagnetic mechanism retains its own historical derivation. -/
theorem source_sensitive_gap_screening_handoff_exposes_screening_derivation
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    {gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    {GapDerivation ScreeningDerivation HandoffDerivation : Type uDerivation}
    {gapSource : GapDerivation}
    {gapObtains : GapDerivation -> Prop}
    {screeningSource : ScreeningDerivation}
    {screeningObtains : ScreeningDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (handoff :
      context.SourceSensitiveGapTransverseScreeningHandoffAt
        gapContext gapModel model gapSource gapObtains
          screeningSource screeningObtains handoffSource handoffObtains) :
    screeningObtains screeningSource :=
  model.source_mechanistic_transverse_screening_explanation_exposes_derivation
    handoff.2.2.1

/-- Neither completed child source can manufacture their joining derivation. -/
theorem source_sensitive_gap_screening_handoff_exposes_handoff_derivation
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    {gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    {GapDerivation ScreeningDerivation HandoffDerivation : Type uDerivation}
    {gapSource : GapDerivation}
    {gapObtains : GapDerivation -> Prop}
    {screeningSource : ScreeningDerivation}
    {screeningObtains : ScreeningDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (handoff :
      context.SourceSensitiveGapTransverseScreeningHandoffAt
        gapContext gapModel model gapSource gapObtains
          screeningSource screeningObtains handoffSource handoffObtains) :
    handoffObtains handoffSource :=
  handoff.2.2.2

/-- Spectral gaps and electromagnetic screening remain separate outputs. -/
theorem source_sensitive_gap_screening_retains_spectrum_and_opposing_current
    {GapDescription : Type uGapDescription}
    {GapRegime : Type uGapRegime}
    {Gap : Type uGap}
    {Excitation : Type uExcitation}
    {Spectrum : Type uSpectrum}
    (gapContext :
      SelfConsistentSpectralGapContext
        GapDescription GapRegime Gap Excitation Spectrum)
    {gapModel :
      SelfConsistentSpectralGapModel
        GapDescription GapRegime Gap Excitation Spectrum}
    {model :
      TransverseMeissnerScreeningModel
        Description System Response Current Field Regime}
    {GapDerivation ScreeningDerivation HandoffDerivation : Type uDerivation}
    {gapSource : GapDerivation}
    {gapObtains : GapDerivation -> Prop}
    {screeningSource : ScreeningDerivation}
    {screeningObtains : ScreeningDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveGapSupportedTransverseMeissnerScreeningAt
        gapContext gapModel model gapSource gapObtains
          screeningSource screeningObtains handoffSource handoffObtains) :
    gapModel.excitationInSpectrum gapModel.excitation gapModel.spectrum ∧
      gapModel.finiteGap gapModel.gap ∧
        gapModel.spectrumGappedBy gapModel.spectrum gapModel.gap ∧
          model.longWavelengthCurrentOpposesFieldAt
              model.current model.field model.regime ∧
            model.bulkFieldExcludedAt
              model.system model.field model.regime := by
  rcases composition.2.1 with
    ⟨_selectedGap, _nontrivial, excitation, finiteGap, gappedSpectrum,
      _admissibility, _responseSetup, _inducedCurrent,
      opposingCurrent, bulkExclusion⟩
  exact ⟨excitation, finiteGap, gappedSpectrum,
    opposingCurrent, bulkExclusion⟩

namespace Countermodels

open SelfConsistentSpectralGapContext.Countermodels

/--
Real quasiparticle and response distinctions coexist with the completed gap,
the completed transverse screening route, and both child sources; none of
them fabricates an independently false gap-to-response joining derivation.
-/
theorem
    completed_gap_screening_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    physicalBcsSpectralGapModel.gap ≠
        nambuSpectralGapControlModel.gap ∧
      physicalBcsSpectralGapModel.excitation ≠
          PhysicalGapExcitation.nambuCollectiveMode ∧
        physicalMeissnerScreeningModel.current ≠
            ScreeningCurrent.aligned ∧
          physicalMeissnerScreeningModel.field ≠
              ScreeningField.residualBulk ∧
            (physicalMeissnerScreeningContext
              |>.NonvacuousGapSupportedTransverseMeissnerScreeningAt
                physicalBcsSpectralGapContext physicalBcsSpectralGapModel
                  physicalMeissnerScreeningModel) ∧
              (physicalBcsSpectralGapContext
                |>.SourceStructuralSelfConsistentSpectralGapExplanationAt
                  physicalBcsSpectralGapModel ()
                    (fun _ : Unit => True)) ∧
                (physicalMeissnerScreeningModel
                  |>.DirectSourceMechanisticTransverseMeissnerScreeningExplanationAt
                    () (fun _ : Unit => True)) ∧
                  ¬(physicalMeissnerScreeningContext
                    |>.SourceSensitiveGapSupportedTransverseMeissnerScreeningAt
                      physicalBcsSpectralGapContext
                        physicalBcsSpectralGapModel
                          physicalMeissnerScreeningModel
                            () (fun _ : Unit => True)
                            () (fun _ : Unit => True)
                            () (fun _ : Unit => False)) := by
  obtain
      ⟨_descriptionDifferent, gapDifferent, _spectrumDifferent,
        _selfConsistency, _noSolution, _finiteGap, _ungappedSpectrum,
        _collectiveInSpectrum, _collectiveNotGapped,
        establishedGap, _nambuGap⟩ :=
    spectral_gap_distinguishes_pairing_gaps_excitations_spectra_and_controls
  obtain
      ⟨_appliedField, fieldDifferent, _opposingCurrent, currentDifferent,
        _systemDifferent, _alignedCalculated, _alignedNotOpposing,
        _opposingWithoutBulk, _bulkNotExcluded,
        establishedScreening, _controlScreening⟩ :=
    meissner_screening_distinguishes_fields_currents_systems_and_controls
  have responseSetup :
      physicalMeissnerScreeningContext.TransverseResponseSetupAt
        physicalMeissnerScreeningModel :=
    ⟨establishedScreening.1, establishedScreening.2.1⟩
  have admissibility :
      physicalMeissnerScreeningContext
        |>.EstablishedGapAdmissibleForTransverseResponseSetupAt
          physicalBcsSpectralGapContext physicalBcsSpectralGapModel
            physicalMeissnerScreeningModel :=
    fun _ _ _ _ _ => responseSetup
  have composition :
      physicalMeissnerScreeningContext
        |>.NonvacuousGapSupportedTransverseMeissnerScreeningAt
          physicalBcsSpectralGapContext physicalBcsSpectralGapModel
            physicalMeissnerScreeningModel :=
    ⟨establishedGap.2, establishedGap, admissibility,
      responseSetup, establishedScreening.2⟩
  have gapSource :=
    physicalBcsSpectralGapContext
      |>.source_derivation_and_applicable_route_realize_source_structural_self_consistent_spectral_gap_explanation
        () (fun _ : Unit => True) trivial
          (physicalBcsSpectralGapContext
            |>.established_gap_exposes_complete_route establishedGap)
  have screeningSource :=
    physicalMeissnerScreeningModel
      |>.source_derivation_and_nonvacuous_screening_realize_source_mechanistic_explanation
        () (fun _ : Unit => True) trivial establishedScreening.2
  refine
    ⟨gapDifferent, ?_, currentDifferent, fieldDifferent,
      composition, gapSource, screeningSource, ?_⟩
  · change PhysicalGapExcitation.bcsQuasiparticle ≠
      PhysicalGapExcitation.nambuCollectiveMode
    intro equalExcitations
    cases equalExcitations
  · intro sourced
    exact
      physicalMeissnerScreeningContext
        |>.source_sensitive_gap_screening_handoff_exposes_handoff_derivation
          physicalBcsSpectralGapContext sourced.2

end Countermodels

end TransverseMeissnerScreeningContext

end PhysicsLogic.Framework
