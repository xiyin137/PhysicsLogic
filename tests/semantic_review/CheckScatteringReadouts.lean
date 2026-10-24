import PhysicsLogicConsumer.NuclearScattering

set_option autoImplicit false
open PhysicsLogic.Framework.ElasticSWave
open PhysicsLogicConsumer.NuclearScattering.ReadoutComparison
noncomputable section

example : ∀ (phase : Real → Real) (band : Set Real) (sector : Real → Prop),
    (phaseApproximationContext.ActiveTargetSectorAt phase band sector ↔
      ∃ momentum, sector momentum ∧ momentum ∈ band) ∧
    (amplitudeApproximationContext.ActiveTargetSectorAt phase band sector ↔
      ∃ momentum, sector momentum ∧ momentum ∈ band) ∧
    ((amplitudeApproximationContext.predictions.mapValues
      (fun _ amplitude => 4 * Real.pi * Complex.normSq amplitude)).ActivePredictionSectorAt phase band sector ↔
      ∃ momentum, sector momentum ∧ momentum ∈ band) :=
  all_three_readouts_have_the_same_active_momentum_sector

example :
    let phase : Real → Real := fun _ => 0
    let band : Set Real := {0}
    let sector : Real → Prop := fun _ => True
    phaseApproximationContext.ActiveTargetSectorAt phase band sector ∧
      amplitudeApproximationContext.ActiveTargetSectorAt phase band sector ∧
      (amplitudeApproximationContext.predictions.mapValues
        (fun _ amplitude => 4 * Real.pi * Complex.normSq amplitude)).ActivePredictionSectorAt phase band sector ∧
      ¬phaseApproximationContext.validity.validAt phase band ∧
      ¬amplitudeApproximationContext.validity.validAt phase band :=
  active_totalized_readouts_do_not_establish_physical_validity

example : ∀ (left right : Real → Real) (band : Set Real) (sector : Real → Prop),
    phaseApproximationContext.predictions.EmpiricallyEquivalent left right band sector ↔
      amplitudeApproximationContext.predictions.EmpiricallyEquivalent left right band sector :=
  complex_amplitude_equivalence_preserves_the_effective_range_function

example : ∀ (left right : Real → Real) (band : Set Real) (sector : Real → Prop),
    (∀ momentum, sector momentum → momentum ∈ band →
      0 ≤ left momentum ∧ 0 ≤ right momentum) →
    (phaseApproximationContext.predictions.EmpiricallyEquivalent left right band sector ↔
      (phaseApproximationContext.predictions.mapValues
        (fun momentum value => 4 * Real.pi * Complex.normSq (reducedAmplitude value momentum))).EmpiricallyEquivalent
          left right band sector) :=
  a_nonnegative_branch_makes_cross_section_agreement_reflective

example :
    let left : Real → Real := fun _ => 1
    let right : Real → Real := fun _ => -1
    let band : Set Real := Set.Ioi 0
    let sector : Real → Prop := fun momentum => 0 < momentum
    let readout := amplitudeApproximationContext.predictions.mapValues
      (fun _ amplitude => 4 * Real.pi * Complex.normSq amplitude)
    (∀ momentum, 0 < momentum →
      NonvacuousElasticSWaveAt (left momentum) momentum (reducedAmplitude (left momentum) momentum) ∧
        NonvacuousElasticSWaveAt (right momentum) momentum (reducedAmplitude (right momentum) momentum)) ∧
      readout.EmpiricallyEquivalent left right band sector ∧
        ¬amplitudeApproximationContext.predictions.EmpiricallyEquivalent left right band sector :=
  elastic_cross_section_equivalence_does_not_determine_complex_amplitudes

#print axioms PhysicsLogicConsumer.NuclearScattering.ReadoutComparison.complex_amplitude_equivalence_preserves_the_effective_range_function
#print axioms PhysicsLogicConsumer.NuclearScattering.ReadoutComparison.all_three_readouts_have_the_same_active_momentum_sector
#print axioms PhysicsLogicConsumer.NuclearScattering.ReadoutComparison.active_totalized_readouts_do_not_establish_physical_validity
#print axioms PhysicsLogicConsumer.NuclearScattering.ReadoutComparison.a_nonnegative_branch_makes_cross_section_agreement_reflective
#print axioms PhysicsLogicConsumer.NuclearScattering.ReadoutComparison.elastic_cross_section_equivalence_does_not_determine_complex_amplitudes
