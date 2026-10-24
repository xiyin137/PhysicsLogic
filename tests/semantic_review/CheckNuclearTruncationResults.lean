import PhysicsLogicConsumer.NuclearScattering

open PhysicsLogicConsumer.NuclearScattering PhysicsLogic.Framework.ElasticSWave
open RangeTruncation

example : ∀ (d : LowEnergyData) (a b : Real), d.AdmissibleScaleAt a → d.AdmissibleScaleAt b →
    d.leading a = d.leading b ∧ d.correction a = d.correction b :=
  LowEnergyData.running_contacts_preserve_the_two_amplitude_terms
example : nuclearData.LowEnergyHierarchyAt ∧
    nuclearData.runningContact 0 ≠ nuclearData.runningContact 1 ∧
    nuclearData.leading 0 = nuclearData.leading 1 ∧ nuclearData.correction 0 = nuclearData.correction 1 ∧
    NonvacuousElasticSWaveAt (-nuclearData.inverseScatteringLength) nuclearData.momentum (nuclearData.leading 0) ∧
    LinearizedOpticalTheoremAt nuclearData.momentum (nuclearData.leading 0) (nuclearData.correction 0) ∧
    (∀ t : Real, opticalDefect nuclearData.momentum (nuclearData.leading 0 + (t : Complex) * nuclearData.correction 0) =
      -nuclearData.momentum * t^2 * Complex.normSq (nuclearData.correction 0)) ∧
    ¬ElasticUnitaryAt nuclearData.momentum (nuclearData.leading 0 + nuclearData.correction 0) ∧
    ElasticUnitaryAt nuclearData.momentum (nuclearData.resummedDerivativeContact 0) ∧
    nuclearData.resummedDerivativeContact 0 ≠ nuclearData.leading 0 + nuclearData.correction 0 :=
  nuclear_truncation_is_orderwise_not_exactly_unitary
example : nuclearData.leading 0 = nuclearData.leading 1 ∧ nuclearData.correction 0 = nuclearData.correction 1 ∧
    ElasticUnitaryAt nuclearData.momentum (nuclearData.resummedDerivativeContact 0) ∧
    ElasticUnitaryAt nuclearData.momentum (nuclearData.resummedDerivativeContact 1) ∧
    nuclearData.resummedDerivativeContact 0 ≠ nuclearData.resummedDerivativeContact 1 :=
  exactly_unitary_two_contact_resummations_need_not_be_scale_independent
example : ∀ (d : LowEnergyData), d.LowEnergyHierarchyAt →
    |d.effectiveRange / 2 * d.momentum^2| / d.momentum ≤ 1 / 32 :=
  the_declared_hierarchy_bounds_the_relative_insertion
example : ∀ (d : LowEnergyData) (s : Real), d.LowEnergyHierarchyAt → d.AdmissibleScaleAt s →
    ‖d.correction s‖ ≤ (1 / 32 : Real) * ‖d.leading s‖ := the_single_insertion_has_a_small_relative_norm
example : ∀ (d : LowEnergyData) (s : Real), d.LowEnergyHierarchyAt → d.AdmissibleScaleAt s →
    ‖reducedAmplitude (-d.inverseScatteringLength + d.effectiveRange / 2 * d.momentum^2) d.momentum -
      (d.leading s + d.correction s)‖ ≤ (1 / 1024 : Real) * ‖d.leading s‖ :=
  resumming_only_the_range_term_has_a_quadratic_relative_error
example : ∀ (d : LowEnergyData) (s k e : Real), d.LowEnergyHierarchyAt → d.AdmissibleScaleAt s →
    |k - (-d.inverseScatteringLength + d.effectiveRange / 2 * d.momentum^2)| ≤ e →
    ‖reducedAmplitude k d.momentum - (d.leading s + d.correction s)‖ ≤
      e / d.momentum^2 + (1 / 1024 : Real) * ‖d.leading s‖ :=
  a_physical_phase_remainder_needs_its_own_error_budget
example : let phase : Real → Real := fun p => 1 + p^2 / 32 - 33 * p^4 / 32
    nuclearData.LowEnergyHierarchyAt ∧
    PhysicsLogic.Framework.EffectiveRangeExpansion.NonvacuousEffectiveRangeExpansionAt
      phase nuclearData.inverseScatteringLength nuclearData.effectiveRange ∧
    (∀ p : Real, 0 < p → NonvacuousElasticSWaveAt (phase p) p (reducedAmplitude (phase p) p)) ∧
    (1 / 2 : Real) < ‖reducedAmplitude (phase nuclearData.momentum) nuclearData.momentum -
      (nuclearData.leading 0 + nuclearData.correction 0)‖ :=
  two_low_energy_coefficients_and_unitarity_do_not_bound_the_omitted_terms
