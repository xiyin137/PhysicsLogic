import PhysicsLogic.Papers.HughesRobinsonBeltranLopez1960

open PhysicsLogic.Papers.HughesRobinsonBeltranLopez1960

example : ∀ (T : HughesTypes) (f : HughesFramework T), f.NuclearScanSetup →
    f.ReferenceInsensitiveAt f.atomichronFrequency f.selectedRegime ∧
      f.ReferenceInsensitiveAt f.protonReferenceFrequency f.selectedRegime :=
  fun _ => HughesFramework.nuclear_scan_requires_both_frequency_reference_controls

example (T : HughesTypes) (f : HughesFramework T) (reference : T.Frequency)
    (transition : T.Transition) (evidence : T.Evidence) (regime : T.Regime) :
    f.toControlledResonanceModelTestContext.referenceProtectedAt
        reference transition evidence regime =
      (reference = f.atomichronFrequency ∧ transition = f.lithiumTransition ∧
        evidence = f.combinedNullEvidence ∧ regime = f.selectedRegime ∧
        (∀ orientation, f.referenceAnisotropyFrequencyShiftAt reference orientation regime = 0) ∧
        (∀ orientation, f.referenceAnisotropyFrequencyShiftAt
          f.protonReferenceFrequency orientation regime = 0) ∧
        f.magneticFieldStabilizedByAt f.protonReferenceFrequency regime) := rfl

#print axioms HughesFramework.nuclear_scan_requires_both_frequency_reference_controls
