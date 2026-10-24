import PhysicsLogic.Papers.HughesRobinsonBeltranLopez1960

open PhysicsLogic.Papers.HughesRobinsonBeltranLopez1960

example (T : HughesTypes) (f : HughesFramework T) (reference : T.Frequency)
    (regime : T.Regime) : f.ReferenceInsensitiveAt reference regime =
    (∀ orientation, f.referenceAnisotropyFrequencyShiftAt reference orientation regime = 0) := rfl

example (T : HughesTypes) (f : HughesFramework T) : f.NuclearScanSetup =
    (f.nucleusHasTransitionAt f.lithiumNucleus f.lithiumTransition f.selectedRegime ∧
      f.nuclearSpinThreeHalvesAt f.lithiumNucleus f.selectedRegime ∧
      f.SiderealOrientationChange ∧
      f.ReferenceInsensitiveAt f.atomichronFrequency f.selectedRegime ∧
      f.ReferenceInsensitiveAt f.protonReferenceFrequency f.selectedRegime ∧
      f.magneticFieldStabilizedByAt f.protonReferenceFrequency f.selectedRegime ∧
      f.transitionScannedOverAt f.lithiumTransition f.halfSiderealDay f.selectedRegime) := rfl
