import PhysicsLogic.Papers.Bethe1949

open PhysicsLogic.Framework PhysicsLogic.Papers.Bethe1949
open PhysicsLogic.Papers.BlattJackson1949.ThresholdExtraction

example : ∀ {T : BetheTypes} (f : EffectiveRangeFramework T) (l : Lengths) (d : Real),
    PhysicalSignBranch l → coherentAmplitude l ≤ 0 →
    f.reciprocalScatteringLength f.neutronProtonTriplet = l.triplet⁻¹ →
    f.BoundStateRadialComparisonAt f.neutronProtonTriplet f.deuteronBoundEnergy →
    f.tripletBoundStateRelationCalculatedAt f.neutronProtonTriplet f.deuteronBoundEnergy f.nuclearRegime →
    |f.energyDependentRangeValue f.neutronProtonTriplet f.deuteronBoundEnergy -
      f.effectiveRangeValue f.neutronProtonTriplet| ≤ d →
    |NeutralBoundState.extractedRange
      (IntensityExtraction.negativeBranchTriplet (IntensityExtraction.intensityRecords.recordAt () l))⁻¹
      (f.bindingWaveNumber f.neutronProtonTriplet) - f.effectiveRangeValue f.neutronProtonTriplet| ≤ d :=
  EffectiveRangeFramework.equation_nineteen_and_signed_intensity_bound_the_triplet_range_error

#print axioms EffectiveRangeFramework.equation_nineteen_and_signed_intensity_bound_the_triplet_range_error
