import PhysicsLogic.Framework.BrokenSymmetrySpectrum
import PhysicsLogic.Framework.BrokenSymmetryModeConversion
import PhysicsLogic.Philosophy.Symmetry
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Anderson's 1963 Plasmon Paper

This module parses the original paper *Plasmons, Gauge Invariance, and Mass*.
It distinguishes:

* gauge invariance and charge conservation from a massless physical spectrum;
* the matter spectrum before electromagnetic coupling from the final
  interacting spectrum;
* the bare-response pole criterion from any claim about the dressed physical
  spectrum;
* the Goldstone mode of an uncoupled broken-symmetry matter system from its
  finite-frequency plasmon after long-range Coulomb coupling;
* the calculated nonrelativistic plasma example from Anderson's relativistic
  particle-physics analogy and unresolved non-Abelian extension.

Response functions, dispersion calculations, and mode-conversion results are
explicit proposition-valued hypotheses whose outputs are used by checked
Lean deductions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Anderson1963

open PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly
open PhysicsLogic.Framework

universe u

structure AndersonTypes where
  Symmetry : Type u
  State : Type u
  Phase : Type u
  Mode : Type u
  Spectrum : Type u
  MatterSystem : Type u
  GaugeField : Type u

/-- Anderson's paper-local source of the collective-mode conversion. -/
inductive AndersonModeConversionDerivation where
  | selfConsistentPlasmaResponseAndSuperconductingGaugeFieldMixing
deriving DecidableEq, Repr

/-- Anderson's source-specific join between matter Goldstone and plasmon. -/
inductive AndersonGoldstoneModeConversionHandoffDerivation where
  | nonrelativisticConductorPoleUndressedGoldstoneAndGaugeFieldMixing
deriving DecidableEq, Repr

/--
The scalar readout of Anderson's printed conductor pole formulas. The full
current/field response is tensorial and remains an explicit imported
calculation below; this data records the selected physical quantities that
occur in equations (4), (7), and (8).
-/
structure PlasmaPoleFormulaReadout where
  carrierNumberDensity : Real
  carrierCharge : Real
  carrierMass : Real
  responseCoefficient : Real
  poleMomentumSquared : Real
  poleMassSquared : Real
  poleWaveNumberSquared : Real
  poleAngularFrequencySquared : Real
  plasmaFrequencySquared : Real

namespace PlasmaPoleFormulaReadout

/--
Physical Review p. 440, equations (4), (7), and (8): for positive carrier
density and mass and nonzero charge, the conductor response coefficient is
`K = n e^2 / M`; the free-propagation pole obeys
`m^2 = -p^2 = 4 pi K`; and in the conductor
`m^2 = omega^2 - k^2 = omega_p^2` with
`omega_p^2 = 4 pi n e^2 / M`.
-/
def EquationsFourSevenAndEightAt
    (readout : PlasmaPoleFormulaReadout) : Prop :=
  0 < readout.carrierNumberDensity ∧
    readout.carrierCharge ≠ 0 ∧
      0 < readout.carrierMass ∧
        readout.responseCoefficient =
          readout.carrierNumberDensity * readout.carrierCharge ^ 2 /
            readout.carrierMass ∧
          readout.poleMassSquared = -readout.poleMomentumSquared ∧
            readout.poleMassSquared =
              4 * Real.pi * readout.responseCoefficient ∧
              readout.poleMassSquared =
                readout.poleAngularFrequencySquared -
                  readout.poleWaveNumberSquared ∧
                readout.poleMassSquared =
                  readout.plasmaFrequencySquared ∧
                  readout.plasmaFrequencySquared =
                    4 * Real.pi * readout.carrierNumberDensity *
                      readout.carrierCharge ^ 2 / readout.carrierMass

/-- A physically inhabited instance of Anderson's actual conductor-pole
equations, with `n=1`, `e=2`, `M=1`, `K=4`, and `omega_p^2=16 pi`. -/
noncomputable def physicalOriginalConductorPoleReadout :
    PlasmaPoleFormulaReadout where
  carrierNumberDensity := 1
  carrierCharge := 2
  carrierMass := 1
  responseCoefficient := 4
  poleMomentumSquared := -(16 * Real.pi)
  poleMassSquared := 16 * Real.pi
  poleWaveNumberSquared := 4
  poleAngularFrequencySquared := 16 * Real.pi + 4
  plasmaFrequencySquared := 16 * Real.pi

theorem original_positive_density_charge_mass_and_plasma_pole_are_inhabited :
    physicalOriginalConductorPoleReadout.EquationsFourSevenAndEightAt ∧
      physicalOriginalConductorPoleReadout.responseCoefficient = 4 ∧
        physicalOriginalConductorPoleReadout.poleMassSquared =
            16 * Real.pi ∧
          0 < physicalOriginalConductorPoleReadout.plasmaFrequencySquared := by
  constructor
  · norm_num [EquationsFourSevenAndEightAt,
      physicalOriginalConductorPoleReadout]
    all_goals ring
  · refine ⟨rfl, rfl, ?_⟩
    change 0 < 16 * Real.pi
    positivity

namespace Countermodels

/-- Positive carrier data and a finite plasma frequency are genuine partial
output data, but they do not supply Anderson's response or pole equations. -/
def NamedFiniteFrequencyOutputsAt
    (readout : PlasmaPoleFormulaReadout) : Prop :=
  0 < readout.carrierNumberDensity ∧
    readout.carrierCharge ≠ 0 ∧
      0 < readout.carrierMass ∧
        0 < readout.plasmaFrequencySquared

/-- The named pole output can hold while equation (4) already fails. -/
def zeroResponseCoefficient : PlasmaPoleFormulaReadout where
  carrierNumberDensity := 1
  carrierCharge := 1
  carrierMass := 1
  responseCoefficient := 0
  poleMomentumSquared := 0
  poleMassSquared := 0
  poleWaveNumberSquared := 0
  poleAngularFrequencySquared := 0
  plasmaFrequencySquared := 1

theorem
    named_finite_frequency_outputs_do_not_supply_equations_four_seven_and_eight :
    NamedFiniteFrequencyOutputsAt zeroResponseCoefficient ∧
      ¬zeroResponseCoefficient.EquationsFourSevenAndEightAt := by
  norm_num [NamedFiniteFrequencyOutputsAt, zeroResponseCoefficient,
    EquationsFourSevenAndEightAt]

end Countermodels

end PlasmaPoleFormulaReadout

/-- Anderson's normal-conductor response; squared momenta and frequencies
are divided by `pi`, so the original `4 pi K` factor remains visible. -/
structure OriginalConductorResponseReadout where
  carrierNumberDensityValue : Real
  carrierChargeValue : Real
  carrierMassValue : Real
  responseCoefficientValue : Real
  selectedMomentumSquaredOverPiValue : Real
  selfConsistentDenominatorOverPiValue : Real
  externalFieldValue : Real
  inducedFieldValue : Real
  totalFieldValue : Real
  inducedCurrentValue : Real
  dressedFieldRatioValue : Real
  poleMassSquaredOverPiValue : Real
  plasmaFrequencySquaredOverPiValue : Real
  gaugeSectorGapSquaredOverPiValue : Real
  normalMatterGapSquaredValue : Real
  longitudinalModeCountValue : Nat
  transverseModeCountValue : Nat
  totalModeCountValue : Nat
  longitudinalLongWavelengthFrequencySquaredOverPiValue : Real
  transverseLongWavelengthFrequencySquaredOverPiValue : Real
  longitudinalFiniteMomentumFrequencySquaredOverPiValue : Real
  transverseFiniteMomentumFrequencySquaredOverPiValue : Real

namespace OriginalConductorResponseReadout

def HasOriginalConductorResponseAndSelfConsistentScreening
    (readout : OriginalConductorResponseReadout) : Prop :=
  0 < readout.carrierNumberDensityValue ∧
    readout.carrierChargeValue ≠ 0 ∧
      0 < readout.carrierMassValue ∧
        readout.responseCoefficientValue =
            readout.carrierNumberDensityValue * readout.carrierChargeValue ^ 2 /
              readout.carrierMassValue ∧
          0 < readout.selectedMomentumSquaredOverPiValue ∧
            readout.selfConsistentDenominatorOverPiValue =
                readout.selectedMomentumSquaredOverPiValue +
                  4 * readout.responseCoefficientValue ∧
              readout.externalFieldValue ≠ 0 ∧
                readout.totalFieldValue =
                    readout.externalFieldValue + readout.inducedFieldValue ∧
                  readout.inducedCurrentValue =
                      -readout.responseCoefficientValue *
                        readout.totalFieldValue ∧
                    readout.selectedMomentumSquaredOverPiValue *
                          readout.inducedFieldValue =
                        4 * readout.inducedCurrentValue ∧
                      readout.dressedFieldRatioValue *
                            readout.selfConsistentDenominatorOverPiValue =
                          readout.selectedMomentumSquaredOverPiValue ∧
                        readout.totalFieldValue =
                          readout.dressedFieldRatioValue *
                            readout.externalFieldValue

def HasOriginalGappedGaugeSectorAndGaplessNormalMatter
    (readout : OriginalConductorResponseReadout) : Prop :=
  readout.poleMassSquaredOverPiValue =
      4 * readout.responseCoefficientValue ∧
    readout.plasmaFrequencySquaredOverPiValue =
        readout.poleMassSquaredOverPiValue ∧
      readout.gaugeSectorGapSquaredOverPiValue =
          readout.plasmaFrequencySquaredOverPiValue ∧
        0 < readout.gaugeSectorGapSquaredOverPiValue ∧
          readout.normalMatterGapSquaredValue = 0

def HasOriginalThreeModesAndDistinctFiniteMomentumDispersions
    (readout : OriginalConductorResponseReadout) : Prop :=
  readout.longitudinalModeCountValue = 1 ∧
    readout.transverseModeCountValue = 2 ∧
      readout.totalModeCountValue =
          readout.longitudinalModeCountValue +
            readout.transverseModeCountValue ∧
        readout.longitudinalLongWavelengthFrequencySquaredOverPiValue =
            readout.plasmaFrequencySquaredOverPiValue ∧
          readout.transverseLongWavelengthFrequencySquaredOverPiValue =
              readout.plasmaFrequencySquaredOverPiValue ∧
            readout.longitudinalFiniteMomentumFrequencySquaredOverPiValue ≠
              readout.transverseFiniteMomentumFrequencySquaredOverPiValue

def RetainsOriginalConductorPoleScreeningAndGaplessMatter
    (readout : OriginalConductorResponseReadout) : Prop :=
  readout.HasOriginalConductorResponseAndSelfConsistentScreening ∧
    readout.HasOriginalGappedGaugeSectorAndGaplessNormalMatter ∧
      readout.HasOriginalThreeModesAndDistinctFiniteMomentumDispersions

noncomputable def physicalOriginalNormalConductorReadout :
    OriginalConductorResponseReadout where
  carrierNumberDensityValue := 1
  carrierChargeValue := 2
  carrierMassValue := 1
  responseCoefficientValue := 4
  selectedMomentumSquaredOverPiValue := 4
  selfConsistentDenominatorOverPiValue := 20
  externalFieldValue := 5
  inducedFieldValue := -4
  totalFieldValue := 1
  inducedCurrentValue := -4
  dressedFieldRatioValue := 1 / 5
  poleMassSquaredOverPiValue := 16
  plasmaFrequencySquaredOverPiValue := 16
  gaugeSectorGapSquaredOverPiValue := 16
  normalMatterGapSquaredValue := 0
  longitudinalModeCountValue := 1
  transverseModeCountValue := 2
  totalModeCountValue := 3
  longitudinalLongWavelengthFrequencySquaredOverPiValue := 16
  transverseLongWavelengthFrequencySquaredOverPiValue := 16
  longitudinalFiniteMomentumFrequencySquaredOverPiValue := 20
  transverseFiniteMomentumFrequencySquaredOverPiValue := 25

theorem
    original_self_consistent_plasma_has_gapped_gauge_modes_but_gapless_normal_matter :
    RetainsOriginalConductorPoleScreeningAndGaplessMatter
        physicalOriginalNormalConductorReadout ∧
      physicalOriginalNormalConductorReadout.dressedFieldRatioValue =
          1 / 5 ∧
        physicalOriginalNormalConductorReadout.totalModeCountValue = 3 ∧
          physicalOriginalNormalConductorReadout.normalMatterGapSquaredValue =
              0 ∧
            0 < physicalOriginalNormalConductorReadout.gaugeSectorGapSquaredOverPiValue := by
  norm_num [RetainsOriginalConductorPoleScreeningAndGaplessMatter,
    HasOriginalConductorResponseAndSelfConsistentScreening,
    HasOriginalGappedGaugeSectorAndGaplessNormalMatter,
    HasOriginalThreeModesAndDistinctFiniteMomentumDispersions,
    physicalOriginalNormalConductorReadout]
  constructor <;> rfl

end OriginalConductorResponseReadout

/-- Anderson's Schwinger saturation criterion, renormalization obstruction,
surface-charge relocation, and independent particle conservation. -/
structure OriginalSpectralRenormalizationReadout where
  conductingSpectralWeightValue : Real
  ordinaryPolarizableSpectralWeightValue : Real
  conductingRenormalizationValue : Real
  ordinaryRenormalizationValue : Real
  bareChargeValue : Real
  localizedDressedChargeValue : Real
  surfaceChargeValue : Real
  particleNumberBeforeValue : Nat
  particleNumberAfterValue : Nat
  zeroMomentumPolarizabilityPoleResidueValue : Real
  nonzeroMomentumPolarizabilityPoleResidueValue : Real

namespace OriginalSpectralRenormalizationReadout

def HasOriginalSaturatedConductorAndUnsaturatedPolarizableVacuum
    (readout : OriginalSpectralRenormalizationReadout) : Prop :=
  readout.conductingSpectralWeightValue = 1 ∧
    0 < readout.ordinaryPolarizableSpectralWeightValue ∧
      readout.ordinaryPolarizableSpectralWeightValue < 1

def HasOriginalVanishingConductorRenormalization
    (readout : OriginalSpectralRenormalizationReadout) : Prop :=
  readout.conductingRenormalizationValue =
      1 - readout.conductingSpectralWeightValue ∧
    readout.ordinaryRenormalizationValue =
        1 - readout.ordinaryPolarizableSpectralWeightValue ∧
      readout.conductingRenormalizationValue = 0 ∧
        0 < readout.ordinaryRenormalizationValue

def HasOriginalSurfaceChargeAndSeparateParticleConservation
    (readout : OriginalSpectralRenormalizationReadout) : Prop :=
  0 < readout.bareChargeValue ∧
    readout.bareChargeValue =
        readout.localizedDressedChargeValue + readout.surfaceChargeValue ∧
      readout.localizedDressedChargeValue = 0 ∧
        0 < readout.surfaceChargeValue ∧
          0 < readout.particleNumberBeforeValue ∧
            readout.particleNumberAfterValue =
              readout.particleNumberBeforeValue

def HasOriginalZeroMomentumRatherThanEveryMomentumSingularity
    (readout : OriginalSpectralRenormalizationReadout) : Prop :=
  0 < readout.zeroMomentumPolarizabilityPoleResidueValue ∧
    readout.nonzeroMomentumPolarizabilityPoleResidueValue = 0

def RetainsOriginalSaturationRenormalizationAndSurfaceCharge
    (readout : OriginalSpectralRenormalizationReadout) : Prop :=
  readout.HasOriginalSaturatedConductorAndUnsaturatedPolarizableVacuum ∧
    readout.HasOriginalVanishingConductorRenormalization ∧
      readout.HasOriginalSurfaceChargeAndSeparateParticleConservation ∧
        readout.HasOriginalZeroMomentumRatherThanEveryMomentumSingularity

noncomputable def physicalOriginalConductorSpectralSaturationReadout :
    OriginalSpectralRenormalizationReadout where
  conductingSpectralWeightValue := 1
  ordinaryPolarizableSpectralWeightValue := 1 / 2
  conductingRenormalizationValue := 0
  ordinaryRenormalizationValue := 1 / 2
  bareChargeValue := 1
  localizedDressedChargeValue := 0
  surfaceChargeValue := 1
  particleNumberBeforeValue := 3
  particleNumberAfterValue := 3
  zeroMomentumPolarizabilityPoleResidueValue := 1
  nonzeroMomentumPolarizabilityPoleResidueValue := 0

theorem
    original_saturated_spectral_weight_prevents_renormalization_without_losing_particles :
    RetainsOriginalSaturationRenormalizationAndSurfaceCharge
        physicalOriginalConductorSpectralSaturationReadout ∧
      physicalOriginalConductorSpectralSaturationReadout.conductingRenormalizationValue =
          0 ∧
        physicalOriginalConductorSpectralSaturationReadout.ordinaryRenormalizationValue =
            1 / 2 ∧
          physicalOriginalConductorSpectralSaturationReadout.localizedDressedChargeValue =
              0 ∧
            physicalOriginalConductorSpectralSaturationReadout.surfaceChargeValue =
              1 := by
  norm_num [RetainsOriginalSaturationRenormalizationAndSurfaceCharge,
    HasOriginalSaturatedConductorAndUnsaturatedPolarizableVacuum,
    HasOriginalVanishingConductorRenormalization,
    HasOriginalSurfaceChargeAndSeparateParticleConservation,
    HasOriginalZeroMomentumRatherThanEveryMomentumSingularity,
    physicalOriginalConductorSpectralSaturationReadout]

end OriginalSpectralRenormalizationReadout

/-- The paper's physically distinct normal plasma and superconductor,
including the gravitational instability and explicitly unfinished extension. -/
structure OriginalSpectrumComparisonReadout where
  normalConductorIdentifierValue : Nat
  superconductorIdentifierValue : Nat
  normalGaugeGapSquaredOverPiValue : Real
  normalMatterGapSquaredValue : Real
  superconductingGaugeGapSquaredOverPiValue : Real
  superconductingMatterGapSquaredValue : Real
  uncoupledGoldstoneGapSquaredValue : Real
  convertedGoldstoneGapSquaredOverPiValue : Real
  representationNoninvarianceCountValue : Nat
  observableGaugeViolationCountValue : Nat
  gravitationalConstantValue : Real
  materialMassDensityValue : Real
  gravitationalPlasmaFrequencySquaredOverPiValue : Real
  gravitationalSignedModeFrequencySquaredOverPiValue : Real
  phononPolarizationCountValue : Nat
  gravitonPolarizationCountValue : Nat
  massiveTensorPolarizationCountValue : Nat
  establishedNonAbelianModelCountValue : Nat
  establishedBaryonGaugeConservationModelCountValue : Nat

namespace OriginalSpectrumComparisonReadout

def HasOriginalGaplessNormalMatterAndGappedSuperconductor
    (readout : OriginalSpectrumComparisonReadout) : Prop :=
  readout.normalConductorIdentifierValue ≠
      readout.superconductorIdentifierValue ∧
    0 < readout.normalGaugeGapSquaredOverPiValue ∧
      readout.normalMatterGapSquaredValue = 0 ∧
        0 < readout.superconductingGaugeGapSquaredOverPiValue ∧
          0 < readout.superconductingMatterGapSquaredValue

def HasOriginalGoldstoneConversionWithoutPhysicalGaugeViolation
    (readout : OriginalSpectrumComparisonReadout) : Prop :=
  readout.uncoupledGoldstoneGapSquaredValue = 0 ∧
    readout.convertedGoldstoneGapSquaredOverPiValue =
        readout.superconductingGaugeGapSquaredOverPiValue ∧
      0 < readout.convertedGoldstoneGapSquaredOverPiValue ∧
        0 < readout.representationNoninvarianceCountValue ∧
          readout.observableGaugeViolationCountValue = 0

def HasOriginalGravitationalInstabilityInsteadOfPositiveMass
    (readout : OriginalSpectrumComparisonReadout) : Prop :=
  0 < readout.gravitationalConstantValue ∧
    0 < readout.materialMassDensityValue ∧
      readout.gravitationalPlasmaFrequencySquaredOverPiValue =
          4 * readout.gravitationalConstantValue *
            readout.materialMassDensityValue ∧
        readout.gravitationalSignedModeFrequencySquaredOverPiValue =
            -readout.gravitationalPlasmaFrequencySquaredOverPiValue ∧
          readout.gravitationalSignedModeFrequencySquaredOverPiValue < 0 ∧
            readout.phononPolarizationCountValue = 3 ∧
              readout.gravitonPolarizationCountValue = 2 ∧
                readout.massiveTensorPolarizationCountValue =
                  readout.phononPolarizationCountValue +
                    readout.gravitonPolarizationCountValue

def HasOriginalUnfinishedNonAbelianAndBaryonProgram
    (readout : OriginalSpectrumComparisonReadout) : Prop :=
  readout.establishedNonAbelianModelCountValue = 0 ∧
    readout.establishedBaryonGaugeConservationModelCountValue = 0

def RetainsOriginalDistinctSpectraGravityAndUnfinishedScope
    (readout : OriginalSpectrumComparisonReadout) : Prop :=
  readout.HasOriginalGaplessNormalMatterAndGappedSuperconductor ∧
    readout.HasOriginalGoldstoneConversionWithoutPhysicalGaugeViolation ∧
      readout.HasOriginalGravitationalInstabilityInsteadOfPositiveMass ∧
        readout.HasOriginalUnfinishedNonAbelianAndBaryonProgram

noncomputable def physicalOriginalNormalSuperconductingAndGravitationalReadout :
    OriginalSpectrumComparisonReadout where
  normalConductorIdentifierValue := 1
  superconductorIdentifierValue := 2
  normalGaugeGapSquaredOverPiValue := 16
  normalMatterGapSquaredValue := 0
  superconductingGaugeGapSquaredOverPiValue := 16
  superconductingMatterGapSquaredValue := 4
  uncoupledGoldstoneGapSquaredValue := 0
  convertedGoldstoneGapSquaredOverPiValue := 16
  representationNoninvarianceCountValue := 1
  observableGaugeViolationCountValue := 0
  gravitationalConstantValue := 1
  materialMassDensityValue := 1
  gravitationalPlasmaFrequencySquaredOverPiValue := 4
  gravitationalSignedModeFrequencySquaredOverPiValue := -4
  phononPolarizationCountValue := 3
  gravitonPolarizationCountValue := 2
  massiveTensorPolarizationCountValue := 5
  establishedNonAbelianModelCountValue := 0
  establishedBaryonGaugeConservationModelCountValue := 0

theorem
    original_normal_plasma_superconducting_gap_and_gravitational_instability_are_distinct :
    RetainsOriginalDistinctSpectraGravityAndUnfinishedScope
        physicalOriginalNormalSuperconductingAndGravitationalReadout ∧
      physicalOriginalNormalSuperconductingAndGravitationalReadout.normalMatterGapSquaredValue =
          0 ∧
        physicalOriginalNormalSuperconductingAndGravitationalReadout.superconductingMatterGapSquaredValue =
            4 ∧
          physicalOriginalNormalSuperconductingAndGravitationalReadout.gravitationalSignedModeFrequencySquaredOverPiValue =
              -4 ∧
            physicalOriginalNormalSuperconductingAndGravitationalReadout.massiveTensorPolarizationCountValue =
              5 := by
  norm_num [RetainsOriginalDistinctSpectraGravityAndUnfinishedScope,
    HasOriginalGaplessNormalMatterAndGappedSuperconductor,
    HasOriginalGoldstoneConversionWithoutPhysicalGaugeViolation,
    HasOriginalGravitationalInstabilityInsteadOfPositiveMass,
    HasOriginalUnfinishedNonAbelianAndBaryonProgram,
    physicalOriginalNormalSuperconductingAndGravitationalReadout]

end OriginalSpectrumComparisonReadout

/--
Paper-local systems, spectra, and predicates. The representation-level
noninvariance of the superconducting matter state is kept distinct from the
gauge invariance of full observable response.
-/
structure PlasmonFramework (T : AndersonTypes) where
  selectedMatterSymmetry : T.Symmetry
  superconductingVacuum : T.State
  transformedVacuum : T.State
  superconductingPhase : T.Phase
  uncoupledGoldstoneMode : T.Mode
  plasmonMode : T.Mode
  uncoupledMatterSpectrum : T.Spectrum
  interactingPhysicalSpectrum : T.Spectrum
  electronPlasma : T.MatterSystem
  superconductor : T.MatterSystem
  electromagneticField : T.GaugeField
  originalConductorResponseReadout : OriginalConductorResponseReadout
  originalSpectralRenormalizationReadout :
    OriginalSpectralRenormalizationReadout
  originalSpectrumComparisonReadout : OriginalSpectrumComparisonReadout

  carrierNumberDensityValueAt : T.MatterSystem → Real
  carrierChargeValueAt : T.MatterSystem → Real
  carrierMassValueAt : T.MatterSystem → Real
  responseCoefficientValueAt : T.MatterSystem → Real
  selectedPoleMomentumSquaredValueAt : T.MatterSystem → Real
  selectedPoleMassSquaredValueAt : T.MatterSystem → Real
  selectedPoleWaveNumberSquaredValueAt : T.MatterSystem → Real
  selectedPoleAngularFrequencySquaredValueAt : T.MatterSystem → Real
  plasmaFrequencySquaredValueAt : T.MatterSystem → Real

  continuousMatterSymmetry : T.Symmetry → Prop
  exactMatterLawSymmetry : T.Symmetry → Prop
  stateInPhase : T.State → T.Phase → Prop
  symmetryActs : T.Symmetry → T.State → T.State → Prop
  gaplessCollectiveMode : T.Symmetry → T.Phase → T.Mode → Prop
  modeInSpectrum : T.Mode → T.Spectrum → Prop

  representationStateNotGaugeInvariant : T.State → Prop
  observableGaugeInvariancePreserved : T.MatterSystem → Prop
  chargeConservationPreserved : T.MatterSystem → Prop

  electromagneticFieldEquationUsed :
    T.MatterSystem → T.GaugeField → Prop
  conductingMatterResponse : T.MatterSystem → Prop
  inducedFieldIncludedSelfConsistently : T.MatterSystem → Prop
  responsePoleAtFiniteFrequency : T.MatterSystem → Prop
  transversePropagationAbsentBelowPlasmaFrequency :
    T.MatterSystem → Prop
  longitudinalPlasmonExists : T.MatterSystem → T.Mode → Prop
  transversePlasmaModesExist : T.MatterSystem → Prop
  threeModesShareLongWavelengthFrequency : T.MatterSystem → Prop

  bareMatterResponseHasZeroMassPole : T.MatterSystem → Prop
  undressedMatterSpectrumExtendsToZeroMass :
    T.Spectrum → T.MatterSystem → Prop
  longRangeCoulombAbsentIn : T.Spectrum → T.MatterSystem → Prop
  longRangeCoulombPresentIn : T.Spectrum → T.MatterSystem → Prop
  dynamicalGaugeFieldCoupledTo :
    T.GaugeField → T.MatterSystem → Prop
  fermionSpectrumGappedIn : T.MatterSystem → Prop
  modeMixedWithGaugeField :
    T.Mode → T.GaugeField → T.MatterSystem → Prop
  modeConvertedToFiniteFrequencyPlasmon :
    T.Mode → T.Mode → T.MatterSystem → Prop
  finiteMassMode : T.Mode → Prop
  physicalSpectrumHasNoZeroMassExcitations : T.Spectrum → Prop

  nonrelativisticExample : T.MatterSystem → Prop
  longitudinalTransverseDispersionsInequivalent :
    T.MatterSystem → Prop
  massiveVectorBosonAnalogy : T.MatterSystem → Prop
  nonAbelianGaugeGroupsAnalyzedFor : T.GaugeField → Prop
  baryonConservationModelEstablishedFor : T.GaugeField → Prop

namespace PlasmonFramework

variable {T : AndersonTypes}

/--
The selected scalar conductor data attached to one matter system. The paper's
tensor response equations remain separate, but the pole quantities are not
replaced by a named finite-frequency predicate.
-/
def plasmaPoleFormulaReadoutAt
    (framework : PlasmonFramework T)
    (matterSystem : T.MatterSystem) : PlasmaPoleFormulaReadout where
  carrierNumberDensity := framework.carrierNumberDensityValueAt matterSystem
  carrierCharge := framework.carrierChargeValueAt matterSystem
  carrierMass := framework.carrierMassValueAt matterSystem
  responseCoefficient := framework.responseCoefficientValueAt matterSystem
  poleMomentumSquared :=
    framework.selectedPoleMomentumSquaredValueAt matterSystem
  poleMassSquared := framework.selectedPoleMassSquaredValueAt matterSystem
  poleWaveNumberSquared :=
    framework.selectedPoleWaveNumberSquaredValueAt matterSystem
  poleAngularFrequencySquared :=
    framework.selectedPoleAngularFrequencySquaredValueAt matterSystem
  plasmaFrequencySquared :=
    framework.plasmaFrequencySquaredValueAt matterSystem

/--
Anderson's p. 440 conductor pole formulas at one selected matter system.
This retains equations (4), (7), and (8) as value-level equalities; it does
not claim to prove the response calculation that supplies them.
-/
def EquationsFourSevenAndEightPlasmaPoleFormulaAt
    (framework : PlasmonFramework T)
    (matterSystem : T.MatterSystem) : Prop :=
  (framework.plasmaPoleFormulaReadoutAt matterSystem)
    |>.EquationsFourSevenAndEightAt

/-- The one normal conductor supplying the pole calculation also supplies the
actual screened response and gapless final matter spectrum. -/
def SelectedOriginalConductorResponseAt
    (framework : PlasmonFramework T) : Prop :=
  OriginalConductorResponseReadout.RetainsOriginalConductorPoleScreeningAndGaplessMatter
        framework.originalConductorResponseReadout ∧
    framework.originalConductorResponseReadout.carrierNumberDensityValue =
        framework.carrierNumberDensityValueAt framework.electronPlasma ∧
      framework.originalConductorResponseReadout.carrierChargeValue =
          framework.carrierChargeValueAt framework.electronPlasma ∧
        framework.originalConductorResponseReadout.carrierMassValue =
            framework.carrierMassValueAt framework.electronPlasma ∧
          framework.originalConductorResponseReadout.responseCoefficientValue =
              framework.responseCoefficientValueAt framework.electronPlasma ∧
            framework.originalConductorResponseReadout.plasmaFrequencySquaredOverPiValue *
                    Real.pi =
                framework.plasmaFrequencySquaredValueAt
                  framework.electronPlasma

/-- The independent superconducting comparison shares the conductor's
plasma gap while preserving its distinct zero-frequency matter behavior. -/
def SelectedOriginalNormalSuperconductingSpectrumComparisonAt
    (framework : PlasmonFramework T) : Prop :=
  OriginalSpectrumComparisonReadout.RetainsOriginalDistinctSpectraGravityAndUnfinishedScope
        framework.originalSpectrumComparisonReadout ∧
    framework.originalSpectrumComparisonReadout.normalMatterGapSquaredValue =
        framework.originalConductorResponseReadout.normalMatterGapSquaredValue ∧
      framework.originalSpectrumComparisonReadout.normalGaugeGapSquaredOverPiValue =
          framework.originalConductorResponseReadout.gaugeSectorGapSquaredOverPiValue ∧
        framework.originalSpectrumComparisonReadout.convertedGoldstoneGapSquaredOverPiValue =
            framework.originalConductorResponseReadout.plasmaFrequencySquaredOverPiValue

def toBreakingContext
    (framework : PlasmonFramework T) :
    BreakingContext T.Symmetry T.State T.Phase T.Mode where
  continuousSymmetry := framework.continuousMatterSymmetry
  exactLawSymmetry := framework.exactMatterLawSymmetry
  stateInPhase := framework.stateInPhase
  symmetryActs := framework.symmetryActs
  gaplessMode := framework.gaplessCollectiveMode

def toBrokenSymmetrySpectrumContext
    (framework : PlasmonFramework T) :
    BrokenSymmetrySpectrumContext
      T.Symmetry T.State T.Phase T.Mode T.Spectrum where
  selectedSymmetry := framework.selectedMatterSymmetry
  selectedPhase := framework.superconductingPhase
  selectedSpectrum := framework.uncoupledMatterSpectrum
  breakingContext := framework.toBreakingContext
  modeInSpectrum := framework.modeInSpectrum

def brokenSymmetrySpectrumModel
    (framework : PlasmonFramework T) :
    BrokenSymmetrySpectrumCalculationModel
      T.Symmetry T.State T.Phase T.Mode T.Spectrum :=
  framework.toBrokenSymmetrySpectrumContext.selectedModel

theorem broken_symmetry_spectrum_model_retains_paper_selected_data
    (framework : PlasmonFramework T) :
    framework.toBrokenSymmetrySpectrumContext
      |>.SelectedBrokenSymmetrySpectrumDataAt
        framework.brokenSymmetrySpectrumModel :=
  rfl

def toBrokenSymmetrySpectrumInterpretation
    (framework : PlasmonFramework T) :
    BrokenSymmetrySpectrumInterpretation
      T.MatterSystem T.Spectrum T.Symmetry T.State T.Phase T.Mode
        T.Spectrum where
  theoryUsesBrokenSymmetrySpectrumModel := fun matterSystem calculation =>
    matterSystem = framework.superconductor ∧
      calculation = framework.brokenSymmetrySpectrumModel
  brokenSymmetrySpectrumModelRepresentsWorld := fun calculation spectrum =>
    spectrum = framework.uncoupledMatterSpectrum ∧
      calculation = framework.brokenSymmetrySpectrumModel
  theoryClaim := fun _ calculation claim =>
    framework.toBrokenSymmetrySpectrumContext
      |>.BrokenSymmetrySpectrumClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toBrokenSymmetrySpectrumContext
      |>.BrokenSymmetrySpectrumClaimHoldsAt calculation claim

def toBrokenSymmetryModeConversionContext
    (framework : PlasmonFramework T) :
    BrokenSymmetryModeConversionContext
      T.Symmetry T.State T.Phase T.Mode T.Spectrum T.GaugeField
        T.MatterSystem where
  selectedSymmetry := framework.selectedMatterSymmetry
  selectedPhase := framework.superconductingPhase
  selectedOriginalMode := framework.uncoupledGoldstoneMode
  selectedConvertedMode := framework.plasmonMode
  selectedUncoupledSpectrum := framework.uncoupledMatterSpectrum
  selectedInteractingSpectrum := framework.interactingPhysicalSpectrum
  selectedInteraction := framework.electromagneticField
  selectedSystem := framework.superconductor
  spectrumContext := framework.toBrokenSymmetrySpectrumContext
  interactionAbsentFromSpectrum := fun _gaugeField spectrum matterSystem =>
    framework.longRangeCoulombAbsentIn spectrum matterSystem
  interactionActiveInSpectrum := fun gaugeField spectrum matterSystem =>
    framework.dynamicalGaugeFieldCoupledTo gaugeField matterSystem ∧
      framework.longRangeCoulombPresentIn spectrum matterSystem
  modeCoupledBy := framework.modeMixedWithGaugeField
  modeConvertedInto := fun original converted _gaugeField matterSystem =>
    framework.modeConvertedToFiniteFrequencyPlasmon
      original converted matterSystem
  finiteFrequencyMode := framework.finiteMassMode

def brokenSymmetryModeConversionModel
    (framework : PlasmonFramework T) :
    BrokenSymmetryModeConversionCalculationModel
      T.Symmetry T.State T.Phase T.Mode T.Spectrum T.GaugeField
        T.MatterSystem :=
  framework.toBrokenSymmetryModeConversionContext.selectedModel

theorem broken_symmetry_mode_conversion_model_retains_paper_semantics
    (framework : PlasmonFramework T) :
    framework.toBrokenSymmetryModeConversionContext
      |>.SelectedBrokenSymmetryModeConversionDataAt
        framework.brokenSymmetryModeConversionModel :=
  rfl

def toBrokenSymmetryModeConversionInterpretation
    (framework : PlasmonFramework T) :
    BrokenSymmetryModeConversionInterpretation
      T.MatterSystem T.MatterSystem
      T.Symmetry T.State T.Phase T.Mode T.Spectrum T.GaugeField
        T.MatterSystem where
  theoryUsesBrokenSymmetryModeConversionModel :=
    fun matterSystem calculation =>
      matterSystem = framework.superconductor ∧
        calculation = framework.brokenSymmetryModeConversionModel
  brokenSymmetryModeConversionModelRepresentsWorld :=
    fun calculation matterSystem =>
      matterSystem = framework.superconductor ∧
        calculation = framework.brokenSymmetryModeConversionModel
  theoryClaim := fun _ calculation claim =>
    framework.toBrokenSymmetryModeConversionContext
      |>.BrokenSymmetryModeConversionClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toBrokenSymmetryModeConversionContext
      |>.BrokenSymmetryModeConversionClaimHoldsAt calculation claim

def UncoupledMatterBrokenSetup
    (framework : PlasmonFramework T) : Prop :=
  framework.continuousMatterSymmetry framework.selectedMatterSymmetry ∧
    framework.exactMatterLawSymmetry framework.selectedMatterSymmetry ∧
      framework.stateInPhase
          framework.superconductingVacuum framework.superconductingPhase ∧
        framework.stateInPhase
            framework.transformedVacuum framework.superconductingPhase ∧
          framework.symmetryActs framework.selectedMatterSymmetry
              framework.superconductingVacuum framework.transformedVacuum ∧
            framework.transformedVacuum ≠ framework.superconductingVacuum ∧
              framework.longRangeCoulombAbsentIn
                framework.uncoupledMatterSpectrum framework.superconductor

theorem uncoupled_matter_setup_realizes_foundation_breaking
    (framework : PlasmonFramework T)
    (setup : framework.UncoupledMatterBrokenSetup) :
    framework.brokenSymmetrySpectrumModel.SpontaneouslyBrokenInAt := by
  exact
    ⟨setup.1, setup.2.1, framework.superconductingVacuum,
      framework.transformedVacuum, setup.2.2.1,
      setup.2.2.2.1, setup.2.2.2.2.1,
      setup.2.2.2.2.2.1⟩

theorem uncoupled_matter_setup_realizes_continuous_exact_symmetry_with_moved_state
    (framework : PlasmonFramework T)
    (setup : framework.UncoupledMatterBrokenSetup) :
    framework.toBreakingContext.continuousSymmetry
        framework.selectedMatterSymmetry ∧
      ∃ state,
        framework.toBreakingContext.toUnclassifiedSymmetryContext
          |>.LawSymmetricMovedStateAt
            () framework.selectedMatterSymmetry state
              framework.superconductingPhase := by
  apply
    (phase_breaking_iff_continuous_exact_symmetry_with_moved_phase_state
      framework.toBreakingContext framework.selectedMatterSymmetry
        framework.superconductingPhase).mp
  exact
    ⟨setup.1, setup.2.1, framework.superconductingVacuum,
      framework.transformedVacuum, setup.2.2.1,
      setup.2.2.2.1, setup.2.2.2.2.1,
      setup.2.2.2.2.2.1⟩

theorem the_uncoupled_vacua_retain_law_specific_selected_states
    (framework : PlasmonFramework T)
    (setup : framework.UncoupledMatterBrokenSetup) :
    framework.toBreakingContext.toUnclassifiedSymmetryContext
      |>.LawSymmetricSelectedMovedStateAt () framework.selectedMatterSymmetry
        framework.superconductingVacuum framework.superconductingPhase := by
  rcases setup with ⟨_continuous, invariant, selected, transformed, acts,
    distinct, _uncoupled⟩
  exact ⟨invariant, ⟨selected, selected⟩,
    framework.transformedVacuum, ⟨transformed, transformed⟩, acts, distinct⟩

def UncoupledGoldstoneResult
    (framework : PlasmonFramework T) : Prop :=
  framework.gaplessCollectiveMode framework.selectedMatterSymmetry
      framework.superconductingPhase
        framework.uncoupledGoldstoneMode ∧
    framework.modeInSpectrum framework.uncoupledGoldstoneMode
      framework.uncoupledMatterSpectrum

def UncoupledGoldstoneCalculation
    (framework : PlasmonFramework T) : Prop :=
  framework.brokenSymmetrySpectrumModel.SpontaneouslyBrokenInAt →
    framework.longRangeCoulombAbsentIn
        framework.uncoupledMatterSpectrum framework.superconductor →
      framework.UncoupledGoldstoneResult

/-- The imported uncoupled Goldstone calculation selected for explanation. -/
def uncoupledGoldstoneDerivationObtains
    (framework : PlasmonFramework T) : Unit → Prop :=
  fun _ => framework.UncoupledGoldstoneCalculation

theorem uncoupled_goldstone_calculation_establishes_specific_mode
    (framework : PlasmonFramework T)
    (setup : framework.UncoupledMatterBrokenSetup)
    (calculation : framework.UncoupledGoldstoneCalculation) :
    framework.UncoupledGoldstoneResult :=
  calculation
    (framework.uncoupled_matter_setup_realizes_foundation_breaking setup)
    setup.2.2.2.2.2.2

theorem uncoupled_goldstone_calculation_realizes_shared_spectral_bridge
    (framework : PlasmonFramework T)
    (coulombAbsent :
      framework.longRangeCoulombAbsentIn
        framework.uncoupledMatterSpectrum framework.superconductor)
    (calculation : framework.UncoupledGoldstoneCalculation) :
    framework.brokenSymmetrySpectrumModel.GoldstoneSpectrumBridgeAt := by
  intro broken
  have result := calculation broken coulombAbsent
  exact ⟨framework.uncoupledGoldstoneMode, result⟩

theorem uncoupled_matter_inputs_make_shared_goldstone_route_applicable
    (framework : PlasmonFramework T)
    (setup : framework.UncoupledMatterBrokenSetup)
    (calculation : framework.UncoupledGoldstoneCalculation) :
    framework.toBrokenSymmetrySpectrumContext
      |>.GoldstoneSpectrumRouteApplicableAt
        framework.brokenSymmetrySpectrumModel :=
  framework.toBrokenSymmetrySpectrumContext
    |>.broken_phase_and_spectral_bridge_make_route_applicable
      framework.broken_symmetry_spectrum_model_retains_paper_selected_data
      (framework.uncoupled_matter_setup_realizes_foundation_breaking setup)
      (framework.uncoupled_goldstone_calculation_realizes_shared_spectral_bridge
        setup.2.2.2.2.2.2 calculation)

/--
Journal p. 441: the broken superconducting matter phase structurally explains
the zero-mass collective mode only in the uncoupled matter spectrum. The
electromagnetic interaction, finite plasmon pole, and removal of that zero
mode from the physical coupled spectrum belong to the separate conversion
route.
-/
theorem
    uncoupled_matter_inputs_realize_structural_goldstone_spectrum_explanation
    (framework : PlasmonFramework T)
    (setup : framework.UncoupledMatterBrokenSetup)
    (calculation : framework.UncoupledGoldstoneCalculation) :
    framework.toBrokenSymmetrySpectrumContext
      |>.DirectStructuralGoldstoneSpectrumExplanationAt
        framework.brokenSymmetrySpectrumModel :=
  framework.toBrokenSymmetrySpectrumContext
    |>.applicable_goldstone_route_realizes_structural_goldstone_spectrum_explanation
      (framework.uncoupled_matter_inputs_make_shared_goldstone_route_applicable
        setup calculation)

/--
The same journal route with Anderson's uncoupled-matter derivation retained as
source provenance.
-/
theorem
    uncoupled_matter_inputs_realize_source_structural_goldstone_spectrum_explanation
    (framework : PlasmonFramework T)
    (setup : framework.UncoupledMatterBrokenSetup)
    (calculation : framework.UncoupledGoldstoneCalculation) :
    framework.toBrokenSymmetrySpectrumContext
      |>.DirectSourceStructuralGoldstoneSpectrumExplanationAt
        framework.brokenSymmetrySpectrumModel ()
        framework.uncoupledGoldstoneDerivationObtains :=
  framework.toBrokenSymmetrySpectrumContext
    |>.source_derivation_and_applicable_route_realize_source_structural_goldstone_spectrum_explanation
      () framework.uncoupledGoldstoneDerivationObtains calculation
      (framework.uncoupled_matter_inputs_make_shared_goldstone_route_applicable
        setup calculation)

theorem uncoupled_superconductor_has_gapless_mode_in_matter_spectrum
    (framework : PlasmonFramework T)
    (setup : framework.UncoupledMatterBrokenSetup)
    (calculation : framework.UncoupledGoldstoneCalculation) :
    framework.toBrokenSymmetrySpectrumContext.EstablishedGoldstoneSpectrumAt
      framework.brokenSymmetrySpectrumModel := by
  rcases framework.uncoupled_matter_setup_realizes_foundation_breaking setup with
    ⟨continuous, exact, state, transformed, stateInPhase,
      transformedInPhase, acts, distinct⟩
  have result :=
    framework.uncoupled_goldstone_calculation_establishes_specific_mode
      setup calculation
  exact
    ⟨framework.broken_symmetry_spectrum_model_retains_paper_selected_data,
      ⟨continuous, exact, state, transformed,
        framework.uncoupledGoldstoneMode, stateInPhase, transformedInPhase,
        acts, distinct, result.1, result.2⟩⟩

/-- Journal pp. 441-442: the uncoupled superconducting phase exhibits moved
vacua and its concrete zero-mass collective mode in the matter spectrum. -/
theorem uncoupled_superconductor_exhibits_nonvacuous_broken_phase_and_mode
    (framework : PlasmonFramework T)
    (setup : framework.UncoupledMatterBrokenSetup)
    (calculation : framework.UncoupledGoldstoneCalculation) :
    framework.brokenSymmetrySpectrumModel
      |>.NonvacuousBrokenSymmetrySpectrumAt :=
  framework.toBrokenSymmetrySpectrumContext
    |>.established_goldstone_spectrum_exhibits_nonvacuous_broken_phase_and_mode
      (framework.uncoupled_superconductor_has_gapless_mode_in_matter_spectrum
        setup calculation)

theorem uncoupled_superconductor_realizes_every_shared_goldstone_spectrum_claim
    (framework : PlasmonFramework T)
    (setup : framework.UncoupledMatterBrokenSetup)
    (calculation : framework.UncoupledGoldstoneCalculation) :
    ∀ claim,
      framework.toBrokenSymmetrySpectrumContext
        |>.BrokenSymmetrySpectrumClaimHoldsAt
          framework.brokenSymmetrySpectrumModel
          claim :=
  framework.toBrokenSymmetrySpectrumContext
    |>.established_goldstone_spectrum_realizes_every_shared_claim
      (framework.uncoupled_superconductor_has_gapless_mode_in_matter_spectrum
        setup calculation)

/--
Ground the selected broken, Coulomb-decoupled matter spectrum model without
assuming the Goldstone calculation or its spectral conclusion.
-/
theorem uncoupled_matter_model_inputs_establish_theory_model_grounding
    (framework : PlasmonFramework T)
    (setup : framework.UncoupledMatterBrokenSetup) :
    framework.toBrokenSymmetrySpectrumContext
      |>.TheoryModelGroundingAt
        framework.toBrokenSymmetrySpectrumInterpretation
        framework.superconductor framework.uncoupledMatterSpectrum
        framework.brokenSymmetrySpectrumModel := by
  apply
    framework.toBrokenSymmetrySpectrumContext
      |>.theory_model_inputs_establish_grounding
        framework.toBrokenSymmetrySpectrumInterpretation
  · exact
      ⟨framework.broken_symmetry_spectrum_model_retains_paper_selected_data,
        framework.uncoupled_matter_setup_realizes_foundation_breaking setup⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem uncoupled_superconductor_establishes_theory_model_grounded_goldstone_spectrum
    (framework : PlasmonFramework T)
    (setup : framework.UncoupledMatterBrokenSetup)
    (calculation : framework.UncoupledGoldstoneCalculation) :
    framework.toBrokenSymmetrySpectrumContext
      |>.TheoryModelGroundedGoldstoneSpectrumAt
        framework.toBrokenSymmetrySpectrumInterpretation
        framework.superconductor framework.uncoupledMatterSpectrum
        framework.brokenSymmetrySpectrumModel := by
  have established :=
    framework.uncoupled_superconductor_has_gapless_mode_in_matter_spectrum
      setup calculation
  exact
    framework.toBrokenSymmetrySpectrumContext
      |>.established_spectrum_and_grounding_establish_grounded_spectrum
        framework.toBrokenSymmetrySpectrumInterpretation
        established
        (framework.uncoupled_matter_model_inputs_establish_theory_model_grounding
          setup)

theorem grounded_uncoupled_matter_spectrum_transfers_every_shared_claim
    (framework : PlasmonFramework T)
    (setup : framework.UncoupledMatterBrokenSetup)
    (calculation : framework.UncoupledGoldstoneCalculation) :
    ∀ claim,
      (framework.toBrokenSymmetrySpectrumContext
        |>.toTheoryModelContext
          framework.toBrokenSymmetrySpectrumInterpretation
        |>.theoryEntails
          (brokenSymmetrySpectrumTheoryAt
            framework.superconductor
            framework.brokenSymmetrySpectrumModel)
          claim ()) ∧
        (framework.toBrokenSymmetrySpectrumContext
          |>.toTheoryModelContext
            framework.toBrokenSymmetrySpectrumInterpretation
          |>.trueIn
            (brokenSymmetrySpectrumWorldAt
              framework.uncoupledMatterSpectrum
              framework.brokenSymmetrySpectrumModel)
            claim ()) :=
  framework.toBrokenSymmetrySpectrumContext
    |>.grounded_goldstone_spectrum_transfers_all_claims
      (framework.uncoupled_superconductor_establishes_theory_model_grounded_goldstone_spectrum
        setup calculation)

def PlasmaResponseSetup
    (framework : PlasmonFramework T) : Prop :=
  framework.electromagneticFieldEquationUsed
      framework.electronPlasma framework.electromagneticField ∧
    framework.conductingMatterResponse framework.electronPlasma ∧
      framework.inducedFieldIncludedSelfConsistently
        framework.electronPlasma

def PlasmaResponseCalculation
    (framework : PlasmonFramework T) : Prop :=
  framework.PlasmaResponseSetup →
    framework.EquationsFourSevenAndEightPlasmaPoleFormulaAt
        framework.electronPlasma ∧
      framework.responsePoleAtFiniteFrequency framework.electronPlasma ∧
        framework.transversePropagationAbsentBelowPlasmaFrequency
            framework.electronPlasma ∧
          framework.longitudinalPlasmonExists
            framework.electronPlasma framework.plasmonMode ∧
            framework.transversePlasmaModesExist framework.electronPlasma ∧
              framework.threeModesShareLongWavelengthFrequency
                  framework.electronPlasma ∧
                framework.SelectedOriginalConductorResponseAt ∧
                  OriginalSpectralRenormalizationReadout.RetainsOriginalSaturationRenormalizationAndSurfaceCharge
                      framework.originalSpectralRenormalizationReadout

/--
The self-consistent response calculation retains Anderson's printed
equations (4), (7), and (8), rather than allowing the named finite-frequency
pole and three-mode outputs to stand in for their numerical content.
-/
theorem
    plasma_response_calculation_retains_equations_four_seven_and_eight
    (framework : PlasmonFramework T)
    (setup : framework.PlasmaResponseSetup)
    (calculation : framework.PlasmaResponseCalculation) :
    framework.EquationsFourSevenAndEightPlasmaPoleFormulaAt
      framework.electronPlasma :=
  (calculation setup).1

theorem self_consistent_plasma_response_has_finite_frequency_modes
    (framework : PlasmonFramework T)
    (setup : framework.PlasmaResponseSetup)
    (calculation : framework.PlasmaResponseCalculation) :
    framework.responsePoleAtFiniteFrequency framework.electronPlasma ∧
      framework.transversePropagationAbsentBelowPlasmaFrequency
          framework.electronPlasma ∧
        framework.longitudinalPlasmonExists
          framework.electronPlasma framework.plasmonMode ∧
          framework.transversePlasmaModesExist framework.electronPlasma ∧
            framework.threeModesShareLongWavelengthFrequency
              framework.electronPlasma := by
  have result := calculation setup
  exact ⟨result.2.1, result.2.2.1, result.2.2.2.1,
    result.2.2.2.2.1, result.2.2.2.2.2.1⟩

theorem
    normal_plasma_response_retains_gapless_matter_beneath_gapped_gauge_modes
    (framework : PlasmonFramework T)
    (setup : framework.PlasmaResponseSetup)
    (calculation : framework.PlasmaResponseCalculation) :
    OriginalConductorResponseReadout.HasOriginalGappedGaugeSectorAndGaplessNormalMatter
        framework.originalConductorResponseReadout :=
  (calculation setup).2.2.2.2.2.2.1.1.2.1

theorem
    normal_plasma_response_retains_saturated_spectral_weight_and_surface_charge
    (framework : PlasmonFramework T)
    (setup : framework.PlasmaResponseSetup)
    (calculation : framework.PlasmaResponseCalculation) :
    OriginalSpectralRenormalizationReadout.RetainsOriginalSaturationRenormalizationAndSurfaceCharge
        framework.originalSpectralRenormalizationReadout :=
  (calculation setup).2.2.2.2.2.2.2

theorem normal_plasma_response_retains_original_screened_conductor_values
    (framework : PlasmonFramework T)
    (setup : framework.PlasmaResponseSetup)
    (calculation : framework.PlasmaResponseCalculation) :
    framework.SelectedOriginalConductorResponseAt :=
  (calculation setup).2.2.2.2.2.2.1

def GaugeInvariantPlasmaSetup
    (framework : PlasmonFramework T) : Prop :=
  framework.PlasmaResponseSetup ∧
    framework.observableGaugeInvariancePreserved framework.electronPlasma ∧
      framework.chargeConservationPreserved framework.electronPlasma

def GaugeInvariantPlasmaLocalSetup
    (framework : PlasmonFramework T) : Prop :=
  framework.observableGaugeInvariancePreserved framework.electronPlasma ∧
    framework.chargeConservationPreserved framework.electronPlasma

theorem gauge_invariance_and_charge_conservation_allow_finite_frequency_plasma
    (framework : PlasmonFramework T)
    (setup : framework.GaugeInvariantPlasmaSetup)
    (calculation : framework.PlasmaResponseCalculation) :
    framework.EquationsFourSevenAndEightPlasmaPoleFormulaAt
        framework.electronPlasma ∧
      framework.observableGaugeInvariancePreserved framework.electronPlasma ∧
        framework.chargeConservationPreserved framework.electronPlasma ∧
          framework.responsePoleAtFiniteFrequency framework.electronPlasma ∧
            framework.transversePropagationAbsentBelowPlasmaFrequency
              framework.electronPlasma := by
  have response :=
    framework.self_consistent_plasma_response_has_finite_frequency_modes
      setup.1 calculation
  exact
    ⟨framework
        |>.plasma_response_calculation_retains_equations_four_seven_and_eight
          setup.1 calculation,
      setup.2.1, setup.2.2, response.1, response.2.1⟩

/--
Journal p. 441 separates the response of the undressed matter system from
the final response after electromagnetic coupling. The physical inference
from a bare pole at zero mass to zero-mass support in the corresponding
undressed spectrum is retained as an explicit paper-local criterion.
-/
def UndressedResponseSpectrumCriterion
    (framework : PlasmonFramework T) : Prop :=
  ∀ matterSystem spectrum,
    framework.longRangeCoulombAbsentIn spectrum matterSystem →
      framework.bareMatterResponseHasZeroMassPole matterSystem →
        framework.undressedMatterSpectrumExtendsToZeroMass
          spectrum matterSystem

def UndressedMatterResponseSetup
    (framework : PlasmonFramework T) : Prop :=
  framework.longRangeCoulombAbsentIn
      framework.uncoupledMatterSpectrum framework.superconductor ∧
    framework.bareMatterResponseHasZeroMassPole framework.superconductor

theorem bare_response_pole_places_zero_mass_support_in_undressed_spectrum
    (framework : PlasmonFramework T)
    (setup : framework.UndressedMatterResponseSetup)
    (criterion : framework.UndressedResponseSpectrumCriterion) :
    framework.undressedMatterSpectrumExtendsToZeroMass
      framework.uncoupledMatterSpectrum framework.superconductor :=
  criterion framework.superconductor framework.uncoupledMatterSpectrum
    setup.1 setup.2

def SuperconductingConversionSetup
    (framework : PlasmonFramework T) : Prop :=
  framework.toBrokenSymmetryModeConversionContext.ModeConversionSetupAt
      framework.selectedMatterSymmetry framework.superconductingPhase
        framework.uncoupledGoldstoneMode framework.uncoupledMatterSpectrum
          framework.interactingPhysicalSpectrum framework.electromagneticField
            framework.superconductor ∧
    framework.fermionSpectrumGappedIn framework.superconductor

def SuperconductingConversionLocalSetup
    (framework : PlasmonFramework T) : Prop :=
  framework.longRangeCoulombAbsentIn
      framework.uncoupledMatterSpectrum framework.superconductor ∧
    framework.dynamicalGaugeFieldCoupledTo
        framework.electromagneticField framework.superconductor ∧
      framework.longRangeCoulombPresentIn
          framework.interactingPhysicalSpectrum framework.superconductor ∧
        framework.modeMixedWithGaugeField framework.uncoupledGoldstoneMode
            framework.electromagneticField framework.superconductor ∧
          framework.fermionSpectrumGappedIn framework.superconductor

/-!
The source order derives the uncoupled Goldstone mode from the broken matter
system before combining it with the electromagnetic and long-range-Coulomb
premises. The shared conversion setup is therefore an intermediate result,
not a source-level assumption.
-/
theorem uncoupled_goldstone_and_coulomb_inputs_make_conversion_setup
    (framework : PlasmonFramework T)
    (matterSetup : framework.UncoupledMatterBrokenSetup)
    (goldstoneCalculation : framework.UncoupledGoldstoneCalculation)
    (conversionSetup : framework.SuperconductingConversionLocalSetup) :
    framework.SuperconductingConversionSetup := by
  have goldstone :=
    framework.uncoupled_goldstone_calculation_establishes_specific_mode
      matterSetup goldstoneCalculation
  exact
    ⟨⟨⟨goldstone.1, goldstone.2⟩, conversionSetup.1,
        ⟨conversionSetup.2.1, conversionSetup.2.2.1⟩,
        conversionSetup.2.2.2.1⟩,
      conversionSetup.2.2.2.2⟩

theorem superconducting_setup_distinguishes_uncoupled_and_physical_spectra
    (framework : PlasmonFramework T)
    (setup : framework.SuperconductingConversionSetup) :
    framework.longRangeCoulombAbsentIn
        framework.uncoupledMatterSpectrum framework.superconductor ∧
      framework.dynamicalGaugeFieldCoupledTo
          framework.electromagneticField framework.superconductor ∧
        framework.longRangeCoulombPresentIn
          framework.interactingPhysicalSpectrum framework.superconductor :=
  ⟨setup.1.2.1, setup.1.2.2.1⟩

def CoulombModeConversionCalculation
    (framework : PlasmonFramework T) : Prop :=
  framework.SuperconductingConversionSetup →
    framework.modeConvertedToFiniteFrequencyPlasmon
        framework.uncoupledGoldstoneMode framework.plasmonMode
          framework.superconductor ∧
      framework.finiteMassMode framework.plasmonMode ∧
        framework.modeInSpectrum framework.plasmonMode
          framework.interactingPhysicalSpectrum ∧
          ¬framework.modeInSpectrum framework.uncoupledGoldstoneMode
            framework.interactingPhysicalSpectrum ∧
            framework.physicalSpectrumHasNoZeroMassExcitations
                framework.interactingPhysicalSpectrum ∧
              framework.SelectedOriginalNormalSuperconductingSpectrumComparisonAt

theorem
    superconducting_conversion_retains_gapless_normal_matter_and_fully_gapped_superconductor
    (framework : PlasmonFramework T)
    (setup : framework.SuperconductingConversionSetup)
    (calculation : framework.CoulombModeConversionCalculation) :
    OriginalSpectrumComparisonReadout.HasOriginalGaplessNormalMatterAndGappedSuperconductor
        framework.originalSpectrumComparisonReadout :=
  (calculation setup).2.2.2.2.2.1.1

theorem
    superconducting_comparison_retains_gravitational_instability_and_open_gauge_program
    (framework : PlasmonFramework T)
    (setup : framework.SuperconductingConversionSetup)
    (calculation : framework.CoulombModeConversionCalculation) :
    OriginalSpectrumComparisonReadout.HasOriginalGravitationalInstabilityInsteadOfPositiveMass
          framework.originalSpectrumComparisonReadout ∧
      OriginalSpectrumComparisonReadout.HasOriginalUnfinishedNonAbelianAndBaryonProgram
          framework.originalSpectrumComparisonReadout :=
  ⟨(calculation setup).2.2.2.2.2.1.2.2.1,
    (calculation setup).2.2.2.2.2.1.2.2.2⟩

theorem superconducting_calculation_realizes_shared_mode_conversion_calculation
    (framework : PlasmonFramework T)
    (fermionGap :
      framework.fermionSpectrumGappedIn framework.superconductor)
    (calculation : framework.CoulombModeConversionCalculation) :
    framework.toBrokenSymmetryModeConversionContext.ModeConversionCalculationAt
      framework.selectedMatterSymmetry framework.superconductingPhase
        framework.uncoupledGoldstoneMode framework.plasmonMode
          framework.uncoupledMatterSpectrum
            framework.interactingPhysicalSpectrum
              framework.electromagneticField framework.superconductor := by
  intro setup
  have result := calculation ⟨setup, fermionGap⟩
  exact
    ⟨result.1, result.2.1, result.2.2.1,
      result.2.2.2.1⟩

theorem superconducting_conversion_establishes_shared_mode_conversion
    (framework : PlasmonFramework T)
    (setup : framework.SuperconductingConversionSetup)
    (calculation : framework.CoulombModeConversionCalculation) :
    framework.toBrokenSymmetryModeConversionContext.EstablishedModeConversionAt
      framework.selectedMatterSymmetry framework.superconductingPhase
        framework.uncoupledGoldstoneMode framework.plasmonMode
          framework.uncoupledMatterSpectrum
            framework.interactingPhysicalSpectrum
              framework.electromagneticField framework.superconductor := by
  have bridge :=
    framework.superconducting_calculation_realizes_shared_mode_conversion_calculation
      setup.2 calculation
  have applicable :=
    framework.toBrokenSymmetryModeConversionContext
      |>.setup_and_calculation_make_conversion_route_applicable
        framework.selectedMatterSymmetry framework.superconductingPhase
          framework.uncoupledGoldstoneMode framework.plasmonMode
            framework.uncoupledMatterSpectrum
              framework.interactingPhysicalSpectrum
                framework.electromagneticField framework.superconductor
                  framework.broken_symmetry_mode_conversion_model_retains_paper_semantics
                    setup.1 bridge
  exact
    framework.toBrokenSymmetryModeConversionContext
      |>.applicable_route_establishes_mode_conversion
        framework.selectedMatterSymmetry framework.superconductingPhase
          framework.uncoupledGoldstoneMode framework.plasmonMode
            framework.uncoupledMatterSpectrum
              framework.interactingPhysicalSpectrum
                framework.electromagneticField framework.superconductor
                  applicable

/--
The Coulomb/electromagnetic calculation already realizes the generic
two-spectrum conversion before its broken-symmetry origin is added.
-/
theorem superconducting_conversion_exhibits_nonvacuous_shared_mode_conversion
    (framework : PlasmonFramework T)
    (setup : framework.SuperconductingConversionSetup)
    (calculation : framework.CoulombModeConversionCalculation) :
    framework.brokenSymmetryModeConversionModel
      |>.NonvacuousModeConversionAt :=
  framework.toBrokenSymmetryModeConversionContext
    |>.established_conversion_exhibits_nonvacuous_two_spectrum_change
      framework.selectedMatterSymmetry framework.superconductingPhase
        framework.uncoupledGoldstoneMode framework.plasmonMode
          framework.uncoupledMatterSpectrum
            framework.interactingPhysicalSpectrum
              framework.electromagneticField framework.superconductor
      (framework
        |>.superconducting_conversion_establishes_shared_mode_conversion
          setup calculation)

/--
Anderson's active electromagnetic coupling, mode conversion, and final
plasmon spectrum realize the shared mechanistic explanation without using the
stronger Goldstone-origin premise.
-/
theorem superconducting_conversion_realizes_mechanistic_mode_conversion_explanation
    (framework : PlasmonFramework T)
    (setup : framework.SuperconductingConversionSetup)
    (calculation : framework.CoulombModeConversionCalculation) :
    framework.brokenSymmetryModeConversionModel
      |>.DirectMechanisticModeConversionExplanationAt :=
  framework.toBrokenSymmetryModeConversionContext
    |>.established_conversion_realizes_mechanistic_explanation
      framework.selectedMatterSymmetry framework.superconductingPhase
        framework.uncoupledGoldstoneMode framework.plasmonMode
          framework.uncoupledMatterSpectrum
            framework.interactingPhysicalSpectrum
              framework.electromagneticField framework.superconductor
      (framework
        |>.superconducting_conversion_establishes_shared_mode_conversion
          setup calculation)

/-!
Anderson's source route retains the self-consistent electromagnetic response
of the electron plasma, the separate undressed-spectrum pole criterion, and
the superconducting Goldstone/gauge-field mixing argument. It is therefore
not identified with Nambu's matched vertex and polarization-resummation
calculation merely because both end at a finite-frequency plasmon.
-/
def andersonModeConversionDerivationObtains
    (framework : PlasmonFramework T) :
    AndersonModeConversionDerivation -> Prop
  | .selfConsistentPlasmaResponseAndSuperconductingGaugeFieldMixing =>
      framework.GaugeInvariantPlasmaSetup ∧
        framework.PlasmaResponseCalculation ∧
          (framework.EquationsFourSevenAndEightPlasmaPoleFormulaAt
                framework.electronPlasma ∧
            framework.observableGaugeInvariancePreserved
                  framework.electronPlasma ∧
              framework.chargeConservationPreserved framework.electronPlasma ∧
                framework.responsePoleAtFiniteFrequency
                    framework.electronPlasma ∧
                  framework.transversePropagationAbsentBelowPlasmaFrequency
                      framework.electronPlasma ∧
                    framework.longitudinalPlasmonExists
                        framework.electronPlasma framework.plasmonMode ∧
                      framework.transversePlasmaModesExist
                          framework.electronPlasma ∧
                        framework.threeModesShareLongWavelengthFrequency
                          framework.electronPlasma) ∧
            framework.UndressedMatterResponseSetup ∧
              framework.UndressedResponseSpectrumCriterion ∧
                framework.undressedMatterSpectrumExtendsToZeroMass
                    framework.uncoupledMatterSpectrum framework.superconductor ∧
                  framework.UncoupledMatterBrokenSetup ∧
                    framework.UncoupledGoldstoneCalculation ∧
                      framework.UncoupledGoldstoneResult ∧
                        framework.SuperconductingConversionLocalSetup ∧
                          framework.SuperconductingConversionSetup ∧
                            framework.CoulombModeConversionCalculation

/-!
The raw plasma-response, undressed-spectrum, Goldstone, and electromagnetic
mixing inputs realize the source-sensitive mechanism without consuming an
established shared conversion or its ordinary mechanistic explanation.
-/
theorem
    plasma_response_and_superconducting_gauge_mixing_realize_source_mechanistic_mode_conversion_explanation
    (framework : PlasmonFramework T)
    (plasmaSetup : framework.GaugeInvariantPlasmaSetup)
    (plasmaCalculation : framework.PlasmaResponseCalculation)
    (undressedSetup : framework.UndressedMatterResponseSetup)
    (undressedCriterion : framework.UndressedResponseSpectrumCriterion)
    (matterSetup : framework.UncoupledMatterBrokenSetup)
    (goldstoneCalculation : framework.UncoupledGoldstoneCalculation)
    (conversionLocalSetup : framework.SuperconductingConversionLocalSetup)
    (conversionCalculation : framework.CoulombModeConversionCalculation) :
    framework.brokenSymmetryModeConversionModel
      |>.DirectSourceMechanisticModeConversionExplanationAt
        .selfConsistentPlasmaResponseAndSuperconductingGaugeFieldMixing
          framework.andersonModeConversionDerivationObtains := by
  let context := framework.toBrokenSymmetryModeConversionContext
  have plasmaModes :=
    framework.self_consistent_plasma_response_has_finite_frequency_modes
      plasmaSetup.1 plasmaCalculation
  have plasmaSourceResult :
      framework.EquationsFourSevenAndEightPlasmaPoleFormulaAt
          framework.electronPlasma ∧
        framework.observableGaugeInvariancePreserved framework.electronPlasma ∧
          framework.chargeConservationPreserved framework.electronPlasma ∧
            framework.responsePoleAtFiniteFrequency framework.electronPlasma ∧
              framework.transversePropagationAbsentBelowPlasmaFrequency
                  framework.electronPlasma ∧
                framework.longitudinalPlasmonExists
                    framework.electronPlasma framework.plasmonMode ∧
                  framework.transversePlasmaModesExist framework.electronPlasma ∧
                    framework.threeModesShareLongWavelengthFrequency
                      framework.electronPlasma :=
    ⟨framework
        |>.plasma_response_calculation_retains_equations_four_seven_and_eight
          plasmaSetup.1 plasmaCalculation,
      plasmaSetup.2.1, plasmaSetup.2.2, plasmaModes.1,
      plasmaModes.2.1, plasmaModes.2.2.1, plasmaModes.2.2.2.1,
      plasmaModes.2.2.2.2⟩
  have undressed :=
    framework.bare_response_pole_places_zero_mass_support_in_undressed_spectrum
      undressedSetup undressedCriterion
  have goldstone :=
    framework.uncoupled_goldstone_calculation_establishes_specific_mode
      matterSetup goldstoneCalculation
  have conversionSetup :=
    framework.uncoupled_goldstone_and_coulomb_inputs_make_conversion_setup
      matterSetup goldstoneCalculation conversionLocalSetup
  have sharedCalculation :=
    framework.superconducting_calculation_realizes_shared_mode_conversion_calculation
      conversionSetup.2 conversionCalculation
  have route :=
    context.setup_and_calculation_make_conversion_route_applicable
      framework.selectedMatterSymmetry framework.superconductingPhase
        framework.uncoupledGoldstoneMode framework.plasmonMode
          framework.uncoupledMatterSpectrum framework.interactingPhysicalSpectrum
            framework.electromagneticField framework.superconductor
              framework.broken_symmetry_mode_conversion_model_retains_paper_semantics
                conversionSetup.1 sharedCalculation
  have sourceRealized :
      framework.andersonModeConversionDerivationObtains
        .selfConsistentPlasmaResponseAndSuperconductingGaugeFieldMixing :=
    ⟨plasmaSetup, plasmaCalculation, plasmaSourceResult, undressedSetup,
      undressedCriterion, undressed, matterSetup, goldstoneCalculation,
      goldstone, conversionLocalSetup, conversionSetup,
      conversionCalculation⟩
  exact
    context
      |>.source_derivation_and_applicable_route_realize_source_mechanistic_mode_conversion_explanation
        framework.selectedMatterSymmetry framework.superconductingPhase
          framework.uncoupledGoldstoneMode framework.plasmonMode
            framework.uncoupledMatterSpectrum
              framework.interactingPhysicalSpectrum
                framework.electromagneticField framework.superconductor
                  .selfConsistentPlasmaResponseAndSuperconductingGaugeFieldMixing
                    framework.andersonModeConversionDerivationObtains
                      sourceRealized route

theorem broken_matter_goldstone_and_coulomb_conversion_realize_shared_route
    (framework : PlasmonFramework T)
    (matterSetup : framework.UncoupledMatterBrokenSetup)
    (goldstoneCalculation : framework.UncoupledGoldstoneCalculation)
    (conversionSetup : framework.SuperconductingConversionSetup)
    (conversionCalculation : framework.CoulombModeConversionCalculation) :
    framework.toBrokenSymmetryModeConversionContext
        |>.EstablishedGoldstoneOriginatedModeConversionAt
          framework.selectedMatterSymmetry framework.superconductingPhase
            framework.uncoupledGoldstoneMode framework.plasmonMode
              framework.uncoupledMatterSpectrum
                framework.interactingPhysicalSpectrum
                  framework.electromagneticField framework.superconductor := by
  let context := framework.toBrokenSymmetryModeConversionContext
  have goldstoneApplicable :=
    framework.uncoupled_matter_inputs_make_shared_goldstone_route_applicable
      matterSetup goldstoneCalculation
  have conversionBridge :=
    framework.superconducting_calculation_realizes_shared_mode_conversion_calculation
      conversionSetup.2 conversionCalculation
  have conversionApplicable :=
    context.setup_and_calculation_make_conversion_route_applicable
      framework.selectedMatterSymmetry framework.superconductingPhase
        framework.uncoupledGoldstoneMode framework.plasmonMode
          framework.uncoupledMatterSpectrum
            framework.interactingPhysicalSpectrum
              framework.electromagneticField framework.superconductor
                framework.broken_symmetry_mode_conversion_model_retains_paper_semantics
                  conversionSetup.1 conversionBridge
  exact
    context.applicable_originated_route_establishes_goldstone_mode_conversion
      framework.selectedMatterSymmetry framework.superconductingPhase
        framework.uncoupledGoldstoneMode framework.plasmonMode
          framework.uncoupledMatterSpectrum
            framework.interactingPhysicalSpectrum
              framework.electromagneticField framework.superconductor
      (context.goldstone_and_conversion_routes_make_originated_route_applicable
        framework.selectedMatterSymmetry framework.superconductingPhase
          framework.uncoupledGoldstoneMode framework.plasmonMode
            framework.uncoupledMatterSpectrum
              framework.interactingPhysicalSpectrum
                framework.electromagneticField framework.superconductor
                  goldstoneApplicable conversionApplicable)

/-- Journal pp. 441-442: the zero-mass uncoupled matter mode and finite-mass
plasmon inhabit distinct spectra, with the gauge-field interaction converting
the former into the latter and removing the original zero-mass excitation. -/
theorem broken_matter_coulomb_route_exhibits_nonvacuous_two_spectrum_conversion
    (framework : PlasmonFramework T)
    (matterSetup : framework.UncoupledMatterBrokenSetup)
    (goldstoneCalculation : framework.UncoupledGoldstoneCalculation)
    (conversionSetup : framework.SuperconductingConversionSetup)
    (conversionCalculation : framework.CoulombModeConversionCalculation) :
    framework.brokenSymmetryModeConversionModel
      |>.NonvacuousGoldstoneOriginatedModeConversionAt :=
  framework.toBrokenSymmetryModeConversionContext
    |>.established_originated_conversion_exhibits_nonvacuous_two_spectrum_change
      framework.selectedMatterSymmetry framework.superconductingPhase
        framework.uncoupledGoldstoneMode framework.plasmonMode
          framework.uncoupledMatterSpectrum
            framework.interactingPhysicalSpectrum
              framework.electromagneticField framework.superconductor
      (framework
        |>.broken_matter_goldstone_and_coulomb_conversion_realize_shared_route
          matterSetup goldstoneCalculation conversionSetup
            conversionCalculation)

theorem broken_matter_goldstone_and_coulomb_conversion_realizes_every_shared_claim
    (framework : PlasmonFramework T)
    (matterSetup : framework.UncoupledMatterBrokenSetup)
    (goldstoneCalculation : framework.UncoupledGoldstoneCalculation)
    (conversionSetup : framework.SuperconductingConversionSetup)
    (conversionCalculation : framework.CoulombModeConversionCalculation) :
    ∀ claim,
      framework.toBrokenSymmetryModeConversionContext
        |>.BrokenSymmetryModeConversionClaimHoldsAt
          framework.brokenSymmetryModeConversionModel claim :=
  framework.toBrokenSymmetryModeConversionContext
    |>.established_originated_conversion_realizes_every_shared_claim
      framework.selectedMatterSymmetry framework.superconductingPhase
        framework.uncoupledGoldstoneMode framework.plasmonMode
          framework.uncoupledMatterSpectrum
            framework.interactingPhysicalSpectrum
              framework.electromagneticField framework.superconductor
      (framework
        |>.broken_matter_goldstone_and_coulomb_conversion_realize_shared_route
          matterSetup goldstoneCalculation conversionSetup
            conversionCalculation)

/--
Anderson's pre-conversion physical setup realizes the exact selected shared
setup without consuming the fermion gap or Coulomb conversion calculation.
-/
theorem superconducting_conversion_setup_realizes_selected_mode_conversion_setup
    (framework : PlasmonFramework T)
    (conversionSetup : framework.SuperconductingConversionSetup) :
    framework.toBrokenSymmetryModeConversionContext
      |>.SelectedModeConversionSetupAt
        framework.brokenSymmetryModeConversionModel :=
  ⟨framework
      |>.broken_symmetry_mode_conversion_model_retains_paper_semantics,
    conversionSetup.1⟩

theorem coupled_superconductor_model_inputs_establish_theory_model_grounding
    (framework : PlasmonFramework T)
    (conversionSetup : framework.SuperconductingConversionSetup) :
    framework.toBrokenSymmetryModeConversionContext
      |>.TheoryModelGroundingAt
        framework.toBrokenSymmetryModeConversionInterpretation
        framework.superconductor framework.superconductor
        framework.selectedMatterSymmetry framework.superconductingPhase
          framework.uncoupledGoldstoneMode framework.plasmonMode
            framework.uncoupledMatterSpectrum
              framework.interactingPhysicalSpectrum
                framework.electromagneticField framework.superconductor := by
  apply
    framework.toBrokenSymmetryModeConversionContext
      |>.theory_model_inputs_establish_grounding
        framework.toBrokenSymmetryModeConversionInterpretation
  · exact
      framework
        |>.superconducting_conversion_setup_realizes_selected_mode_conversion_setup
          conversionSetup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem broken_matter_goldstone_and_coulomb_conversion_establish_theory_model_grounded_conversion
    (framework : PlasmonFramework T)
    (matterSetup : framework.UncoupledMatterBrokenSetup)
    (goldstoneCalculation : framework.UncoupledGoldstoneCalculation)
    (conversionSetup : framework.SuperconductingConversionSetup)
    (conversionCalculation : framework.CoulombModeConversionCalculation) :
    framework.toBrokenSymmetryModeConversionContext
      |>.TheoryModelGroundedGoldstoneOriginatedModeConversionAt
        framework.toBrokenSymmetryModeConversionInterpretation
        framework.superconductor framework.superconductor
        framework.selectedMatterSymmetry framework.superconductingPhase
          framework.uncoupledGoldstoneMode framework.plasmonMode
            framework.uncoupledMatterSpectrum
              framework.interactingPhysicalSpectrum
                framework.electromagneticField framework.superconductor :=
  framework.toBrokenSymmetryModeConversionContext
    |>.established_originated_conversion_and_grounding_establish_theory_model_grounded_conversion
      framework.toBrokenSymmetryModeConversionInterpretation
      (framework
        |>.broken_matter_goldstone_and_coulomb_conversion_realize_shared_route
          matterSetup goldstoneCalculation conversionSetup
            conversionCalculation)
      (framework
        |>.coupled_superconductor_model_inputs_establish_theory_model_grounding
          conversionSetup)

theorem grounded_broken_matter_conversion_transfers_every_shared_claim
    (framework : PlasmonFramework T)
    (matterSetup : framework.UncoupledMatterBrokenSetup)
    (goldstoneCalculation : framework.UncoupledGoldstoneCalculation)
    (conversionSetup : framework.SuperconductingConversionSetup)
    (conversionCalculation : framework.CoulombModeConversionCalculation) :
    ∀ claim : BrokenSymmetryModeConversionClaim,
      (framework.toBrokenSymmetryModeConversionContext.toTheoryModelContext
        framework.toBrokenSymmetryModeConversionInterpretation
        framework.selectedMatterSymmetry framework.superconductingPhase
          framework.uncoupledGoldstoneMode framework.plasmonMode
            framework.uncoupledMatterSpectrum
              framework.interactingPhysicalSpectrum
                framework.electromagneticField framework.superconductor
        |>.theoryEntails
          (brokenSymmetryModeConversionTheoryAt
            framework.superconductor
            framework.brokenSymmetryModeConversionModel)
          claim ()) ∧
        (framework.toBrokenSymmetryModeConversionContext.toTheoryModelContext
          framework.toBrokenSymmetryModeConversionInterpretation
          framework.selectedMatterSymmetry framework.superconductingPhase
            framework.uncoupledGoldstoneMode framework.plasmonMode
              framework.uncoupledMatterSpectrum
                framework.interactingPhysicalSpectrum
                  framework.electromagneticField framework.superconductor
          |>.trueIn
            (brokenSymmetryModeConversionWorldAt
              framework.superconductor
              framework.brokenSymmetryModeConversionModel)
            claim ()) :=
  framework.toBrokenSymmetryModeConversionContext
    |>.grounded_originated_conversion_transfers_all_claims
      (framework
        |>.broken_matter_goldstone_and_coulomb_conversion_establish_theory_model_grounded_conversion
          matterSetup goldstoneCalculation conversionSetup
            conversionCalculation)

theorem coulomb_coupling_converts_goldstone_mode_in_final_spectrum
    (framework : PlasmonFramework T)
    (setup : framework.SuperconductingConversionSetup)
    (calculation : framework.CoulombModeConversionCalculation) :
    framework.modeConvertedToFiniteFrequencyPlasmon
        framework.uncoupledGoldstoneMode framework.plasmonMode
          framework.superconductor ∧
      framework.finiteMassMode framework.plasmonMode ∧
        framework.modeInSpectrum framework.plasmonMode
          framework.interactingPhysicalSpectrum ∧
          ¬framework.modeInSpectrum framework.uncoupledGoldstoneMode
            framework.interactingPhysicalSpectrum ∧
    framework.physicalSpectrumHasNoZeroMassExcitations
              framework.interactingPhysicalSpectrum := by
  have established :=
    framework.superconducting_conversion_establishes_shared_mode_conversion
      setup calculation
  have sharedConversion :=
    framework.toBrokenSymmetryModeConversionContext
      |>.established_conversion_exposes_conversion_result
        framework.selectedMatterSymmetry framework.superconductingPhase
          framework.uncoupledGoldstoneMode framework.plasmonMode
            framework.uncoupledMatterSpectrum
              framework.interactingPhysicalSpectrum
                framework.electromagneticField framework.superconductor
                  established
  have fullResult := calculation setup
  exact
    ⟨sharedConversion.1, sharedConversion.2.1,
      sharedConversion.2.2.1, sharedConversion.2.2.2,
      fullResult.2.2.2.2.1⟩

theorem observable_gauge_invariance_does_not_force_massless_physical_mode
    (framework : PlasmonFramework T)
    (gaugeInvariant :
      framework.observableGaugeInvariancePreserved framework.superconductor)
    (conversionSetup : framework.SuperconductingConversionSetup)
    (calculation : framework.CoulombModeConversionCalculation) :
    framework.observableGaugeInvariancePreserved framework.superconductor ∧
      framework.physicalSpectrumHasNoZeroMassExcitations
        framework.interactingPhysicalSpectrum := by
  exact ⟨gaugeInvariant, (calculation conversionSetup).2.2.2.2.1⟩

/--
Journal p. 441: the zero-mass support demanded by the bare response belongs
to the undressed matter spectrum. The separately calculated Coulomb-coupled
physical spectrum can nevertheless contain no zero-mass excitation.
-/
theorem undressed_zero_mass_support_need_not_survive_in_physical_spectrum
    (framework : PlasmonFramework T)
    (responseSetup : framework.UndressedMatterResponseSetup)
    (criterion : framework.UndressedResponseSpectrumCriterion)
    (conversionSetup : framework.SuperconductingConversionSetup)
    (calculation : framework.CoulombModeConversionCalculation) :
    framework.undressedMatterSpectrumExtendsToZeroMass
        framework.uncoupledMatterSpectrum framework.superconductor ∧
      framework.physicalSpectrumHasNoZeroMassExcitations
        framework.interactingPhysicalSpectrum := by
  exact
    ⟨framework
      |>.bare_response_pole_places_zero_mass_support_in_undressed_spectrum
          responseSetup criterion,
      (calculation conversionSetup).2.2.2.2.1⟩

def RepresentationGaugeDistinction
    (framework : PlasmonFramework T) : Prop :=
  framework.representationStateNotGaugeInvariant
      framework.superconductingVacuum ∧
    framework.observableGaugeInvariancePreserved framework.superconductor

theorem representation_noninvariance_can_coexist_with_gauge_invariant_response
    (framework : PlasmonFramework T)
    (representationNoninvariant :
      framework.representationStateNotGaugeInvariant
        framework.superconductingVacuum)
    (observableInvariant :
      framework.observableGaugeInvariancePreserved framework.superconductor) :
    framework.RepresentationGaugeDistinction :=
  ⟨representationNoninvariant, observableInvariant⟩

def RelativisticAnalogySetup
    (framework : PlasmonFramework T) : Prop :=
  framework.nonrelativisticExample framework.electronPlasma ∧
    framework.longitudinalTransverseDispersionsInequivalent
      framework.electronPlasma ∧
      framework.responsePoleAtFiniteFrequency framework.electronPlasma ∧
        framework.threeModesShareLongWavelengthFrequency
          framework.electronPlasma

def RelativisticAnalogyLocalSetup
    (framework : PlasmonFramework T) : Prop :=
  framework.nonrelativisticExample framework.electronPlasma ∧
    framework.longitudinalTransverseDispersionsInequivalent
      framework.electronPlasma

def RelativisticAnalogyInterpretation
    (framework : PlasmonFramework T) : Prop :=
  framework.RelativisticAnalogySetup →
    framework.massiveVectorBosonAnalogy framework.electronPlasma

theorem plasma_supports_qualified_massive_vector_analogy
    (framework : PlasmonFramework T)
    (setup : framework.RelativisticAnalogySetup)
    (interpretation : framework.RelativisticAnalogyInterpretation) :
    framework.massiveVectorBosonAnalogy framework.electronPlasma ∧
      framework.nonrelativisticExample framework.electronPlasma ∧
        framework.longitudinalTransverseDispersionsInequivalent
          framework.electronPlasma :=
  ⟨interpretation setup, setup.1, setup.2.1⟩

def ProgramScope
    (framework : PlasmonFramework T) : Prop :=
  framework.nonrelativisticExample framework.electronPlasma ∧
    ¬framework.nonAbelianGaugeGroupsAnalyzedFor
        framework.electromagneticField ∧
      ¬framework.baryonConservationModelEstablishedFor
        framework.electromagneticField

theorem particle_physics_extension_remains_open
    (framework : PlasmonFramework T)
    (scope : framework.ProgramScope) :
    ¬framework.nonAbelianGaugeGroupsAnalyzedFor
        framework.electromagneticField ∧
      ¬framework.baryonConservationModelEstablishedFor
        framework.electromagneticField :=
  scope.2

/--
Anderson's join keeps the printed normal-conductor pole, self-consistent
induced field, conserved gauge-invariant response, distinct longitudinal and
transverse finite-momentum behavior, and explicitly limited nonrelativistic
scope separate from the broken superconducting matter spectrum that is
converted by electromagnetic coupling. No non-Abelian or baryon-conservation
model is imported from the paper's speculative concluding analogy.
-/
def andersonGoldstoneModeConversionHandoffDerivationObtains
    (framework : PlasmonFramework T) :
    AndersonGoldstoneModeConversionHandoffDerivation → Prop
  | .nonrelativisticConductorPoleUndressedGoldstoneAndGaugeFieldMixing =>
      framework.uncoupledGoldstoneDerivationObtains () ∧
        framework.andersonModeConversionDerivationObtains
            .selfConsistentPlasmaResponseAndSuperconductingGaugeFieldMixing ∧
          framework.EquationsFourSevenAndEightPlasmaPoleFormulaAt
              framework.electronPlasma ∧
            framework.conductingMatterResponse framework.electronPlasma ∧
              framework.inducedFieldIncludedSelfConsistently
                  framework.electronPlasma ∧
                framework.observableGaugeInvariancePreserved
                    framework.electronPlasma ∧
                  framework.chargeConservationPreserved
                      framework.electronPlasma ∧
                    framework.longitudinalPlasmonExists
                        framework.electronPlasma framework.plasmonMode ∧
                      framework.transversePlasmaModesExist
                          framework.electronPlasma ∧
                        framework.threeModesShareLongWavelengthFrequency
                            framework.electronPlasma ∧
                          framework.RelativisticAnalogyLocalSetup ∧
                            framework.ProgramScope ∧
                              framework.longRangeCoulombAbsentIn
                                  framework.uncoupledMatterSpectrum
                                    framework.superconductor ∧
                                framework.longRangeCoulombPresentIn
                                    framework.interactingPhysicalSpectrum
                                      framework.superconductor ∧
                                  framework.modeMixedWithGaugeField
                                      framework.uncoupledGoldstoneMode
                                        framework.electromagneticField
                                          framework.superconductor ∧
                                    framework.modeConvertedToFiniteFrequencyPlasmon
                                        framework.uncoupledGoldstoneMode
                                          framework.plasmonMode
                                            framework.superconductor ∧
                                      framework.finiteMassMode
                                          framework.plasmonMode ∧
                                        framework.modeInSpectrum
                                            framework.plasmonMode
                                              framework.interactingPhysicalSpectrum ∧
                                          ¬framework.modeInSpectrum
                                            framework.uncoupledGoldstoneMode
                                              framework.interactingPhysicalSpectrum

/--
The conductor response supplies Anderson's printed pole and limited analogy;
the independent broken-superconductor calculation supplies the actual
Goldstone-to-plasmon conversion. Both sourced children must be joined by the
paper-local argument rather than identified by their shared finite frequency.
-/
theorem
    conductor_pole_undressed_goldstone_and_gauge_mixing_realize_source_sensitive_mode_conversion
    (framework : PlasmonFramework T)
    (plasmaSetup : framework.GaugeInvariantPlasmaSetup)
    (plasmaCalculation : framework.PlasmaResponseCalculation)
    (undressedSetup : framework.UndressedMatterResponseSetup)
    (undressedCriterion : framework.UndressedResponseSpectrumCriterion)
    (matterSetup : framework.UncoupledMatterBrokenSetup)
    (goldstoneCalculation : framework.UncoupledGoldstoneCalculation)
    (conversionLocalSetup : framework.SuperconductingConversionLocalSetup)
    (conversionCalculation : framework.CoulombModeConversionCalculation)
    (analogyScope : framework.RelativisticAnalogyLocalSetup)
    (programScope : framework.ProgramScope) :
    framework.toBrokenSymmetryModeConversionContext
      |>.SourceSensitiveGoldstoneSupportedModeConversionAt
        framework.brokenSymmetryModeConversionModel
          () framework.uncoupledGoldstoneDerivationObtains
          .selfConsistentPlasmaResponseAndSuperconductingGaugeFieldMixing
          framework.andersonModeConversionDerivationObtains
          .nonrelativisticConductorPoleUndressedGoldstoneAndGaugeFieldMixing
          framework.andersonGoldstoneModeConversionHandoffDerivationObtains := by
  have conversionSetup :=
    framework.uncoupled_goldstone_and_coulomb_inputs_make_conversion_setup
      matterSetup goldstoneCalculation conversionLocalSetup
  have plasmaResult := plasmaCalculation plasmaSetup.1
  have conversionResult := conversionCalculation conversionSetup
  have split :=
    framework.superconducting_setup_distinguishes_uncoupled_and_physical_spectra
      conversionSetup
  have goldstoneExplanation :=
    framework
      |>.uncoupled_matter_inputs_realize_source_structural_goldstone_spectrum_explanation
        matterSetup goldstoneCalculation
  have conversionExplanation :=
    framework
      |>.plasma_response_and_superconducting_gauge_mixing_realize_source_mechanistic_mode_conversion_explanation
        plasmaSetup plasmaCalculation undressedSetup undressedCriterion
          matterSetup goldstoneCalculation conversionLocalSetup
            conversionCalculation
  have conversionSource :=
    framework.brokenSymmetryModeConversionModel
      |>.source_mechanistic_mode_conversion_explanation_exposes_derivation
        conversionExplanation
  have handoff :
      framework.andersonGoldstoneModeConversionHandoffDerivationObtains
        .nonrelativisticConductorPoleUndressedGoldstoneAndGaugeFieldMixing :=
    ⟨goldstoneCalculation, conversionSource, plasmaResult.1,
      plasmaSetup.1.2.1, plasmaSetup.1.2.2, plasmaSetup.2.1,
      plasmaSetup.2.2, plasmaResult.2.2.2.1,
      plasmaResult.2.2.2.2.1, plasmaResult.2.2.2.2.2.1,
      analogyScope, programScope, split.1, split.2.2,
      conversionSetup.1.2.2.2, conversionResult.1,
      conversionResult.2.1, conversionResult.2.2.1,
      conversionResult.2.2.2.1⟩
  exact
    framework.toBrokenSymmetryModeConversionContext
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_mode_conversion
        () framework.uncoupledGoldstoneDerivationObtains
        .selfConsistentPlasmaResponseAndSuperconductingGaugeFieldMixing
        framework.andersonModeConversionDerivationObtains
        .nonrelativisticConductorPoleUndressedGoldstoneAndGaugeFieldMixing
        framework.andersonGoldstoneModeConversionHandoffDerivationObtains
        framework.broken_symmetry_mode_conversion_model_retains_paper_semantics
        framework.broken_symmetry_spectrum_model_retains_paper_selected_data
        (framework
          |>.broken_matter_coulomb_route_exhibits_nonvacuous_two_spectrum_conversion
            matterSetup goldstoneCalculation conversionSetup
              conversionCalculation)
        goldstoneExplanation conversionExplanation handoff

namespace Countermodels

open OriginalConductorResponseReadout
open OriginalSpectralRenormalizationReadout
open OriginalSpectrumComparisonReadout

noncomputable def conductorResponseWithoutSelfConsistentInducedField :
    OriginalConductorResponseReadout :=
  { physicalOriginalNormalConductorReadout with inducedFieldValue := 0 }

theorem conductor_response_does_not_supply_self_consistent_induced_field :
    conductorResponseWithoutSelfConsistentInducedField.responseCoefficientValue =
        4 ∧
      ¬conductorResponseWithoutSelfConsistentInducedField.HasOriginalConductorResponseAndSelfConsistentScreening := by
  norm_num [HasOriginalConductorResponseAndSelfConsistentScreening,
    conductorResponseWithoutSelfConsistentInducedField,
    physicalOriginalNormalConductorReadout]

noncomputable def inducedFieldWithoutCorrectDressedRatio :
    OriginalConductorResponseReadout :=
  { physicalOriginalNormalConductorReadout with dressedFieldRatioValue := 1 }

theorem an_induced_field_does_not_fix_the_self_consistent_dressed_field_ratio :
    inducedFieldWithoutCorrectDressedRatio.inducedFieldValue = -4 ∧
      ¬inducedFieldWithoutCorrectDressedRatio.HasOriginalConductorResponseAndSelfConsistentScreening := by
  norm_num [HasOriginalConductorResponseAndSelfConsistentScreening,
    inducedFieldWithoutCorrectDressedRatio,
    physicalOriginalNormalConductorReadout]

noncomputable def screenedConductorWithoutOriginalPlasmaPole :
    OriginalConductorResponseReadout :=
  { physicalOriginalNormalConductorReadout with
      poleMassSquaredOverPiValue := 4 }

theorem a_self_consistently_screened_field_does_not_fix_the_plasma_pole :
    screenedConductorWithoutOriginalPlasmaPole.dressedFieldRatioValue =
        1 / 5 ∧
      ¬screenedConductorWithoutOriginalPlasmaPole.HasOriginalGappedGaugeSectorAndGaplessNormalMatter := by
  norm_num [HasOriginalGappedGaugeSectorAndGaplessNormalMatter,
    screenedConductorWithoutOriginalPlasmaPole,
    physicalOriginalNormalConductorReadout]

noncomputable def finiteGaugePoleWithoutGaplessNormalMatter :
    OriginalConductorResponseReadout :=
  { physicalOriginalNormalConductorReadout with
      normalMatterGapSquaredValue := 1 }

theorem a_finite_gauge_plasma_pole_does_not_make_normal_matter_gapless :
    0 < finiteGaugePoleWithoutGaplessNormalMatter.gaugeSectorGapSquaredOverPiValue ∧
      ¬finiteGaugePoleWithoutGaplessNormalMatter.HasOriginalGappedGaugeSectorAndGaplessNormalMatter := by
  norm_num [HasOriginalGappedGaugeSectorAndGaplessNormalMatter,
    finiteGaugePoleWithoutGaplessNormalMatter,
    physicalOriginalNormalConductorReadout]

theorem gapless_normal_matter_does_not_make_the_gauge_sector_massless :
    physicalOriginalNormalConductorReadout.normalMatterGapSquaredValue = 0 ∧
      ¬physicalOriginalNormalConductorReadout.gaugeSectorGapSquaredOverPiValue = 0 := by
  norm_num [physicalOriginalNormalConductorReadout]

theorem a_gapped_gauge_sector_does_not_fully_gap_the_normal_plasma :
    0 < physicalOriginalNormalConductorReadout.gaugeSectorGapSquaredOverPiValue ∧
      ¬0 < physicalOriginalNormalConductorReadout.normalMatterGapSquaredValue := by
  norm_num [physicalOriginalNormalConductorReadout]

noncomputable def oneLongitudinalModeWithoutTwoTransverseModes :
    OriginalConductorResponseReadout :=
  { physicalOriginalNormalConductorReadout with
      transverseModeCountValue := 1 }

theorem one_longitudinal_plasmon_does_not_supply_two_transverse_modes :
    oneLongitudinalModeWithoutTwoTransverseModes.longitudinalModeCountValue =
        1 ∧
      ¬oneLongitudinalModeWithoutTwoTransverseModes.HasOriginalThreeModesAndDistinctFiniteMomentumDispersions := by
  norm_num [HasOriginalThreeModesAndDistinctFiniteMomentumDispersions,
    oneLongitudinalModeWithoutTwoTransverseModes,
    physicalOriginalNormalConductorReadout]

theorem
    equal_long_wavelength_plasma_frequencies_do_not_imply_equal_finite_momentum_dispersion :
    physicalOriginalNormalConductorReadout.longitudinalLongWavelengthFrequencySquaredOverPiValue =
        physicalOriginalNormalConductorReadout.transverseLongWavelengthFrequencySquaredOverPiValue ∧
      ¬physicalOriginalNormalConductorReadout.longitudinalFiniteMomentumFrequencySquaredOverPiValue =
          physicalOriginalNormalConductorReadout.transverseFiniteMomentumFrequencySquaredOverPiValue := by
  norm_num [physicalOriginalNormalConductorReadout]

noncomputable def ordinaryPolarizabilityWithoutConductorSaturation :
    OriginalSpectralRenormalizationReadout :=
  { physicalOriginalConductorSpectralSaturationReadout with
      conductingSpectralWeightValue := 1 / 2
      conductingRenormalizationValue := 1 / 2 }

theorem a_finite_plasma_pole_does_not_supply_saturated_spectral_weight :
    0 < physicalOriginalNormalConductorReadout.poleMassSquaredOverPiValue ∧
      ¬ordinaryPolarizabilityWithoutConductorSaturation.HasOriginalSaturatedConductorAndUnsaturatedPolarizableVacuum := by
  norm_num [HasOriginalSaturatedConductorAndUnsaturatedPolarizableVacuum,
    ordinaryPolarizabilityWithoutConductorSaturation,
    physicalOriginalNormalConductorReadout,
    physicalOriginalConductorSpectralSaturationReadout]

theorem ordinary_polarizability_does_not_saturate_the_conductor_sum_rule :
    0 < ordinaryPolarizabilityWithoutConductorSaturation.ordinaryPolarizableSpectralWeightValue ∧
      ¬ordinaryPolarizabilityWithoutConductorSaturation.conductingSpectralWeightValue = 1 := by
  norm_num [ordinaryPolarizabilityWithoutConductorSaturation,
    physicalOriginalConductorSpectralSaturationReadout]

theorem saturated_conductor_spectral_weight_does_not_leave_positive_renormalization :
    physicalOriginalConductorSpectralSaturationReadout.conductingSpectralWeightValue = 1 ∧
      ¬0 < physicalOriginalConductorSpectralSaturationReadout.conductingRenormalizationValue := by
  norm_num [physicalOriginalConductorSpectralSaturationReadout]

theorem ordinary_positive_renormalization_does_not_extend_to_the_conductor :
    0 < physicalOriginalConductorSpectralSaturationReadout.ordinaryRenormalizationValue ∧
      ¬0 < physicalOriginalConductorSpectralSaturationReadout.conductingRenormalizationValue := by
  norm_num [physicalOriginalConductorSpectralSaturationReadout]

noncomputable def conductorSaturationWithoutSurfaceChargeRelocation :
    OriginalSpectralRenormalizationReadout :=
  { physicalOriginalConductorSpectralSaturationReadout with
      surfaceChargeValue := 0 }

theorem spectral_saturation_does_not_supply_surface_charge_relocation :
    conductorSaturationWithoutSurfaceChargeRelocation.conductingSpectralWeightValue = 1 ∧
      ¬conductorSaturationWithoutSurfaceChargeRelocation.HasOriginalSurfaceChargeAndSeparateParticleConservation := by
  norm_num [HasOriginalSurfaceChargeAndSeparateParticleConservation,
    conductorSaturationWithoutSurfaceChargeRelocation,
    physicalOriginalConductorSpectralSaturationReadout]

theorem surface_charge_is_not_a_localized_dressed_charge :
    0 < physicalOriginalConductorSpectralSaturationReadout.surfaceChargeValue ∧
      ¬0 < physicalOriginalConductorSpectralSaturationReadout.localizedDressedChargeValue := by
  norm_num [physicalOriginalConductorSpectralSaturationReadout]

theorem loss_of_localized_charge_does_not_destroy_particle_conservation :
    physicalOriginalConductorSpectralSaturationReadout.localizedDressedChargeValue = 0 ∧
      ¬physicalOriginalConductorSpectralSaturationReadout.particleNumberAfterValue ≠
          physicalOriginalConductorSpectralSaturationReadout.particleNumberBeforeValue := by
  norm_num [physicalOriginalConductorSpectralSaturationReadout]

theorem conserved_particles_do_not_keep_the_bare_charge_localized :
    physicalOriginalConductorSpectralSaturationReadout.particleNumberAfterValue =
        physicalOriginalConductorSpectralSaturationReadout.particleNumberBeforeValue ∧
      ¬physicalOriginalConductorSpectralSaturationReadout.localizedDressedChargeValue =
          physicalOriginalConductorSpectralSaturationReadout.bareChargeValue := by
  norm_num [physicalOriginalConductorSpectralSaturationReadout]

theorem the_zero_momentum_polarizability_pole_is_not_a_pole_at_every_momentum :
    0 < physicalOriginalConductorSpectralSaturationReadout.zeroMomentumPolarizabilityPoleResidueValue ∧
      ¬0 < physicalOriginalConductorSpectralSaturationReadout.nonzeroMomentumPolarizabilityPoleResidueValue := by
  norm_num [physicalOriginalConductorSpectralSaturationReadout]

theorem the_normal_plasma_is_not_the_superconducting_matter_system :
    physicalOriginalNormalSuperconductingAndGravitationalReadout.normalConductorIdentifierValue =
        1 ∧
      ¬physicalOriginalNormalSuperconductingAndGravitationalReadout.normalConductorIdentifierValue =
          physicalOriginalNormalSuperconductingAndGravitationalReadout.superconductorIdentifierValue := by
  norm_num [physicalOriginalNormalSuperconductingAndGravitationalReadout]

theorem gapless_normal_matter_does_not_imply_gapless_superconducting_matter :
    physicalOriginalNormalSuperconductingAndGravitationalReadout.normalMatterGapSquaredValue =
        0 ∧
      ¬physicalOriginalNormalSuperconductingAndGravitationalReadout.superconductingMatterGapSquaredValue =
        0 := by
  norm_num [physicalOriginalNormalSuperconductingAndGravitationalReadout]

theorem the_superconducting_matter_gap_does_not_gap_the_normal_plasma :
    0 < physicalOriginalNormalSuperconductingAndGravitationalReadout.superconductingMatterGapSquaredValue ∧
      ¬0 < physicalOriginalNormalSuperconductingAndGravitationalReadout.normalMatterGapSquaredValue := by
  norm_num [physicalOriginalNormalSuperconductingAndGravitationalReadout]

theorem the_uncoupled_goldstone_zero_mode_is_not_a_final_zero_mass_mode :
    physicalOriginalNormalSuperconductingAndGravitationalReadout.uncoupledGoldstoneGapSquaredValue =
        0 ∧
      ¬physicalOriginalNormalSuperconductingAndGravitationalReadout.convertedGoldstoneGapSquaredOverPiValue =
        0 := by
  norm_num [physicalOriginalNormalSuperconductingAndGravitationalReadout]

theorem noninvariant_matter_representation_does_not_break_observable_gauge_symmetry :
    0 < physicalOriginalNormalSuperconductingAndGravitationalReadout.representationNoninvarianceCountValue ∧
      ¬0 < physicalOriginalNormalSuperconductingAndGravitationalReadout.observableGaugeViolationCountValue := by
  norm_num [physicalOriginalNormalSuperconductingAndGravitationalReadout]

theorem a_positive_gravitational_frequency_scale_does_not_make_the_mode_stable :
    0 < physicalOriginalNormalSuperconductingAndGravitationalReadout.gravitationalPlasmaFrequencySquaredOverPiValue ∧
      ¬0 < physicalOriginalNormalSuperconductingAndGravitationalReadout.gravitationalSignedModeFrequencySquaredOverPiValue := by
  norm_num [physicalOriginalNormalSuperconductingAndGravitationalReadout]

theorem five_phonon_graviton_components_do_not_supply_a_stable_massive_tensor :
    physicalOriginalNormalSuperconductingAndGravitationalReadout.massiveTensorPolarizationCountValue =
        5 ∧
      ¬0 < physicalOriginalNormalSuperconductingAndGravitationalReadout.gravitationalSignedModeFrequencySquaredOverPiValue := by
  norm_num [physicalOriginalNormalSuperconductingAndGravitationalReadout]

noncomputable def normalGaugeGapWithoutSuperconductingMatterGap :
    OriginalSpectrumComparisonReadout :=
  { physicalOriginalNormalSuperconductingAndGravitationalReadout with
      superconductingMatterGapSquaredValue := 0 }

theorem a_normal_plasma_gauge_gap_does_not_supply_the_superconducting_matter_gap :
    0 < normalGaugeGapWithoutSuperconductingMatterGap.normalGaugeGapSquaredOverPiValue ∧
      ¬normalGaugeGapWithoutSuperconductingMatterGap.HasOriginalGaplessNormalMatterAndGappedSuperconductor := by
  norm_num [HasOriginalGaplessNormalMatterAndGappedSuperconductor,
    normalGaugeGapWithoutSuperconductingMatterGap,
    physicalOriginalNormalSuperconductingAndGravitationalReadout]

noncomputable def conductorResponseWithoutSuperconductingGoldstone :
    OriginalSpectrumComparisonReadout :=
  { physicalOriginalNormalSuperconductingAndGravitationalReadout with
      uncoupledGoldstoneGapSquaredValue := 1 }

theorem conductor_response_does_not_supply_superconducting_goldstone_conversion :
    physicalOriginalNormalConductorReadout.responseCoefficientValue = 4 ∧
      ¬conductorResponseWithoutSuperconductingGoldstone.HasOriginalGoldstoneConversionWithoutPhysicalGaugeViolation := by
  norm_num [HasOriginalGoldstoneConversionWithoutPhysicalGaugeViolation,
    conductorResponseWithoutSuperconductingGoldstone,
    physicalOriginalNormalConductorReadout,
    physicalOriginalNormalSuperconductingAndGravitationalReadout]

theorem an_unfinished_nonabelian_program_does_not_construct_baryon_gauge_conservation :
    physicalOriginalNormalSuperconductingAndGravitationalReadout.establishedNonAbelianModelCountValue =
        0 ∧
      ¬0 < physicalOriginalNormalSuperconductingAndGravitationalReadout.establishedBaryonGaugeConservationModelCountValue := by
  norm_num [physicalOriginalNormalSuperconductingAndGravitationalReadout]

end Countermodels

end PlasmonFramework

end PhysicsLogic.Papers.Anderson1963
