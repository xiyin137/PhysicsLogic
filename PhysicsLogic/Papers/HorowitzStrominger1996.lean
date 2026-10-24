import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PhysicsLogic.Framework.BlackHoleMicrostateEntropy

/-!
# Formal Logic of Horowitz and Strominger 1996

This module parses *Counting States of Near-Extremal Black Holes*. It
separates the black-string entropy calculation, the low-density D-brane
state count, the leading same-sector entropy comparison, and the paper's
qualified discussion of coupling and perturbative unitarity.

The black-string solution, thermodynamic expansion, two-dimensional
state-counting formula, and weak/strong comparison are explicit hypotheses.
In particular, the non-BPS comparison control is not protected transport:
the leading match is established first, and a separate route then records
the author's no-transition expectation and the agreement's evidential role.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.HorowitzStrominger1996

open PhysicsLogic.Framework

structure ChargeSector where
  dStringCharge : Nat
  dFivebraneCharge : Nat
  longitudinalMomentumQuantum : Nat
  leftMovingMomentum : Nat
  rightMovingMomentum : Nat
  circleLength : Real
  excitationEnergy : Real
  admMomentum : Real
  excitationEnergyDensity : Real
  momentumDensity : Real

inductive MacroscopicDescription where
  | sixDimensionalBlackString
deriving DecidableEq, Repr

inductive MicroscopicDescription where
  | dStringFivebraneEffectiveString
deriving DecidableEq, Repr

inductive CouplingRegime where
  | strongBlackString
  | weakDbrane
deriving DecidableEq, Repr

inductive Theory where
  | typeIIBOnT4OrK3
deriving DecidableEq, Repr

inductive World where
  | selectedNearExtremalSector
deriving DecidableEq, Repr

/-- The low-density left/right-moving black-string state-counting route. -/
inductive HorowitzStromingerMicrostateEntropyDerivation where
  | chiralEffectiveStringThermodynamicCount

def ChargeSector.PositiveCharges (sector : ChargeSector) : Prop :=
  sector.dStringCharge ≠ 0 ∧ sector.dFivebraneCharge ≠ 0

def ChargeSector.AdmissibleDensityCoordinates
    (sector : ChargeSector) : Prop :=
  0 < sector.circleLength ∧
    0 ≤ sector.excitationEnergyDensity ∧
      0 ≤ sector.momentumDensity

def ChargeSector.PositiveChiralMomenta
    (sector : ChargeSector) : Prop :=
  0 < sector.leftMovingMomentum ∧
    0 < sector.rightMovingMomentum

def ChargeSector.ChiralMomentumDifferenceMatchesQuantum
    (sector : ChargeSector) : Prop :=
  sector.leftMovingMomentum + sector.longitudinalMomentumQuantum =
    sector.rightMovingMomentum

/--
Original author TeX lines 344-349. The paper first writes
`n_R - n_L = n`, then defines

`n_R = L/(4 pi) (delta E + P)` and
`n_L = L/(4 pi) (delta E - P)`.

The earlier momentum quantization formula on TeX lines 259-265 is
`P = 2 pi n/L`. The stored density coordinates are tied to the same total
`delta E` and `P`, so "defined from excitation energy and momentum" is a
literal proposition rather than only a relation name.
-/
def ChargeSector.PrintedChiralMomentumDefinitionFormulae
    (sector : ChargeSector) : Prop :=
  sector.excitationEnergy =
      sector.excitationEnergyDensity * sector.circleLength ∧
    sector.admMomentum =
        sector.momentumDensity * sector.circleLength ∧
      sector.admMomentum =
          2 * Real.pi * (sector.longitudinalMomentumQuantum : Real) /
            sector.circleLength ∧
        (sector.rightMovingMomentum : Real) =
            sector.circleLength / (4 * Real.pi) *
              (sector.excitationEnergy + sector.admMomentum) ∧
          (sector.leftMovingMomentum : Real) =
            sector.circleLength / (4 * Real.pi) *
              (sector.excitationEnergy - sector.admMomentum)

/--
The printed `n_R` and `n_L` definitions together with quantized `P` recover
the real-valued difference `n_R - n_L = n`. This is the arithmetic step used
when the entropy is rewritten in chiral-momentum variables; the physical
identification of the readouts remains an explicit source hypothesis.
-/
theorem ChargeSector.printed_chiral_momentum_formulae_imply_real_difference
    (sector : ChargeSector)
    (circlePositive : 0 < sector.circleLength)
    (formulae : sector.PrintedChiralMomentumDefinitionFormulae) :
    (sector.rightMovingMomentum : Real) -
        (sector.leftMovingMomentum : Real) =
      (sector.longitudinalMomentumQuantum : Real) := by
  rcases formulae with
    ⟨_energyDensity, _momentumDensity, momentumQuantum, right, left⟩
  rw [right, left, momentumQuantum]
  field_simp [Real.pi_ne_zero, ne_of_gt circlePositive]
  ring

/--
Because the chiral momenta and momentum quantum are natural-number counts,
the real difference recovered from the displayed formulas also gives the
paper's exact count relation `n_L + n = n_R`.
-/
theorem ChargeSector.printed_chiral_momentum_formulae_recover_quantum_difference
    (sector : ChargeSector)
    (circlePositive : 0 < sector.circleLength)
    (formulae : sector.PrintedChiralMomentumDefinitionFormulae) :
    sector.ChiralMomentumDifferenceMatchesQuantum := by
  have realDifference :=
    sector.printed_chiral_momentum_formulae_imply_real_difference
      circlePositive formulae
  unfold ChiralMomentumDifferenceMatchesQuantum
  have realSum :
      (sector.leftMovingMomentum : Real) +
          (sector.longitudinalMomentumQuantum : Real) =
        (sector.rightMovingMomentum : Real) := by
    linarith
  exact_mod_cast realSum

def effectiveCharge (sector : ChargeSector) : Real :=
  Real.sqrt
    (2 * (sector.dStringCharge : Real) *
      (sector.dFivebraneCharge : Real))

def nearExtremalEntropyFormula (sector : ChargeSector) : Real :=
  Real.pi * effectiveCharge sector *
    (Real.sqrt (2 * (sector.leftMovingMomentum : Real)) +
      Real.sqrt (2 * (sector.rightMovingMomentum : Real)))

/-- Paper-local physical vocabulary with no proof-carrying fields. -/
structure Framework where
  selectedSector : ChargeSector
  blackStringEntropy : ChargeSector → Real
  statisticalEntropy : ChargeSector → Real
  masslessBosonSpecies : ChargeSector → Nat
  masslessFermionSpecies : ChargeSector → Nat
  effectiveCentralCharge : ChargeSector → Nat

  typeIIBCompactificationOnT4OrK3 : ChargeSector → Prop
  sixDimensionalChargedBlackStringSolution : ChargeSector → Prop
  integerChargeAndMomentumQuantization : ChargeSector → Prop
  constantScalarRepresentativeSufficesForEntropy : ChargeSector → Prop
  nearExtremalExpansionApplicable : ChargeSector → Prop
  lowDensityNearExtremalRegime : ChargeSector → Prop
  leftRightMomentaDefinedFromExcitationEnergyAndMomentum :
    ChargeSector → Prop
  alphaPrimeCorrectionsNegligible : ChargeSector → Prop
  bekensteinHawkingAreaLawApplicable : ChargeSector → Prop

  sameMassAndChargesSelected : ChargeSector → Prop
  dStringFivebraneBoundState : ChargeSector → Prop
  smallInternalCompactSpaceMakesBoundStateSixDimensionalString :
    ChargeSector → Prop
  internalFourSpaceMotionSuppliesMasslessSpecies : ChargeSector → Prop
  fivebraneChargeOneCountPerformed : ChargeSector → Prop
  otherFivebraneChargesNeedDifferentCount : ChargeSector → Prop
  otherFivebraneChargesExpectedByDuality : ChargeSector → Prop
  extremalBPSCountUsesOnlyRightMovers : ChargeSector → Prop
  nonextremalCountIncludesBothChiralities : ChargeSector → Prop
  largeLeftRightMomentaForThermodynamicCount : ChargeSector → Prop
  rightAndLeftMovingStateCountApplicable : ChargeSector → Prop
  leftRightInteractionsNegligibleAtLowDensity : ChargeSector → Prop
  largeCircleMaintainsThermodynamicLimitNearExtremality :
    ChargeSector → Prop

  weakDbraneDescriptionReliable : ChargeSector → Prop
  strongBlackStringDescriptionReliable : ChargeSector → Prop
  validityRegimesDoNotOverlap : ChargeSector → Prop
  nonBPSProtectionArgumentNotDirectlyApplicable : ChargeSector → Prop
  leadingEntropyCouplingIndependent : ChargeSector → Prop
  degreeChangingPhaseTransitionOnlyLeadingChangeObstruction :
    ChargeSector → Prop
  noDegreeChangingPhaseTransitionExpected : ChargeSector → Prop
  entropyAgreementEvidenceAgainstPhaseTransition : ChargeSector → Prop
  leadingNearExtremalAgreement : ChargeSector → Real → Real → Prop
  beyondLeadingComparisonRequiresStrongCouplingControl :
    ChargeSector → Prop

  perturbativeDbraneScatteringUnitary : ChargeSector → Prop
  perturbativeHawkingProcessDescriptionUnitary : ChargeSector → Prop
  nonperturbativeInformationLossNotResolved : ChargeSector → Prop

namespace Framework

variable (framework : Framework)

def MacroscopicBlackStringSetupAt (sector : ChargeSector) : Prop :=
  sector.PositiveCharges ∧
    sector.AdmissibleDensityCoordinates ∧
      sector.PrintedChiralMomentumDefinitionFormulae ∧
        sector.ChiralMomentumDifferenceMatchesQuantum ∧
          framework.lowDensityNearExtremalRegime sector ∧
            framework.leftRightMomentaDefinedFromExcitationEnergyAndMomentum
              sector ∧
              framework.typeIIBCompactificationOnT4OrK3 sector ∧
                framework.sixDimensionalChargedBlackStringSolution sector ∧
                  framework.integerChargeAndMomentumQuantization sector ∧
                    framework.constantScalarRepresentativeSufficesForEntropy
                      sector ∧
                      framework.nearExtremalExpansionApplicable sector ∧
                        framework.alphaPrimeCorrectionsNegligible sector ∧
                          framework.bekensteinHawkingAreaLawApplicable
                            sector ∧
                            framework.strongBlackStringDescriptionReliable
                              sector

def MacroscopicEntropyCalculationAt (sector : ChargeSector) : Prop :=
  framework.MacroscopicBlackStringSetupAt sector →
    framework.blackStringEntropy sector =
      nearExtremalEntropyFormula sector

def MacroscopicEntropyRouteApplicableAt (sector : ChargeSector) : Prop :=
  framework.MacroscopicBlackStringSetupAt sector ∧
    framework.MacroscopicEntropyCalculationAt sector

def EstablishedMacroscopicEntropyAt (sector : ChargeSector) : Prop :=
  framework.MacroscopicEntropyRouteApplicableAt sector ∧
    framework.blackStringEntropy sector =
      nearExtremalEntropyFormula sector

theorem black_string_inputs_establish_macroscopic_entropy
    {sector : ChargeSector}
    (route : framework.MacroscopicEntropyRouteApplicableAt sector) :
    framework.EstablishedMacroscopicEntropyAt sector :=
  ⟨route, route.2 route.1⟩

theorem established_macroscopic_entropy_retains_printed_chiral_momentum_formulae
    {sector : ChargeSector}
    (result : framework.EstablishedMacroscopicEntropyAt sector) :
    sector.PrintedChiralMomentumDefinitionFormulae := by
  rcases result with ⟨⟨setup, _calculation⟩, _entropy⟩
  exact setup.2.2.1

def MicroscopicCountingSetupAt (sector : ChargeSector) : Prop :=
  sector.PositiveCharges ∧
    sector.dFivebraneCharge = 1 ∧
    sector.AdmissibleDensityCoordinates ∧
      sector.PrintedChiralMomentumDefinitionFormulae ∧
        sector.PositiveChiralMomenta ∧
          sector.ChiralMomentumDifferenceMatchesQuantum ∧
            framework.lowDensityNearExtremalRegime sector ∧
              framework.leftRightMomentaDefinedFromExcitationEnergyAndMomentum
                sector ∧
                framework.typeIIBCompactificationOnT4OrK3 sector ∧
                  framework.sameMassAndChargesSelected sector ∧
                    framework.dStringFivebraneBoundState sector ∧
                      framework.smallInternalCompactSpaceMakesBoundStateSixDimensionalString
                        sector ∧
                        framework.internalFourSpaceMotionSuppliesMasslessSpecies
                          sector ∧
                          framework.fivebraneChargeOneCountPerformed sector ∧
                            framework.extremalBPSCountUsesOnlyRightMovers
                              sector ∧
                              framework.nonextremalCountIncludesBothChiralities
                                sector ∧
                                framework.largeLeftRightMomentaForThermodynamicCount
                                  sector ∧
                                  framework.rightAndLeftMovingStateCountApplicable
                                    sector ∧
                                    framework.leftRightInteractionsNegligibleAtLowDensity
                                      sector ∧
                                      framework.largeCircleMaintainsThermodynamicLimitNearExtremality
                                        sector ∧
                                        framework.weakDbraneDescriptionReliable
                                          sector

def MicroscopicSpeciesCalculationAt (sector : ChargeSector) : Prop :=
  framework.MicroscopicCountingSetupAt sector →
    framework.masslessBosonSpecies sector =
        4 * sector.dStringCharge ∧
      framework.masslessFermionSpecies sector =
          4 * sector.dStringCharge ∧
        framework.effectiveCentralCharge sector =
          6 * sector.dStringCharge

theorem microscopic_counting_setup_retains_printed_chiral_momentum_formulae
    {sector : ChargeSector}
    (setup : framework.MicroscopicCountingSetupAt sector) :
    sector.PrintedChiralMomentumDefinitionFormulae :=
  setup.2.2.2.1

def MicroscopicEntropyCalculationAt (sector : ChargeSector) : Prop :=
  framework.MicroscopicCountingSetupAt sector →
    framework.effectiveCentralCharge sector =
        6 * sector.dStringCharge →
      framework.statisticalEntropy sector =
        nearExtremalEntropyFormula sector

def MicroscopicEntropyRouteApplicableAt (sector : ChargeSector) : Prop :=
  framework.MicroscopicCountingSetupAt sector ∧
    framework.MicroscopicSpeciesCalculationAt sector ∧
      framework.MicroscopicEntropyCalculationAt sector

def EstablishedMicroscopicEntropyAt (sector : ChargeSector) : Prop :=
  framework.MicroscopicEntropyRouteApplicableAt sector ∧
    framework.masslessBosonSpecies sector =
        4 * sector.dStringCharge ∧
      framework.masslessFermionSpecies sector =
          4 * sector.dStringCharge ∧
        framework.effectiveCentralCharge sector =
            6 * sector.dStringCharge ∧
          framework.statisticalEntropy sector =
            nearExtremalEntropyFormula sector

theorem dbrane_counting_inputs_establish_microscopic_entropy
    {sector : ChargeSector}
    (route : framework.MicroscopicEntropyRouteApplicableAt sector) :
    framework.EstablishedMicroscopicEntropyAt sector := by
  have species := route.2.1 route.1
  have entropy := route.2.2 route.1 species.2.2
  exact ⟨route, species.1, species.2.1, species.2.2, entropy⟩

/--
The paper's control for comparing two nonoverlapping descriptions. The later
transition obstruction, no-transition expectation, and claim that agreement
is evidence are deliberately absent here, so they cannot become premises of
the agreement they interpret.
-/
def WeakStrongComparisonControlAt (sector : ChargeSector) : Prop :=
  framework.validityRegimesDoNotOverlap sector ∧
    framework.nonBPSProtectionArgumentNotDirectlyApplicable sector ∧
      framework.leadingEntropyCouplingIndependent sector

def LeadingEntropyAgreementCalculationAt
    (sector : ChargeSector) : Prop :=
  framework.EstablishedMacroscopicEntropyAt sector →
    framework.EstablishedMicroscopicEntropyAt sector →
      framework.sameMassAndChargesSelected sector →
        framework.WeakStrongComparisonControlAt sector →
          framework.leadingNearExtremalAgreement sector
            (framework.blackStringEntropy sector)
            (framework.statisticalEntropy sector)

def EntropyMatchRouteApplicableAt (sector : ChargeSector) : Prop :=
  framework.EstablishedMacroscopicEntropyAt sector ∧
    framework.EstablishedMicroscopicEntropyAt sector ∧
      framework.sameMassAndChargesSelected sector ∧
        framework.WeakStrongComparisonControlAt sector ∧
          framework.LeadingEntropyAgreementCalculationAt sector

def EstablishedLeadingNearExtremalEntropyMatchAt
    (sector : ChargeSector) : Prop :=
  framework.EntropyMatchRouteApplicableAt sector ∧
    framework.leadingNearExtremalAgreement sector
      (framework.blackStringEntropy sector)
      (framework.statisticalEntropy sector)

theorem same_sector_calculations_establish_leading_entropy_match
    {sector : ChargeSector}
    (route : framework.EntropyMatchRouteApplicableAt sector) :
    framework.EstablishedLeadingNearExtremalEntropyMatchAt sector :=
  ⟨route, route.2.2.2.2 route.1 route.2.1 route.2.2.1 route.2.2.2.1⟩

/--
The discussion's evidential step consumes an already established match and
the stated degree-changing-transition obstruction. It does not turn
agreement into a proof that no transition occurs.
-/
def EntropyAgreementEvidenceCalculationAt
    (sector : ChargeSector) : Prop :=
  framework.EstablishedLeadingNearExtremalEntropyMatchAt sector →
    framework.degreeChangingPhaseTransitionOnlyLeadingChangeObstruction
      sector →
      framework.entropyAgreementEvidenceAgainstPhaseTransition sector

def PhaseTransitionAssessmentRouteApplicableAt
    (sector : ChargeSector) : Prop :=
  framework.EstablishedLeadingNearExtremalEntropyMatchAt sector ∧
    framework.degreeChangingPhaseTransitionOnlyLeadingChangeObstruction
      sector ∧
      framework.noDegreeChangingPhaseTransitionExpected sector ∧
        framework.EntropyAgreementEvidenceCalculationAt sector

def EstablishedPhaseTransitionAssessmentAt
    (sector : ChargeSector) : Prop :=
  framework.PhaseTransitionAssessmentRouteApplicableAt sector ∧
    framework.entropyAgreementEvidenceAgainstPhaseTransition sector

theorem leading_match_supplies_phase_transition_evidence
    {sector : ChargeSector}
    (route : framework.PhaseTransitionAssessmentRouteApplicableAt sector) :
    framework.EstablishedPhaseTransitionAssessmentAt sector :=
  ⟨route, route.2.2.2 route.1 route.2.1⟩

def PerturbativeUnitarityRouteApplicableAt
    (sector : ChargeSector) : Prop :=
  framework.EstablishedLeadingNearExtremalEntropyMatchAt sector ∧
    framework.perturbativeDbraneScatteringUnitary sector ∧
      (framework.perturbativeDbraneScatteringUnitary sector →
        framework.perturbativeHawkingProcessDescriptionUnitary sector)

def EstablishedPerturbativeUnitarityAt (sector : ChargeSector) : Prop :=
  framework.PerturbativeUnitarityRouteApplicableAt sector ∧
    framework.perturbativeHawkingProcessDescriptionUnitary sector

theorem dbrane_scattering_establishes_perturbative_unitarity
    {sector : ChargeSector}
    (route : framework.PerturbativeUnitarityRouteApplicableAt sector) :
    framework.EstablishedPerturbativeUnitarityAt sector :=
  ⟨route, route.2.2 route.2.1⟩

def ScopeQualificationsAt (sector : ChargeSector) : Prop :=
  framework.otherFivebraneChargesNeedDifferentCount sector ∧
    framework.otherFivebraneChargesExpectedByDuality sector ∧
      framework.beyondLeadingComparisonRequiresStrongCouplingControl
        sector ∧
        framework.nonperturbativeInformationLossNotResolved sector

def CompleteScopedResultAt (sector : ChargeSector) : Prop :=
  framework.EstablishedLeadingNearExtremalEntropyMatchAt sector ∧
    framework.EstablishedPhaseTransitionAssessmentAt sector ∧
      framework.EstablishedPerturbativeUnitarityAt sector ∧
        framework.ScopeQualificationsAt sector

theorem complete_argument_retains_epistemic_scope
    {sector : ChargeSector}
    (entropyMatch :
      framework.EstablishedLeadingNearExtremalEntropyMatchAt sector)
    (phaseTransition :
      framework.EstablishedPhaseTransitionAssessmentAt sector)
    (unitarity : framework.EstablishedPerturbativeUnitarityAt sector)
    (scope : framework.ScopeQualificationsAt sector) :
    framework.CompleteScopedResultAt sector :=
  ⟨entropyMatch, phaseTransition, unitarity, scope⟩

/--
The source-native input boundary for the leading near-extremal comparison.
It retains the low-density black-string setup, the weak D-string/fivebrane
counting setup, and their common mass-and-charge sector. Both entropy values,
weak/strong comparison control, and leading agreement remain outputs.
-/
def SelectedNearExtremalBlackStringEntropyComparisonSetupAt
    (sector : ChargeSector) : Prop :=
  framework.MacroscopicBlackStringSetupAt sector ∧
    framework.MicroscopicCountingSetupAt sector ∧
      framework.sameMassAndChargesSelected sector

def microstateEntropyContext (sector : ChargeSector) :
    BlackHoleMicrostateEntropyContext
      MacroscopicDescription MicroscopicDescription ChargeSector Real
        CouplingRegime where
  selectedMacroscopicDescription := .sixDimensionalBlackString
  selectedMicroscopicDescription := .dStringFivebraneEffectiveString
  selectedSector := sector
  selectedMacroscopicRegime := .strongBlackString
  selectedMicroscopicRegime := .weakDbrane
  selectedMacroscopicEntropy := nearExtremalEntropyFormula sector
  selectedMicroscopicEntropy := nearExtremalEntropyFormula sector
  macroscopicValidity :=
    { validAt := fun description regime =>
        description = .sixDimensionalBlackString ∧
          regime = .strongBlackString ∧
            framework.MacroscopicBlackStringSetupAt sector }
  microscopicValidity :=
    { validAt := fun description regime =>
        description = .dStringFivebraneEffectiveString ∧
          regime = .weakDbrane ∧
            framework.MicroscopicCountingSetupAt sector }
  macroscopicDescriptionRepresentsSector := fun description sector regime =>
    description = .sixDimensionalBlackString ∧
      regime = .strongBlackString ∧
        framework.sameMassAndChargesSelected sector
  microscopicDescriptionRepresentsSector := fun description sector regime =>
    description = .dStringFivebraneEffectiveString ∧
      regime = .weakDbrane ∧
        framework.sameMassAndChargesSelected sector
  descriptionsRepresentSameConservedSector :=
    fun macroscopicDescription microscopicDescription sector =>
    macroscopicDescription = .sixDimensionalBlackString ∧
      microscopicDescription = .dStringFivebraneEffectiveString ∧
        framework.sameMassAndChargesSelected sector
  macroscopicEntropyCalculated := fun description sector regime value =>
    description = .sixDimensionalBlackString ∧
      regime = .strongBlackString ∧
        framework.blackStringEntropy sector = value
  microscopicEntropyCalculated := fun description sector regime value =>
    description = .dStringFivebraneEffectiveString ∧
      regime = .weakDbrane ∧
        framework.statisticalEntropy sector = value
  comparisonControlled :=
    fun macroscopicDescription microscopicDescription sector
        macroscopicRegime microscopicRegime =>
    macroscopicDescription = .sixDimensionalBlackString ∧
      microscopicDescription = .dStringFivebraneEffectiveString ∧
        macroscopicRegime = .strongBlackString ∧
          microscopicRegime = .weakDbrane ∧
            framework.WeakStrongComparisonControlAt sector
  entropyAgreementCalculated := fun sector macroEntropy microEntropy =>
    framework.leadingNearExtremalAgreement
      sector macroEntropy microEntropy

def sharedMicrostateEntropyModel
    (sector : ChargeSector) :
    BlackHoleMicrostateEntropyModel
      MacroscopicDescription MicroscopicDescription ChargeSector Real
        CouplingRegime :=
  (framework.microstateEntropyContext sector).selectedModel

theorem microstate_entropy_model_retains_paper_semantics
    (sector : ChargeSector) :
    (framework.microstateEntropyContext sector)
      |>.SelectedBlackHoleMicrostateEntropySemanticsAt
        (framework.sharedMicrostateEntropyModel sector) :=
  rfl

theorem paper_setup_makes_shared_selected_entropy_comparison_setup
    {sector : ChargeSector}
    (setup :
      framework.SelectedNearExtremalBlackStringEntropyComparisonSetupAt
        sector) :
    (framework.microstateEntropyContext sector)
      |>.SelectedEntropyComparisonSetupAt
        (framework.sharedMicrostateEntropyModel sector) := by
  rcases setup with ⟨macroscopicSetup, microscopicSetup, sameSector⟩
  exact
    ⟨framework.microstate_entropy_model_retains_paper_semantics sector,
      ⟨⟨rfl, rfl, macroscopicSetup⟩,
        ⟨rfl, rfl, microscopicSetup⟩,
        ⟨rfl, rfl, sameSector⟩,
        ⟨rfl, rfl, sameSector⟩,
        ⟨rfl, rfl, sameSector⟩⟩⟩

theorem established_shared_match_exposes_selected_source_setup
    {sector : ChargeSector}
    (established :
      (framework.microstateEntropyContext sector)
        |>.EstablishedBlackHoleMicrostateEntropyMatchAt
          (framework.sharedMicrostateEntropyModel sector)) :
    framework.SelectedNearExtremalBlackStringEntropyComparisonSetupAt
      sector := by
  have setup :=
    (framework.microstateEntropyContext sector)
      |>.established_match_exposes_setup established
  exact ⟨setup.1.2.2, setup.2.1.2.2, setup.2.2.1.2.2⟩

/-!
The source relation retains the near-extremal black-string calculation, the
fivebrane-charge-one massless-species and chiral thermodynamic count, and the
qualified leading weak/strong comparison. It contains no established entropy,
phase-transition assessment, or shared match.
-/
def horowitzStromingerMicrostateEntropyDerivationObtains
    (sector : ChargeSector) :
    HorowitzStromingerMicrostateEntropyDerivation -> Prop
  | .chiralEffectiveStringThermodynamicCount =>
      framework.MacroscopicEntropyRouteApplicableAt sector ∧
        framework.MicroscopicEntropyRouteApplicableAt sector ∧
          framework.sameMassAndChargesSelected sector ∧
            framework.WeakStrongComparisonControlAt sector ∧
              framework.LeadingEntropyAgreementCalculationAt sector

theorem paper_inputs_make_shared_microstate_entropy_route_applicable
    {sector : ChargeSector}
    (macroscopic : framework.EstablishedMacroscopicEntropyAt sector)
    (microscopic : framework.EstablishedMicroscopicEntropyAt sector)
    (sameSector : framework.sameMassAndChargesSelected sector)
    (comparison : framework.WeakStrongComparisonControlAt sector)
    (agreement :
      framework.leadingNearExtremalAgreement sector
        (framework.blackStringEntropy sector)
        (framework.statisticalEntropy sector)) :
    (framework.microstateEntropyContext sector)
      |>.BlackHoleMicrostateEntropyRouteApplicableAt
        (framework.sharedMicrostateEntropyModel sector) := by
  have sourceSetup :
      framework.SelectedNearExtremalBlackStringEntropyComparisonSetupAt
        sector :=
    ⟨macroscopic.1.1, microscopic.1.1, sameSector⟩
  have sharedSetup :=
    framework.paper_setup_makes_shared_selected_entropy_comparison_setup
      sourceSetup
  apply
    (framework.microstateEntropyContext sector)
      |>.inputs_make_microstate_entropy_route_applicable
  · exact
      sharedSetup.1
  · exact
      sharedSetup.2
  · intro _
    exact ⟨rfl, rfl, macroscopic.2⟩
  · intro _
    exact ⟨rfl, rfl, microscopic.2.2.2.2⟩
  · intro _ _ _
    exact ⟨rfl, rfl, rfl, rfl, comparison⟩
  · intro _ _ _ _
    simpa [microstateEntropyContext, macroscopic.2,
      microscopic.2.2.2.2] using agreement

/--
The v1 pp. 6-8 thermodynamic state count and qualified weak/strong comparison
directly derive the leading near-extremal entropy agreement without treating
the paper's no-phase-transition expectation as a premise.
-/
theorem paper_inputs_realize_microstate_entropy_derivational_reduction
    {sector : ChargeSector}
    (macroscopic : framework.EstablishedMacroscopicEntropyAt sector)
    (microscopic : framework.EstablishedMicroscopicEntropyAt sector)
    (sameSector : framework.sameMassAndChargesSelected sector)
    (comparison : framework.WeakStrongComparisonControlAt sector)
    (agreement :
      framework.leadingNearExtremalAgreement sector
        (framework.blackStringEntropy sector)
        (framework.statisticalEntropy sector)) :
    (framework.sharedMicrostateEntropyModel sector)
      |>.DirectMicrostateEntropyDerivationalReductionAt :=
  (framework.microstateEntropyContext sector)
    |>.applicable_route_realizes_microstate_entropy_derivational_reduction
      (framework.paper_inputs_make_shared_microstate_entropy_route_applicable
        macroscopic microscopic sameSector comparison agreement)

/-!
The v1 pp. 6-8 thermodynamic state count and qualified weak/strong comparison
structurally explain the selected leading near-extremal entropy agreement
directly from the raw route, without consuming an endpoint or reduction.
-/
theorem paper_inputs_realize_structural_microstate_entropy_explanation
    {sector : ChargeSector}
    (macroscopic : framework.EstablishedMacroscopicEntropyAt sector)
    (microscopic : framework.EstablishedMicroscopicEntropyAt sector)
    (sameSector : framework.sameMassAndChargesSelected sector)
    (comparison : framework.WeakStrongComparisonControlAt sector)
    (agreement :
      framework.leadingNearExtremalAgreement sector
        (framework.blackStringEntropy sector)
        (framework.statisticalEntropy sector)) :
    (framework.microstateEntropyContext sector)
      |>.DirectStructuralBlackHoleMicrostateEntropyExplanationAt
        (framework.sharedMicrostateEntropyModel sector) :=
  (framework.microstateEntropyContext sector)
    |>.applicable_route_realizes_structural_black_hole_microstate_entropy_explanation
      (framework.paper_inputs_make_shared_microstate_entropy_route_applicable
        macroscopic microscopic sameSector comparison agreement)

/-!
Original v1 pp. 4-7: the near-extremal black-string expansion and the
fivebrane-charge-one left/right-moving effective-string thermodynamic count
realize the source-sensitive reduction from raw calculations.
-/
theorem
    paper_inputs_realize_source_microstate_entropy_derivational_reduction
    {sector : ChargeSector}
    (macroscopicRoute :
      framework.MacroscopicEntropyRouteApplicableAt sector)
    (microscopicRoute :
      framework.MicroscopicEntropyRouteApplicableAt sector)
    (sameSector : framework.sameMassAndChargesSelected sector)
    (comparison : framework.WeakStrongComparisonControlAt sector)
    (agreementCalculation :
      framework.LeadingEntropyAgreementCalculationAt sector) :
    (framework.sharedMicrostateEntropyModel sector)
      |>.DirectSourceMicrostateEntropyDerivationalReductionAt
        .chiralEffectiveStringThermodynamicCount
        (framework.horowitzStromingerMicrostateEntropyDerivationObtains sector) := by
  have macroscopic :=
    framework.black_string_inputs_establish_macroscopic_entropy
      macroscopicRoute
  have microscopic :=
    framework.dbrane_counting_inputs_establish_microscopic_entropy
      microscopicRoute
  have agreement :=
    agreementCalculation macroscopic microscopic sameSector comparison
  have route :=
    framework.paper_inputs_make_shared_microstate_entropy_route_applicable
      macroscopic microscopic sameSector comparison agreement
  exact
    (framework.microstateEntropyContext sector)
      |>.source_derivation_and_applicable_route_realize_source_microstate_entropy_derivational_reduction
        (framework.sharedMicrostateEntropyModel sector)
        .chiralEffectiveStringThermodynamicCount
        (framework.horowitzStromingerMicrostateEntropyDerivationObtains sector)
        ⟨macroscopicRoute, microscopicRoute, sameSector, comparison,
          agreementCalculation⟩
        route

/-!
Original v1 pp. 4-7: the near-extremal black-string expansion and
fivebrane-charge-one chiral effective-string thermodynamic count
source-sensitively explain the scoped agreement from their raw calculations.
-/
theorem
    paper_inputs_realize_source_structural_microstate_entropy_explanation
    {sector : ChargeSector}
    (macroscopicRoute :
      framework.MacroscopicEntropyRouteApplicableAt sector)
    (microscopicRoute :
      framework.MicroscopicEntropyRouteApplicableAt sector)
    (sameSector : framework.sameMassAndChargesSelected sector)
    (comparison : framework.WeakStrongComparisonControlAt sector)
    (agreementCalculation :
      framework.LeadingEntropyAgreementCalculationAt sector) :
    (framework.microstateEntropyContext sector)
      |>.DirectSourceStructuralBlackHoleMicrostateEntropyExplanationAt
        (framework.sharedMicrostateEntropyModel sector)
        .chiralEffectiveStringThermodynamicCount
        (framework.horowitzStromingerMicrostateEntropyDerivationObtains sector) := by
  have macroscopic :=
    framework.black_string_inputs_establish_macroscopic_entropy
      macroscopicRoute
  have microscopic :=
    framework.dbrane_counting_inputs_establish_microscopic_entropy
      microscopicRoute
  have agreement :=
    agreementCalculation macroscopic microscopic sameSector comparison
  have route :=
    framework.paper_inputs_make_shared_microstate_entropy_route_applicable
      macroscopic microscopic sameSector comparison agreement
  exact
    (framework.microstateEntropyContext sector)
      |>.source_derivation_and_applicable_route_realize_source_structural_black_hole_microstate_entropy_explanation
        (framework.sharedMicrostateEntropyModel sector)
        .chiralEffectiveStringThermodynamicCount
        (framework.horowitzStromingerMicrostateEntropyDerivationObtains sector)
        ⟨macroscopicRoute, microscopicRoute, sameSector, comparison,
          agreementCalculation⟩
        route

theorem paper_inputs_realize_shared_microstate_entropy_match
    {sector : ChargeSector}
    (macroscopic : framework.EstablishedMacroscopicEntropyAt sector)
    (microscopic : framework.EstablishedMicroscopicEntropyAt sector)
    (sameSector : framework.sameMassAndChargesSelected sector)
    (comparison : framework.WeakStrongComparisonControlAt sector)
    (agreement :
      framework.leadingNearExtremalAgreement sector
        (framework.blackStringEntropy sector)
        (framework.statisticalEntropy sector)) :
    (framework.microstateEntropyContext sector)
      |>.EstablishedBlackHoleMicrostateEntropyMatchAt
        (framework.sharedMicrostateEntropyModel sector) :=
  (framework.microstateEntropyContext sector)
    |>.applicable_route_establishes_microstate_entropy_match
      (framework.paper_inputs_make_shared_microstate_entropy_route_applicable
        macroscopic microscopic sameSector comparison agreement)

/-
Source: original v1 PDF pp. 6-8. The thermodynamic-limit state count agrees
at leading near-extremal order, while the weak/strong comparison retains the
paper's explicit no-phase-transition expectation and evidential status.
-/
theorem paper_inputs_exhibit_nonvacuous_shared_microstate_entropy_match
    {sector : ChargeSector}
    (macroscopic : framework.EstablishedMacroscopicEntropyAt sector)
    (microscopic : framework.EstablishedMicroscopicEntropyAt sector)
    (sameSector : framework.sameMassAndChargesSelected sector)
    (comparison : framework.WeakStrongComparisonControlAt sector)
    (agreement :
      framework.leadingNearExtremalAgreement sector
        (framework.blackStringEntropy sector)
        (framework.statisticalEntropy sector)) :
    (framework.sharedMicrostateEntropyModel sector)
      |>.NonvacuousBlackHoleMicrostateEntropyMatchAt := by
  exact
    (framework.microstateEntropyContext sector)
      |>.established_match_exhibits_nonvacuous_microstate_entropy_match
        (paper_inputs_realize_shared_microstate_entropy_match
          framework macroscopic microscopic sameSector comparison agreement)

def microstateEntropyInterpretation (sector : ChargeSector) :
    BlackHoleMicrostateEntropyInterpretation
      Theory World MacroscopicDescription MicroscopicDescription
        ChargeSector Real CouplingRegime where
  theoryUsesEntropyModel := fun theory model =>
    theory = .typeIIBOnT4OrK3 ∧
      model = framework.sharedMicrostateEntropyModel sector
  entropyModelRepresentsWorld := fun model world =>
    world = .selectedNearExtremalSector ∧
      model = framework.sharedMicrostateEntropyModel sector
  theoryClaim := fun _theory model claim =>
    (framework.microstateEntropyContext sector).ClaimHoldsAt model claim
  physicalClaim := fun _world model claim =>
    (framework.microstateEntropyContext sector).ClaimHoldsAt model claim

/--
The v1 abstract and Introduction select the six-dimensional black string and
its fixed mass-and-charge sector before the entropy comparison. The
source-native setup additionally retains the low-density gravitational and
thermodynamic counting assumptions. Together with model use, world
representation, and conditional transfer, it grounds the selected model
without consuming the expected weak/strong comparison or entropy outputs.
-/
theorem microstate_entropy_model_inputs_establish_grounding
    (sector : ChargeSector)
    (setup :
      framework.SelectedNearExtremalBlackStringEntropyComparisonSetupAt
        sector) :
    (framework.microstateEntropyContext sector)
      |>.TheoryModelGroundingAt
        (framework.microstateEntropyInterpretation sector)
        .typeIIBOnT4OrK3 .selectedNearExtremalSector
        (framework.sharedMicrostateEntropyModel sector) := by
  apply
    (framework.microstateEntropyContext sector)
      |>.theory_model_inputs_establish_grounding
  · exact framework.microstate_entropy_model_retains_paper_semantics sector
  · exact
      framework.paper_setup_makes_shared_selected_entropy_comparison_setup setup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem established_shared_entropy_match_establishes_grounded_match
    (sector : ChargeSector)
    (established :
      (framework.microstateEntropyContext sector)
        |>.EstablishedBlackHoleMicrostateEntropyMatchAt
          (framework.sharedMicrostateEntropyModel sector)) :
    (framework.microstateEntropyContext sector)
      |>.TheoryModelGroundedBlackHoleMicrostateEntropyMatchAt
        (framework.microstateEntropyInterpretation sector)
        .typeIIBOnT4OrK3 .selectedNearExtremalSector
        (framework.sharedMicrostateEntropyModel sector) := by
  exact
    (framework.microstateEntropyContext sector)
      |>.established_match_and_grounding_establish_grounded_match
        established
        (framework.microstate_entropy_model_inputs_establish_grounding sector
          (framework.established_shared_match_exposes_selected_source_setup
            established))

theorem grounded_shared_entropy_match_transfers_every_claim
    (sector : ChargeSector)
    (grounded :
      (framework.microstateEntropyContext sector)
        |>.TheoryModelGroundedBlackHoleMicrostateEntropyMatchAt
          (framework.microstateEntropyInterpretation sector)
          .typeIIBOnT4OrK3 .selectedNearExtremalSector
          (framework.sharedMicrostateEntropyModel sector)) :
    ∀ claim,
      (((framework.microstateEntropyContext sector)
          |>.toTheoryModelContext
            (framework.microstateEntropyInterpretation sector))
          |>.theoryEntails
            (BlackHoleMicrostateEntropyContext.entropyTheoryAt
              Theory.typeIIBOnT4OrK3
              (framework.sharedMicrostateEntropyModel sector))
            claim ()) ∧
        (((framework.microstateEntropyContext sector)
          |>.toTheoryModelContext
            (framework.microstateEntropyInterpretation sector))
          |>.trueIn
            (BlackHoleMicrostateEntropyContext.entropyWorldAt
              World.selectedNearExtremalSector
              (framework.sharedMicrostateEntropyModel sector))
            claim ()) :=
  (framework.microstateEntropyContext sector)
    |>.grounded_match_transfers_all_claims_to_theory_and_world grounded

namespace Countermodels

structure ReducedChiralMomentumDefinitionModel where
  circleLength : Real
  excitationEnergy : Real
  admMomentum : Real
  momentumQuantum : Real
  rightMovingMomentum : Real
  leftMovingMomentum : Real

def HasNamedChiralMomentumDefinition
    (model : ReducedChiralMomentumDefinitionModel) : Prop :=
  0 < model.circleLength

def RealizesPrintedChiralMomentumDefinitionFormulae
    (model : ReducedChiralMomentumDefinitionModel) : Prop :=
  model.admMomentum =
      2 * Real.pi * model.momentumQuantum / model.circleLength ∧
    model.rightMovingMomentum =
        model.circleLength / (4 * Real.pi) *
          (model.excitationEnergy + model.admMomentum) ∧
      model.leftMovingMomentum =
        model.circleLength / (4 * Real.pi) *
          (model.excitationEnergy - model.admMomentum)

def wrongNamedChiralMomentumDefinition :
    ReducedChiralMomentumDefinitionModel where
  circleLength := 1
  excitationEnergy := 0
  admMomentum := 0
  momentumQuantum := 0
  rightMovingMomentum := 1
  leftMovingMomentum := 0

theorem named_chiral_momentum_definition_does_not_supply_printed_formulae :
    HasNamedChiralMomentumDefinition wrongNamedChiralMomentumDefinition ∧
      ¬RealizesPrintedChiralMomentumDefinitionFormulae
        wrongNamedChiralMomentumDefinition := by
  norm_num [HasNamedChiralMomentumDefinition,
    RealizesPrintedChiralMomentumDefinitionFormulae,
    wrongNamedChiralMomentumDefinition]

structure ReducedHorowitzStromingerEntropyReadout where
  onebraneChargeValue : Nat
  fivebraneChargeValue : Nat
  comparisonFivebraneChargeValue : Nat
  leftMovingMomentumValue : Nat
  rightMovingMomentumValue : Nat
  masslessBosonSpeciesValue : Nat
  entropyNormalizationValue : Real
  effectiveChargeValue : Real
  leftEntropyContributionValue : Real
  rightEntropyContributionValue : Real
  macroscopicEntropyValue : Real
  microscopicEntropyValue : Real
  macroscopicEntropyResidualValue : Real
  microscopicEntropyResidualValue : Real
  energyDensityValue : Real
  momentumDensityValue : Real
  densityBoundValue : Real
  comparisonControlResidualValue : Real
  degreeChangingTransitionIndicatorValue : Nat
  phaseTransitionEvidenceResidualValue : Real
  comparisonChargeCountResidualValue : Real
  perturbativeUnitarityResidualValue : Real
  nonperturbativeInformationResidualValue : Real
  macroscopicDecayRateValue : Real
  microscopicDecayRateValue : Real
  decayRateResidualValue : Real

def ReducedHorowitzStromingerEntropyReadout.HasLeadingEntropyMatchAt
    (readout : ReducedHorowitzStromingerEntropyReadout) : Prop :=
  0 < readout.onebraneChargeValue ∧
    0 < readout.fivebraneChargeValue ∧
      0 < readout.leftMovingMomentumValue ∧
        0 < readout.rightMovingMomentumValue ∧
          0 < readout.densityBoundValue ∧
            0 ≤ readout.energyDensityValue ∧
              readout.energyDensityValue < readout.densityBoundValue ∧
                0 ≤ readout.momentumDensityValue ∧
                  readout.momentumDensityValue < readout.densityBoundValue ∧
                    readout.leftEntropyContributionValue ^ 2 =
                        2 * (readout.leftMovingMomentumValue : Real) ∧
                      readout.rightEntropyContributionValue ^ 2 =
                          2 * (readout.rightMovingMomentumValue : Real) ∧
                        readout.macroscopicEntropyValue =
                            readout.entropyNormalizationValue *
                              readout.effectiveChargeValue *
                              (readout.leftEntropyContributionValue +
                                readout.rightEntropyContributionValue) +
                              readout.macroscopicEntropyResidualValue ∧
                          readout.microscopicEntropyValue =
                              readout.entropyNormalizationValue *
                                readout.effectiveChargeValue *
                                (readout.leftEntropyContributionValue +
                                  readout.rightEntropyContributionValue) +
                                readout.microscopicEntropyResidualValue ∧
                            readout.macroscopicEntropyResidualValue = 0 ∧
                              readout.microscopicEntropyResidualValue = 0

def ReducedHorowitzStromingerEntropyReadout.HasNoDegreeChangingTransitionAt
    (readout : ReducedHorowitzStromingerEntropyReadout) : Prop :=
  readout.degreeChangingTransitionIndicatorValue = 0

def ReducedHorowitzStromingerEntropyReadout.HasPhaseTransitionEvidenceAt
    (readout : ReducedHorowitzStromingerEntropyReadout) : Prop :=
  readout.comparisonControlResidualValue = 0 ∧
    readout.phaseTransitionEvidenceResidualValue = 0

def ReducedHorowitzStromingerEntropyReadout.HasFivebraneChargeOneCountAt
    (readout : ReducedHorowitzStromingerEntropyReadout) : Prop :=
  readout.fivebraneChargeValue = 1 ∧
    readout.masslessBosonSpeciesValue =
        4 * readout.onebraneChargeValue ∧
      readout.microscopicEntropyResidualValue = 0

def ReducedHorowitzStromingerEntropyReadout.HasAllFivebraneChargeCountAt
    (readout : ReducedHorowitzStromingerEntropyReadout) : Prop :=
  1 < readout.comparisonFivebraneChargeValue ∧
    readout.comparisonChargeCountResidualValue = 0

def ReducedHorowitzStromingerEntropyReadout.HasPerturbativeUnitarityAt
    (readout : ReducedHorowitzStromingerEntropyReadout) : Prop :=
  readout.perturbativeUnitarityResidualValue = 0

def ReducedHorowitzStromingerEntropyReadout.HasNonperturbativeResolutionAt
    (readout : ReducedHorowitzStromingerEntropyReadout) : Prop :=
  readout.perturbativeUnitarityResidualValue = 0 ∧
    readout.nonperturbativeInformationResidualValue = 0

def ReducedHorowitzStromingerEntropyReadout.HasDecayRateAgreementAt
    (readout : ReducedHorowitzStromingerEntropyReadout) : Prop :=
  readout.macroscopicDecayRateValue =
      readout.microscopicDecayRateValue + readout.decayRateResidualValue ∧
    readout.decayRateResidualValue = 0

def completeReducedHorowitzStromingerEntropyReadout :
    ReducedHorowitzStromingerEntropyReadout where
  onebraneChargeValue := 1
  fivebraneChargeValue := 1
  comparisonFivebraneChargeValue := 2
  leftMovingMomentumValue := 2
  rightMovingMomentumValue := 8
  masslessBosonSpeciesValue := 4
  entropyNormalizationValue := 1
  effectiveChargeValue := 1
  leftEntropyContributionValue := 2
  rightEntropyContributionValue := 4
  macroscopicEntropyValue := 6
  microscopicEntropyValue := 6
  macroscopicEntropyResidualValue := 0
  microscopicEntropyResidualValue := 0
  energyDensityValue := 1 / 4
  momentumDensityValue := 1 / 4
  densityBoundValue := 1
  comparisonControlResidualValue := 0
  degreeChangingTransitionIndicatorValue := 0
  phaseTransitionEvidenceResidualValue := 0
  comparisonChargeCountResidualValue := 1
  perturbativeUnitarityResidualValue := 0
  nonperturbativeInformationResidualValue := 1
  macroscopicDecayRateValue := 1
  microscopicDecayRateValue := 2
  decayRateResidualValue := -1

def leadingEntropyMatchWithDegreeChangingTransition :
    ReducedHorowitzStromingerEntropyReadout :=
  { completeReducedHorowitzStromingerEntropyReadout with
    degreeChangingTransitionIndicatorValue := 1 }

def leadingEntropyMatchWithoutTransitionEvidence :
    ReducedHorowitzStromingerEntropyReadout :=
  { completeReducedHorowitzStromingerEntropyReadout with
    comparisonControlResidualValue := 1
    phaseTransitionEvidenceResidualValue := 1 }

theorem complete_reduced_horowitz_strominger_readout_realizes_source_boundaries :
    ReducedHorowitzStromingerEntropyReadout.HasLeadingEntropyMatchAt
        completeReducedHorowitzStromingerEntropyReadout ∧
      ReducedHorowitzStromingerEntropyReadout.HasFivebraneChargeOneCountAt
          completeReducedHorowitzStromingerEntropyReadout ∧
        ReducedHorowitzStromingerEntropyReadout.HasPhaseTransitionEvidenceAt
            completeReducedHorowitzStromingerEntropyReadout ∧
          ReducedHorowitzStromingerEntropyReadout.HasPerturbativeUnitarityAt
            completeReducedHorowitzStromingerEntropyReadout := by
  norm_num [ReducedHorowitzStromingerEntropyReadout.HasLeadingEntropyMatchAt,
    ReducedHorowitzStromingerEntropyReadout.HasFivebraneChargeOneCountAt,
    ReducedHorowitzStromingerEntropyReadout.HasPhaseTransitionEvidenceAt,
    ReducedHorowitzStromingerEntropyReadout.HasPerturbativeUnitarityAt,
    completeReducedHorowitzStromingerEntropyReadout]

theorem matching_leading_entropies_does_not_prove_a_phase_transition_absent :
    ReducedHorowitzStromingerEntropyReadout.HasLeadingEntropyMatchAt
        leadingEntropyMatchWithDegreeChangingTransition ∧
      ¬ReducedHorowitzStromingerEntropyReadout.HasNoDegreeChangingTransitionAt
          leadingEntropyMatchWithDegreeChangingTransition := by
  norm_num [ReducedHorowitzStromingerEntropyReadout.HasLeadingEntropyMatchAt,
    ReducedHorowitzStromingerEntropyReadout.HasNoDegreeChangingTransitionAt,
    leadingEntropyMatchWithDegreeChangingTransition,
    completeReducedHorowitzStromingerEntropyReadout]

theorem matching_leading_entropies_do_not_supply_phase_transition_evidence :
    ReducedHorowitzStromingerEntropyReadout.HasLeadingEntropyMatchAt
        leadingEntropyMatchWithoutTransitionEvidence ∧
      ¬ReducedHorowitzStromingerEntropyReadout.HasPhaseTransitionEvidenceAt
        leadingEntropyMatchWithoutTransitionEvidence := by
  norm_num [ReducedHorowitzStromingerEntropyReadout.HasLeadingEntropyMatchAt,
    ReducedHorowitzStromingerEntropyReadout.HasPhaseTransitionEvidenceAt,
    leadingEntropyMatchWithoutTransitionEvidence,
    completeReducedHorowitzStromingerEntropyReadout]

theorem a_count_at_fivebrane_charge_one_does_not_count_all_charges :
    ReducedHorowitzStromingerEntropyReadout.HasFivebraneChargeOneCountAt
        completeReducedHorowitzStromingerEntropyReadout ∧
      ¬ReducedHorowitzStromingerEntropyReadout.HasAllFivebraneChargeCountAt
        completeReducedHorowitzStromingerEntropyReadout := by
  norm_num [ReducedHorowitzStromingerEntropyReadout.HasFivebraneChargeOneCountAt,
    ReducedHorowitzStromingerEntropyReadout.HasAllFivebraneChargeCountAt,
    completeReducedHorowitzStromingerEntropyReadout]

theorem perturbative_unitarity_does_not_resolve_nonperturbative_information_loss :
    ReducedHorowitzStromingerEntropyReadout.HasPerturbativeUnitarityAt
        completeReducedHorowitzStromingerEntropyReadout ∧
      ¬ReducedHorowitzStromingerEntropyReadout.HasNonperturbativeResolutionAt
        completeReducedHorowitzStromingerEntropyReadout := by
  norm_num [ReducedHorowitzStromingerEntropyReadout.HasPerturbativeUnitarityAt,
    ReducedHorowitzStromingerEntropyReadout.HasNonperturbativeResolutionAt,
    completeReducedHorowitzStromingerEntropyReadout]

theorem a_leading_match_does_not_supply_decay_rate_agreement :
    ReducedHorowitzStromingerEntropyReadout.HasLeadingEntropyMatchAt
        completeReducedHorowitzStromingerEntropyReadout ∧
      ¬ReducedHorowitzStromingerEntropyReadout.HasDecayRateAgreementAt
        completeReducedHorowitzStromingerEntropyReadout := by
  norm_num [ReducedHorowitzStromingerEntropyReadout.HasLeadingEntropyMatchAt,
    ReducedHorowitzStromingerEntropyReadout.HasDecayRateAgreementAt,
    completeReducedHorowitzStromingerEntropyReadout]

end Countermodels

end Framework

end PhysicsLogic.Papers.HorowitzStrominger1996
