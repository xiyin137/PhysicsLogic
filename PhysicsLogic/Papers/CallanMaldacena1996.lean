import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import PhysicsLogic.Framework.BlackHoleMicrostateEntropy

/-!
# Formal Logic of Callan and Maldacena 1996

This module parses *D-brane Approach to Black Hole Quantum Mechanics*. It
keeps four routes distinct:

1. extremal five-dimensional black-hole entropy from the horizon area;
2. extremal D1-D5-P open-string counting and entropy agreement;
3. the specially balanced, controlled near-extremal entropy comparison;
4. thermal emission and its explicitly retained limitations.

The supergravity solution, open-string spectrum, asymptotic partition-function
calculation, T-duality count, and radiation calculation are explicit theorem
hypotheses. Lean checks their logical composition and does not recreate them.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.CallanMaldacena1996

open PhysicsLogic.Framework

structure ChargeSector where
  d1Charge : Nat
  d5Charge : Nat
  momentumCharge : Nat
  rightMovingExcitation : Real
  antiD1Excitation : Real
  antiD5Excitation : Real
  massAboveExtremality : Real
  extremalMass : Real
  extremalRadius : Real

inductive ComparisonCase where
  | extremal
  | nearExtremal
deriving DecidableEq, Repr

inductive MacroscopicDescription where
  | fiveDimensionalBlackHole
deriving DecidableEq, Repr

inductive MicroscopicDescription where
  | d1D5OpenStrings
deriving DecidableEq, Repr

inductive ComparisonRegime where
  | extremalGravity
  | extremalDbrane
  | nearExtremalGravity
  | nearExtremalDbrane
deriving DecidableEq, Repr

inductive Theory where
  | typeIIBOnFiveTorus
deriving DecidableEq, Repr

inductive World where
  | selectedD1D5PSector
deriving DecidableEq, Repr

/-- The paper's physically distinct extremal and near-extremal count routes. -/
inductive CallanMaldacenaMicrostateEntropyDerivation where
  | extremalOpenStringSpeciesAndPartitionCount
  | balancedNearExtremalExcitationAndDualityCount

def ChargeSector.PositiveCharges (sector : ChargeSector) : Prop :=
  sector.d1Charge ≠ 0 ∧
    sector.d5Charge ≠ 0 ∧
      sector.momentumCharge ≠ 0

def ChargeSector.PositiveScales (sector : ChargeSector) : Prop :=
  0 < sector.extremalMass ∧ 0 < sector.extremalRadius

def ChargeSector.NearExtremalRegime (sector : ChargeSector) : Prop :=
  0 < sector.massAboveExtremality ∧
    sector.massAboveExtremality < sector.extremalMass ∧
      0 < sector.rightMovingExcitation

def extremalEntropyFormula (sector : ChargeSector) : Real :=
  2 * Real.pi *
    Real.sqrt
      ((sector.momentumCharge : Real) *
        (sector.d1Charge : Real) * (sector.d5Charge : Real))

def relativeEntropyIncreaseFormula (sector : ChargeSector) : Real :=
  Real.sqrt
      (sector.rightMovingExcitation / (sector.momentumCharge : Real)) +
    Real.sqrt
      (sector.antiD1Excitation / (sector.d1Charge : Real)) +
    Real.sqrt
      (sector.antiD5Excitation / (sector.d5Charge : Real))

def nearExtremalEntropyFormula (sector : ChargeSector) : Real :=
  extremalEntropyFormula sector *
    (1 + relativeEntropyIncreaseFormula sector)

def hawkingTemperatureFormula (sector : ChargeSector) : Real :=
  2 / (Real.pi * sector.extremalRadius) *
    Real.sqrt
      (sector.massAboveExtremality / (2 * sector.extremalMass))

/--
Selected scalar readout for the extremal formula spine in the original v1
author TeX. The source imports the horizon-area and partition-function
calculations; this readout retains their printed values without pretending
that Lean has evaluated the five-dimensional geometry or the asymptotic
partition product.
-/
structure ExtremalEntropyFormulaReadout where
  sector : ChargeSector
  horizonAreaValue : Real
  fiveDimensionalNewtonConstantValue : Real
  partitionDegeneracyAt : Nat → Nat
  asymptoticallyEquivalentAt : (Nat → Real) → (Nat → Real) → Prop
  macroscopicEntropyValue : Real
  microscopicEntropyValue : Real

namespace ExtremalEntropyFormulaReadout

/-- The selected charge sector and area-law denominator are nondegenerate. -/
def FormulaDomainAt
    (readout : ExtremalEntropyFormulaReadout) : Prop :=
  readout.sector.PositiveCharges ∧
    0 < readout.fiveDimensionalNewtonConstantValue ∧
      0 < readout.horizonAreaValue

/--
Author TeX lines 309-310: `S = A/(4 G_N)` for the selected
five-dimensional horizon.
-/
def HorizonAreaEntropyEquationAt
    (readout : ExtremalEntropyFormulaReadout) : Prop :=
  readout.macroscopicEntropyValue =
    readout.horizonAreaValue /
      (4 * readout.fiveDimensionalNewtonConstantValue)

/--
Author TeX lines 441-443, equation `entropyext`:
`S_e = 2 pi sqrt(N Q_1 Q_5)`.
-/
def EquationEntropyExtAt
    (readout : ExtremalEntropyFormulaReadout) : Prop :=
  readout.macroscopicEntropyValue =
    extremalEntropyFormula readout.sector

/--
Author TeX lines 594-603: the partition coefficient has large-`N`
asymptotics `d(N) ~ exp(2 pi sqrt(Q_1 Q_5 N))`. The relation
itself remains an imported asymptotic calculation rather than being
strengthened to pointwise equality.
-/
def PartitionAsymptoticEquationAt
    (readout : ExtremalEntropyFormulaReadout) : Prop :=
  readout.asymptoticallyEquivalentAt
    (fun momentum => (readout.partitionDegeneracyAt momentum : Real))
    (fun momentum =>
      Real.exp
        (2 * Real.pi *
          Real.sqrt
            ((readout.sector.d1Charge : Real) *
              (readout.sector.d5Charge : Real) * (momentum : Real))))

/--
Author TeX lines 603-605, equation `entropyd`: the asymptotic
open-string count gives the same selected entropy value.
-/
def EquationEntropyDAt
    (readout : ExtremalEntropyFormulaReadout) : Prop :=
  readout.microscopicEntropyValue =
    extremalEntropyFormula readout.sector

def GravitySourceFormulaAt
    (readout : ExtremalEntropyFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.HorizonAreaEntropyEquationAt ∧
      readout.EquationEntropyExtAt

def DbraneSourceFormulaAt
    (readout : ExtremalEntropyFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.PartitionAsymptoticEquationAt ∧
      readout.EquationEntropyDAt

def SourceFormulaAt
    (readout : ExtremalEntropyFormulaReadout) : Prop :=
  readout.GravitySourceFormulaAt ∧
    readout.DbraneSourceFormulaAt

theorem source_formula_retains_common_extremal_entropy
    (readout : ExtremalEntropyFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.macroscopicEntropyValue =
        extremalEntropyFormula readout.sector ∧
      readout.microscopicEntropyValue =
        extremalEntropyFormula readout.sector ∧
        readout.PartitionAsymptoticEquationAt :=
  ⟨formula.1.2.2, formula.2.2.2, formula.2.2.1⟩

namespace Countermodels

def unitChargeSector : ChargeSector where
  d1Charge := 1
  d5Charge := 1
  momentumCharge := 1
  rightMovingExcitation := 1
  antiD1Excitation := 0
  antiD5Excitation := 0
  massAboveExtremality := 1
  extremalMass := 2
  extremalRadius := 1

def wrongNamedEntropyReadout : ExtremalEntropyFormulaReadout where
  sector := unitChargeSector
  horizonAreaValue := 4
  fiveDimensionalNewtonConstantValue := 1
  partitionDegeneracyAt := fun _ => 0
  asymptoticallyEquivalentAt := fun _ _ => True
  macroscopicEntropyValue := 0
  microscopicEntropyValue := 0

def NamedExtremalEntropyAgreementAt
    (readout : ExtremalEntropyFormulaReadout) : Prop :=
  readout.FormulaDomainAt

/--
A named extremal entropy agreement does not supply the printed
horizon-and-partition source package.
-/
theorem named_extremal_entropy_agreement_does_not_supply_source_formulas :
    NamedExtremalEntropyAgreementAt wrongNamedEntropyReadout ∧
      ¬wrongNamedEntropyReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedExtremalEntropyAgreementAt, FormulaDomainAt,
      wrongNamedEntropyReadout, unitChargeSector, ChargeSector.PositiveCharges]
  · intro formulas
    have areaEquation := formulas.1.2.1
    norm_num [HorizonAreaEntropyEquationAt,
      wrongNamedEntropyReadout, unitChargeSector] at areaEquation

end Countermodels

end ExtremalEntropyFormulaReadout

/--
Selected scalar readout for the balanced near-extremal comparison. It keeps
the printed gravity expansion, the three D-brane entropy increments, the
balanced-ratio reduction, and the mass-ratio conversion separate.
-/
structure NearExtremalEntropyFormulaReadout where
  sector : ChargeSector
  macroscopicRelativeEntropyIncreaseValue : Real
  microscopicRelativeEntropyIncreaseValue : Real

namespace NearExtremalEntropyFormulaReadout

def FormulaDomainAt
    (readout : NearExtremalEntropyFormulaReadout) : Prop :=
  readout.sector.NearExtremalRegime ∧
    0 ≤ readout.sector.antiD1Excitation ∧
      0 ≤ readout.sector.antiD5Excitation

/--
Author TeX lines 315-324: the near-extremal horizon entropy obeys
`Delta S/S_e = (3/sqrt 2) sqrt(Delta M/M_e)`.
-/
def MacroscopicEntropyIncreaseEquationAt
    (readout : NearExtremalEntropyFormulaReadout) : Prop :=
  readout.macroscopicRelativeEntropyIncreaseValue =
    3 / Real.sqrt 2 *
      Real.sqrt
        (readout.sector.massAboveExtremality /
          readout.sector.extremalMass)

/--
Author TeX lines 720-769: the right-moving, anti-D1, and anti-D5 excitation
ratios are balanced before the three square-root entropy increments are
identified.
-/
def BalancedExcitationRatioEquationAt
    (readout : NearExtremalEntropyFormulaReadout) : Prop :=
  readout.sector.rightMovingExcitation /
        (readout.sector.momentumCharge : Real) =
      readout.sector.antiD1Excitation /
        (readout.sector.d1Charge : Real) ∧
    readout.sector.rightMovingExcitation /
          (readout.sector.momentumCharge : Real) =
        readout.sector.antiD5Excitation /
          (readout.sector.d5Charge : Real)

/--
Author TeX lines 767-772, equation `entropynon`: the total
relative increase is the sum of the three square roots and, on the balanced
branch, equals three copies of the right-moving term.
-/
def EquationEntropyNonAt
    (readout : NearExtremalEntropyFormulaReadout) : Prop :=
  readout.microscopicRelativeEntropyIncreaseValue =
      relativeEntropyIncreaseFormula readout.sector ∧
    readout.microscopicRelativeEntropyIncreaseValue =
      3 *
        Real.sqrt
          (readout.sector.rightMovingExcitation /
            (readout.sector.momentumCharge : Real))

/--
Author TeX lines 776-781: balancing the added charges relates the selected
right-moving ratio to the excess-mass ratio.
-/
def MassRatioEquationAt
    (readout : NearExtremalEntropyFormulaReadout) : Prop :=
  readout.sector.rightMovingExcitation /
        (readout.sector.momentumCharge : Real) =
    (1 / 2 : Real) *
      (readout.sector.massAboveExtremality /
        readout.sector.extremalMass)

/--
Author TeX lines 782-787: the microscopic entropy increase has the same
coefficient and excess-mass dependence as the horizon expansion.
-/
def MicroscopicMassIncreaseEquationAt
    (readout : NearExtremalEntropyFormulaReadout) : Prop :=
  readout.microscopicRelativeEntropyIncreaseValue =
    3 / Real.sqrt 2 *
      Real.sqrt
        (readout.sector.massAboveExtremality /
          readout.sector.extremalMass)

def GravitySourceFormulaAt
    (readout : NearExtremalEntropyFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.MacroscopicEntropyIncreaseEquationAt

def DbraneSourceFormulaAt
    (readout : NearExtremalEntropyFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.BalancedExcitationRatioEquationAt ∧
      readout.EquationEntropyNonAt ∧
        readout.MassRatioEquationAt ∧
          readout.MicroscopicMassIncreaseEquationAt

def SourceFormulaAt
    (readout : NearExtremalEntropyFormulaReadout) : Prop :=
  readout.GravitySourceFormulaAt ∧
    readout.DbraneSourceFormulaAt

/--
The selected equal-ratio hypothesis really turns the three printed square
roots into three copies of the right-moving term; the formula is not merely
a renamed `balancedChargeCondition` predicate.
-/
theorem balanced_ratios_recover_three_equal_square_root_terms
    (readout : NearExtremalEntropyFormulaReadout)
    (balanced : readout.BalancedExcitationRatioEquationAt) :
    relativeEntropyIncreaseFormula readout.sector =
      3 *
        Real.sqrt
          (readout.sector.rightMovingExcitation /
            (readout.sector.momentumCharge : Real)) := by
  rw [relativeEntropyIncreaseFormula, ← balanced.1, ← balanced.2]
  ring

theorem source_formula_retains_balanced_increment_and_mass_conversion
    (readout : NearExtremalEntropyFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.BalancedExcitationRatioEquationAt ∧
      readout.EquationEntropyNonAt ∧
        readout.MassRatioEquationAt ∧
          readout.MicroscopicMassIncreaseEquationAt :=
  ⟨formula.2.2.1, formula.2.2.2.1,
    formula.2.2.2.2.1, formula.2.2.2.2.2⟩

namespace Countermodels

def wrongNamedNearExtremalReadout : NearExtremalEntropyFormulaReadout where
  sector := ExtremalEntropyFormulaReadout.Countermodels.unitChargeSector
  macroscopicRelativeEntropyIncreaseValue := 0
  microscopicRelativeEntropyIncreaseValue := 0

def NamedNearExtremalEntropyOutputAt
    (readout : NearExtremalEntropyFormulaReadout) : Prop :=
  readout.FormulaDomainAt

/--
A named near-extremal entropy output does not supply the printed balanced
right-moving, anti-D1, and anti-D5 excitation ratios.
-/
theorem named_near_extremal_entropy_output_does_not_supply_balanced_formulas :
    NamedNearExtremalEntropyOutputAt wrongNamedNearExtremalReadout ∧
      ¬wrongNamedNearExtremalReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedNearExtremalEntropyOutputAt, FormulaDomainAt,
      wrongNamedNearExtremalReadout,
      ExtremalEntropyFormulaReadout.Countermodels.unitChargeSector,
      ChargeSector.NearExtremalRegime]
  · intro formulas
    have balanced := formulas.2.2.1
    norm_num [BalancedExcitationRatioEquationAt,
      wrongNamedNearExtremalReadout,
      ExtremalEntropyFormulaReadout.Countermodels.unitChargeSector]
      at balanced

end Countermodels

end NearExtremalEntropyFormulaReadout

/-- Paper-local physical vocabulary. All unresolved content is Prop-valued. -/
structure Framework where
  selectedSector : ChargeSector
  macroscopicEntropy : ComparisonCase → ChargeSector → Real
  microscopicEntropy : ComparisonCase → ChargeSector → Real
  emittedTemperature : ChargeSector → Real
  masslessBosonSpecies : ChargeSector → Nat
  masslessFermionSpecies : ChargeSector → Nat
  extremalEntropyFormulaReadout : ExtremalEntropyFormulaReadout
  nearExtremalEntropyFormulaReadout : NearExtremalEntropyFormulaReadout

  typeIIBCompactifiedOnM5TimesT5 : ChargeSector → Prop
  d1D5MomentumChargesQuantized : ChargeSector → Prop
  fiveDimensionalChargedSupersymmetricSolution : ChargeSector → Prop
  finiteAreaEventHorizon : ChargeSector → Prop
  semiclassicalAreaLawReliable : ComparisonCase → ChargeSector → Prop

  wrappedD1D5BoundState : ChargeSector → Prop
  masslessOneFiveStringsDominateBPSCount : ChargeSector → Prop
  leftMoversCarryQuantizedMomentum : ChargeSector → Prop
  largeMomentumAsymptoticsApplicable : ChargeSector → Prop
  sameD1D5MomentumSector : ChargeSector → Prop

  balancedChargeCondition : ChargeSector → Prop
  couplingAndCompactificationUniformInSpace : ChargeSector → Prop
  weakCouplingCanBeChosenEverywhere : ChargeSector → Prop
  nonBPSCorrectionsControllable : ChargeSector → Prop
  macroscopicallySmallMicroscopicallyLargeExcitation :
    ChargeSector → Prop
  oneFiveModesGiveLeadingEntropyIncrease : ChargeSector → Prop
  chargePreservingLeftRightBalance : ChargeSector → Prop
  antiD1AndAntiD5AdditionsRequired : ChargeSector → Prop
  excitationRatiosBalanced : ChargeSector → Prop
  independentEntropyAdditionExpected : ChargeSector → Prop
  tDualityMapsAntibranesToMomentumStates : ChargeSector → Prop

  extremalComparisonControlled : ChargeSector → Prop
  nearExtremalComparisonControlled : ChargeSector → Prop
  extremalEntropyAgreement : ChargeSector → Real → Real → Prop
  nearExtremalEntropyAgreement : ChargeSector → Real → Real → Prop

  oppositeMovingOpenStringsAnnihilateToClosedString : ChargeSector → Prop
  thermalEnsembleApproximationApplicable : ChargeSector → Prop
  emittedSpectrumThermal : ChargeSector → Prop
  radiationAreaDependenceObtained : ChargeSector → Prop

  overallRadiationCoefficientNotCalculated : ChargeSector → Prop
  allPolarizationChannelsNotEstablished : ChargeSector → Prop
  veryNearExtremalStatisticsFail : ChargeSector → Prop
  noInformationLossPresentedAsInterpretation : ChargeSector → Prop
  universalInformationLossResolutionNotEstablished : ChargeSector → Prop

namespace Framework

variable (framework : Framework)

def SelectedExtremalGravityFormulaAt
    (sector : ChargeSector) : Prop :=
  let readout := framework.extremalEntropyFormulaReadout
  readout.sector = sector ∧
    readout.GravitySourceFormulaAt ∧
      readout.macroscopicEntropyValue =
        framework.macroscopicEntropy .extremal sector

def SelectedExtremalDbraneFormulaAt
    (sector : ChargeSector) : Prop :=
  let readout := framework.extremalEntropyFormulaReadout
  readout.sector = sector ∧
    readout.DbraneSourceFormulaAt ∧
      readout.microscopicEntropyValue =
        framework.microscopicEntropy .extremal sector

def SelectedNearExtremalGravityFormulaAt
    (sector : ChargeSector) : Prop :=
  let readout := framework.nearExtremalEntropyFormulaReadout
  readout.sector = sector ∧
    readout.GravitySourceFormulaAt ∧
      readout.macroscopicRelativeEntropyIncreaseValue =
          relativeEntropyIncreaseFormula sector ∧
        framework.macroscopicEntropy .nearExtremal sector =
          extremalEntropyFormula sector *
            (1 + readout.macroscopicRelativeEntropyIncreaseValue)

def SelectedNearExtremalDbraneFormulaAt
    (sector : ChargeSector) : Prop :=
  let readout := framework.nearExtremalEntropyFormulaReadout
  readout.sector = sector ∧
    readout.DbraneSourceFormulaAt ∧
      readout.microscopicRelativeEntropyIncreaseValue =
          relativeEntropyIncreaseFormula sector ∧
        framework.microscopicEntropy .nearExtremal sector =
          extremalEntropyFormula sector *
            (1 + readout.microscopicRelativeEntropyIncreaseValue)

def ExtremalMacroscopicSetupAt (sector : ChargeSector) : Prop :=
  sector.PositiveCharges ∧
    sector.PositiveScales ∧
      framework.typeIIBCompactifiedOnM5TimesT5 sector ∧
        framework.d1D5MomentumChargesQuantized sector ∧
          framework.fiveDimensionalChargedSupersymmetricSolution sector ∧
            framework.finiteAreaEventHorizon sector ∧
              framework.semiclassicalAreaLawReliable .extremal sector

def ExtremalMacroscopicCalculationAt (sector : ChargeSector) : Prop :=
  framework.ExtremalMacroscopicSetupAt sector →
    framework.macroscopicEntropy .extremal sector =
        extremalEntropyFormula sector ∧
      framework.SelectedExtremalGravityFormulaAt sector

def ExtremalMacroscopicRouteApplicableAt (sector : ChargeSector) : Prop :=
  framework.ExtremalMacroscopicSetupAt sector ∧
    framework.ExtremalMacroscopicCalculationAt sector

def EstablishedExtremalMacroscopicEntropyAt
    (sector : ChargeSector) : Prop :=
  framework.ExtremalMacroscopicRouteApplicableAt sector ∧
    framework.macroscopicEntropy .extremal sector =
        extremalEntropyFormula sector ∧
      framework.SelectedExtremalGravityFormulaAt sector

theorem extremal_gravity_inputs_establish_macroscopic_entropy
    {sector : ChargeSector}
    (route : framework.ExtremalMacroscopicRouteApplicableAt sector) :
    framework.EstablishedExtremalMacroscopicEntropyAt sector := by
  have result := route.2 route.1
  exact ⟨route, result.1, result.2⟩

theorem extremal_gravity_calculation_retains_source_formula
    {sector : ChargeSector}
    (route : framework.ExtremalMacroscopicRouteApplicableAt sector) :
    framework.SelectedExtremalGravityFormulaAt sector :=
  (route.2 route.1).2

theorem extremal_gravity_inputs_and_source_formula_establish_macroscopic_entropy
    {sector : ChargeSector}
    (route : framework.ExtremalMacroscopicRouteApplicableAt sector)
    (formula : framework.SelectedExtremalGravityFormulaAt sector) :
    framework.EstablishedExtremalMacroscopicEntropyAt sector :=
  ⟨route, (route.2 route.1).1, formula⟩

def ExtremalMicroscopicSetupAt (sector : ChargeSector) : Prop :=
  sector.PositiveCharges ∧
    framework.typeIIBCompactifiedOnM5TimesT5 sector ∧
      framework.wrappedD1D5BoundState sector ∧
        framework.masslessOneFiveStringsDominateBPSCount sector ∧
          framework.leftMoversCarryQuantizedMomentum sector ∧
            framework.largeMomentumAsymptoticsApplicable sector

def OpenStringSpeciesCalculationAt (sector : ChargeSector) : Prop :=
  framework.ExtremalMicroscopicSetupAt sector →
    framework.masslessBosonSpecies sector =
        4 * sector.d1Charge * sector.d5Charge ∧
      framework.masslessFermionSpecies sector =
        4 * sector.d1Charge * sector.d5Charge

def ExtremalMicroscopicCalculationAt (sector : ChargeSector) : Prop :=
  framework.ExtremalMicroscopicSetupAt sector →
    framework.masslessBosonSpecies sector =
        4 * sector.d1Charge * sector.d5Charge →
      framework.masslessFermionSpecies sector =
          4 * sector.d1Charge * sector.d5Charge →
        framework.microscopicEntropy .extremal sector =
            extremalEntropyFormula sector ∧
          framework.SelectedExtremalDbraneFormulaAt sector

def ExtremalMicroscopicRouteApplicableAt (sector : ChargeSector) : Prop :=
  framework.ExtremalMicroscopicSetupAt sector ∧
    framework.OpenStringSpeciesCalculationAt sector ∧
      framework.ExtremalMicroscopicCalculationAt sector

def EstablishedExtremalMicroscopicEntropyAt
    (sector : ChargeSector) : Prop :=
  framework.ExtremalMicroscopicRouteApplicableAt sector ∧
    framework.masslessBosonSpecies sector =
        4 * sector.d1Charge * sector.d5Charge ∧
      framework.masslessFermionSpecies sector =
          4 * sector.d1Charge * sector.d5Charge ∧
        framework.microscopicEntropy .extremal sector =
            extremalEntropyFormula sector ∧
          framework.SelectedExtremalDbraneFormulaAt sector

theorem extremal_dbrane_inputs_establish_microscopic_entropy
    {sector : ChargeSector}
    (route : framework.ExtremalMicroscopicRouteApplicableAt sector) :
    framework.EstablishedExtremalMicroscopicEntropyAt sector := by
  have species := route.2.1 route.1
  have entropy := route.2.2 route.1 species.1 species.2
  exact ⟨route, species.1, species.2, entropy.1, entropy.2⟩

theorem extremal_dbrane_calculation_retains_source_formula
    {sector : ChargeSector}
    (route : framework.ExtremalMicroscopicRouteApplicableAt sector) :
    framework.SelectedExtremalDbraneFormulaAt sector := by
  have species := route.2.1 route.1
  exact (route.2.2 route.1 species.1 species.2).2

theorem extremal_dbrane_inputs_and_source_formula_establish_microscopic_entropy
    {sector : ChargeSector}
    (route : framework.ExtremalMicroscopicRouteApplicableAt sector)
    (formula : framework.SelectedExtremalDbraneFormulaAt sector) :
    framework.EstablishedExtremalMicroscopicEntropyAt sector := by
  have species := route.2.1 route.1
  exact
    ⟨route, species.1, species.2,
      (route.2.2 route.1 species.1 species.2).1, formula⟩

def ExtremalEntropyMatchCalculationAt (sector : ChargeSector) : Prop :=
  framework.EstablishedExtremalMacroscopicEntropyAt sector →
    framework.EstablishedExtremalMicroscopicEntropyAt sector →
      framework.sameD1D5MomentumSector sector →
        framework.extremalComparisonControlled sector →
          framework.extremalEntropyAgreement sector
            (framework.macroscopicEntropy .extremal sector)
            (framework.microscopicEntropy .extremal sector)

def ExtremalEntropyMatchRouteApplicableAt
    (sector : ChargeSector) : Prop :=
  framework.EstablishedExtremalMacroscopicEntropyAt sector ∧
    framework.EstablishedExtremalMicroscopicEntropyAt sector ∧
      framework.sameD1D5MomentumSector sector ∧
        framework.extremalComparisonControlled sector ∧
          framework.ExtremalEntropyMatchCalculationAt sector

def EstablishedExtremalEntropyMatchAt (sector : ChargeSector) : Prop :=
  framework.ExtremalEntropyMatchRouteApplicableAt sector ∧
    framework.extremalEntropyAgreement sector
      (framework.macroscopicEntropy .extremal sector)
      (framework.microscopicEntropy .extremal sector)

theorem extremal_calculations_establish_entropy_match
    {sector : ChargeSector}
    (route : framework.ExtremalEntropyMatchRouteApplicableAt sector) :
    framework.EstablishedExtremalEntropyMatchAt sector :=
  ⟨route, route.2.2.2.2 route.1 route.2.1 route.2.2.1 route.2.2.2.1⟩

def NearExtremalMacroscopicSetupAt (sector : ChargeSector) : Prop :=
  framework.ExtremalMacroscopicSetupAt sector ∧
    sector.NearExtremalRegime ∧
      framework.balancedChargeCondition sector

def NearExtremalMacroscopicCalculationAt (sector : ChargeSector) : Prop :=
  framework.NearExtremalMacroscopicSetupAt sector →
    framework.macroscopicEntropy .nearExtremal sector =
        nearExtremalEntropyFormula sector ∧
      framework.SelectedNearExtremalGravityFormulaAt sector

def EstablishedNearExtremalMacroscopicEntropyAt
    (sector : ChargeSector) : Prop :=
  framework.NearExtremalMacroscopicSetupAt sector ∧
    framework.NearExtremalMacroscopicCalculationAt sector ∧
      framework.macroscopicEntropy .nearExtremal sector =
          nearExtremalEntropyFormula sector ∧
        framework.SelectedNearExtremalGravityFormulaAt sector

theorem near_extremal_gravity_inputs_establish_macroscopic_entropy
    {sector : ChargeSector}
    (setup : framework.NearExtremalMacroscopicSetupAt sector)
    (calculation : framework.NearExtremalMacroscopicCalculationAt sector) :
    framework.EstablishedNearExtremalMacroscopicEntropyAt sector :=
  ⟨setup, calculation, (calculation setup).1, (calculation setup).2⟩

theorem near_extremal_gravity_calculation_retains_source_formula
    {sector : ChargeSector}
    (setup : framework.NearExtremalMacroscopicSetupAt sector)
    (calculation : framework.NearExtremalMacroscopicCalculationAt sector) :
    framework.SelectedNearExtremalGravityFormulaAt sector :=
  (calculation setup).2

theorem near_extremal_gravity_inputs_and_source_formula_establish_macroscopic_entropy
    {sector : ChargeSector}
    (setup : framework.NearExtremalMacroscopicSetupAt sector)
    (calculation : framework.NearExtremalMacroscopicCalculationAt sector)
    (formula : framework.SelectedNearExtremalGravityFormulaAt sector) :
    framework.EstablishedNearExtremalMacroscopicEntropyAt sector :=
  ⟨setup, calculation, (calculation setup).1, formula⟩

def ControlledNearExtremalDbraneSetupAt
    (sector : ChargeSector) : Prop :=
  framework.ExtremalMicroscopicSetupAt sector ∧
    sector.NearExtremalRegime ∧
      framework.balancedChargeCondition sector ∧
        framework.couplingAndCompactificationUniformInSpace sector ∧
          framework.weakCouplingCanBeChosenEverywhere sector ∧
            framework.nonBPSCorrectionsControllable sector ∧
              framework.macroscopicallySmallMicroscopicallyLargeExcitation
                sector ∧
                framework.oneFiveModesGiveLeadingEntropyIncrease sector ∧
                  framework.chargePreservingLeftRightBalance sector ∧
                    framework.antiD1AndAntiD5AdditionsRequired sector ∧
                      framework.excitationRatiosBalanced sector

def NearExtremalMicroscopicCalculationAt
    (sector : ChargeSector) : Prop :=
  framework.ControlledNearExtremalDbraneSetupAt sector →
    framework.independentEntropyAdditionExpected sector →
      framework.tDualityMapsAntibranesToMomentumStates sector →
        framework.microscopicEntropy .nearExtremal sector =
            nearExtremalEntropyFormula sector ∧
          framework.SelectedNearExtremalDbraneFormulaAt sector

def EstablishedNearExtremalMicroscopicEntropyAt
    (sector : ChargeSector) : Prop :=
  framework.ControlledNearExtremalDbraneSetupAt sector ∧
    framework.independentEntropyAdditionExpected sector ∧
      framework.tDualityMapsAntibranesToMomentumStates sector ∧
        framework.NearExtremalMicroscopicCalculationAt sector ∧
          framework.microscopicEntropy .nearExtremal sector =
              nearExtremalEntropyFormula sector ∧
            framework.SelectedNearExtremalDbraneFormulaAt sector

theorem near_extremal_dbrane_inputs_establish_microscopic_entropy
    {sector : ChargeSector}
    (setup : framework.ControlledNearExtremalDbraneSetupAt sector)
    (addition : framework.independentEntropyAdditionExpected sector)
    (duality : framework.tDualityMapsAntibranesToMomentumStates sector)
    (calculation :
      framework.NearExtremalMicroscopicCalculationAt sector) :
    framework.EstablishedNearExtremalMicroscopicEntropyAt sector :=
  ⟨setup, addition, duality, calculation,
    (calculation setup addition duality).1,
    (calculation setup addition duality).2⟩

theorem near_extremal_dbrane_calculation_retains_source_formula
    {sector : ChargeSector}
    (setup : framework.ControlledNearExtremalDbraneSetupAt sector)
    (addition : framework.independentEntropyAdditionExpected sector)
    (duality : framework.tDualityMapsAntibranesToMomentumStates sector)
    (calculation :
      framework.NearExtremalMicroscopicCalculationAt sector) :
    framework.SelectedNearExtremalDbraneFormulaAt sector :=
  (calculation setup addition duality).2

theorem near_extremal_dbrane_inputs_and_source_formula_establish_microscopic_entropy
    {sector : ChargeSector}
    (setup : framework.ControlledNearExtremalDbraneSetupAt sector)
    (addition : framework.independentEntropyAdditionExpected sector)
    (duality : framework.tDualityMapsAntibranesToMomentumStates sector)
    (calculation :
      framework.NearExtremalMicroscopicCalculationAt sector)
    (formula : framework.SelectedNearExtremalDbraneFormulaAt sector) :
    framework.EstablishedNearExtremalMicroscopicEntropyAt sector :=
  ⟨setup, addition, duality, calculation,
    (calculation setup addition duality).1, formula⟩

def NearExtremalEntropyMatchCalculationAt
    (sector : ChargeSector) : Prop :=
  framework.EstablishedNearExtremalMacroscopicEntropyAt sector →
    framework.EstablishedNearExtremalMicroscopicEntropyAt sector →
      framework.sameD1D5MomentumSector sector →
        framework.nearExtremalComparisonControlled sector →
          framework.nearExtremalEntropyAgreement sector
            (framework.macroscopicEntropy .nearExtremal sector)
            (framework.microscopicEntropy .nearExtremal sector)

def NearExtremalEntropyMatchRouteApplicableAt
    (sector : ChargeSector) : Prop :=
  framework.EstablishedNearExtremalMacroscopicEntropyAt sector ∧
    framework.EstablishedNearExtremalMicroscopicEntropyAt sector ∧
      framework.sameD1D5MomentumSector sector ∧
        framework.nearExtremalComparisonControlled sector ∧
          framework.NearExtremalEntropyMatchCalculationAt sector

def EstablishedNearExtremalEntropyMatchAt
    (sector : ChargeSector) : Prop :=
  framework.NearExtremalEntropyMatchRouteApplicableAt sector ∧
    framework.nearExtremalEntropyAgreement sector
      (framework.macroscopicEntropy .nearExtremal sector)
      (framework.microscopicEntropy .nearExtremal sector)

theorem controlled_near_extremal_calculations_establish_entropy_match
    {sector : ChargeSector}
    (route : framework.NearExtremalEntropyMatchRouteApplicableAt sector) :
    framework.EstablishedNearExtremalEntropyMatchAt sector :=
  ⟨route, route.2.2.2.2 route.1 route.2.1 route.2.2.1 route.2.2.2.1⟩

def ThermalRadiationCalculationAt (sector : ChargeSector) : Prop :=
  framework.EstablishedNearExtremalMicroscopicEntropyAt sector →
    framework.oppositeMovingOpenStringsAnnihilateToClosedString sector →
      framework.thermalEnsembleApproximationApplicable sector →
        framework.emittedSpectrumThermal sector ∧
          framework.radiationAreaDependenceObtained sector ∧
            framework.emittedTemperature sector =
              hawkingTemperatureFormula sector

def ThermalRadiationRouteApplicableAt (sector : ChargeSector) : Prop :=
  framework.EstablishedNearExtremalMicroscopicEntropyAt sector ∧
    framework.oppositeMovingOpenStringsAnnihilateToClosedString sector ∧
      framework.thermalEnsembleApproximationApplicable sector ∧
        framework.ThermalRadiationCalculationAt sector

def EstablishedThermalRadiationAt (sector : ChargeSector) : Prop :=
  framework.ThermalRadiationRouteApplicableAt sector ∧
    framework.emittedSpectrumThermal sector ∧
      framework.radiationAreaDependenceObtained sector ∧
        framework.emittedTemperature sector =
          hawkingTemperatureFormula sector

theorem open_string_decay_establishes_thermal_temperature_match
    {sector : ChargeSector}
    (route : framework.ThermalRadiationRouteApplicableAt sector) :
    framework.EstablishedThermalRadiationAt sector := by
  have result := route.2.2.2 route.1 route.2.1 route.2.2.1
  exact ⟨route, result.1, result.2.1, result.2.2⟩

def ScopeQualificationsAt (sector : ChargeSector) : Prop :=
  framework.overallRadiationCoefficientNotCalculated sector ∧
    framework.allPolarizationChannelsNotEstablished sector ∧
      framework.veryNearExtremalStatisticsFail sector ∧
        framework.noInformationLossPresentedAsInterpretation sector ∧
          framework.universalInformationLossResolutionNotEstablished sector

def CompleteScopedResultAt (sector : ChargeSector) : Prop :=
  framework.EstablishedExtremalEntropyMatchAt sector ∧
    framework.EstablishedNearExtremalEntropyMatchAt sector ∧
      framework.EstablishedThermalRadiationAt sector ∧
        framework.ScopeQualificationsAt sector

theorem complete_argument_retains_calculations_and_scope
    {sector : ChargeSector}
    (extremal : framework.EstablishedExtremalEntropyMatchAt sector)
    (nearExtremal :
      framework.EstablishedNearExtremalEntropyMatchAt sector)
    (radiation : framework.EstablishedThermalRadiationAt sector)
    (scope : framework.ScopeQualificationsAt sector) :
    framework.CompleteScopedResultAt sector :=
  ⟨extremal, nearExtremal, radiation, scope⟩

def macroscopicRegime : ComparisonCase → ComparisonRegime
  | .extremal => .extremalGravity
  | .nearExtremal => .nearExtremalGravity

def microscopicRegime : ComparisonCase → ComparisonRegime
  | .extremal => .extremalDbrane
  | .nearExtremal => .nearExtremalDbrane

def entropyValue (case : ComparisonCase) (sector : ChargeSector) : Real :=
  match case with
  | .extremal => extremalEntropyFormula sector
  | .nearExtremal => nearExtremalEntropyFormula sector

/--
The source-native physical input boundary for either entropy comparison.
The extremal branch retains the selected supergravity and D1--D5 counting
setups; the near-extremal branch retains the balanced, uniformly weak-coupling
setup in which the paper controls non-BPS corrections. Entropy values,
comparison control, and agreement remain outputs.
-/
def SelectedBlackHoleDbraneEntropyComparisonSetupAt
    (case : ComparisonCase) (sector : ChargeSector) : Prop :=
  match case with
  | .extremal =>
      framework.ExtremalMacroscopicSetupAt sector ∧
        framework.ExtremalMicroscopicSetupAt sector ∧
          framework.sameD1D5MomentumSector sector
  | .nearExtremal =>
      framework.NearExtremalMacroscopicSetupAt sector ∧
        framework.ControlledNearExtremalDbraneSetupAt sector ∧
          framework.sameD1D5MomentumSector sector

def microstateEntropyContext
    (case : ComparisonCase) (sector : ChargeSector) :
    BlackHoleMicrostateEntropyContext
      MacroscopicDescription MicroscopicDescription ChargeSector Real
        ComparisonRegime where
  selectedMacroscopicDescription := .fiveDimensionalBlackHole
  selectedMicroscopicDescription := .d1D5OpenStrings
  selectedSector := sector
  selectedMacroscopicRegime := macroscopicRegime case
  selectedMicroscopicRegime := microscopicRegime case
  selectedMacroscopicEntropy := entropyValue case sector
  selectedMicroscopicEntropy := entropyValue case sector
  macroscopicValidity :=
    { validAt := fun description regime =>
        description = .fiveDimensionalBlackHole ∧
          regime = macroscopicRegime case ∧
            match case with
            | .extremal => framework.ExtremalMacroscopicSetupAt sector
            | .nearExtremal =>
                framework.NearExtremalMacroscopicSetupAt sector }
  microscopicValidity :=
    { validAt := fun description regime =>
        description = .d1D5OpenStrings ∧
          regime = microscopicRegime case ∧
            match case with
            | .extremal => framework.ExtremalMicroscopicSetupAt sector
            | .nearExtremal =>
                framework.ControlledNearExtremalDbraneSetupAt sector }
  macroscopicDescriptionRepresentsSector := fun description sector regime =>
    description = .fiveDimensionalBlackHole ∧
      regime = macroscopicRegime case ∧
        framework.sameD1D5MomentumSector sector
  microscopicDescriptionRepresentsSector := fun description sector regime =>
    description = .d1D5OpenStrings ∧
      regime = microscopicRegime case ∧
        framework.sameD1D5MomentumSector sector
  descriptionsRepresentSameConservedSector :=
    fun macroscopicDescription microscopicDescription sector =>
    macroscopicDescription = .fiveDimensionalBlackHole ∧
      microscopicDescription = .d1D5OpenStrings ∧
        framework.sameD1D5MomentumSector sector
  macroscopicEntropyCalculated := fun description sector regime value =>
    description = .fiveDimensionalBlackHole ∧
      regime = macroscopicRegime case ∧
        framework.macroscopicEntropy case sector = value
  microscopicEntropyCalculated := fun description sector regime value =>
    description = .d1D5OpenStrings ∧
      regime = microscopicRegime case ∧
        framework.microscopicEntropy case sector = value
  comparisonControlled :=
    fun macroscopicDescription microscopicDescription sector
        selectedMacroscopicRegime selectedMicroscopicRegime =>
    macroscopicDescription = .fiveDimensionalBlackHole ∧
      microscopicDescription = .d1D5OpenStrings ∧
        selectedMacroscopicRegime = macroscopicRegime case ∧
          selectedMicroscopicRegime = microscopicRegime case ∧
            match case with
            | .extremal => framework.extremalComparisonControlled sector
            | .nearExtremal =>
                framework.nearExtremalComparisonControlled sector
  entropyAgreementCalculated := fun sector macroEntropy microEntropy =>
    match case with
    | .extremal =>
        framework.extremalEntropyAgreement
          sector macroEntropy microEntropy
    | .nearExtremal =>
        framework.nearExtremalEntropyAgreement
          sector macroEntropy microEntropy

def sharedMicrostateEntropyModel
    (case : ComparisonCase) (sector : ChargeSector) :
    BlackHoleMicrostateEntropyModel
      MacroscopicDescription MicroscopicDescription ChargeSector Real
        ComparisonRegime :=
  (framework.microstateEntropyContext case sector).selectedModel

theorem microstate_entropy_model_retains_paper_semantics
    (case : ComparisonCase) (sector : ChargeSector) :
    (framework.microstateEntropyContext case sector)
      |>.SelectedBlackHoleMicrostateEntropySemanticsAt
        (framework.sharedMicrostateEntropyModel case sector) :=
  rfl

theorem paper_setup_makes_shared_selected_entropy_comparison_setup
    {case : ComparisonCase} {sector : ChargeSector}
    (setup :
      framework.SelectedBlackHoleDbraneEntropyComparisonSetupAt case sector) :
    (framework.microstateEntropyContext case sector)
      |>.SelectedEntropyComparisonSetupAt
        (framework.sharedMicrostateEntropyModel case sector) := by
  cases case with
  | extremal =>
      rcases setup with ⟨macroscopicSetup, microscopicSetup, sameSector⟩
      exact
        ⟨framework.microstate_entropy_model_retains_paper_semantics
            .extremal sector,
          ⟨⟨rfl, rfl, macroscopicSetup⟩,
            ⟨rfl, rfl, microscopicSetup⟩,
            ⟨rfl, rfl, sameSector⟩,
            ⟨rfl, rfl, sameSector⟩,
            ⟨rfl, rfl, sameSector⟩⟩⟩
  | nearExtremal =>
      rcases setup with ⟨macroscopicSetup, microscopicSetup, sameSector⟩
      exact
        ⟨framework.microstate_entropy_model_retains_paper_semantics
            .nearExtremal sector,
          ⟨⟨rfl, rfl, macroscopicSetup⟩,
            ⟨rfl, rfl, microscopicSetup⟩,
            ⟨rfl, rfl, sameSector⟩,
            ⟨rfl, rfl, sameSector⟩,
            ⟨rfl, rfl, sameSector⟩⟩⟩

theorem established_shared_match_exposes_selected_source_setup
    {case : ComparisonCase} {sector : ChargeSector}
    (established :
      (framework.microstateEntropyContext case sector)
        |>.EstablishedBlackHoleMicrostateEntropyMatchAt
          (framework.sharedMicrostateEntropyModel case sector)) :
    framework.SelectedBlackHoleDbraneEntropyComparisonSetupAt case sector := by
  have setup :=
    (framework.microstateEntropyContext case sector)
      |>.established_match_exposes_setup established
  cases case with
  | extremal =>
      exact ⟨setup.1.2.2, setup.2.1.2.2, setup.2.2.1.2.2⟩
  | nearExtremal =>
      exact ⟨setup.1.2.2, setup.2.1.2.2, setup.2.2.1.2.2⟩

/-!
The two source relations retain different raw calculations. The extremal
branch counts massless one-five open-string species and their asymptotic
partition function. The near-extremal branch instead uses a balanced,
uniformly weak setup, leading left/right excitations, independent entropy
addition, and T-duality for antibranes. Neither case contains an established
entropy or shared match.
-/
def callanMaldacenaMicrostateEntropyDerivationObtains
    (sector : ChargeSector) :
    CallanMaldacenaMicrostateEntropyDerivation -> Prop
  | .extremalOpenStringSpeciesAndPartitionCount =>
      framework.ExtremalMacroscopicRouteApplicableAt sector ∧
        framework.ExtremalMicroscopicRouteApplicableAt sector ∧
          framework.sameD1D5MomentumSector sector ∧
            framework.extremalComparisonControlled sector ∧
              framework.ExtremalEntropyMatchCalculationAt sector
  | .balancedNearExtremalExcitationAndDualityCount =>
      framework.NearExtremalMacroscopicSetupAt sector ∧
        framework.NearExtremalMacroscopicCalculationAt sector ∧
          framework.ControlledNearExtremalDbraneSetupAt sector ∧
            framework.independentEntropyAdditionExpected sector ∧
              framework.tDualityMapsAntibranesToMomentumStates sector ∧
                framework.NearExtremalMicroscopicCalculationAt sector ∧
                  framework.sameD1D5MomentumSector sector ∧
                    framework.nearExtremalComparisonControlled sector ∧
                      framework.NearExtremalEntropyMatchCalculationAt sector

theorem paper_inputs_make_shared_extremal_entropy_route_applicable
    {sector : ChargeSector}
    (macroscopic :
      framework.EstablishedExtremalMacroscopicEntropyAt sector)
    (microscopic :
      framework.EstablishedExtremalMicroscopicEntropyAt sector)
    (sameSector : framework.sameD1D5MomentumSector sector)
    (controlled : framework.extremalComparisonControlled sector)
    (agreement :
      framework.extremalEntropyAgreement sector
        (framework.macroscopicEntropy .extremal sector)
        (framework.microscopicEntropy .extremal sector)) :
    (framework.microstateEntropyContext .extremal sector)
      |>.BlackHoleMicrostateEntropyRouteApplicableAt
        (framework.sharedMicrostateEntropyModel .extremal sector) := by
  have sourceSetup :
      framework.SelectedBlackHoleDbraneEntropyComparisonSetupAt
        .extremal sector :=
    ⟨macroscopic.1.1, microscopic.1.1, sameSector⟩
  have sharedSetup :=
    framework.paper_setup_makes_shared_selected_entropy_comparison_setup
      sourceSetup
  apply
    (framework.microstateEntropyContext .extremal sector)
      |>.inputs_make_microstate_entropy_route_applicable
  · exact
      sharedSetup.1
  · exact
      sharedSetup.2
  · intro _
    exact ⟨rfl, rfl, macroscopic.2.1⟩
  · intro _
    exact ⟨rfl, rfl, microscopic.2.2.2.1⟩
  · intro _ _ _
    exact ⟨rfl, rfl, rfl, rfl, controlled⟩
  · intro _ _ _ _
    simpa [microstateEntropyContext, macroscopic.2.1,
      microscopic.2.2.2.1] using agreement

/-- The v1 pp. 7-8 extremal count directly derives the scoped entropy match. -/
theorem paper_inputs_realize_extremal_microstate_entropy_derivational_reduction
    {sector : ChargeSector}
    (macroscopic :
      framework.EstablishedExtremalMacroscopicEntropyAt sector)
    (microscopic :
      framework.EstablishedExtremalMicroscopicEntropyAt sector)
    (sameSector : framework.sameD1D5MomentumSector sector)
    (controlled : framework.extremalComparisonControlled sector)
    (agreement :
      framework.extremalEntropyAgreement sector
        (framework.macroscopicEntropy .extremal sector)
        (framework.microscopicEntropy .extremal sector)) :
    (framework.sharedMicrostateEntropyModel .extremal sector)
      |>.DirectMicrostateEntropyDerivationalReductionAt :=
  (framework.microstateEntropyContext .extremal sector)
    |>.applicable_route_realizes_microstate_entropy_derivational_reduction
      (framework.paper_inputs_make_shared_extremal_entropy_route_applicable
        macroscopic microscopic sameSector controlled agreement)

/-!
The v1 pp. 7-8 extremal open-string count structurally explains the selected
scoped entropy agreement directly from the raw route, without consuming an
established match or reduction wrapper.
-/
theorem
    paper_inputs_realize_structural_extremal_microstate_entropy_explanation
    {sector : ChargeSector}
    (macroscopic :
      framework.EstablishedExtremalMacroscopicEntropyAt sector)
    (microscopic :
      framework.EstablishedExtremalMicroscopicEntropyAt sector)
    (sameSector : framework.sameD1D5MomentumSector sector)
    (controlled : framework.extremalComparisonControlled sector)
    (agreement :
      framework.extremalEntropyAgreement sector
        (framework.macroscopicEntropy .extremal sector)
        (framework.microscopicEntropy .extremal sector)) :
    (framework.microstateEntropyContext .extremal sector)
      |>.DirectStructuralBlackHoleMicrostateEntropyExplanationAt
        (framework.sharedMicrostateEntropyModel .extremal sector) :=
  (framework.microstateEntropyContext .extremal sector)
    |>.applicable_route_realizes_structural_black_hole_microstate_entropy_explanation
      (framework.paper_inputs_make_shared_extremal_entropy_route_applicable
        macroscopic microscopic sameSector controlled agreement)

/-!
Original v1 pp. 4-8: the horizon-area route and the massless one-five
open-string species plus partition-function calculation realize the extremal
source-sensitive reduction from raw inputs.
-/
theorem
    paper_inputs_realize_source_extremal_microstate_entropy_derivational_reduction
    {sector : ChargeSector}
    (macroscopicRoute :
      framework.ExtremalMacroscopicRouteApplicableAt sector)
    (microscopicRoute :
      framework.ExtremalMicroscopicRouteApplicableAt sector)
    (sameSector : framework.sameD1D5MomentumSector sector)
    (controlled : framework.extremalComparisonControlled sector)
    (agreementCalculation :
      framework.ExtremalEntropyMatchCalculationAt sector) :
    (framework.sharedMicrostateEntropyModel .extremal sector)
      |>.DirectSourceMicrostateEntropyDerivationalReductionAt
        CallanMaldacenaMicrostateEntropyDerivation.extremalOpenStringSpeciesAndPartitionCount
        (framework.callanMaldacenaMicrostateEntropyDerivationObtains sector) := by
  have macroscopic :=
    framework.extremal_gravity_inputs_establish_macroscopic_entropy
      macroscopicRoute
  have microscopic :=
    framework.extremal_dbrane_inputs_establish_microscopic_entropy
      microscopicRoute
  have agreement :=
    agreementCalculation macroscopic microscopic sameSector controlled
  have route :=
    framework.paper_inputs_make_shared_extremal_entropy_route_applicable
      macroscopic microscopic sameSector controlled agreement
  exact
    (framework.microstateEntropyContext .extremal sector)
      |>.source_derivation_and_applicable_route_realize_source_microstate_entropy_derivational_reduction
        (framework.sharedMicrostateEntropyModel .extremal sector)
        CallanMaldacenaMicrostateEntropyDerivation.extremalOpenStringSpeciesAndPartitionCount
        (framework.callanMaldacenaMicrostateEntropyDerivationObtains sector)
        ⟨macroscopicRoute, microscopicRoute, sameSector, controlled,
          agreementCalculation⟩
        route

/-!
Original v1 pp. 4-8: the horizon route and massless one-five open-string
species plus partition count source-sensitively explain the extremal scoped
agreement while retaining that microscopic derivation.
-/
theorem
    paper_inputs_realize_source_structural_extremal_microstate_entropy_explanation
    {sector : ChargeSector}
    (macroscopicRoute :
      framework.ExtremalMacroscopicRouteApplicableAt sector)
    (microscopicRoute :
      framework.ExtremalMicroscopicRouteApplicableAt sector)
    (sameSector : framework.sameD1D5MomentumSector sector)
    (controlled : framework.extremalComparisonControlled sector)
    (agreementCalculation :
      framework.ExtremalEntropyMatchCalculationAt sector) :
    (framework.microstateEntropyContext .extremal sector)
      |>.DirectSourceStructuralBlackHoleMicrostateEntropyExplanationAt
        (framework.sharedMicrostateEntropyModel .extremal sector)
        CallanMaldacenaMicrostateEntropyDerivation.extremalOpenStringSpeciesAndPartitionCount
        (framework.callanMaldacenaMicrostateEntropyDerivationObtains sector) := by
  have macroscopic :=
    framework.extremal_gravity_inputs_establish_macroscopic_entropy
      macroscopicRoute
  have microscopic :=
    framework.extremal_dbrane_inputs_establish_microscopic_entropy
      microscopicRoute
  have agreement :=
    agreementCalculation macroscopic microscopic sameSector controlled
  have route :=
    framework.paper_inputs_make_shared_extremal_entropy_route_applicable
      macroscopic microscopic sameSector controlled agreement
  exact
    (framework.microstateEntropyContext .extremal sector)
      |>.source_derivation_and_applicable_route_realize_source_structural_black_hole_microstate_entropy_explanation
        (framework.sharedMicrostateEntropyModel .extremal sector)
        CallanMaldacenaMicrostateEntropyDerivation.extremalOpenStringSpeciesAndPartitionCount
        (framework.callanMaldacenaMicrostateEntropyDerivationObtains sector)
        ⟨macroscopicRoute, microscopicRoute, sameSector, controlled,
          agreementCalculation⟩
        route

theorem paper_inputs_realize_shared_extremal_entropy_match
    {sector : ChargeSector}
    (macroscopic :
      framework.EstablishedExtremalMacroscopicEntropyAt sector)
    (microscopic :
      framework.EstablishedExtremalMicroscopicEntropyAt sector)
    (sameSector : framework.sameD1D5MomentumSector sector)
    (controlled : framework.extremalComparisonControlled sector)
    (agreement :
      framework.extremalEntropyAgreement sector
        (framework.macroscopicEntropy .extremal sector)
        (framework.microscopicEntropy .extremal sector)) :
    (framework.microstateEntropyContext .extremal sector)
      |>.EstablishedBlackHoleMicrostateEntropyMatchAt
        (framework.sharedMicrostateEntropyModel .extremal sector) :=
  (framework.microstateEntropyContext .extremal sector)
    |>.applicable_route_establishes_microstate_entropy_match
      (framework.paper_inputs_make_shared_extremal_entropy_route_applicable
        macroscopic microscopic sameSector controlled agreement)

/-
Source: original v1 PDF pp. 7-8. D1-D5-momentum state counting gives the
extremal entropy in the same selected charge sector.
-/
theorem paper_inputs_exhibit_nonvacuous_shared_extremal_entropy_match
    {sector : ChargeSector}
    (macroscopic :
      framework.EstablishedExtremalMacroscopicEntropyAt sector)
    (microscopic :
      framework.EstablishedExtremalMicroscopicEntropyAt sector)
    (sameSector : framework.sameD1D5MomentumSector sector)
    (controlled : framework.extremalComparisonControlled sector)
    (agreement :
      framework.extremalEntropyAgreement sector
        (framework.macroscopicEntropy .extremal sector)
        (framework.microscopicEntropy .extremal sector)) :
    (framework.sharedMicrostateEntropyModel .extremal sector)
      |>.NonvacuousBlackHoleMicrostateEntropyMatchAt := by
  exact
    (framework.microstateEntropyContext .extremal sector)
      |>.established_match_exhibits_nonvacuous_microstate_entropy_match
        (paper_inputs_realize_shared_extremal_entropy_match
          framework macroscopic microscopic sameSector controlled agreement)

theorem paper_inputs_make_shared_near_extremal_entropy_route_applicable
    {sector : ChargeSector}
    (macroscopic :
      framework.EstablishedNearExtremalMacroscopicEntropyAt sector)
    (microscopic :
      framework.EstablishedNearExtremalMicroscopicEntropyAt sector)
    (sameSector : framework.sameD1D5MomentumSector sector)
    (controlled : framework.nearExtremalComparisonControlled sector)
    (agreement :
      framework.nearExtremalEntropyAgreement sector
        (framework.macroscopicEntropy .nearExtremal sector)
        (framework.microscopicEntropy .nearExtremal sector)) :
    (framework.microstateEntropyContext .nearExtremal sector)
      |>.BlackHoleMicrostateEntropyRouteApplicableAt
        (framework.sharedMicrostateEntropyModel .nearExtremal sector) := by
  have sourceSetup :
      framework.SelectedBlackHoleDbraneEntropyComparisonSetupAt
        .nearExtremal sector :=
    ⟨macroscopic.1, microscopic.1, sameSector⟩
  have sharedSetup :=
    framework.paper_setup_makes_shared_selected_entropy_comparison_setup
      sourceSetup
  apply
    (framework.microstateEntropyContext .nearExtremal sector)
      |>.inputs_make_microstate_entropy_route_applicable
  · exact
      sharedSetup.1
  · exact
      sharedSetup.2
  · intro _
    exact ⟨rfl, rfl, macroscopic.2.2.1⟩
  · intro _
    exact ⟨rfl, rfl, microscopic.2.2.2.2.1⟩
  · intro _ _ _
    exact ⟨rfl, rfl, rfl, rfl, controlled⟩
  · intro _ _ _ _
    simpa [microstateEntropyContext, macroscopic.2.2.1,
      microscopic.2.2.2.2.1] using agreement

/--
The balanced v1 pp. 9-11 near-extremal route directly derives only the scoped
entropy increment agreement; later radiation and information claims remain
outside the reduction.
-/
theorem
    paper_inputs_realize_near_extremal_microstate_entropy_derivational_reduction
    {sector : ChargeSector}
    (macroscopic :
      framework.EstablishedNearExtremalMacroscopicEntropyAt sector)
    (microscopic :
      framework.EstablishedNearExtremalMicroscopicEntropyAt sector)
    (sameSector : framework.sameD1D5MomentumSector sector)
    (controlled : framework.nearExtremalComparisonControlled sector)
    (agreement :
      framework.nearExtremalEntropyAgreement sector
        (framework.macroscopicEntropy .nearExtremal sector)
        (framework.microscopicEntropy .nearExtremal sector)) :
    (framework.sharedMicrostateEntropyModel .nearExtremal sector)
      |>.DirectMicrostateEntropyDerivationalReductionAt :=
  (framework.microstateEntropyContext .nearExtremal sector)
    |>.applicable_route_realizes_microstate_entropy_derivational_reduction
      (framework.paper_inputs_make_shared_near_extremal_entropy_route_applicable
        macroscopic microscopic sameSector controlled agreement)

/-!
The balanced v1 pp. 9-11 near-extremal route structurally explains only the
selected entropy-increment agreement directly from its raw route; later
radiation and information claims remain outside this explanation.
-/
theorem
    paper_inputs_realize_structural_near_extremal_microstate_entropy_explanation
    {sector : ChargeSector}
    (macroscopic :
      framework.EstablishedNearExtremalMacroscopicEntropyAt sector)
    (microscopic :
      framework.EstablishedNearExtremalMicroscopicEntropyAt sector)
    (sameSector : framework.sameD1D5MomentumSector sector)
    (controlled : framework.nearExtremalComparisonControlled sector)
    (agreement :
      framework.nearExtremalEntropyAgreement sector
        (framework.macroscopicEntropy .nearExtremal sector)
        (framework.microscopicEntropy .nearExtremal sector)) :
    (framework.microstateEntropyContext .nearExtremal sector)
      |>.DirectStructuralBlackHoleMicrostateEntropyExplanationAt
        (framework.sharedMicrostateEntropyModel .nearExtremal sector) :=
  (framework.microstateEntropyContext .nearExtremal sector)
    |>.applicable_route_realizes_structural_black_hole_microstate_entropy_explanation
      (framework.paper_inputs_make_shared_near_extremal_entropy_route_applicable
        macroscopic microscopic sameSector controlled agreement)

/-!
Original v1 pp. 9-11: the balanced non-BPS setup, leading chiral excitation
count, independent entropy additions, and T-duality antibrane count realize a
second source-sensitive reduction distinct from the extremal BPS count.
-/
theorem
    paper_inputs_realize_source_near_extremal_microstate_entropy_derivational_reduction
    {sector : ChargeSector}
    (macroscopicSetup : framework.NearExtremalMacroscopicSetupAt sector)
    (macroscopicCalculation :
      framework.NearExtremalMacroscopicCalculationAt sector)
    (microscopicSetup :
      framework.ControlledNearExtremalDbraneSetupAt sector)
    (addition : framework.independentEntropyAdditionExpected sector)
    (duality : framework.tDualityMapsAntibranesToMomentumStates sector)
    (microscopicCalculation :
      framework.NearExtremalMicroscopicCalculationAt sector)
    (sameSector : framework.sameD1D5MomentumSector sector)
    (controlled : framework.nearExtremalComparisonControlled sector)
    (agreementCalculation :
      framework.NearExtremalEntropyMatchCalculationAt sector) :
    (framework.sharedMicrostateEntropyModel .nearExtremal sector)
      |>.DirectSourceMicrostateEntropyDerivationalReductionAt
        CallanMaldacenaMicrostateEntropyDerivation.balancedNearExtremalExcitationAndDualityCount
        (framework.callanMaldacenaMicrostateEntropyDerivationObtains sector) := by
  have macroscopic :=
    framework.near_extremal_gravity_inputs_establish_macroscopic_entropy
      macroscopicSetup macroscopicCalculation
  have microscopic :=
    framework.near_extremal_dbrane_inputs_establish_microscopic_entropy
      microscopicSetup addition duality microscopicCalculation
  have agreement :=
    agreementCalculation macroscopic microscopic sameSector controlled
  have route :=
    framework.paper_inputs_make_shared_near_extremal_entropy_route_applicable
      macroscopic microscopic sameSector controlled agreement
  exact
    (framework.microstateEntropyContext .nearExtremal sector)
      |>.source_derivation_and_applicable_route_realize_source_microstate_entropy_derivational_reduction
        (framework.sharedMicrostateEntropyModel .nearExtremal sector)
        CallanMaldacenaMicrostateEntropyDerivation.balancedNearExtremalExcitationAndDualityCount
        (framework.callanMaldacenaMicrostateEntropyDerivationObtains sector)
        ⟨macroscopicSetup, macroscopicCalculation, microscopicSetup, addition,
          duality, microscopicCalculation, sameSector, controlled,
            agreementCalculation⟩
        route

/-!
Original v1 pp. 9-11: the balanced non-BPS setup, chiral excitation count,
independent entropy addition, and T-duality antibrane count source-sensitively
explain the near-extremal scoped agreement as a distinct derivation.
-/
theorem
    paper_inputs_realize_source_structural_near_extremal_microstate_entropy_explanation
    {sector : ChargeSector}
    (macroscopicSetup : framework.NearExtremalMacroscopicSetupAt sector)
    (macroscopicCalculation :
      framework.NearExtremalMacroscopicCalculationAt sector)
    (microscopicSetup :
      framework.ControlledNearExtremalDbraneSetupAt sector)
    (addition : framework.independentEntropyAdditionExpected sector)
    (duality : framework.tDualityMapsAntibranesToMomentumStates sector)
    (microscopicCalculation :
      framework.NearExtremalMicroscopicCalculationAt sector)
    (sameSector : framework.sameD1D5MomentumSector sector)
    (controlled : framework.nearExtremalComparisonControlled sector)
    (agreementCalculation :
      framework.NearExtremalEntropyMatchCalculationAt sector) :
    (framework.microstateEntropyContext .nearExtremal sector)
      |>.DirectSourceStructuralBlackHoleMicrostateEntropyExplanationAt
        (framework.sharedMicrostateEntropyModel .nearExtremal sector)
        CallanMaldacenaMicrostateEntropyDerivation.balancedNearExtremalExcitationAndDualityCount
        (framework.callanMaldacenaMicrostateEntropyDerivationObtains sector) := by
  have macroscopic :=
    framework.near_extremal_gravity_inputs_establish_macroscopic_entropy
      macroscopicSetup macroscopicCalculation
  have microscopic :=
    framework.near_extremal_dbrane_inputs_establish_microscopic_entropy
      microscopicSetup addition duality microscopicCalculation
  have agreement :=
    agreementCalculation macroscopic microscopic sameSector controlled
  have route :=
    framework.paper_inputs_make_shared_near_extremal_entropy_route_applicable
      macroscopic microscopic sameSector controlled agreement
  exact
    (framework.microstateEntropyContext .nearExtremal sector)
      |>.source_derivation_and_applicable_route_realize_source_structural_black_hole_microstate_entropy_explanation
        (framework.sharedMicrostateEntropyModel .nearExtremal sector)
        CallanMaldacenaMicrostateEntropyDerivation.balancedNearExtremalExcitationAndDualityCount
        (framework.callanMaldacenaMicrostateEntropyDerivationObtains sector)
        ⟨macroscopicSetup, macroscopicCalculation, microscopicSetup, addition,
          duality, microscopicCalculation, sameSector, controlled,
            agreementCalculation⟩
        route

theorem paper_inputs_realize_shared_near_extremal_entropy_match
    {sector : ChargeSector}
    (macroscopic :
      framework.EstablishedNearExtremalMacroscopicEntropyAt sector)
    (microscopic :
      framework.EstablishedNearExtremalMicroscopicEntropyAt sector)
    (sameSector : framework.sameD1D5MomentumSector sector)
    (controlled : framework.nearExtremalComparisonControlled sector)
    (agreement :
      framework.nearExtremalEntropyAgreement sector
        (framework.macroscopicEntropy .nearExtremal sector)
        (framework.microscopicEntropy .nearExtremal sector)) :
    (framework.microstateEntropyContext .nearExtremal sector)
      |>.EstablishedBlackHoleMicrostateEntropyMatchAt
        (framework.sharedMicrostateEntropyModel .nearExtremal sector) :=
  (framework.microstateEntropyContext .nearExtremal sector)
    |>.applicable_route_establishes_microstate_entropy_match
      (framework.paper_inputs_make_shared_near_extremal_entropy_route_applicable
        macroscopic microscopic sameSector controlled agreement)

/-
Source: original v1 PDF pp. 9-11. The balanced setup makes the non-BPS
corrections controllable and yields the same near-extremal entropy increment.
-/
theorem paper_inputs_exhibit_nonvacuous_shared_near_extremal_entropy_match
    {sector : ChargeSector}
    (macroscopic :
      framework.EstablishedNearExtremalMacroscopicEntropyAt sector)
    (microscopic :
      framework.EstablishedNearExtremalMicroscopicEntropyAt sector)
    (sameSector : framework.sameD1D5MomentumSector sector)
    (controlled : framework.nearExtremalComparisonControlled sector)
    (agreement :
      framework.nearExtremalEntropyAgreement sector
        (framework.macroscopicEntropy .nearExtremal sector)
        (framework.microscopicEntropy .nearExtremal sector)) :
    (framework.sharedMicrostateEntropyModel .nearExtremal sector)
      |>.NonvacuousBlackHoleMicrostateEntropyMatchAt := by
  exact
    (framework.microstateEntropyContext .nearExtremal sector)
      |>.established_match_exhibits_nonvacuous_microstate_entropy_match
        (paper_inputs_realize_shared_near_extremal_entropy_match
          framework macroscopic microscopic sameSector controlled agreement)

def microstateEntropyInterpretation
    (case : ComparisonCase) (sector : ChargeSector) :
    BlackHoleMicrostateEntropyInterpretation
      Theory World MacroscopicDescription MicroscopicDescription
        ChargeSector Real ComparisonRegime where
  theoryUsesEntropyModel := fun theory model =>
    theory = .typeIIBOnFiveTorus ∧
      model = framework.sharedMicrostateEntropyModel case sector
  entropyModelRepresentsWorld := fun model world =>
    world = .selectedD1D5PSector ∧
      model = framework.sharedMicrostateEntropyModel case sector
  theoryClaim := fun _theory model claim =>
    (framework.microstateEntropyContext case sector).ClaimHoldsAt model claim
  physicalClaim := fun _world model claim =>
    (framework.microstateEntropyContext case sector).ClaimHoldsAt model claim

/--
The v1 abstract and Introduction select type IIB on `T5` and the
D1--D5--momentum sector before the extremal or near-extremal entropy
calculation. The case-indexed source setup retains the corresponding
gravitational and microscopic assumptions. Together with model use, world
representation, and conditional transfer, it grounds each model without
consuming entropy-match outputs.
-/
theorem microstate_entropy_model_inputs_establish_grounding
    (case : ComparisonCase) (sector : ChargeSector)
    (setup :
      framework.SelectedBlackHoleDbraneEntropyComparisonSetupAt case sector) :
    (framework.microstateEntropyContext case sector)
      |>.TheoryModelGroundingAt
        (framework.microstateEntropyInterpretation case sector)
        .typeIIBOnFiveTorus .selectedD1D5PSector
        (framework.sharedMicrostateEntropyModel case sector) := by
  apply
    (framework.microstateEntropyContext case sector)
      |>.theory_model_inputs_establish_grounding
  · exact
      framework.microstate_entropy_model_retains_paper_semantics case sector
  · exact
      framework.paper_setup_makes_shared_selected_entropy_comparison_setup
        setup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem established_shared_entropy_match_establishes_grounded_match
    (case : ComparisonCase)
    (sector : ChargeSector)
    (established :
      (framework.microstateEntropyContext case sector)
        |>.EstablishedBlackHoleMicrostateEntropyMatchAt
          (framework.sharedMicrostateEntropyModel case sector)) :
    (framework.microstateEntropyContext case sector)
      |>.TheoryModelGroundedBlackHoleMicrostateEntropyMatchAt
        (framework.microstateEntropyInterpretation case sector)
        .typeIIBOnFiveTorus .selectedD1D5PSector
        (framework.sharedMicrostateEntropyModel case sector) := by
  exact
    (framework.microstateEntropyContext case sector)
      |>.established_match_and_grounding_establish_grounded_match
        established
        (framework.microstate_entropy_model_inputs_establish_grounding
          case sector
          (framework.established_shared_match_exposes_selected_source_setup
            established))

theorem grounded_shared_entropy_match_transfers_every_claim
    (case : ComparisonCase)
    (sector : ChargeSector)
    (grounded :
      (framework.microstateEntropyContext case sector)
        |>.TheoryModelGroundedBlackHoleMicrostateEntropyMatchAt
          (framework.microstateEntropyInterpretation case sector)
          .typeIIBOnFiveTorus .selectedD1D5PSector
          (framework.sharedMicrostateEntropyModel case sector)) :
    ∀ claim,
      ((framework.microstateEntropyContext case sector
          |>.toTheoryModelContext
            (framework.microstateEntropyInterpretation case sector))
          |>.theoryEntails
            (BlackHoleMicrostateEntropyContext.entropyTheoryAt
              Theory.typeIIBOnFiveTorus
              (framework.sharedMicrostateEntropyModel case sector))
            claim ()) ∧
        ((framework.microstateEntropyContext case sector
          |>.toTheoryModelContext
            (framework.microstateEntropyInterpretation case sector))
          |>.trueIn
            (BlackHoleMicrostateEntropyContext.entropyWorldAt
              World.selectedD1D5PSector
              (framework.sharedMicrostateEntropyModel case sector))
            claim ()) :=
  (framework.microstateEntropyContext case sector)
    |>.grounded_match_transfers_all_claims_to_theory_and_world grounded

namespace Countermodels

structure ReducedCallanMaldacenaEntropyReadout where
  onebraneChargeValue : Nat
  fivebraneChargeValue : Nat
  momentumQuantumValue : Nat
  entropyNormalizationSquaredValue : Real
  extremalMacroscopicEntropySquaredValue : Real
  extremalMicroscopicEntropySquaredValue : Real
  extremalMacroscopicResidualValue : Real
  extremalMicroscopicResidualValue : Real
  rightMovingExcitationValue : Real
  antiOnebraneExcitationValue : Real
  antiFivebraneExcitationValue : Real
  rightMovingEntropyContributionValue : Real
  antiOnebraneEntropyContributionValue : Real
  antiFivebraneEntropyContributionValue : Real
  totalRelativeEntropyIncreaseValue : Real
  nearExtremalControlResidualValue : Real
  dualityResidualValue : Real
  independentAdditionResidualValue : Real
  hawkingTemperatureValue : Real
  emittedTemperatureValue : Real
  temperatureMatchResidualValue : Real
  radiationAreaCoefficientValue : Real
  blackBodyCoefficientValue : Real
  radiationNormalizationResidualValue : Real
  selectedHorizonStateCountValue : Nat
  perturbativeHorizonDynamicsResidualValue : Real
  comparisonSectorInformationResidualValue : Real

def ReducedCallanMaldacenaEntropyReadout.HasExtremalAgreementAt
    (readout : ReducedCallanMaldacenaEntropyReadout) : Prop :=
  0 < readout.onebraneChargeValue ∧
    0 < readout.fivebraneChargeValue ∧
      0 < readout.momentumQuantumValue ∧
        0 < readout.entropyNormalizationSquaredValue ∧
          readout.extremalMacroscopicEntropySquaredValue =
              readout.entropyNormalizationSquaredValue *
                  (readout.onebraneChargeValue : Real) *
                  (readout.fivebraneChargeValue : Real) *
                  (readout.momentumQuantumValue : Real) +
                readout.extremalMacroscopicResidualValue ∧
            readout.extremalMicroscopicEntropySquaredValue =
                readout.entropyNormalizationSquaredValue *
                    (readout.onebraneChargeValue : Real) *
                    (readout.fivebraneChargeValue : Real) *
                    (readout.momentumQuantumValue : Real) +
                  readout.extremalMicroscopicResidualValue ∧
              readout.extremalMacroscopicResidualValue = 0 ∧
                readout.extremalMicroscopicResidualValue = 0

def ReducedCallanMaldacenaEntropyReadout.HasNearExtremalControlAt
    (readout : ReducedCallanMaldacenaEntropyReadout) : Prop :=
  0 < readout.rightMovingExcitationValue ∧
    0 < readout.antiOnebraneExcitationValue ∧
      0 < readout.antiFivebraneExcitationValue ∧
        readout.rightMovingExcitationValue /
            (readout.momentumQuantumValue : Real) =
          readout.antiOnebraneExcitationValue /
            (readout.onebraneChargeValue : Real) ∧
          readout.antiOnebraneExcitationValue /
              (readout.onebraneChargeValue : Real) =
            readout.antiFivebraneExcitationValue /
              (readout.fivebraneChargeValue : Real) ∧
            readout.nearExtremalControlResidualValue = 0

def ReducedCallanMaldacenaEntropyReadout.HasTDualityMotivationAt
    (readout : ReducedCallanMaldacenaEntropyReadout) : Prop :=
  0 < readout.onebraneChargeValue ∧
    0 < readout.fivebraneChargeValue ∧
      readout.dualityResidualValue = 0

def ReducedCallanMaldacenaEntropyReadout.HasIndependentEntropyAdditionAt
    (readout : ReducedCallanMaldacenaEntropyReadout) : Prop :=
  readout.rightMovingEntropyContributionValue ^ 2 =
      readout.rightMovingExcitationValue /
        (readout.momentumQuantumValue : Real) ∧
    readout.antiOnebraneEntropyContributionValue ^ 2 =
        readout.antiOnebraneExcitationValue /
          (readout.onebraneChargeValue : Real) ∧
      readout.antiFivebraneEntropyContributionValue ^ 2 =
          readout.antiFivebraneExcitationValue /
            (readout.fivebraneChargeValue : Real) ∧
        readout.totalRelativeEntropyIncreaseValue =
            readout.rightMovingEntropyContributionValue +
              readout.antiOnebraneEntropyContributionValue +
              readout.antiFivebraneEntropyContributionValue +
              readout.independentAdditionResidualValue ∧
          readout.independentAdditionResidualValue = 0

def ReducedCallanMaldacenaEntropyReadout.HasTemperatureMatchAt
    (readout : ReducedCallanMaldacenaEntropyReadout) : Prop :=
  0 < readout.hawkingTemperatureValue ∧
    readout.hawkingTemperatureValue =
        readout.emittedTemperatureValue +
          readout.temperatureMatchResidualValue ∧
      readout.temperatureMatchResidualValue = 0

def ReducedCallanMaldacenaEntropyReadout.HasRadiationNormalizationAt
    (readout : ReducedCallanMaldacenaEntropyReadout) : Prop :=
  readout.radiationAreaCoefficientValue =
      readout.blackBodyCoefficientValue +
        readout.radiationNormalizationResidualValue ∧
    readout.radiationNormalizationResidualValue = 0

def ReducedCallanMaldacenaEntropyReadout.HasHorizonStateInterpretationAt
    (readout : ReducedCallanMaldacenaEntropyReadout) : Prop :=
  0 < readout.selectedHorizonStateCountValue ∧
    readout.perturbativeHorizonDynamicsResidualValue = 0

def ReducedCallanMaldacenaEntropyReadout.HasUniversalInformationResolutionAt
    (readout : ReducedCallanMaldacenaEntropyReadout) : Prop :=
  readout.comparisonSectorInformationResidualValue = 0

def completeReducedCallanMaldacenaEntropyReadout :
    ReducedCallanMaldacenaEntropyReadout where
  onebraneChargeValue := 1
  fivebraneChargeValue := 1
  momentumQuantumValue := 1
  entropyNormalizationSquaredValue := 1
  extremalMacroscopicEntropySquaredValue := 1
  extremalMicroscopicEntropySquaredValue := 1
  extremalMacroscopicResidualValue := 0
  extremalMicroscopicResidualValue := 0
  rightMovingExcitationValue := 1 / 4
  antiOnebraneExcitationValue := 1 / 4
  antiFivebraneExcitationValue := 1 / 4
  rightMovingEntropyContributionValue := 1 / 2
  antiOnebraneEntropyContributionValue := 1 / 2
  antiFivebraneEntropyContributionValue := 1 / 2
  totalRelativeEntropyIncreaseValue := 3 / 2
  nearExtremalControlResidualValue := 0
  dualityResidualValue := 0
  independentAdditionResidualValue := 0
  hawkingTemperatureValue := 1
  emittedTemperatureValue := 1
  temperatureMatchResidualValue := 0
  radiationAreaCoefficientValue := 1
  blackBodyCoefficientValue := 1
  radiationNormalizationResidualValue := 0
  selectedHorizonStateCountValue := 2
  perturbativeHorizonDynamicsResidualValue := 0
  comparisonSectorInformationResidualValue := 1

def extremalAgreementWithoutNearExtremalControl :
    ReducedCallanMaldacenaEntropyReadout :=
  { completeReducedCallanMaldacenaEntropyReadout with
    nearExtremalControlResidualValue := 1 }

def dualityMotivationWithoutIndependentAddition :
    ReducedCallanMaldacenaEntropyReadout :=
  { completeReducedCallanMaldacenaEntropyReadout with
    independentAdditionResidualValue := 1 }

def temperatureMatchWithoutRadiationNormalization :
    ReducedCallanMaldacenaEntropyReadout :=
  { completeReducedCallanMaldacenaEntropyReadout with
    blackBodyCoefficientValue := 2
    radiationNormalizationResidualValue := -1 }

theorem complete_reduced_callan_maldacena_readout_realizes_source_boundaries :
    ReducedCallanMaldacenaEntropyReadout.HasExtremalAgreementAt
        completeReducedCallanMaldacenaEntropyReadout ∧
      ReducedCallanMaldacenaEntropyReadout.HasNearExtremalControlAt
          completeReducedCallanMaldacenaEntropyReadout ∧
        ReducedCallanMaldacenaEntropyReadout.HasTDualityMotivationAt
            completeReducedCallanMaldacenaEntropyReadout ∧
          ReducedCallanMaldacenaEntropyReadout.HasIndependentEntropyAdditionAt
              completeReducedCallanMaldacenaEntropyReadout ∧
            ReducedCallanMaldacenaEntropyReadout.HasTemperatureMatchAt
              completeReducedCallanMaldacenaEntropyReadout := by
  norm_num [ReducedCallanMaldacenaEntropyReadout.HasExtremalAgreementAt,
    ReducedCallanMaldacenaEntropyReadout.HasNearExtremalControlAt,
    ReducedCallanMaldacenaEntropyReadout.HasTDualityMotivationAt,
    ReducedCallanMaldacenaEntropyReadout.HasIndependentEntropyAdditionAt,
    ReducedCallanMaldacenaEntropyReadout.HasTemperatureMatchAt,
    completeReducedCallanMaldacenaEntropyReadout]

theorem extremal_agreement_does_not_supply_near_extremal_control :
    ReducedCallanMaldacenaEntropyReadout.HasExtremalAgreementAt
        extremalAgreementWithoutNearExtremalControl ∧
      ¬ReducedCallanMaldacenaEntropyReadout.HasNearExtremalControlAt
        extremalAgreementWithoutNearExtremalControl := by
  norm_num [ReducedCallanMaldacenaEntropyReadout.HasExtremalAgreementAt,
    ReducedCallanMaldacenaEntropyReadout.HasNearExtremalControlAt,
    extremalAgreementWithoutNearExtremalControl,
    completeReducedCallanMaldacenaEntropyReadout]

theorem t_duality_motivation_does_not_prove_independent_entropy_addition :
    ReducedCallanMaldacenaEntropyReadout.HasTDualityMotivationAt
        dualityMotivationWithoutIndependentAddition ∧
      ¬ReducedCallanMaldacenaEntropyReadout.HasIndependentEntropyAdditionAt
        dualityMotivationWithoutIndependentAddition := by
  norm_num [ReducedCallanMaldacenaEntropyReadout.HasTDualityMotivationAt,
    ReducedCallanMaldacenaEntropyReadout.HasIndependentEntropyAdditionAt,
    dualityMotivationWithoutIndependentAddition,
    completeReducedCallanMaldacenaEntropyReadout]

theorem temperature_match_does_not_supply_radiation_normalization :
    ReducedCallanMaldacenaEntropyReadout.HasTemperatureMatchAt
        temperatureMatchWithoutRadiationNormalization ∧
      ¬ReducedCallanMaldacenaEntropyReadout.HasRadiationNormalizationAt
        temperatureMatchWithoutRadiationNormalization := by
  norm_num [ReducedCallanMaldacenaEntropyReadout.HasTemperatureMatchAt,
    ReducedCallanMaldacenaEntropyReadout.HasRadiationNormalizationAt,
    temperatureMatchWithoutRadiationNormalization,
    completeReducedCallanMaldacenaEntropyReadout]

theorem perturbative_horizon_state_interpretation_is_not_universal_resolution :
    ReducedCallanMaldacenaEntropyReadout.HasHorizonStateInterpretationAt
        completeReducedCallanMaldacenaEntropyReadout ∧
      ¬ReducedCallanMaldacenaEntropyReadout.HasUniversalInformationResolutionAt
        completeReducedCallanMaldacenaEntropyReadout := by
  norm_num [ReducedCallanMaldacenaEntropyReadout.HasHorizonStateInterpretationAt,
    ReducedCallanMaldacenaEntropyReadout.HasUniversalInformationResolutionAt,
    completeReducedCallanMaldacenaEntropyReadout]

end Countermodels

end Framework

end PhysicsLogic.Papers.CallanMaldacena1996
