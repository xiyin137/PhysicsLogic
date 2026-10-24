import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import PhysicsLogic.Framework.KaluzaKleinTowerOrigin

/-!
# Formal Logic of Townsend's Eleven-Dimensional Supermembrane Revisited

This module parses P. K. Townsend's 1995 paper, arXiv:hep-th/9501068v1.
It keeps separate the massless reduction, the conjectural identification of
fundamental and solitonic membranes, the assumed discrete nonperturbative
spectrum, the quantized extreme-black-hole tower, its Kaluza-Klein
identification, the regular eleven-dimensional lift of the magnetic sixbrane,
and the broader p-brane-democracy interpretation.

No membrane spectrum, semiclassical quantization, Dirac condition, metric
calculation, or p-brane reduction is proved here.  Each exact output required
by a checked deduction is an explicit proposition-valued hypothesis. The
completed Kaluza-Klein result retains the calculated mode, charge, mass,
matching, state-identity, and origin outputs; its shared adapter consumes that
terminal result without replaying the calculation or interpretation contracts.
A separate raw-input adapter retains the typed charged-black-hole/KK
derivation rather than only its shared reduction output.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.TownsendSupermembrane1995

open PhysicsLogic.Framework

inductive Description where
  | typeIIAString
  | typeIIBString
  | elevenDimensionalSupergravity
  | compactifiedSupermembrane
deriving DecidableEq, Repr

inductive PhysicalSystem where
  | tenDimensionalTypeIIA
deriving DecidableEq, Repr

inductive Compactification where
  | circle
deriving DecidableEq, Repr

inductive Regime where
  | tenDimensionalNonperturbative
  | elevenDimensionalCircle
deriving DecidableEq, Repr

inductive StateKind where
  | extremeBlackHole
  | kaluzaKleinMode
  | membrane
  | fivebrane
  | string
  | fourbrane
  | sixbrane
deriving DecidableEq, Repr

structure State where
  kind : StateKind
  charge : Int
deriving DecidableEq, Repr

structure MassDatum where
  chargeQuantum : Int
deriving DecidableEq, Repr

/--
Coefficient slots in Townsend's eleven-dimensional metric (1). The last
slot multiplies the squared Kaluza-Klein fiber
\`(dx^11 - A(x) . dx)^2\`.
-/
inductive ElevenMetricCoefficient where
  | elevenTime
  | elevenWorldvolume
  | elevenTransverse
  | elevenCircleFiber
deriving DecidableEq, Repr

/-- Coefficient slots in the ten-dimensional string-frame metric (4). -/
inductive TenMetricCoefficient where
  | tenTime
  | tenWorldvolume
  | tenTransverse
deriving DecidableEq, Repr

/-- Coefficient slots in the shifted-radius form of metric (6). -/
inductive ShiftedTenMetricCoefficient where
  | shiftedTenTime
  | shiftedTenWorldvolume
  | shiftedTenRadial
  | shiftedTenSphere
deriving DecidableEq, Repr

/-- Typed token for the connection one-form in the KK fiber. -/
structure SixbraneConnectionOneForm where
  label : Nat
deriving DecidableEq, Repr

/-- Typed token for the magnetic two-form and the unit-sphere volume form. -/
structure SixbraneTwoForm where
  label : Nat
deriving DecidableEq, Repr

/--
The two coefficients inside Townsend's Kaluza-Klein one-form combination.
Keeping them as data retains the minus sign in
\`dx^11 - A(x) . dx\` without pretending to formalize differential forms.
-/
structure SixbraneFiberCombination where
  circleDifferentialCoefficient : Real
  connectionOneForm : SixbraneConnectionOneForm
  connectionCoefficient : Real

/--
Typed readout of Townsend's author-TeX equations (1)-(6). The scalar
coefficient functions keep the printed metric, harmonic function, magnetic
two-form coefficient, regularizing circle period, and dilaton formulas.
Differentiating the metric and proving the vacuum equations remain imported
mathematical work.
-/
structure SixbraneMetricFormulaReadout where
  selectedState : State
  magneticParameterValue : Real
  harmonicFunctionValueAt : Real -> Real
  elevenMetricCoefficientValueAt :
    ElevenMetricCoefficient -> Real -> Real
  tenMetricCoefficientValueAt : TenMetricCoefficient -> Real -> Real
  shiftedTenMetricCoefficientValueAt :
    ShiftedTenMetricCoefficient -> Real -> Real
  rhoDilatonExponentialValueAt : Real -> Real
  shiftedDilatonExponentialValueAt : Real -> Real
  fiberCombination : SixbraneFiberCombination
  circlePeriodValue : Real
  magneticFieldStrength : SixbraneTwoForm
  unitSphereVolumeForm : SixbraneTwoForm
  twoFormScalarMultipleAt :
    SixbraneTwoForm -> Real -> SixbraneTwoForm -> Prop
  magneticFluxSphereCoefficientValue : Real

namespace SixbraneMetricFormulaReadout

/--
Author TeX lines 279-330, equations (1)-(6):

* equation (1) has coefficients \`-1, 1, V, V^-1\` and the fiber
  \`dx^11 - A . dx\`;
* equations (2)-(3) give \`V = 1 + mu/rho\` and \`F = mu epsilon_2\`;
* regularity uses period \`4 pi mu\`;
* equations (4)-(6) give the two ten-dimensional metric charts and
  \`exp(-2 phi)\`.

The radial domain \`rho > 0\` and shifted factor
\`1 - mu / (rho + mu) > 0\` are retained explicitly.
-/
def SourceFormulaAt (readout : SixbraneMetricFormulaReadout) : Prop :=
  let mu := readout.magneticParameterValue
  let V := readout.harmonicFunctionValueAt
  0 < mu ∧
    readout.fiberCombination.circleDifferentialCoefficient = 1 ∧
      readout.fiberCombination.connectionCoefficient = -1 ∧
        readout.circlePeriodValue = 4 * Real.pi * mu ∧
          readout.twoFormScalarMultipleAt readout.magneticFieldStrength
              readout.magneticFluxSphereCoefficientValue
                readout.unitSphereVolumeForm ∧
            readout.magneticFluxSphereCoefficientValue = mu ∧
              ∀ rho : Real,
                0 < rho ->
                  let shiftedRadius := rho + mu
                  let shiftedFactor := 1 - mu / shiftedRadius
                  V rho = 1 + mu / rho ∧
                    readout.elevenMetricCoefficientValueAt
                        .elevenTime rho = -1 ∧
                      readout.elevenMetricCoefficientValueAt
                          .elevenWorldvolume rho = 1 ∧
                        readout.elevenMetricCoefficientValueAt
                            .elevenTransverse rho = V rho ∧
                          readout.elevenMetricCoefficientValueAt
                              .elevenCircleFiber rho = 1 / V rho ∧
                            readout.tenMetricCoefficientValueAt
                                .tenTime rho =
                              -(1 / Real.sqrt (V rho)) ∧
                              readout.tenMetricCoefficientValueAt
                                  .tenWorldvolume rho =
                                1 / Real.sqrt (V rho) ∧
                                readout.tenMetricCoefficientValueAt
                                    .tenTransverse rho =
                                  Real.sqrt (V rho) ∧
                                  readout.rhoDilatonExponentialValueAt rho =
                                    V rho * Real.sqrt (V rho) ∧
                                    0 < shiftedFactor ∧
                                      readout.shiftedTenMetricCoefficientValueAt
                                          .shiftedTenTime shiftedRadius =
                                        -Real.sqrt shiftedFactor ∧
                                        readout.shiftedTenMetricCoefficientValueAt
                                            .shiftedTenWorldvolume
                                            shiftedRadius =
                                          Real.sqrt shiftedFactor ∧
                                          readout.shiftedTenMetricCoefficientValueAt
                                              .shiftedTenRadial
                                              shiftedRadius =
                                            1 / Real.sqrt shiftedFactor ∧
                                            readout.shiftedTenMetricCoefficientValueAt
                                                .shiftedTenSphere
                                                shiftedRadius =
                                              shiftedRadius ^ 2 *
                                                (shiftedFactor *
                                                  Real.sqrt shiftedFactor) ∧
                                              readout.shiftedDilatonExponentialValueAt
                                                  shiftedRadius =
                                                1 /
                                                  (shiftedFactor *
                                                    Real.sqrt shiftedFactor)

/--
The source package visibly retains both the harmonic-function equation and
the regularity-fixing circle period, rather than only a named lift.
-/
theorem source_formula_retains_harmonic_function_and_regularizing_period
    (readout : SixbraneMetricFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.circlePeriodValue =
        4 * Real.pi * readout.magneticParameterValue ∧
      ∀ rho : Real,
        0 < rho ->
          readout.harmonicFunctionValueAt rho =
            1 + readout.magneticParameterValue / rho := by
  rcases formula with
    ⟨_positiveMu, _circleCoefficient, _connectionCoefficient,
      period, _twoFormRelation, _flux, radialFormulas⟩
  exact ⟨period, fun rho positiveRho => (radialFormulas rho positiveRho).1⟩

end SixbraneMetricFormulaReadout

inductive Theory where
  | nonperturbativeTypeIIA
  | compactifiedSupermembrane
deriving DecidableEq, Repr

inductive World where
  | selectedTypeIIASystem
deriving DecidableEq, Repr

/-- The paper-local route by which Townsend obtains the compactification tower. -/
inductive TownsendCompactificationTowerDerivation where
  | chargedBlackHoleAndKaluzaKleinTowerIdentification
deriving DecidableEq, Repr

/--
The paper-local route by which Townsend further interprets the identified
tower as evidence for a compactified supermembrane origin.
-/
inductive TownsendKaluzaKleinOriginExplanationDerivation where
  | chargedBlackHoleTowerMatchingIdentificationAndOriginInterpretation
deriving DecidableEq, Repr

/-- Paper-local data and proposition-valued physical relations. -/
structure PaperFramework where
  selectedSystem : PhysicalSystem
  circle : Compactification
  blackHoleAt : Int -> State
  kaluzaKleinStateAt : Int -> State
  massAt : Int -> MassDatum
  membraneState : State
  fivebraneState : State
  stringState : State
  fourbraneState : State
  sixbraneState : State
  sixbraneMetricFormulaReadout : SixbraneMetricFormulaReadout

  descriptionValidAt : Description -> Regime -> Prop
  descriptionModelsSystem : Description -> PhysicalSystem -> Regime -> Prop
  elevenDimensionalCircleReducesToTypeIIA :
    Description -> Compactification -> Description -> Regime -> Prop

  masslessFieldContentsMatch : Description -> Description -> Prop
  dilatonHasKaluzaKleinInterpretation : Description -> Compactification -> Prop
  doubleDimensionalReductionGivesGreenSchwarzString :
    State -> Description -> Prop

  kappaSymmetryRequiresSourceFreeBackgroundEquations : State -> Prop
  solitonicMembraneSolvesSourceFreeEquations : State -> Prop
  membraneHorizonHasNonsingularAnalyticContinuation : State -> Prop
  fundamentalAndSolitonicMembranesIdentified : State -> Prop
  gravitationalCoreGivesPositiveSpikeArea : State -> Prop
  positiveSpikeAreaGivesPositiveEnergyCost : State -> Prop
  nonperturbativeSupermembraneSpectrumDiscrete : Description -> Prop

  chargeQuantizedFor : PhysicalSystem -> Int -> Prop
  nonperturbativeStateIn : State -> PhysicalSystem -> Regime -> Prop
  carriesCharge : State -> Int -> Prop
  preservesHalfSupersymmetry : State -> Prop
  semiclassicalBPSMassProtected : State -> MassDatum -> Regime -> Prop
  blackHoleMassCalculated : State -> MassDatum -> Regime -> Prop
  magneticSixbraneIncluded : State -> Prop
  generalizedDiracQuantizationCalculated : State -> State -> Prop

  kaluzaKleinModeAt :
    State -> Description -> Compactification -> Int -> Regime -> Prop
  kaluzaKleinMassCalculated :
    State -> MassDatum -> Compactification -> Regime -> Prop
  sameChargeAndMassData : State -> State -> Int -> MassDatum -> Prop
  blackHoleAndKaluzaKleinStateIdentified : State -> State -> Prop
  towerSupportsCompactifiedSupermembraneOrigin :
    Description -> Description -> Compactification -> PhysicalSystem -> Prop

  elevenMetricSolvesVacuumEquations : State -> Prop
  circlePeriodRemovesSixbraneCoordinateSingularity :
    State -> Compactification -> Prop
  elevenMetricReducesToTypeIIASixbrane : State -> Prop
  sixbraneCompletelyNonsingularInElevenDimensions : State -> Prop

  typeIIABraneHasElevenDimensionalOrigin : State -> Prop
  fundamentalAndSolitonicStringsIdentified : State -> Prop
  extendedObjectSpectraCoincideAfterIdentifications : Description -> Prop
  pBraneDemocracySupported : Description -> Prop

  typeIIBHasAnalogousElevenDimensionalInterpretation : Description -> Prop
  fivebraneDualQuantumTheoryEstablished : State -> Prop
  exactInteractingSupermembraneSpectrumCalculated : Description -> Prop

  theoryUsesSelectedTower : Theory -> Prop
  selectedTowerRepresentsWorld : World -> Prop

namespace PaperFramework

variable (framework : PaperFramework)

def LowEnergyReductionSetup : Prop :=
  framework.descriptionValidAt .elevenDimensionalSupergravity
      .elevenDimensionalCircle ∧
    framework.descriptionValidAt .typeIIAString
        .tenDimensionalNonperturbative

def LowEnergyReductionCalculation : Prop :=
  framework.LowEnergyReductionSetup ->
    framework.masslessFieldContentsMatch
        .elevenDimensionalSupergravity .typeIIAString ∧
      framework.dilatonHasKaluzaKleinInterpretation
          .typeIIAString framework.circle ∧
        framework.elevenDimensionalCircleReducesToTypeIIA
          .elevenDimensionalSupergravity framework.circle .typeIIAString
            .elevenDimensionalCircle ∧
          framework.descriptionModelsSystem .typeIIAString
            framework.selectedSystem .tenDimensionalNonperturbative ∧
          framework.descriptionModelsSystem .elevenDimensionalSupergravity
            framework.selectedSystem .elevenDimensionalCircle ∧
          framework.doubleDimensionalReductionGivesGreenSchwarzString
            framework.stringState .typeIIAString

def EstablishedLowEnergyReduction : Prop :=
  framework.LowEnergyReductionSetup ∧
    framework.masslessFieldContentsMatch
        .elevenDimensionalSupergravity .typeIIAString ∧
      framework.dilatonHasKaluzaKleinInterpretation
          .typeIIAString framework.circle ∧
        framework.elevenDimensionalCircleReducesToTypeIIA
          .elevenDimensionalSupergravity framework.circle .typeIIAString
            .elevenDimensionalCircle ∧
          framework.descriptionModelsSystem .typeIIAString
            framework.selectedSystem .tenDimensionalNonperturbative ∧
          framework.descriptionModelsSystem .elevenDimensionalSupergravity
            framework.selectedSystem .elevenDimensionalCircle ∧
          framework.doubleDimensionalReductionGivesGreenSchwarzString
            framework.stringState .typeIIAString

theorem massless_reduction_matches_type_iia_fields_and_string_action
    (setup : framework.LowEnergyReductionSetup)
    (calculation : framework.LowEnergyReductionCalculation) :
    framework.EstablishedLowEnergyReduction := by
  have result := calculation setup
  exact
    ⟨setup, result.1, result.2.1, result.2.2.1,
      result.2.2.2.1, result.2.2.2.2.1, result.2.2.2.2.2⟩

def MembraneIdentitySetup : Prop :=
  framework.kappaSymmetryRequiresSourceFreeBackgroundEquations
      framework.membraneState ∧
    framework.solitonicMembraneSolvesSourceFreeEquations
      framework.membraneState ∧
    framework.membraneHorizonHasNonsingularAnalyticContinuation
      framework.membraneState

def MembraneIdentityAssessment : Prop :=
  framework.MembraneIdentitySetup ->
    framework.fundamentalAndSolitonicMembranesIdentified
        framework.membraneState ∧
      framework.gravitationalCoreGivesPositiveSpikeArea
          framework.membraneState ∧
        framework.positiveSpikeAreaGivesPositiveEnergyCost
          framework.membraneState

def QualifiedMembraneIdentity : Prop :=
  framework.MembraneIdentitySetup ∧
    framework.fundamentalAndSolitonicMembranesIdentified
        framework.membraneState ∧
      framework.gravitationalCoreGivesPositiveSpikeArea
          framework.membraneState ∧
        framework.positiveSpikeAreaGivesPositiveEnergyCost
            framework.membraneState ∧
          framework.nonperturbativeSupermembraneSpectrumDiscrete
            .compactifiedSupermembrane

theorem source_free_soliton_identity_supports_a_discrete_spectrum_only_with_assumption
    (setup : framework.MembraneIdentitySetup)
    (assessment : framework.MembraneIdentityAssessment)
    (discreteSpectrum :
      framework.nonperturbativeSupermembraneSpectrumDiscrete
        .compactifiedSupermembrane) :
    framework.QualifiedMembraneIdentity := by
  have result := assessment setup
  exact ⟨setup, result.1, result.2.1, result.2.2, discreteSpectrum⟩

def ChargedTowerSetup : Prop :=
  framework.EstablishedLowEnergyReduction ∧
    framework.nonperturbativeSupermembraneSpectrumDiscrete
        .compactifiedSupermembrane ∧
      framework.magneticSixbraneIncluded framework.sixbraneState

def ChargedTowerCalculation : Prop :=
  framework.ChargedTowerSetup ->
    framework.generalizedDiracQuantizationCalculated
        (framework.blackHoleAt 1) framework.sixbraneState ∧
      ∀ charge,
        framework.chargeQuantizedFor framework.selectedSystem charge ∧
          framework.nonperturbativeStateIn
              (framework.blackHoleAt charge) framework.selectedSystem
                .tenDimensionalNonperturbative ∧
            framework.carriesCharge (framework.blackHoleAt charge) charge ∧
              framework.preservesHalfSupersymmetry
                  (framework.blackHoleAt charge) ∧
                framework.semiclassicalBPSMassProtected
                    (framework.blackHoleAt charge) (framework.massAt charge)
                      .tenDimensionalNonperturbative ∧
                  framework.blackHoleMassCalculated
                    (framework.blackHoleAt charge) (framework.massAt charge)
                      .tenDimensionalNonperturbative

def EstablishedChargedBlackHoleTower : Prop :=
  framework.ChargedTowerSetup ∧
    framework.generalizedDiracQuantizationCalculated
        (framework.blackHoleAt 1) framework.sixbraneState ∧
      ∀ charge,
        framework.chargeQuantizedFor framework.selectedSystem charge ∧
          framework.nonperturbativeStateIn
              (framework.blackHoleAt charge) framework.selectedSystem
                .tenDimensionalNonperturbative ∧
            framework.carriesCharge (framework.blackHoleAt charge) charge ∧
              framework.preservesHalfSupersymmetry
                  (framework.blackHoleAt charge) ∧
                framework.semiclassicalBPSMassProtected
                    (framework.blackHoleAt charge) (framework.massAt charge)
                      .tenDimensionalNonperturbative ∧
                  framework.blackHoleMassCalculated
                    (framework.blackHoleAt charge) (framework.massAt charge)
                      .tenDimensionalNonperturbative

theorem regular_magnetic_dual_and_bps_quantization_supply_the_charged_tower
    (setup : framework.ChargedTowerSetup)
    (calculation : framework.ChargedTowerCalculation) :
    framework.EstablishedChargedBlackHoleTower := by
  have result := calculation setup
  exact ⟨setup, result.1, result.2⟩

def KaluzaKleinIdentificationSetup : Prop :=
  framework.EstablishedChargedBlackHoleTower ∧
    framework.EstablishedLowEnergyReduction

def KaluzaKleinTowerMatchingCalculation : Prop :=
  framework.KaluzaKleinIdentificationSetup ->
    ∀ charge,
      framework.kaluzaKleinModeAt
          (framework.kaluzaKleinStateAt charge)
            .elevenDimensionalSupergravity framework.circle charge
              .elevenDimensionalCircle ∧
        framework.carriesCharge
            (framework.kaluzaKleinStateAt charge) charge ∧
          framework.kaluzaKleinMassCalculated
            (framework.kaluzaKleinStateAt charge) (framework.massAt charge)
              framework.circle .elevenDimensionalCircle ∧
            framework.sameChargeAndMassData
              (framework.blackHoleAt charge)
                (framework.kaluzaKleinStateAt charge) charge
                  (framework.massAt charge)

def KaluzaKleinStateIdentificationBridge : Prop :=
  (∀ charge,
    framework.sameChargeAndMassData
      (framework.blackHoleAt charge) (framework.kaluzaKleinStateAt charge)
        charge (framework.massAt charge)) ->
    ∀ charge,
      framework.blackHoleAndKaluzaKleinStateIdentified
        (framework.blackHoleAt charge)
          (framework.kaluzaKleinStateAt charge)

def CompactifiedSupermembraneOriginBridge : Prop :=
  (∀ charge,
    framework.blackHoleAndKaluzaKleinStateIdentified
      (framework.blackHoleAt charge)
        (framework.kaluzaKleinStateAt charge)) ->
    framework.towerSupportsCompactifiedSupermembraneOrigin
      .typeIIAString .elevenDimensionalSupergravity framework.circle
        framework.selectedSystem

def OriginInterpretation : Prop :=
  framework.KaluzaKleinStateIdentificationBridge ∧
    framework.CompactifiedSupermembraneOriginBridge

def KaluzaKleinOriginResult : Prop :=
  (∀ charge,
    framework.kaluzaKleinModeAt
        (framework.kaluzaKleinStateAt charge)
          .elevenDimensionalSupergravity framework.circle charge
            .elevenDimensionalCircle ∧
      framework.carriesCharge
          (framework.kaluzaKleinStateAt charge) charge ∧
        framework.kaluzaKleinMassCalculated
            (framework.kaluzaKleinStateAt charge) (framework.massAt charge)
              framework.circle .elevenDimensionalCircle ∧
          framework.sameChargeAndMassData
            (framework.blackHoleAt charge)
              (framework.kaluzaKleinStateAt charge) charge
                (framework.massAt charge) ∧
            framework.blackHoleAndKaluzaKleinStateIdentified
              (framework.blackHoleAt charge)
                (framework.kaluzaKleinStateAt charge)) ∧
    framework.towerSupportsCompactifiedSupermembraneOrigin
      .typeIIAString .elevenDimensionalSupergravity framework.circle
        framework.selectedSystem

def SupportedCompactifiedSupermembraneOrigin : Prop :=
  framework.KaluzaKleinIdentificationSetup ∧
    framework.KaluzaKleinOriginResult

theorem matching_quantized_towers_support_the_compactified_origin_only_through_identification
    (setup : framework.KaluzaKleinIdentificationSetup)
    (calculation : framework.KaluzaKleinTowerMatchingCalculation)
    (interpretation : framework.OriginInterpretation) :
    framework.SupportedCompactifiedSupermembraneOrigin := by
  have result := calculation setup
  have matched :
      ∀ charge,
        framework.sameChargeAndMassData
          (framework.blackHoleAt charge)
            (framework.kaluzaKleinStateAt charge) charge
              (framework.massAt charge) :=
    fun charge => (result charge).2.2.2
  have identified :
      ∀ charge,
        framework.blackHoleAndKaluzaKleinStateIdentified
          (framework.blackHoleAt charge)
            (framework.kaluzaKleinStateAt charge) :=
    interpretation.1 matched
  exact
    ⟨setup,
      fun charge =>
        ⟨(result charge).1, (result charge).2.1,
          (result charge).2.2.1, (result charge).2.2.2,
            identified charge⟩,
      interpretation.2 identified⟩

def SixbraneLiftSetup : Prop :=
  framework.magneticSixbraneIncluded framework.sixbraneState ∧
    framework.descriptionValidAt .elevenDimensionalSupergravity
      .elevenDimensionalCircle

/--
The selected regular-lift calculation retains Townsend's actual metric,
harmonic-function, flux, period, reduced-metric, and dilaton equations before
the abstract vacuum and nonsingularity conclusions are used.
-/
def SelectedSixbraneMetricFormulaAt : Prop :=
  framework.sixbraneMetricFormulaReadout.selectedState =
      framework.sixbraneState ∧
    framework.sixbraneMetricFormulaReadout.SourceFormulaAt

def SixbraneLiftCalculation : Prop :=
  framework.SixbraneLiftSetup ->
    framework.elevenMetricSolvesVacuumEquations framework.sixbraneState ∧
      framework.SelectedSixbraneMetricFormulaAt ∧
        framework.circlePeriodRemovesSixbraneCoordinateSingularity
            framework.sixbraneState framework.circle ∧
          framework.elevenMetricReducesToTypeIIASixbrane
              framework.sixbraneState ∧
            framework.sixbraneCompletelyNonsingularInElevenDimensions
              framework.sixbraneState

def EstablishedRegularSixbraneLift : Prop :=
  framework.SixbraneLiftSetup ∧
    framework.elevenMetricSolvesVacuumEquations framework.sixbraneState ∧
      framework.SelectedSixbraneMetricFormulaAt ∧
        framework.circlePeriodRemovesSixbraneCoordinateSingularity
            framework.sixbraneState framework.circle ∧
          framework.elevenMetricReducesToTypeIIASixbrane
              framework.sixbraneState ∧
            framework.sixbraneCompletelyNonsingularInElevenDimensions
              framework.sixbraneState

/--
The sixbrane route carries the literal source equations (1)-(6), not merely a
named regular-lift output.
-/
theorem sixbrane_lift_calculation_retains_printed_equations_one_through_six
    (setup : framework.SixbraneLiftSetup)
    (calculation : framework.SixbraneLiftCalculation) :
    framework.SelectedSixbraneMetricFormulaAt := by
  rcases calculation setup with
    ⟨_vacuum, formula, _period, _reduction, _regularity⟩
  exact formula

theorem eleven_dimensional_taub_nut_lift_makes_the_sixbrane_regular
    (setup : framework.SixbraneLiftSetup)
    (calculation : framework.SixbraneLiftCalculation) :
    framework.EstablishedRegularSixbraneLift := by
  rcases calculation setup with
    ⟨vacuum, formula, period, reduction, regularity⟩
  exact ⟨setup, vacuum, formula, period, reduction, regularity⟩

def BraneOriginSetup : Prop :=
  framework.EstablishedRegularSixbraneLift ∧
    framework.QualifiedMembraneIdentity

def BraneOriginCalculation : Prop :=
  framework.BraneOriginSetup ->
    framework.typeIIABraneHasElevenDimensionalOrigin
        framework.stringState ∧
      framework.typeIIABraneHasElevenDimensionalOrigin
          framework.membraneState ∧
        framework.typeIIABraneHasElevenDimensionalOrigin
            framework.fourbraneState ∧
          framework.typeIIABraneHasElevenDimensionalOrigin
              framework.fivebraneState ∧
            framework.typeIIABraneHasElevenDimensionalOrigin
                framework.sixbraneState ∧
              framework.fundamentalAndSolitonicStringsIdentified
                framework.stringState

def BraneDemocracyInterpretation : Prop :=
  (framework.typeIIABraneHasElevenDimensionalOrigin framework.stringState ∧
    framework.typeIIABraneHasElevenDimensionalOrigin framework.membraneState ∧
      framework.typeIIABraneHasElevenDimensionalOrigin
          framework.fourbraneState ∧
        framework.typeIIABraneHasElevenDimensionalOrigin
            framework.fivebraneState ∧
          framework.typeIIABraneHasElevenDimensionalOrigin
              framework.sixbraneState ∧
            framework.fundamentalAndSolitonicStringsIdentified
              framework.stringState) ->
    framework.extendedObjectSpectraCoincideAfterIdentifications
        .compactifiedSupermembrane ∧
      framework.pBraneDemocracySupported .compactifiedSupermembrane

def EstablishedBraneOriginAssessment : Prop :=
  framework.BraneOriginSetup ∧
    framework.typeIIABraneHasElevenDimensionalOrigin framework.stringState ∧
      framework.typeIIABraneHasElevenDimensionalOrigin
          framework.membraneState ∧
        framework.typeIIABraneHasElevenDimensionalOrigin
            framework.fourbraneState ∧
          framework.typeIIABraneHasElevenDimensionalOrigin
              framework.fivebraneState ∧
            framework.typeIIABraneHasElevenDimensionalOrigin
                framework.sixbraneState ∧
              framework.fundamentalAndSolitonicStringsIdentified
                  framework.stringState ∧
                framework.extendedObjectSpectraCoincideAfterIdentifications
                    .compactifiedSupermembrane ∧
                  framework.pBraneDemocracySupported
                    .compactifiedSupermembrane

theorem eleven_dimensional_lifts_and_soliton_identifications_support_brane_democracy
    (setup : framework.BraneOriginSetup)
    (calculation : framework.BraneOriginCalculation)
    (interpretation : framework.BraneDemocracyInterpretation) :
    framework.EstablishedBraneOriginAssessment := by
  have result := calculation setup
  have interpreted := interpretation result
  exact
    ⟨setup, result.1, result.2.1, result.2.2.1,
      result.2.2.2.1, result.2.2.2.2.1, result.2.2.2.2.2,
      interpreted.1, interpreted.2⟩

def ScopeAssessment : Prop :=
  ¬framework.typeIIBHasAnalogousElevenDimensionalInterpretation
      .typeIIBString ∧
    ¬framework.fivebraneDualQuantumTheoryEstablished
        framework.fivebraneState ∧
      ¬framework.exactInteractingSupermembraneSpectrumCalculated
        .compactifiedSupermembrane

def CompleteResult : Prop :=
  framework.EstablishedLowEnergyReduction ∧
    framework.QualifiedMembraneIdentity ∧
      framework.EstablishedChargedBlackHoleTower ∧
        framework.SupportedCompactifiedSupermembraneOrigin ∧
          framework.EstablishedRegularSixbraneLift ∧
            framework.EstablishedBraneOriginAssessment ∧
              framework.ScopeAssessment

theorem complete_townsend_1995_logic
    (reduction : framework.EstablishedLowEnergyReduction)
    (membrane : framework.QualifiedMembraneIdentity)
    (tower : framework.EstablishedChargedBlackHoleTower)
    (origin : framework.SupportedCompactifiedSupermembraneOrigin)
    (sixbrane : framework.EstablishedRegularSixbraneLift)
    (branes : framework.EstablishedBraneOriginAssessment)
    (scope : framework.ScopeAssessment) :
    framework.CompleteResult :=
  ⟨reduction, membrane, tower, origin, sixbrane, branes, scope⟩

def TheoryModelGrounding : Prop :=
  framework.theoryUsesSelectedTower .compactifiedSupermembrane ∧
    framework.selectedTowerRepresentsWorld .selectedTypeIIASystem

def GroundedCompleteResult : Prop :=
  framework.CompleteResult ∧ framework.TheoryModelGrounding

theorem complete_logic_and_grounding_establish_grounded_result
    (result : framework.CompleteResult)
    (grounding : framework.TheoryModelGrounding) :
    framework.GroundedCompleteResult :=
  ⟨result, grounding⟩

namespace Countermodels

structure ReducedMasslessTowerReadout where
  circleRadiusValue : Real
  masslessFieldMismatchValue : Real
  wrappedStringActionResidualValue : Real
  chargedTowerMultiplicityValue : Nat

def masslessReductionMatches
    (readout : ReducedMasslessTowerReadout) : Prop :=
  0 < readout.circleRadiusValue /\
    readout.masslessFieldMismatchValue = 0 /\
      readout.wrappedStringActionResidualValue = 0

def quantumTowerExists
    (readout : ReducedMasslessTowerReadout) : Prop :=
  0 < readout.chargedTowerMultiplicityValue

def masslessReductionWithoutTower : ReducedMasslessTowerReadout where
  circleRadiusValue := 1
  masslessFieldMismatchValue := 0
  wrappedStringActionResidualValue := 0
  chargedTowerMultiplicityValue := 0

theorem massless_field_matching_does_not_supply_the_nonperturbative_tower :
    masslessReductionMatches masslessReductionWithoutTower /\
      Not (quantumTowerExists masslessReductionWithoutTower) := by
  norm_num [masslessReductionMatches, quantumTowerExists,
    masslessReductionWithoutTower]

structure ReducedHalfBpsReadout where
  electricChargeValue : Real
  bpsMassCoefficientValue : Real
  classicalMassValue : Real
  preservedSuperchargeCountValue : Nat
  totalSuperchargeCountValue : Nat
  quantumMultipletMultiplicityValue : Nat

def classicalHalfBpsSolution (readout : ReducedHalfBpsReadout) : Prop :=
  readout.electricChargeValue != 0 /\
    0 < readout.bpsMassCoefficientValue /\
      readout.classicalMassValue =
        readout.bpsMassCoefficientValue * abs readout.electricChargeValue /\
        2 * readout.preservedSuperchargeCountValue =
          readout.totalSuperchargeCountValue

def exactQuantumMultiplet (readout : ReducedHalfBpsReadout) : Prop :=
  0 < readout.quantumMultipletMultiplicityValue

def halfBpsWithoutQuantumMultiplet : ReducedHalfBpsReadout where
  electricChargeValue := 1
  bpsMassCoefficientValue := 2
  classicalMassValue := 2
  preservedSuperchargeCountValue := 16
  totalSuperchargeCountValue := 32
  quantumMultipletMultiplicityValue := 0

theorem a_classical_half_bps_solution_does_not_quantize_itself :
    classicalHalfBpsSolution halfBpsWithoutQuantumMultiplet /\
      Not (exactQuantumMultiplet halfBpsWithoutQuantumMultiplet) := by
  norm_num [classicalHalfBpsSolution, exactQuantumMultiplet,
    halfBpsWithoutQuantumMultiplet]

structure ReducedBlackHoleKaluzaKleinReadout where
  blackHoleStateLabelValue : Nat
  kaluzaKleinStateLabelValue : Nat
  blackHoleChargeValue : Int
  kaluzaKleinChargeValue : Int
  blackHoleMassValue : Real
  kaluzaKleinMassValue : Real

def identicalQuantumNumbers
    (readout : ReducedBlackHoleKaluzaKleinReadout) : Prop :=
  readout.blackHoleChargeValue != 0 /\
    readout.blackHoleChargeValue = readout.kaluzaKleinChargeValue /\
      0 < readout.blackHoleMassValue /\
        readout.blackHoleMassValue = readout.kaluzaKleinMassValue

def stateIdentity
    (readout : ReducedBlackHoleKaluzaKleinReadout) : Prop :=
  readout.blackHoleStateLabelValue = readout.kaluzaKleinStateLabelValue

def matchedQuantumNumbersWithoutIdentity : ReducedBlackHoleKaluzaKleinReadout where
  blackHoleStateLabelValue := 0
  kaluzaKleinStateLabelValue := 1
  blackHoleChargeValue := 1
  kaluzaKleinChargeValue := 1
  blackHoleMassValue := 1
  kaluzaKleinMassValue := 1

theorem identical_quantum_numbers_do_not_definitionally_identify_states :
    identicalQuantumNumbers matchedQuantumNumbersWithoutIdentity /\
      Not (stateIdentity matchedQuantumNumbersWithoutIdentity) := by
  norm_num [identicalQuantumNumbers, stateIdentity,
    matchedQuantumNumbersWithoutIdentity]

structure ReducedTownsendTowerRouteReadout where
  circleRadiusValue : Real
  blackHoleChargeValue : Int
  kaluzaKleinChargeValue : Int
  blackHoleMassValue : Real
  kaluzaKleinMassValue : Real
  compactificationSetupResidualValue : Real
  stateIdentificationResidualValue : Real
  originInterpretationResidualValue : Real

def testKaluzaKleinIdentificationSetup
    (readout : ReducedTownsendTowerRouteReadout) : Prop :=
  0 < readout.circleRadiusValue /\
    readout.blackHoleChargeValue != 0 /\
      readout.compactificationSetupResidualValue = 0

def testKaluzaKleinTowerMatchingResult
    (readout : ReducedTownsendTowerRouteReadout) : Prop :=
  readout.blackHoleChargeValue = readout.kaluzaKleinChargeValue /\
    0 < readout.blackHoleMassValue /\
      readout.blackHoleMassValue = readout.kaluzaKleinMassValue

def testKaluzaKleinTowerMatchingCalculation
    (readout : ReducedTownsendTowerRouteReadout) : Prop :=
  testKaluzaKleinIdentificationSetup readout ->
    testKaluzaKleinTowerMatchingResult readout

def testIdentifiedTower
    (readout : ReducedTownsendTowerRouteReadout) : Prop :=
  readout.stateIdentificationResidualValue = 0

def testKaluzaKleinStateIdentificationBridge
    (readout : ReducedTownsendTowerRouteReadout) : Prop :=
  testKaluzaKleinTowerMatchingResult readout -> testIdentifiedTower readout

def testOriginSupport
    (readout : ReducedTownsendTowerRouteReadout) : Prop :=
  readout.originInterpretationResidualValue = 0

def testCompactifiedSupermembraneOriginBridge
    (readout : ReducedTownsendTowerRouteReadout) : Prop :=
  testIdentifiedTower readout -> testOriginSupport readout

def testSupportedCompactifiedSupermembraneOrigin
    (readout : ReducedTownsendTowerRouteReadout) : Prop :=
  testKaluzaKleinIdentificationSetup readout /\
    testKaluzaKleinTowerMatchingResult readout /\
      testIdentifiedTower readout /\ testOriginSupport readout

def failedTownsendTowerRoute : ReducedTownsendTowerRouteReadout where
  circleRadiusValue := 1
  blackHoleChargeValue := 1
  kaluzaKleinChargeValue := 2
  blackHoleMassValue := 1
  kaluzaKleinMassValue := 2
  compactificationSetupResidualValue := 1
  stateIdentificationResidualValue := 1
  originInterpretationResidualValue := 1

theorem vacuous_townsend_tower_contracts_do_not_establish_origin :
    testKaluzaKleinTowerMatchingCalculation failedTownsendTowerRoute /\
      testKaluzaKleinStateIdentificationBridge failedTownsendTowerRoute /\
        testCompactifiedSupermembraneOriginBridge failedTownsendTowerRoute /\
          Not (testSupportedCompactifiedSupermembraneOrigin
            failedTownsendTowerRoute) := by
  simp [testKaluzaKleinTowerMatchingCalculation,
    testKaluzaKleinStateIdentificationBridge,
    testCompactifiedSupermembraneOriginBridge,
    testSupportedCompactifiedSupermembraneOrigin,
    testKaluzaKleinIdentificationSetup,
    testKaluzaKleinTowerMatchingResult, testIdentifiedTower,
    testOriginSupport, failedTownsendTowerRoute]

structure ReducedRegularLiftSpectrumReadout where
  magneticParameterValue : Real
  radialValue : Real
  harmonicFunctionValue : Real
  circlePeriodValue : Real
  interactingSpectrumResidualValue : Real

def coordinateRegularLift
    (readout : ReducedRegularLiftSpectrumReadout) : Prop :=
  0 < readout.magneticParameterValue /\
    0 < readout.radialValue /\
      readout.harmonicFunctionValue =
        1 + readout.magneticParameterValue / readout.radialValue /\
        readout.circlePeriodValue =
          4 * Real.pi * readout.magneticParameterValue

def exactInteractingSpectrum
    (readout : ReducedRegularLiftSpectrumReadout) : Prop :=
  readout.interactingSpectrumResidualValue = 0

noncomputable def regularLiftWithoutSpectrum :
    ReducedRegularLiftSpectrumReadout where
  magneticParameterValue := 1
  radialValue := 1
  harmonicFunctionValue := 2
  circlePeriodValue := 4 * Real.pi
  interactingSpectrumResidualValue := 1

theorem a_regular_classical_lift_does_not_calculate_the_interacting_spectrum :
    coordinateRegularLift regularLiftWithoutSpectrum /\
      Not (exactInteractingSpectrum regularLiftWithoutSpectrum) := by
  norm_num [coordinateRegularLift, exactInteractingSpectrum,
    regularLiftWithoutSpectrum]

structure ReducedSixbraneFormulaReadout where
  magneticParameterValue : Real
  radialValue : Real
  harmonicFunctionValue : Real
  circlePeriodValue : Real
  magneticFluxSphereCoefficientValue : Real

def namedRegularSixbraneLift
    (readout : ReducedSixbraneFormulaReadout) : Prop :=
  0 < readout.magneticParameterValue /\
    0 < readout.radialValue /\
      readout.circlePeriodValue =
        4 * Real.pi * readout.magneticParameterValue

def printedSixbraneMetricEquations
    (readout : ReducedSixbraneFormulaReadout) : Prop :=
  readout.harmonicFunctionValue =
      1 + readout.magneticParameterValue / readout.radialValue /\
    readout.magneticFluxSphereCoefficientValue =
      readout.magneticParameterValue

noncomputable def regularPeriodWithoutPrintedSixbraneEquations :
    ReducedSixbraneFormulaReadout where
  magneticParameterValue := 1
  radialValue := 1
  harmonicFunctionValue := 1
  circlePeriodValue := 4 * Real.pi
  magneticFluxSphereCoefficientValue := 0

theorem named_regular_sixbrane_lift_does_not_supply_printed_equations :
    namedRegularSixbraneLift regularPeriodWithoutPrintedSixbraneEquations /\
      Not (printedSixbraneMetricEquations
        regularPeriodWithoutPrintedSixbraneEquations) := by
  norm_num [namedRegularSixbraneLift, printedSixbraneMetricEquations,
    regularPeriodWithoutPrintedSixbraneEquations]

structure ReducedTypeIIOriginReadout where
  circleRadiusValue : Real
  typeIIAMasslessReductionResidualValue : Real
  typeIIABraneLiftResidualValue : Real
  typeIIBBraneLiftResidualValue : Real

def typeIIAOriginSupported (readout : ReducedTypeIIOriginReadout) : Prop :=
  0 < readout.circleRadiusValue /\
    readout.typeIIAMasslessReductionResidualValue = 0 /\
      readout.typeIIABraneLiftResidualValue = 0

def typeIIBOriginSupported (readout : ReducedTypeIIOriginReadout) : Prop :=
  readout.typeIIBBraneLiftResidualValue = 0

def typeIIAWithoutTypeIIBLift : ReducedTypeIIOriginReadout where
  circleRadiusValue := 1
  typeIIAMasslessReductionResidualValue := 0
  typeIIABraneLiftResidualValue := 0
  typeIIBBraneLiftResidualValue := 1

theorem the_type_iia_argument_does_not_supply_a_type_iib_analogue :
    typeIIAOriginSupported typeIIAWithoutTypeIIBLift /\
      Not (typeIIBOriginSupported typeIIAWithoutTypeIIBLift) := by
  norm_num [typeIIAOriginSupported, typeIIBOriginSupported,
    typeIIAWithoutTypeIIBLift]

end Countermodels

def selectedKaluzaKleinTowerContext :
    KaluzaKleinTowerContext
      Description PhysicalSystem State Int MassDatum Compactification Regime where
  selectedLowerDescription := .typeIIAString
  selectedHigherDescription := .elevenDimensionalSupergravity
  selectedSystem := framework.selectedSystem
  selectedCompactification := framework.circle
  selectedLowerRegime := .tenDimensionalNonperturbative
  selectedHigherRegime := .elevenDimensionalCircle
  selectedLowerStateAt := framework.blackHoleAt
  selectedKaluzaKleinStateAt := framework.kaluzaKleinStateAt
  selectedMassAt := framework.massAt
  validity := { validAt := framework.descriptionValidAt }
  describes := framework.descriptionModelsSystem
  compactifiesTo := framework.elevenDimensionalCircleReducesToTypeIIA
  chargeQuantizedFor := framework.chargeQuantizedFor
  nonperturbativeStateIn := framework.nonperturbativeStateIn
  carriesCharge := framework.carriesCharge
  protectedMassAt := framework.semiclassicalBPSMassProtected
  lowerMassCalculatedAt := framework.blackHoleMassCalculated
  kaluzaKleinModeAt := framework.kaluzaKleinModeAt
  kaluzaKleinMassCalculatedAt := framework.kaluzaKleinMassCalculated
  sameChargeAndMassData := framework.sameChargeAndMassData
  identifiedAsSamePhysicalState :=
    framework.blackHoleAndKaluzaKleinStateIdentified
  supportsCompactifiedOrigin :=
    framework.towerSupportsCompactifiedSupermembraneOrigin

def selectedKaluzaKleinTowerModel :
    KaluzaKleinTowerModel
      Description PhysicalSystem State Int MassDatum Compactification Regime :=
  framework.selectedKaluzaKleinTowerContext.modelAt

theorem kaluza_klein_tower_model_retains_townsend_semantics :
    framework.selectedKaluzaKleinTowerContext
      |>.SelectedKaluzaKleinTowerSemanticsAt
        framework.selectedKaluzaKleinTowerModel :=
  rfl

/-- The compactified eleven-to-ten-dimensional reduction selects the shared setup. -/
theorem townsend_reduction_realizes_selected_compactification_setup
    (reduction : framework.EstablishedLowEnergyReduction) :
    framework.selectedKaluzaKleinTowerContext
      |>.SelectedCompactificationSetupAt
        framework.selectedKaluzaKleinTowerModel :=
  ⟨framework.kaluza_klein_tower_model_retains_townsend_semantics,
    reduction.1.2, reduction.1.1, reduction.2.2.2.2.1,
    reduction.2.2.2.2.2.1, reduction.2.2.2.1⟩

/--
The exact raw Townsend route retained by the source-sensitive reduction.
No established tower or compactified-origin endpoint is stored here.
-/
def townsendCompactificationTowerDerivationObtains :
    TownsendCompactificationTowerDerivation -> Prop
  | .chargedBlackHoleAndKaluzaKleinTowerIdentification =>
      framework.LowEnergyReductionSetup ∧
        framework.LowEnergyReductionCalculation ∧
          framework.nonperturbativeSupermembraneSpectrumDiscrete
              .compactifiedSupermembrane ∧
            framework.magneticSixbraneIncluded framework.sixbraneState ∧
              framework.ChargedTowerCalculation ∧
                framework.KaluzaKleinTowerMatchingCalculation ∧
                  framework.KaluzaKleinStateIdentificationBridge

/-!
The origin-explanation source extends the narrower tower-identification
derivation by exactly Townsend's further compactified-supermembrane-origin
interpretation bridge. It stores no established origin result.
-/
def townsendKaluzaKleinOriginExplanationDerivationObtains :
    TownsendKaluzaKleinOriginExplanationDerivation -> Prop
  | .chargedBlackHoleTowerMatchingIdentificationAndOriginInterpretation =>
      framework.townsendCompactificationTowerDerivationObtains
          .chargedBlackHoleAndKaluzaKleinTowerIdentification ∧
        framework.CompactifiedSupermembraneOriginBridge

/--
Original arXiv pp. 4-5: calculate the quantized protected black-hole tower,
calculate and match the compactification tower, and then apply Townsend's
explicitly conjectural state-identification bridge. The stronger
compactified-supermembrane-origin interpretation is not used.
-/
theorem townsend_source_inputs_realize_compactification_derivational_reduction
    (framework : PaperFramework)
    (towerSetup : framework.ChargedTowerSetup)
    (towerCalculation : framework.ChargedTowerCalculation)
    (matchingCalculation : framework.KaluzaKleinTowerMatchingCalculation)
    (identificationBridge : framework.KaluzaKleinStateIdentificationBridge) :
    framework.selectedKaluzaKleinTowerModel
      |>.DirectCompactificationTowerDerivationalReductionAt := by
  have towerResult := towerCalculation towerSetup
  have identificationSetup : framework.KaluzaKleinIdentificationSetup :=
    ⟨⟨towerSetup, towerResult.1, towerResult.2⟩, towerSetup.1⟩
  have matchingResult := matchingCalculation identificationSetup
  apply
    framework.selectedKaluzaKleinTowerContext
      |>.selected_setup_calculations_and_identification_realize_compactification_derivational_reduction
  · exact
      framework.townsend_reduction_realizes_selected_compactification_setup
        towerSetup.1
  · intro charge
    have result := towerResult.2 charge
    exact
      ⟨result.1, result.2.1, result.2.2.1,
        result.2.2.2.2.1, result.2.2.2.2.2⟩
  · intro charge
    have result := matchingResult charge
    exact ⟨result.1, result.2.1, result.2.2.1⟩
  · intro charge
    exact (matchingResult charge).2.2.2
  · intro _setup _protectedTower _kaluzaKleinTower matched
    exact identificationBridge matched

/--
Townsend's low-energy reduction, discrete-spectrum and magnetic-dual inputs,
charged-black-hole calculation, and state identification realize the shared
reduction while retaining that exact paper-local derivation.
-/
theorem
    townsend_source_inputs_realize_source_compactification_derivational_reduction
    (framework : PaperFramework)
    (lowEnergySetup : framework.LowEnergyReductionSetup)
    (lowEnergyCalculation : framework.LowEnergyReductionCalculation)
    (discreteSpectrum :
      framework.nonperturbativeSupermembraneSpectrumDiscrete
        .compactifiedSupermembrane)
    (magneticSixbrane :
      framework.magneticSixbraneIncluded framework.sixbraneState)
    (towerCalculation : framework.ChargedTowerCalculation)
    (matchingCalculation : framework.KaluzaKleinTowerMatchingCalculation)
    (identificationBridge : framework.KaluzaKleinStateIdentificationBridge) :
    framework.selectedKaluzaKleinTowerModel
      |>.DirectSourceCompactificationTowerDerivationalReductionAt
        .chargedBlackHoleAndKaluzaKleinTowerIdentification
          framework.townsendCompactificationTowerDerivationObtains := by
  have sourceRealized :
      framework.townsendCompactificationTowerDerivationObtains
        .chargedBlackHoleAndKaluzaKleinTowerIdentification :=
    ⟨lowEnergySetup, lowEnergyCalculation, discreteSpectrum,
      magneticSixbrane, towerCalculation, matchingCalculation,
      identificationBridge⟩
  have reduction : framework.EstablishedLowEnergyReduction :=
    framework.massless_reduction_matches_type_iia_fields_and_string_action
      lowEnergySetup lowEnergyCalculation
  have towerSetup : framework.ChargedTowerSetup :=
    ⟨reduction, discreteSpectrum, magneticSixbrane⟩
  have towerResult := towerCalculation towerSetup
  have identificationSetup : framework.KaluzaKleinIdentificationSetup :=
    ⟨⟨towerSetup, towerResult.1, towerResult.2⟩, reduction⟩
  have matchingResult := matchingCalculation identificationSetup
  apply
    framework.selectedKaluzaKleinTowerContext
      |>.source_derivation_and_selected_setup_calculations_and_identification_realize_source_compactification_derivational_reduction
        framework.selectedKaluzaKleinTowerModel
          .chargedBlackHoleAndKaluzaKleinTowerIdentification
            framework.townsendCompactificationTowerDerivationObtains
              sourceRealized
  · exact
      framework.townsend_reduction_realizes_selected_compactification_setup
        reduction
  · intro charge
    have result := towerResult.2 charge
    exact
      ⟨result.1, result.2.1, result.2.2.1,
        result.2.2.2.2.1, result.2.2.2.2.2⟩
  · intro charge
    have result := matchingResult charge
    exact ⟨result.1, result.2.1, result.2.2.1⟩
  · intro charge
    exact (matchingResult charge).2.2.2
  · intro _setup _protectedTower _kaluzaKleinTower matched
    exact identificationBridge matched

/-!
Original arXiv pp. 4-5: the raw low-energy, charged-tower, matching,
identification, and compactified-origin interpretation inputs make the full
shared origin route applicable without consuming a paper-local origin result.
-/
theorem townsend_source_inputs_make_shared_kaluza_klein_tower_route_applicable
    (framework : PaperFramework)
    (lowEnergySetup : framework.LowEnergyReductionSetup)
    (lowEnergyCalculation : framework.LowEnergyReductionCalculation)
    (discreteSpectrum :
      framework.nonperturbativeSupermembraneSpectrumDiscrete
        .compactifiedSupermembrane)
    (magneticSixbrane :
      framework.magneticSixbraneIncluded framework.sixbraneState)
    (towerCalculation : framework.ChargedTowerCalculation)
    (matchingCalculation : framework.KaluzaKleinTowerMatchingCalculation)
    (identificationBridge : framework.KaluzaKleinStateIdentificationBridge)
    (originBridge : framework.CompactifiedSupermembraneOriginBridge) :
    framework.selectedKaluzaKleinTowerContext
      |>.KaluzaKleinTowerRouteApplicableAt
        framework.selectedKaluzaKleinTowerModel := by
  have reduction : framework.EstablishedLowEnergyReduction :=
    framework.massless_reduction_matches_type_iia_fields_and_string_action
      lowEnergySetup lowEnergyCalculation
  have towerSetup : framework.ChargedTowerSetup :=
    ⟨reduction, discreteSpectrum, magneticSixbrane⟩
  have towerResult := towerCalculation towerSetup
  have identificationSetup : framework.KaluzaKleinIdentificationSetup :=
    ⟨⟨towerSetup, towerResult.1, towerResult.2⟩, reduction⟩
  have matchingResult := matchingCalculation identificationSetup
  apply
    framework.selectedKaluzaKleinTowerContext
      |>.setup_calculations_and_bridges_make_kaluza_klein_tower_route_applicable
  · exact
      framework.townsend_reduction_realizes_selected_compactification_setup
        reduction
  · intro charge
    have result := towerResult.2 charge
    exact
      ⟨result.1, result.2.1, result.2.2.1,
        result.2.2.2.2.1, result.2.2.2.2.2⟩
  · intro charge
    have result := matchingResult charge
    exact ⟨result.1, result.2.1, result.2.2.1⟩
  · intro charge
    exact (matchingResult charge).2.2.2
  · intro _setup _protectedTower _kaluzaKleinTower matched
    exact identificationBridge matched
  · intro identified
    exact originBridge identified

/-!
The same raw Townsend route structurally explains the supported compactified
origin without consuming an established origin endpoint or a reduction.
-/
theorem
    townsend_source_inputs_realize_structural_kaluza_klein_tower_origin_explanation
    (framework : PaperFramework)
    (lowEnergySetup : framework.LowEnergyReductionSetup)
    (lowEnergyCalculation : framework.LowEnergyReductionCalculation)
    (discreteSpectrum :
      framework.nonperturbativeSupermembraneSpectrumDiscrete
        .compactifiedSupermembrane)
    (magneticSixbrane :
      framework.magneticSixbraneIncluded framework.sixbraneState)
    (towerCalculation : framework.ChargedTowerCalculation)
    (matchingCalculation : framework.KaluzaKleinTowerMatchingCalculation)
    (identificationBridge : framework.KaluzaKleinStateIdentificationBridge)
    (originBridge : framework.CompactifiedSupermembraneOriginBridge) :
    framework.selectedKaluzaKleinTowerContext
      |>.DirectStructuralKaluzaKleinTowerOriginExplanationAt
        framework.selectedKaluzaKleinTowerModel :=
  framework.selectedKaluzaKleinTowerContext
    |>.applicable_route_realizes_structural_kaluza_klein_tower_origin_explanation
      (framework.townsend_source_inputs_make_shared_kaluza_klein_tower_route_applicable
        lowEnergySetup lowEnergyCalculation discreteSpectrum magneticSixbrane
          towerCalculation matchingCalculation identificationBridge originBridge)

/-!
The full raw Townsend route source-sensitively explains compactified origin
while retaining the origin-interpretation step absent from the narrower
compactification-reduction source token.
-/
theorem
    townsend_source_inputs_realize_source_structural_kaluza_klein_tower_origin_explanation
    (framework : PaperFramework)
    (lowEnergySetup : framework.LowEnergyReductionSetup)
    (lowEnergyCalculation : framework.LowEnergyReductionCalculation)
    (discreteSpectrum :
      framework.nonperturbativeSupermembraneSpectrumDiscrete
        .compactifiedSupermembrane)
    (magneticSixbrane :
      framework.magneticSixbraneIncluded framework.sixbraneState)
    (towerCalculation : framework.ChargedTowerCalculation)
    (matchingCalculation : framework.KaluzaKleinTowerMatchingCalculation)
    (identificationBridge : framework.KaluzaKleinStateIdentificationBridge)
    (originBridge : framework.CompactifiedSupermembraneOriginBridge) :
    framework.selectedKaluzaKleinTowerContext
      |>.DirectSourceStructuralKaluzaKleinTowerOriginExplanationAt
        framework.selectedKaluzaKleinTowerModel
        .chargedBlackHoleTowerMatchingIdentificationAndOriginInterpretation
        framework.townsendKaluzaKleinOriginExplanationDerivationObtains := by
  have sourceRealized :
      framework.townsendKaluzaKleinOriginExplanationDerivationObtains
        .chargedBlackHoleTowerMatchingIdentificationAndOriginInterpretation :=
    ⟨⟨lowEnergySetup, lowEnergyCalculation, discreteSpectrum,
        magneticSixbrane, towerCalculation, matchingCalculation,
        identificationBridge⟩,
      originBridge⟩
  exact
    framework.selectedKaluzaKleinTowerContext
      |>.source_derivation_and_applicable_route_realize_source_structural_kaluza_klein_tower_origin_explanation
        framework.selectedKaluzaKleinTowerModel
        .chargedBlackHoleTowerMatchingIdentificationAndOriginInterpretation
        framework.townsendKaluzaKleinOriginExplanationDerivationObtains
        sourceRealized
        (framework.townsend_source_inputs_make_shared_kaluza_klein_tower_route_applicable
          lowEnergySetup lowEnergyCalculation discreteSpectrum magneticSixbrane
            towerCalculation matchingCalculation identificationBridge originBridge)

def selectedKaluzaKleinTowerInterpretation :
    KaluzaKleinTowerInterpretation
      Theory World Description PhysicalSystem State Int MassDatum
        Compactification Regime where
  theoryUsesKaluzaKleinTowerModel := fun theory model =>
    theory = .compactifiedSupermembrane ∧
      model = framework.selectedKaluzaKleinTowerModel ∧
        framework.theoryUsesSelectedTower theory
  kaluzaKleinTowerModelRepresentsWorld := fun model world =>
    world = .selectedTypeIIASystem ∧
      model = framework.selectedKaluzaKleinTowerModel ∧
        framework.selectedTowerRepresentsWorld world
  theoryClaim := fun theory model claim =>
    theory = .compactifiedSupermembrane ∧
      model = framework.selectedKaluzaKleinTowerModel ∧
        framework.selectedKaluzaKleinTowerContext.SharedClaimHoldsAt
          model claim
  physicalClaim := fun world model claim =>
    world = .selectedTypeIIASystem ∧
      model = framework.selectedKaluzaKleinTowerModel ∧
        framework.selectedKaluzaKleinTowerContext.SharedClaimHoldsAt
          model claim

theorem townsend_routes_make_shared_kaluza_klein_tower_route_applicable
    (origin : framework.SupportedCompactifiedSupermembraneOrigin) :
    framework.selectedKaluzaKleinTowerContext
      |>.KaluzaKleinTowerRouteApplicableAt
        framework.selectedKaluzaKleinTowerModel := by
  rcases origin with ⟨identificationSetup, towerResult, originSupport⟩
  have tower := identificationSetup.1
  have reduction := identificationSetup.2
  apply
    framework.selectedKaluzaKleinTowerContext
      |>.setup_calculations_and_bridges_make_kaluza_klein_tower_route_applicable
  · exact
      framework.townsend_reduction_realizes_selected_compactification_setup
        reduction
  · intro charge
    have result := tower.2.2 charge
    exact
      ⟨result.1, result.2.1, result.2.2.1,
        result.2.2.2.2.1, result.2.2.2.2.2⟩
  · intro charge
    have result := towerResult charge
    exact ⟨result.1, result.2.1, result.2.2.1⟩
  · intro charge
    exact (towerResult charge).2.2.2.1
  · intro _setup _protectedTower _kaluzaKleinTower _matched
    exact fun charge => (towerResult charge).2.2.2.2
  · intro _identified
    exact originSupport

theorem townsend_routes_establish_shared_kaluza_klein_tower_origin_evidence
    (origin : framework.SupportedCompactifiedSupermembraneOrigin) :
    framework.selectedKaluzaKleinTowerContext
      |>.EstablishedKaluzaKleinTowerOriginEvidenceAt
        framework.selectedKaluzaKleinTowerModel :=
  framework.selectedKaluzaKleinTowerContext
    |>.applicable_route_establishes_kaluza_klein_tower_origin_evidence
      (framework.townsend_routes_make_shared_kaluza_klein_tower_route_applicable
        origin)

/--
Townsend's compactified eleven-dimensional tower realizes the scoped
derivational relation to the identified ten-dimensional protected tower. The
further supermembrane-origin interpretation remains a separate conclusion.
-/
theorem
    townsend_tower_origin_realizes_compactification_derivational_reduction
    (origin : framework.SupportedCompactifiedSupermembraneOrigin) :
    framework.selectedKaluzaKleinTowerModel
      |>.DirectCompactificationTowerDerivationalReductionAt :=
  framework.selectedKaluzaKleinTowerContext
    |>.established_tower_origin_evidence_realizes_compactification_derivational_reduction
      (framework.townsend_routes_establish_shared_kaluza_klein_tower_origin_evidence
        origin)

theorem townsend_routes_exhibit_nonvacuous_shared_kaluza_klein_tower_origin
    (origin : framework.SupportedCompactifiedSupermembraneOrigin) :
    framework.selectedKaluzaKleinTowerModel
      |>.NonvacuousKaluzaKleinTowerOriginEvidenceAt :=
  framework.selectedKaluzaKleinTowerContext
    |>.established_tower_origin_evidence_exhibits_nonvacuous_kaluza_klein_tower_origin
      (framework.townsend_routes_establish_shared_kaluza_klein_tower_origin_evidence
        origin)

theorem kaluza_klein_tower_model_inputs_establish_theory_model_grounding
    (reduction : framework.EstablishedLowEnergyReduction)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedKaluzaKleinTowerContext
      |>.TheoryModelGroundingAt
        framework.selectedKaluzaKleinTowerInterpretation
          .compactifiedSupermembrane .selectedTypeIIASystem
            framework.selectedKaluzaKleinTowerModel := by
  apply
    framework.selectedKaluzaKleinTowerContext
      |>.theory_model_inputs_establish_grounding
        framework.selectedKaluzaKleinTowerInterpretation
  · exact
      framework.townsend_reduction_realizes_selected_compactification_setup
        reduction
  · exact ⟨rfl, rfl, grounding.1⟩
  · exact ⟨rfl, rfl, grounding.2⟩
  · intro claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩
  · intro claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩

theorem townsend_routes_establish_grounded_shared_kaluza_klein_tower_evidence
    (origin : framework.SupportedCompactifiedSupermembraneOrigin)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedKaluzaKleinTowerContext
      |>.TheoryModelGroundedKaluzaKleinTowerOriginEvidenceAt
        framework.selectedKaluzaKleinTowerInterpretation
          .compactifiedSupermembrane .selectedTypeIIASystem
            framework.selectedKaluzaKleinTowerModel :=
  framework.selectedKaluzaKleinTowerContext
    |>.established_tower_origin_evidence_and_grounding_establish_grounded_result
      framework.selectedKaluzaKleinTowerInterpretation
        (framework.townsend_routes_establish_shared_kaluza_klein_tower_origin_evidence
          origin)
        (framework.kaluza_klein_tower_model_inputs_establish_theory_model_grounding
          origin.1.2 grounding)

theorem grounded_townsend_tower_evidence_transfers_every_shared_claim
    (grounded :
      framework.selectedKaluzaKleinTowerContext
        |>.TheoryModelGroundedKaluzaKleinTowerOriginEvidenceAt
          framework.selectedKaluzaKleinTowerInterpretation
            .compactifiedSupermembrane .selectedTypeIIASystem
              framework.selectedKaluzaKleinTowerModel) :
    ∀ claim,
      (framework.selectedKaluzaKleinTowerContext.toTheoryModelContext
          framework.selectedKaluzaKleinTowerInterpretation).theoryEntails
            (KaluzaKleinTowerContext.kaluzaKleinTowerTheoryAt
              .compactifiedSupermembrane
              framework.selectedKaluzaKleinTowerModel) claim () ∧
        (framework.selectedKaluzaKleinTowerContext.toTheoryModelContext
          framework.selectedKaluzaKleinTowerInterpretation).trueIn
            (KaluzaKleinTowerContext.kaluzaKleinTowerWorldAt
              .selectedTypeIIASystem
              framework.selectedKaluzaKleinTowerModel) claim () :=
  framework.selectedKaluzaKleinTowerContext
    |>.grounded_tower_origin_evidence_transfers_all_claims_to_theory_and_world
      framework.selectedKaluzaKleinTowerInterpretation grounded

end PaperFramework

end PhysicsLogic.Papers.TownsendSupermembrane1995
