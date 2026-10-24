import PhysicsLogic.Framework.BraneWorldvolumeDecoupling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Formal Logic of Itzhaki-Maldacena-Sonnenschein-Yankielowicz 1998

This module parses the logical structure of the original arXiv v1 paper
`hep-th/9802042`. It separates the common Dp field-theory limit, the
effective-coupling and supergravity-validity calculations, the paper's
energy-dependent description maps for D0, D1, D2, D4, D5, and D6 systems,
the IIA NS5 extension, and the D6 non-decoupling argument.

Metric substitutions, curvature and dilaton calculations, duality
transformations, thermodynamic calculations, and localization analyses are
represented as named proposition-valued calculation hypotheses. Their exact
logical outputs are consumed by checked theorems.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.ItzhakiMaldacenaSonnenscheinYankielowicz1998

open PhysicsLogic.Framework

inductive BraneSystem where
  | d0
  | d1
  | d2
  | d4
  | d5
  | d6
  | iiaNS5
deriving DecidableEq, Repr

inductive Description where
  | typeIIWithDpBranes
  | asymptoticBulk
  | worldvolumeSYM
  | perturbativeSYM
  | typeIIAD0
  | elevenDimensionalWave
  | matrixBlackHole
  | typeIIBD1
  | fundamentalString
  | freeOrbifoldCFT
  | typeIIAD2
  | upliftedM2
  | localizedM2
  | ads4TimesS7
  | typeIIAD4
  | compactifiedSixDimensional02Theory
  | ads7TimesS4
  | typeIIBD5
  | typeIIBNS5
  | localizedM5
  | typeIIAD6
  | aleMTheory
deriving DecidableEq, Repr

inductive PhysicalLimit where
  | fieldTheory
deriving DecidableEq, Repr

inductive HolographicTheory where
  | largeNMaximallySupersymmetricYangMills
deriving DecidableEq, Repr

inductive HolographicWorld where
  | selectedD2LowEnergySystem
deriving DecidableEq, Repr

/-- Itzhaki et al.'s fixed-coupling D2 field-theory-limit derivation. -/
inductive D2WorldvolumeDecouplingDerivation where
  | fixedYangMillsCouplingEnergyAndRadialScaleBulkDecoupling
deriving DecidableEq, Repr

/--
Paper-local scaling data for the Dp field-theory limit. The sequence index
approaches `alpha' = 0`; no convergence or fixed-scale claim is stored as a
proof field.
-/
structure DpFieldTheoryScalingProfile where
  alphaPrime : Nat -> Real
  stringCoupling : Nat -> Real
  radialSeparation : Nat -> Real
  fieldTheoryEnergyAt : Nat -> Real
  radialEnergyScale : Real
  fieldTheoryEnergy : Real

namespace DpFieldTheoryScalingProfile

def AlphaPrimeTendsToZero
    (profile : DpFieldTheoryScalingProfile) : Prop :=
  Filter.Tendsto profile.alphaPrime Filter.atTop (nhds 0)

def PositiveStringScale
    (profile : DpFieldTheoryScalingProfile) : Prop :=
  forall step, 0 < profile.alphaPrime step

/-- Fixed `U = r / alpha'`, written without division. -/
def FixedRadialEnergyScale
    (profile : DpFieldTheoryScalingProfile) : Prop :=
  forall step,
    profile.radialSeparation step =
      profile.alphaPrime step * profile.radialEnergyScale

def FixedFieldTheoryEnergy
    (profile : DpFieldTheoryScalingProfile) : Prop :=
  forall step,
    profile.fieldTheoryEnergyAt step = profile.fieldTheoryEnergy

/-- D2 specialization of `gYM^2 = gs / sqrt(alpha')`. -/
def D2YangMillsCouplingScaling
    (profile : DpFieldTheoryScalingProfile)
    (yangMillsCouplingSquared : Real) : Prop :=
  forall step,
    profile.stringCoupling step =
      yangMillsCouplingSquared * Real.sqrt (profile.alphaPrime step)

end DpFieldTheoryScalingProfile

/-- Source-valued effective coupling, curvature, dilaton, and validity bound. -/
structure DpSupergravityValidityReadout where
  rankValue : Nat
  spatialDimensionValue : Nat
  yangMillsCouplingSquaredValue : Real
  radialEnergyValue : Real
  effectiveCouplingSquaredValue : Real
  stringCurvatureValue : Real
  localStringCouplingValue : Real
  supergravityUpperBoundValue : Real

namespace DpSupergravityValidityReadout

/--
The original general formulas, with the dilaton relation raised to the fourth
power to avoid replacing the printed physical scaling by an arbitrary label.
-/
def RetainsPrintedEffectiveCouplingCurvatureAndDilaton
    (readout : DpSupergravityValidityReadout) : Prop :=
  1 < readout.rankValue ∧
    readout.spatialDimensionValue < 7 ∧
      0 < readout.yangMillsCouplingSquaredValue ∧
        0 < readout.radialEnergyValue ∧
          readout.effectiveCouplingSquaredValue =
              readout.yangMillsCouplingSquaredValue *
                readout.rankValue *
                  readout.radialEnergyValue ^
                    ((readout.spatialDimensionValue : Int) - 3) ∧
            readout.supergravityUpperBoundValue =
                Real.rpow (readout.rankValue : Real)
                  (4 / (7 - (readout.spatialDimensionValue : Real))) ∧
              0 < readout.stringCurvatureValue ∧
                readout.stringCurvatureValue ^ 2 *
                    readout.effectiveCouplingSquaredValue = 1 ∧
                  0 < readout.localStringCouplingValue ∧
                    readout.localStringCouplingValue ^ 4 *
                        (readout.rankValue : Real) ^ 4 =
                      readout.effectiveCouplingSquaredValue ^
                        (7 - readout.spatialDimensionValue)

def IsInsidePrintedTypeIIWindow
    (readout : DpSupergravityValidityReadout) : Prop :=
  1 < readout.effectiveCouplingSquaredValue ∧
    readout.effectiveCouplingSquaredValue <
      readout.supergravityUpperBoundValue

def HasSmallStringCurvature
    (readout : DpSupergravityValidityReadout) : Prop :=
  readout.stringCurvatureValue < 1

def HasSmallLocalStringCoupling
    (readout : DpSupergravityValidityReadout) : Prop :=
  readout.localStringCouplingValue < 1

def physicalD6SupergravityWindow : DpSupergravityValidityReadout where
  rankValue := 3
  spatialDimensionValue := 6
  yangMillsCouplingSquaredValue := 2 / 3
  radialEnergyValue := 2
  effectiveCouplingSquaredValue := 16
  stringCurvatureValue := 1 / 4
  localStringCouplingValue := 2 / 3
  supergravityUpperBoundValue := 81

theorem d6_witness_realizes_printed_coupling_curvature_dilaton_and_window :
    (physicalD6SupergravityWindow
      |>.RetainsPrintedEffectiveCouplingCurvatureAndDilaton) ∧
      physicalD6SupergravityWindow.IsInsidePrintedTypeIIWindow ∧
        physicalD6SupergravityWindow.HasSmallStringCurvature ∧
          physicalD6SupergravityWindow.HasSmallLocalStringCoupling := by
  norm_num [RetainsPrintedEffectiveCouplingCurvatureAndDilaton,
    IsInsidePrintedTypeIIWindow, HasSmallStringCurvature,
    HasSmallLocalStringCoupling, physicalD6SupergravityWindow,
    Real.rpow_natCast]
  change (81 : Real) = Real.rpow 3 (4 / 1)
  have fourthPower : Real.rpow (3 : Real) (4 : Real) = 81 := by
    calc
      Real.rpow (3 : Real) (4 : Real) =
          (3 : Real) ^ (4 : Real) := by rfl
      _ = (3 : Real) ^ (4 : Nat) := Real.rpow_natCast 3 4
      _ = 81 := by norm_num
  simpa using fourthPower.symm

end DpSupergravityValidityReadout

/-- The S-dual NS5 throat retains its unbounded proper length and escape mode. -/
structure D5InfiniteThroatReadout where
  rankValue : Nat
  dualStringScaleSquaredValue : Real
  stringCurvatureValue : Real
  escapingModeEnergyValue : Real
  escapeThresholdValue : Real
  properThroatLengthAt : Nat -> Real

namespace D5InfiniteThroatReadout

def RetainsPrintedInfiniteThroat
    (readout : D5InfiniteThroatReadout) : Prop :=
  1 < readout.rankValue ∧
    0 < readout.dualStringScaleSquaredValue ∧
      readout.stringCurvatureValue * readout.rankValue = 1 ∧
        0 < readout.escapeThresholdValue ∧
          readout.escapeThresholdValue ^ 2 *
              readout.rankValue * readout.dualStringScaleSquaredValue = 1 ∧
            readout.escapeThresholdValue <
              readout.escapingModeEnergyValue ∧
              ∀ step,
                readout.properThroatLengthAt step =
                  (step : Real) * readout.dualStringScaleSquaredValue

def physicalInfiniteThroat : D5InfiniteThroatReadout where
  rankValue := 4
  dualStringScaleSquaredValue := 1
  stringCurvatureValue := 1 / 4
  escapingModeEnergyValue := 1
  escapeThresholdValue := 1 / 2
  properThroatLengthAt := fun step => step

theorem physical_ns5_throat_retains_curvature_escape_and_unbounded_length :
    physicalInfiniteThroat.RetainsPrintedInfiniteThroat ∧
      ∀ bound : Real, ∃ step,
        bound < physicalInfiniteThroat.properThroatLengthAt step := by
  constructor
  · norm_num [RetainsPrintedInfiniteThroat, physicalInfiniteThroat]
  · intro bound
    obtain ⟨step, larger⟩ := exists_nat_gt bound
    exact ⟨step, larger⟩

end D5InfiniteThroatReadout

/-- D6's actual flat ALE uplift and escaping massive geodesic. -/
structure D6AsymptoticGeometryReadout where
  rankValue : Nat
  planckLengthValue : Real
  radialEnergyValue : Real
  radialCoordinateValue : Real
  normalizedOrbifoldPeriodValue : Real
  riemannCurvatureValue : Real
  massiveGeodesicRestMassValue : Real
  massiveGeodesicEnergyValue : Real
  asymptoticEscapeFluxValue : Real

namespace D6AsymptoticGeometryReadout

def RetainsPrintedALEGeometryAndMassiveEscape
    (readout : D6AsymptoticGeometryReadout) : Prop :=
  0 < readout.rankValue ∧
    0 < readout.planckLengthValue ∧
      0 < readout.radialEnergyValue ∧
        0 < readout.radialCoordinateValue ∧
          readout.radialCoordinateValue ^ 2 =
              2 * readout.rankValue *
                readout.planckLengthValue ^ 3 * readout.radialEnergyValue ∧
            readout.normalizedOrbifoldPeriodValue * readout.rankValue = 1 ∧
              readout.riemannCurvatureValue = 0 ∧
                0 < readout.massiveGeodesicRestMassValue ∧
                  readout.massiveGeodesicRestMassValue <
                      readout.massiveGeodesicEnergyValue ∧
                    0 < readout.asymptoticEscapeFluxValue

def physicalD6ALEGeometry : D6AsymptoticGeometryReadout where
  rankValue := 3
  planckLengthValue := 1
  radialEnergyValue := 3 / 2
  radialCoordinateValue := 3
  normalizedOrbifoldPeriodValue := 1 / 3
  riemannCurvatureValue := 0
  massiveGeodesicRestMassValue := 1
  massiveGeodesicEnergyValue := 2
  asymptoticEscapeFluxValue := 1

theorem physical_d6_ale_geometry_retains_orbifold_and_massive_escape :
    physicalD6ALEGeometry.RetainsPrintedALEGeometryAndMassiveEscape := by
  norm_num [RetainsPrintedALEGeometryAndMassiveEscape, physicalD6ALEGeometry]
  rfl

end D6AsymptoticGeometryReadout

/-- Nonextremal D6 uplift, horizon scale, Hawking temperature, and bulk flux. -/
structure D6ThermalEmissionReadout where
  rankValue : Nat
  planckLengthValue : Real
  energyDensityAboveExtremalityValue : Real
  horizonRadialEnergyValue : Real
  horizonRadiusValue : Real
  hawkingTemperatureValue : Real
  asymptoticHawkingFluxValue : Real
  worldvolumeEnergyLeakageValue : Real

namespace D6ThermalEmissionReadout

def RetainsPrintedNonextremalHorizonTemperatureAndFlux
    (readout : D6ThermalEmissionReadout) : Prop :=
  0 < readout.rankValue ∧
    0 < readout.planckLengthValue ∧
      0 < readout.energyDensityAboveExtremalityValue ∧
        0 < readout.horizonRadialEnergyValue ∧
          0 < readout.horizonRadiusValue ∧
            readout.horizonRadiusValue ^ 2 =
                2 * readout.rankValue * readout.planckLengthValue ^ 3 *
                  readout.horizonRadialEnergyValue ∧
              0 < readout.hawkingTemperatureValue ∧
                readout.hawkingTemperatureValue ^ 2 *
                    readout.rankValue * readout.planckLengthValue ^ 9 *
                      readout.energyDensityAboveExtremalityValue = 1 ∧
                  0 < readout.asymptoticHawkingFluxValue ∧
                    readout.worldvolumeEnergyLeakageValue =
                      readout.asymptoticHawkingFluxValue

def physicalNonextremalD6Emission : D6ThermalEmissionReadout where
  rankValue := 3
  planckLengthValue := 1
  energyDensityAboveExtremalityValue := 3
  horizonRadialEnergyValue := 3 / 2
  horizonRadiusValue := 3
  hawkingTemperatureValue := 1 / 3
  asymptoticHawkingFluxValue := 2
  worldvolumeEnergyLeakageValue := 2

theorem physical_d6_horizon_realizes_hawking_temperature_and_bulk_flux :
    physicalNonextremalD6Emission
      |>.RetainsPrintedNonextremalHorizonTemperatureAndFlux := by
  norm_num [RetainsPrintedNonextremalHorizonTemperatureAndFlux,
    physicalNonextremalD6Emission]
  rfl

end D6ThermalEmissionReadout

def spatialDimension : BraneSystem → Int
  | .d0 => 0
  | .d1 => 1
  | .d2 => 2
  | .d4 => 4
  | .d5 => 5
  | .d6 => 6
  | .iiaNS5 => 5

/--
Paper-local physical vocabulary. Proof fields are deliberately absent:
calculations and physical principles occur as explicit theorem hypotheses.
-/
structure PaperFramework where
  rank : Nat
  yangMillsCoupling : Real
  yangMillsCouplingSquared : Real
  scaling : DpFieldTheoryScalingProfile
  supergravityValidityReadout : DpSupergravityValidityReadout
  d5InfiniteThroatReadout : D5InfiniteThroatReadout
  d6AsymptoticGeometryReadout : D6AsymptoticGeometryReadout
  d6ThermalEmissionReadout : D6ThermalEmissionReadout

  selectedSystem : BraneSystem → Prop
  fieldTheoryLimitSelected : BraneSystem → Prop
  survivesLimit : Description → PhysicalLimit → Prop
  lowEnergySectorOf :
    Description → Description → PhysicalLimit → Prop
  decouplesFrom :
    Description → Description → PhysicalLimit → Prop

  worldvolumeDimension : BraneSystem → Nat
  worldvolumeSupersymmetryCount : BraneSystem → Nat
  worldvolumeGaugeRank : BraneSystem → Nat

  effectiveCouplingSquared : BraneSystem → Real → Real
  typeIISupergravityUpperBound : BraneSystem → Real
  perturbativeSYMReliableAt : BraneSystem → Real → Prop
  typeIISupergravityReliableAt : BraneSystem → Real → Prop
  descriptionReliableAt : Description → BraneSystem → Real → Prop

  d2M2LocalizationThreshold : Real
  d2IIALowerThreshold : Real
  d2IIAUpperThreshold : Real

  d1OrbifoldThreshold : Real
  d1FStringUpperThreshold : Real
  d1DStringUpperThreshold : Real

  d0MatrixBlackHoleThreshold : Real
  d0IIALowerThreshold : Real
  d0IIAUpperThreshold : Real

  d4SYMUpperThreshold : Real
  d4IIAUpperThreshold : Real

  d5SYMUpperThreshold : Real
  d5D5UpperThreshold : Real

  d6SYMUpperThreshold : Real
  d6IIAUpperThreshold : Real

  massiveGeodesicCanReachAsymptoticBulk : BraneSystem → Prop
  hawkingRadiationReachesAsymptoticBulk : BraneSystem → Prop
  hasDecoupledWorldvolumeLimit : BraneSystem → Prop

namespace PaperFramework

def GeneralDpSetup
    (framework : PaperFramework) : Prop :=
  0 < framework.rank ∧
    0 < framework.yangMillsCoupling ∧
      framework.yangMillsCouplingSquared =
        framework.yangMillsCoupling ^ 2 ∧
        (∀ system,
          system ≠ .iiaNS5 →
            framework.worldvolumeDimension system =
              Int.toNat (spatialDimension system + 1)) ∧
          (∀ system,
            system ≠ .iiaNS5 →
              framework.worldvolumeSupersymmetryCount system = 16) ∧
            (∀ system,
              system ≠ .iiaNS5 →
                framework.worldvolumeGaugeRank system = framework.rank)

def D2LocalSetup
    (framework : PaperFramework) : Prop :=
  framework.selectedSystem .d2 ∧
    framework.worldvolumeDimension .d2 = 3 ∧
      framework.worldvolumeSupersymmetryCount .d2 = 16 ∧
        framework.worldvolumeGaugeRank .d2 = framework.rank

def D2Setup
    (framework : PaperFramework) : Prop :=
  framework.GeneralDpSetup ∧ framework.D2LocalSetup

theorem general_dp_setup_and_d2_local_setup_establish_d2_setup
    (framework : PaperFramework)
    (generalSetup : framework.GeneralDpSetup)
    (localSetup : framework.D2LocalSetup) :
    framework.D2Setup :=
  ⟨generalSetup, localSetup⟩

/--
The actual D2 field-theory scaling of the original paper: `alpha'` tends to
zero while positive string scale, `U`, field-theory energy, and `gYM^2` are
kept in the stated relations.
-/
def D2FieldTheoryLimitScaling
    (framework : PaperFramework) : Prop :=
  framework.scaling.AlphaPrimeTendsToZero ∧
    framework.scaling.PositiveStringScale ∧
      0 < framework.scaling.radialEnergyScale ∧
        framework.scaling.FixedRadialEnergyScale ∧
          0 < framework.scaling.fieldTheoryEnergy ∧
            framework.scaling.FixedFieldTheoryEnergy ∧
              framework.scaling.D2YangMillsCouplingScaling
                framework.yangMillsCouplingSquared

def FieldTheoryLimitAt
    (framework : PaperFramework) (system : BraneSystem) : Prop :=
  framework.fieldTheoryLimitSelected system ∧
    (system = .d2 -> framework.D2FieldTheoryLimitScaling)

theorem d2_field_theory_limit_retains_fixed_scales
    (framework : PaperFramework)
    (limit : framework.FieldTheoryLimitAt .d2) :
    framework.D2FieldTheoryLimitScaling :=
  limit.2 rfl

def D2WorldvolumeTheorySurvives
    (framework : PaperFramework) : Prop :=
  framework.survivesLimit .worldvolumeSYM .fieldTheory

def D2OpenStringLowEnergyDecomposition
    (framework : PaperFramework) : Prop :=
  framework.lowEnergySectorOf
      .worldvolumeSYM .typeIIWithDpBranes .fieldTheory ∧
    framework.lowEnergySectorOf
      .asymptoticBulk .typeIIWithDpBranes .fieldTheory ∧
      framework.decouplesFrom
        .worldvolumeSYM .asymptoticBulk .fieldTheory ∧
        framework.decouplesFrom
          .asymptoticBulk .worldvolumeSYM .fieldTheory

/--
Exact output imported from the D2 field-theory-limit analysis: the
three-dimensional `U(N)` theory with sixteen supersymmetries survives, and
the worldvolume and asymptotic bulk sectors decouple.
-/
def D2FieldTheoryLimitCalculation
    (framework : PaperFramework) : Prop :=
  framework.D2Setup →
    framework.FieldTheoryLimitAt .d2 →
      framework.D2WorldvolumeTheorySurvives ∧
        framework.D2OpenStringLowEnergyDecomposition

def toBraneWorldvolumeDecouplingContext
    (framework : PaperFramework) :
    BraneWorldvolumeDecouplingContext
      BraneSystem Description PhysicalLimit where
  selectedSystem := .d2
  selectedParentDescription := .typeIIWithDpBranes
  selectedWorldvolumeDescription := .worldvolumeSYM
  selectedAsymptoticBulkDescription := .asymptoticBulk
  selectedLimit := .fieldTheory
  selectedBraneSystem := fun system =>
    system = .d2 ∧ framework.D2Setup
  parentDescription := fun system description =>
    system = .d2 ∧ description = .typeIIWithDpBranes
  worldvolumeDescription := fun system description =>
    system = .d2 ∧ description = .worldvolumeSYM
  asymptoticBulkDescription := fun system description =>
    system = .d2 ∧ description = .asymptoticBulk
  fieldTheoryLimit := fun system limit =>
    system = .d2 ∧ limit = .fieldTheory ∧
      framework.FieldTheoryLimitAt .d2
  survivesLimit := framework.survivesLimit
  lowEnergySectorOf := framework.lowEnergySectorOf
  decouplesFrom := framework.decouplesFrom

def selectedD2DecouplingModel
    (framework : PaperFramework) :
    BraneWorldvolumeDecouplingModel
      BraneSystem Description PhysicalLimit :=
  framework.toBraneWorldvolumeDecouplingContext.selectedModel

theorem d2_decoupling_model_retains_paper_semantics
    (framework : PaperFramework) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.SelectedBraneWorldvolumeDecouplingSemanticsAt
        framework.selectedD2DecouplingModel :=
  rfl

def toBraneWorldvolumeDecouplingInterpretation
    (framework : PaperFramework) :
    BraneWorldvolumeDecouplingInterpretation
      HolographicTheory HolographicWorld
        BraneSystem Description PhysicalLimit where
  theoryUsesDecouplingModel := fun theory model =>
    theory = .largeNMaximallySupersymmetricYangMills ∧
      model.system = .d2 ∧
        framework.D2Setup ∧
          framework.FieldTheoryLimitAt .d2 ∧
            model.parent = .typeIIWithDpBranes ∧
              model.worldvolume = .worldvolumeSYM ∧
                model.asymptoticBulk = .asymptoticBulk ∧
                  model.limit = .fieldTheory
  decouplingModelRepresentsWorld := fun model world =>
    world = .selectedD2LowEnergySystem ∧
      model.system = .d2 ∧
        framework.D2Setup ∧
          framework.FieldTheoryLimitAt .d2 ∧
            model.parent = .typeIIWithDpBranes ∧
              model.worldvolume = .worldvolumeSYM ∧
                model.asymptoticBulk = .asymptoticBulk ∧
                  model.limit = .fieldTheory
  theoryClaim := fun _ model claim =>
    framework.toBraneWorldvolumeDecouplingContext
      |>.BraneWorldvolumeDecouplingClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toBraneWorldvolumeDecouplingContext
      |>.BraneWorldvolumeDecouplingClaimHoldsAt model claim

/--
Raw paper-local inputs constituting the D2 worldvolume-decoupling route. The
field-theory-limit proposition retains the original fixed `gYM^2`, energy,
and `U` scaling rather than an opaque limit label.
-/
def D2WorldvolumeDecouplingDerivationObtains
    (framework : PaperFramework) :
    D2WorldvolumeDecouplingDerivation -> Prop
  | .fixedYangMillsCouplingEnergyAndRadialScaleBulkDecoupling =>
      framework.D2Setup ∧
        framework.FieldTheoryLimitAt .d2 ∧
          framework.D2FieldTheoryLimitCalculation

theorem d2_setup_realizes_shared_brane_limit_setup
    (framework : PaperFramework)
    (setup : framework.D2Setup)
    (limit : framework.FieldTheoryLimitAt .d2) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.BraneLimitSetupAt
        framework.selectedD2DecouplingModel := by
  exact
    ⟨⟨rfl, setup⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, limit⟩,
      by simp [selectedD2DecouplingModel,
        toBraneWorldvolumeDecouplingContext,
        BraneWorldvolumeDecouplingContext.selectedModel,
        BraneWorldvolumeDecouplingContext.modelAt],
      by simp [selectedD2DecouplingModel,
        toBraneWorldvolumeDecouplingContext,
        BraneWorldvolumeDecouplingContext.selectedModel,
        BraneWorldvolumeDecouplingContext.modelAt],
      by simp [selectedD2DecouplingModel,
        toBraneWorldvolumeDecouplingContext,
        BraneWorldvolumeDecouplingContext.selectedModel,
        BraneWorldvolumeDecouplingContext.modelAt]⟩

theorem d2_limit_calculation_realizes_shared_decoupling_calculation
    (framework : PaperFramework)
    (calculation : framework.D2FieldTheoryLimitCalculation) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.WorldvolumeDecouplingCalculationAt
        framework.selectedD2DecouplingModel := by
  intro sharedSetup
  have setup : framework.D2Setup := sharedSetup.1.2
  have limit : framework.FieldTheoryLimitAt .d2 :=
    sharedSetup.2.2.2.2.1.2.2
  exact calculation setup limit

theorem d2_inputs_make_shared_decoupling_route_applicable
    (framework : PaperFramework)
    (setup : framework.D2Setup)
    (limit : framework.FieldTheoryLimitAt .d2)
    (calculation : framework.D2FieldTheoryLimitCalculation) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.BraneWorldvolumeDecouplingRouteApplicableAt
        framework.selectedD2DecouplingModel := by
  apply
    framework.toBraneWorldvolumeDecouplingContext
      |>.setup_and_calculation_make_decoupling_route_applicable
  · exact framework.d2_decoupling_model_retains_paper_semantics
  · exact framework.d2_setup_realizes_shared_brane_limit_setup setup limit
  · exact
      framework.d2_limit_calculation_realizes_shared_decoupling_calculation
        calculation

/--
The raw D2 setup, field-theory limit, and decoupling calculation structurally
explain the selected surviving, mutually-decoupled worldvolume sector without
consuming a shared endpoint or derivational-reduction wrapper.
-/
theorem
    d2_inputs_realize_structural_brane_worldvolume_decoupling_explanation
    (framework : PaperFramework)
    (setup : framework.D2Setup)
    (limit : framework.FieldTheoryLimitAt .d2)
    (calculation : framework.D2FieldTheoryLimitCalculation) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.DirectStructuralBraneWorldvolumeDecouplingExplanationAt
        framework.selectedD2DecouplingModel :=
  framework.toBraneWorldvolumeDecouplingContext
    |>.applicable_route_realizes_structural_brane_worldvolume_decoupling_explanation
      (framework.d2_inputs_make_shared_decoupling_route_applicable
        setup limit calculation)

/--
The typed D2 source reconstructs the raw shared route rather than storing an
established decoupling output or ordinary explanation.
-/
theorem d2_source_derivation_makes_shared_decoupling_route_applicable
    (framework : PaperFramework)
    (source :
      framework.D2WorldvolumeDecouplingDerivationObtains
        .fixedYangMillsCouplingEnergyAndRadialScaleBulkDecoupling) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.BraneWorldvolumeDecouplingRouteApplicableAt
        framework.selectedD2DecouplingModel := by
  rcases source with ⟨setup, limit, calculation⟩
  exact
    framework.d2_inputs_make_shared_decoupling_route_applicable
      setup limit calculation

/--
The typed D2 source realizes the stronger source-sensitive structural
explanation without identifying this fixed-coupling scaling route with
Maldacena's fixed-`U` D3 construction.
-/
theorem
    d2_source_inputs_realize_source_structural_brane_worldvolume_decoupling_explanation
    (framework : PaperFramework)
    (source :
      framework.D2WorldvolumeDecouplingDerivationObtains
        .fixedYangMillsCouplingEnergyAndRadialScaleBulkDecoupling) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.DirectSourceStructuralBraneWorldvolumeDecouplingExplanationAt
        framework.selectedD2DecouplingModel
        .fixedYangMillsCouplingEnergyAndRadialScaleBulkDecoupling
        framework.D2WorldvolumeDecouplingDerivationObtains := by
  apply
    framework.toBraneWorldvolumeDecouplingContext
      |>.source_derivation_and_applicable_route_realize_source_structural_brane_worldvolume_decoupling_explanation
        framework.selectedD2DecouplingModel
        .fixedYangMillsCouplingEnergyAndRadialScaleBulkDecoupling
        framework.D2WorldvolumeDecouplingDerivationObtains
  · exact source
  · exact
      framework
        |>.d2_source_derivation_makes_shared_decoupling_route_applicable
          source

theorem d2_field_theory_limit_realizes_shared_worldvolume_decoupling
    (framework : PaperFramework)
    (setup : framework.D2Setup)
    (limit : framework.FieldTheoryLimitAt .d2)
    (calculation : framework.D2FieldTheoryLimitCalculation) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.EstablishedBraneWorldvolumeDecouplingAt
        framework.selectedD2DecouplingModel :=
  framework.toBraneWorldvolumeDecouplingContext
    |>.applicable_route_establishes_brane_worldvolume_decoupling
      (framework.d2_inputs_make_shared_decoupling_route_applicable
        setup limit calculation)

theorem
    d2_field_theory_limit_exhibits_nonvacuous_shared_worldvolume_decoupling
    (framework : PaperFramework)
    (setup : framework.D2Setup)
    (limit : framework.FieldTheoryLimitAt .d2)
    (calculation : framework.D2FieldTheoryLimitCalculation) :
    framework.selectedD2DecouplingModel
      |>.NonvacuousBraneWorldvolumeDecouplingAt :=
  framework.toBraneWorldvolumeDecouplingContext
    |>.established_decoupling_exhibits_nonvacuous_brane_worldvolume_decoupling
      (framework.d2_field_theory_limit_realizes_shared_worldvolume_decoupling
        setup limit calculation)

/-- The D2 field-theory limit realizes derivational, not equivalence, semantics. -/
theorem d2_field_theory_limit_realizes_derivational_reduction
    (framework : PaperFramework)
    (setup : framework.D2Setup)
    (limit : framework.FieldTheoryLimitAt .d2)
    (calculation : framework.D2FieldTheoryLimitCalculation) :
    framework.selectedD2DecouplingModel
      |>.DirectBraneWorldvolumeDerivationalReductionAt :=
  framework.toBraneWorldvolumeDecouplingContext
    |>.applicable_route_realizes_brane_worldvolume_derivational_reduction
      (framework.d2_inputs_make_shared_decoupling_route_applicable
        setup limit calculation)

/--
The raw D2 setup, scaling limit, and decoupling calculation realize a
source-sensitive derivational reduction without identifying this route with
Maldacena's superconformal D3 construction or the paper's later D2/M2 regime
map.

Primary-source anchors: original TeX lines 395-425 and 637-649.
-/
theorem
    d2_source_inputs_realize_source_brane_worldvolume_derivational_reduction
    (framework : PaperFramework)
    (setup : framework.D2Setup)
    (limit : framework.FieldTheoryLimitAt .d2)
    (calculation : framework.D2FieldTheoryLimitCalculation) :
    framework.selectedD2DecouplingModel
      |>.DirectSourceBraneWorldvolumeDerivationalReductionAt
        .fixedYangMillsCouplingEnergyAndRadialScaleBulkDecoupling
          framework.D2WorldvolumeDecouplingDerivationObtains := by
  have route :=
    framework.d2_inputs_make_shared_decoupling_route_applicable
      setup limit calculation
  exact
    framework.toBraneWorldvolumeDecouplingContext
      |>.source_derivation_and_applicable_route_realize_brane_worldvolume_derivational_reduction
        .fixedYangMillsCouplingEnergyAndRadialScaleBulkDecoupling
          framework.D2WorldvolumeDecouplingDerivationObtains
            ⟨setup, limit, calculation⟩ route

/--
The selected D2 system and field-theory limit identify the worldvolume model
and represented low-energy system without assuming the calculation that later
establishes survival and mutual decoupling.

Primary-source anchors: original paper lines 395-407 and 638-649.
-/
theorem d2_model_inputs_establish_theory_model_grounding
    (framework : PaperFramework)
    (setup : framework.D2Setup)
    (limit : framework.FieldTheoryLimitAt .d2) :
    framework.toBraneWorldvolumeDecouplingContext.TheoryModelGroundingAt
      framework.toBraneWorldvolumeDecouplingInterpretation
      .largeNMaximallySupersymmetricYangMills
      .selectedD2LowEnergySystem
      framework.selectedD2DecouplingModel := by
  have theoryUses :
      framework.toBraneWorldvolumeDecouplingInterpretation
        |>.theoryUsesDecouplingModel
          .largeNMaximallySupersymmetricYangMills
          framework.selectedD2DecouplingModel :=
    ⟨rfl, rfl, setup, limit, rfl, rfl, rfl, rfl⟩
  have representsWorld :
      framework.toBraneWorldvolumeDecouplingInterpretation
        |>.decouplingModelRepresentsWorld
          framework.selectedD2DecouplingModel
          .selectedD2LowEnergySystem :=
    ⟨rfl, rfl, setup, limit, rfl, rfl, rfl, rfl⟩
  apply
    framework.toBraneWorldvolumeDecouplingContext
      |>.theory_model_inputs_establish_grounding
        framework.toBraneWorldvolumeDecouplingInterpretation
  · exact framework.d2_decoupling_model_retains_paper_semantics
  · exact framework.d2_setup_realizes_shared_brane_limit_setup setup limit
  · exact theoryUses
  · exact representsWorld
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem d2_field_theory_limit_establishes_grounded_shared_decoupling
    (framework : PaperFramework)
    (setup : framework.D2Setup)
    (limit : framework.FieldTheoryLimitAt .d2)
    (calculation : framework.D2FieldTheoryLimitCalculation) :
    framework.toBraneWorldvolumeDecouplingContext
      |>.TheoryModelGroundedBraneWorldvolumeDecouplingAt
        framework.toBraneWorldvolumeDecouplingInterpretation
        .largeNMaximallySupersymmetricYangMills
        .selectedD2LowEnergySystem
        framework.selectedD2DecouplingModel := by
  exact
    ⟨framework.d2_field_theory_limit_realizes_shared_worldvolume_decoupling
        setup limit calculation,
      framework.d2_model_inputs_establish_theory_model_grounding
        setup limit⟩

theorem grounded_d2_decoupling_transfers_every_shared_claim
    (framework : PaperFramework)
    (grounded :
      framework.toBraneWorldvolumeDecouplingContext
        |>.TheoryModelGroundedBraneWorldvolumeDecouplingAt
          framework.toBraneWorldvolumeDecouplingInterpretation
          .largeNMaximallySupersymmetricYangMills
          .selectedD2LowEnergySystem
          framework.selectedD2DecouplingModel) :
    ∀ claim,
      (framework.toBraneWorldvolumeDecouplingContext
        |>.toTheoryModelContext
          framework.toBraneWorldvolumeDecouplingInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.BraneWorldvolumeDecouplingContext.decouplingTheoryAt
            HolographicTheory.largeNMaximallySupersymmetricYangMills
            framework.selectedD2DecouplingModel)
          claim ()) ∧
        (framework.toBraneWorldvolumeDecouplingContext
          |>.toTheoryModelContext
            framework.toBraneWorldvolumeDecouplingInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.BraneWorldvolumeDecouplingContext.decouplingWorldAt
              HolographicWorld.selectedD2LowEnergySystem
              framework.selectedD2DecouplingModel)
            claim ()) :=
  framework.toBraneWorldvolumeDecouplingContext
    |>.grounded_decoupling_transfers_all_shared_claims grounded

def EffectiveCouplingFormulaAt
    (framework : PaperFramework)
    (system : BraneSystem) (energy : Real) : Prop :=
  framework.effectiveCouplingSquared system energy =
    framework.yangMillsCouplingSquared * framework.rank *
      energy ^ (spatialDimension system - 3)

def GeneralEffectiveCouplingCalculation
    (framework : PaperFramework) : Prop :=
  ∀ system energy,
    0 < energy →
      framework.EffectiveCouplingFormulaAt system energy

/-- The selected D6 readout is tied to the paper's actual rank and coupling. -/
def SelectedPrintedSupergravityValidityFormulaAt
    (framework : PaperFramework) : Prop :=
  (framework.supergravityValidityReadout
    |>.RetainsPrintedEffectiveCouplingCurvatureAndDilaton) ∧
    framework.supergravityValidityReadout.rankValue = framework.rank ∧
      framework.supergravityValidityReadout.spatialDimensionValue = 6 ∧
        framework.supergravityValidityReadout.yangMillsCouplingSquaredValue =
            framework.yangMillsCouplingSquared ∧
          framework.supergravityValidityReadout.effectiveCouplingSquaredValue =
              framework.effectiveCouplingSquared .d6
                framework.supergravityValidityReadout.radialEnergyValue ∧
            framework.supergravityValidityReadout.supergravityUpperBoundValue =
              framework.typeIISupergravityUpperBound .d6

/--
The paper's general trust criteria: perturbative SYM requires
`g_eff^2 < 1`; type-II supergravity requires
`1 < g_eff^2 < N^(4/(7-p))`.
-/
def GeneralValidityWindowCalculation
    (framework : PaperFramework) : Prop :=
  framework.SelectedPrintedSupergravityValidityFormulaAt ∧
    ∀ system energy,
      system ≠ .iiaNS5 →
        0 < energy →
          framework.typeIISupergravityUpperBound system =
              Real.rpow (framework.rank : Real)
                (4 / (7 - (spatialDimension system : Real))) ∧
            (framework.perturbativeSYMReliableAt system energy ↔
              framework.effectiveCouplingSquared system energy < 1) ∧
              (framework.typeIISupergravityReliableAt system energy ↔
                1 < framework.effectiveCouplingSquared system energy ∧
                  framework.effectiveCouplingSquared system energy <
                    framework.typeIISupergravityUpperBound system)

theorem general_validity_retains_printed_upper_bound_curvature_and_dilaton
    (framework : PaperFramework)
    (validity : framework.GeneralValidityWindowCalculation) :
    (framework.supergravityValidityReadout
      |>.RetainsPrintedEffectiveCouplingCurvatureAndDilaton) ∧
      framework.supergravityValidityReadout.rankValue = framework.rank ∧
        framework.supergravityValidityReadout.supergravityUpperBoundValue =
          framework.typeIISupergravityUpperBound .d6 := by
  exact ⟨validity.1.1, validity.1.2.1, validity.1.2.2.2.2.2⟩

theorem perturbative_and_typeII_supergravity_windows_do_not_overlap
    (framework : PaperFramework)
    (validity : framework.GeneralValidityWindowCalculation)
    (system : BraneSystem)
    (notNS5 : system ≠ .iiaNS5)
    (energy : Real)
    (positiveEnergy : 0 < energy) :
    ¬(framework.perturbativeSYMReliableAt system energy ∧
      framework.typeIISupergravityReliableAt system energy) := by
  intro both
  have windows := validity.2 system energy notNS5 positiveEnergy
  have weak := windows.2.1.mp both.1
  have strong := (windows.2.2.mp both.2).1
  linarith

def ReliableAbove
    (framework : PaperFramework)
    (description : Description)
    (system : BraneSystem)
    (threshold : Real) : Prop :=
  ∀ energy,
    threshold < energy →
      framework.descriptionReliableAt description system energy

def ReliableBelow
    (framework : PaperFramework)
    (description : Description)
    (system : BraneSystem)
    (threshold : Real) : Prop :=
  ∀ energy,
    0 < energy →
      energy < threshold →
        framework.descriptionReliableAt description system energy

def ReliableBetween
    (framework : PaperFramework)
    (description : Description)
    (system : BraneSystem)
    (lower upper : Real) : Prop :=
  ∀ energy,
    lower < energy →
      energy < upper →
        framework.descriptionReliableAt description system energy

def D2ThresholdCalculation
    (framework : PaperFramework) : Prop :=
  framework.d2M2LocalizationThreshold =
      framework.yangMillsCouplingSquared ∧
    framework.d2IIALowerThreshold =
      framework.yangMillsCouplingSquared *
        Real.rpow framework.rank (1 / 5 : Real) ∧
      framework.d2IIAUpperThreshold =
        framework.yangMillsCouplingSquared * framework.rank

/-- Large rank makes all three original D2 crossover intervals nonempty. -/
def NonemptyOrderedD2DescriptionWindows
    (framework : PaperFramework) : Prop :=
  1 < framework.rank ∧
    0 < framework.d2M2LocalizationThreshold ∧
      framework.d2M2LocalizationThreshold <
          framework.d2IIALowerThreshold ∧
        framework.d2IIALowerThreshold < framework.d2IIAUpperThreshold

def D2RegimeCalculation
    (framework : PaperFramework) : Prop :=
  framework.D2ThresholdCalculation ∧
    framework.NonemptyOrderedD2DescriptionWindows ∧
      framework.ReliableAbove
        .perturbativeSYM .d2 framework.d2IIAUpperThreshold ∧
        framework.ReliableBetween
          .typeIIAD2 .d2
            framework.d2IIALowerThreshold framework.d2IIAUpperThreshold ∧
          framework.ReliableBetween
            .upliftedM2 .d2
              framework.d2M2LocalizationThreshold
                framework.d2IIALowerThreshold ∧
            framework.ReliableBelow
              .ads4TimesS7 .d2 framework.d2M2LocalizationThreshold

theorem d2_regime_retains_large_rank_and_inhabited_supergravity_interval
    (framework : PaperFramework)
    (calculation : framework.D2RegimeCalculation) :
    1 < framework.rank ∧
      framework.d2M2LocalizationThreshold <
          framework.d2IIALowerThreshold ∧
        framework.d2IIALowerThreshold < framework.d2IIAUpperThreshold ∧
          ∃ energy,
            framework.d2IIALowerThreshold < energy ∧
              energy < framework.d2IIAUpperThreshold := by
  have ordered := calculation.2.1
  refine ⟨ordered.1, ordered.2.2.1, ordered.2.2.2, ?_⟩
  refine ⟨(framework.d2IIALowerThreshold +
    framework.d2IIAUpperThreshold) / 2, ?_, ?_⟩ <;>
      linarith [ordered.2.2.2]

theorem d2_calculation_yields_ordered_description_chart
    (framework : PaperFramework)
    (calculation : framework.D2RegimeCalculation) :
    framework.ReliableAbove
        .perturbativeSYM .d2 framework.d2IIAUpperThreshold ∧
      framework.ReliableBetween
        .typeIIAD2 .d2
          framework.d2IIALowerThreshold framework.d2IIAUpperThreshold ∧
        framework.ReliableBetween
          .upliftedM2 .d2
            framework.d2M2LocalizationThreshold
              framework.d2IIALowerThreshold ∧
          framework.ReliableBelow
            .ads4TimesS7 .d2 framework.d2M2LocalizationThreshold :=
  calculation.2.2

def D1ThresholdCalculation
    (framework : PaperFramework) : Prop :=
  framework.d1OrbifoldThreshold = framework.yangMillsCoupling ∧
    framework.d1FStringUpperThreshold =
      framework.yangMillsCoupling *
        Real.rpow framework.rank (1 / 6 : Real) ∧
      framework.d1DStringUpperThreshold =
        framework.yangMillsCoupling *
          Real.rpow framework.rank (1 / 2 : Real)

def D1RegimeCalculation
    (framework : PaperFramework) : Prop :=
  framework.D1ThresholdCalculation ∧
    framework.ReliableAbove
      .perturbativeSYM .d1 framework.d1DStringUpperThreshold ∧
      framework.ReliableBetween
        .typeIIBD1 .d1
          framework.d1FStringUpperThreshold
            framework.d1DStringUpperThreshold ∧
        framework.ReliableBetween
          .fundamentalString .d1
            framework.d1OrbifoldThreshold
              framework.d1FStringUpperThreshold ∧
          framework.ReliableBelow
            .freeOrbifoldCFT .d1 framework.d1OrbifoldThreshold

theorem d1_calculation_yields_intermediate_string_description_chart
    (framework : PaperFramework)
    (calculation : framework.D1RegimeCalculation) :
    framework.ReliableAbove
        .perturbativeSYM .d1 framework.d1DStringUpperThreshold ∧
      framework.ReliableBetween
        .typeIIBD1 .d1
          framework.d1FStringUpperThreshold
            framework.d1DStringUpperThreshold ∧
        framework.ReliableBetween
          .fundamentalString .d1
            framework.d1OrbifoldThreshold
              framework.d1FStringUpperThreshold ∧
          framework.ReliableBelow
            .freeOrbifoldCFT .d1 framework.d1OrbifoldThreshold :=
  calculation.2

def D0ThresholdCalculation
    (framework : PaperFramework) : Prop :=
  framework.d0MatrixBlackHoleThreshold =
      Real.rpow framework.yangMillsCoupling (2 / 3 : Real) *
        Real.rpow framework.rank (1 / 9 : Real) ∧
    framework.d0IIALowerThreshold =
      Real.rpow framework.yangMillsCoupling (2 / 3 : Real) *
        Real.rpow framework.rank (1 / 7 : Real) ∧
      framework.d0IIAUpperThreshold =
        Real.rpow framework.yangMillsCoupling (2 / 3 : Real) *
          Real.rpow framework.rank (1 / 3 : Real)

def D0RegimeCalculation
    (framework : PaperFramework) : Prop :=
  framework.D0ThresholdCalculation ∧
    framework.ReliableAbove
      .perturbativeSYM .d0 framework.d0IIAUpperThreshold ∧
      framework.ReliableBetween
        .typeIIAD0 .d0
          framework.d0IIALowerThreshold framework.d0IIAUpperThreshold ∧
        framework.ReliableBetween
          .elevenDimensionalWave .d0
            framework.d0MatrixBlackHoleThreshold
              framework.d0IIALowerThreshold ∧
          framework.ReliableBelow
            .matrixBlackHole .d0 framework.d0MatrixBlackHoleThreshold

theorem d0_calculation_yields_matrix_description_chart
    (framework : PaperFramework)
    (calculation : framework.D0RegimeCalculation) :
    framework.ReliableAbove
        .perturbativeSYM .d0 framework.d0IIAUpperThreshold ∧
      framework.ReliableBetween
        .typeIIAD0 .d0
          framework.d0IIALowerThreshold framework.d0IIAUpperThreshold ∧
        framework.ReliableBetween
          .elevenDimensionalWave .d0
            framework.d0MatrixBlackHoleThreshold
              framework.d0IIALowerThreshold ∧
          framework.ReliableBelow
            .matrixBlackHole .d0 framework.d0MatrixBlackHoleThreshold :=
  calculation.2

def D4ThresholdCalculation
    (framework : PaperFramework) : Prop :=
  framework.d4SYMUpperThreshold =
      1 / (framework.yangMillsCouplingSquared * framework.rank) ∧
    framework.d4IIAUpperThreshold =
      Real.rpow framework.rank (1 / 3 : Real) /
        framework.yangMillsCouplingSquared

def D4RegimeCalculation
    (framework : PaperFramework) : Prop :=
  framework.D4ThresholdCalculation ∧
    framework.ReliableBelow
      .perturbativeSYM .d4 framework.d4SYMUpperThreshold ∧
      framework.ReliableBetween
        .typeIIAD4 .d4
          framework.d4SYMUpperThreshold framework.d4IIAUpperThreshold ∧
        framework.ReliableAbove
          .ads7TimesS4 .d4 framework.d4IIAUpperThreshold ∧
          framework.ReliableAbove
            .compactifiedSixDimensional02Theory .d4
              framework.d4IIAUpperThreshold

theorem d4_calculation_yields_compactified_six_dimensional_chart
    (framework : PaperFramework)
    (calculation : framework.D4RegimeCalculation) :
    framework.ReliableBelow
        .perturbativeSYM .d4 framework.d4SYMUpperThreshold ∧
      framework.ReliableBetween
        .typeIIAD4 .d4
          framework.d4SYMUpperThreshold framework.d4IIAUpperThreshold ∧
        framework.ReliableAbove
          .ads7TimesS4 .d4 framework.d4IIAUpperThreshold ∧
          framework.ReliableAbove
            .compactifiedSixDimensional02Theory .d4
              framework.d4IIAUpperThreshold :=
  calculation.2

def D5ThresholdCalculation
    (framework : PaperFramework) : Prop :=
  framework.d5SYMUpperThreshold =
      1 /
        (framework.yangMillsCoupling *
          Real.rpow framework.rank (1 / 2 : Real)) ∧
    framework.d5D5UpperThreshold =
      Real.rpow framework.rank (1 / 2 : Real) /
        framework.yangMillsCoupling

def D5RegimeCalculation
    (framework : PaperFramework) : Prop :=
  framework.D5ThresholdCalculation ∧
    framework.ReliableBelow
      .perturbativeSYM .d5 framework.d5SYMUpperThreshold ∧
      framework.ReliableBetween
        .typeIIBD5 .d5
          framework.d5SYMUpperThreshold framework.d5D5UpperThreshold ∧
        framework.ReliableAbove
          .typeIIBNS5 .d5 framework.d5D5UpperThreshold ∧
          (framework.d5InfiniteThroatReadout
            |>.RetainsPrintedInfiniteThroat) ∧
            framework.d5InfiniteThroatReadout.rankValue = framework.rank

theorem d5_calculation_yields_d5_to_ns5_chart
    (framework : PaperFramework)
    (calculation : framework.D5RegimeCalculation) :
    framework.ReliableBelow
        .perturbativeSYM .d5 framework.d5SYMUpperThreshold ∧
      framework.ReliableBetween
        .typeIIBD5 .d5
          framework.d5SYMUpperThreshold framework.d5D5UpperThreshold ∧
        framework.ReliableAbove
          .typeIIBNS5 .d5 framework.d5D5UpperThreshold :=
  ⟨calculation.2.1, calculation.2.2.1, calculation.2.2.2.1⟩

theorem d5_regime_retains_infinite_ns5_throat_and_escaping_mode
    (framework : PaperFramework)
    (calculation : framework.D5RegimeCalculation) :
    (framework.d5InfiniteThroatReadout
      |>.RetainsPrintedInfiniteThroat) ∧
      framework.d5InfiniteThroatReadout.rankValue = framework.rank :=
  calculation.2.2.2.2

def IIANS5LowEnergyCalculation
    (framework : PaperFramework) : Prop :=
  framework.ReliableBelow
      .localizedM5 .iiaNS5
        (1 / Real.sqrt framework.yangMillsCouplingSquared) ∧
    framework.ReliableBelow
      .ads7TimesS4 .iiaNS5
        (1 / Real.sqrt framework.yangMillsCouplingSquared)

theorem iia_ns5_low_energy_limit_uses_localized_m5_and_02_descriptions
    (framework : PaperFramework)
    (calculation : framework.IIANS5LowEnergyCalculation) :
    framework.ReliableBelow
        .localizedM5 .iiaNS5
          (1 / Real.sqrt framework.yangMillsCouplingSquared) ∧
      framework.ReliableBelow
        .ads7TimesS4 .iiaNS5
          (1 / Real.sqrt framework.yangMillsCouplingSquared) :=
  calculation

def D6ThresholdCalculation
    (framework : PaperFramework) : Prop :=
  framework.d6SYMUpperThreshold =
      1 /
        (Real.rpow framework.yangMillsCoupling (2 / 3 : Real) *
          Real.rpow framework.rank (1 / 3 : Real)) ∧
    framework.d6IIAUpperThreshold =
      framework.rank /
        Real.rpow framework.yangMillsCoupling (2 / 3 : Real)

def D6RegimeCalculation
    (framework : PaperFramework) : Prop :=
  framework.D6ThresholdCalculation ∧
    framework.ReliableBelow
      .perturbativeSYM .d6 framework.d6SYMUpperThreshold ∧
      framework.ReliableBetween
        .typeIIAD6 .d6
          framework.d6SYMUpperThreshold framework.d6IIAUpperThreshold ∧
        framework.ReliableAbove
          .aleMTheory .d6 framework.d6IIAUpperThreshold

theorem d6_calculation_yields_sym_to_iia_to_m_theory_chart
    (framework : PaperFramework)
    (calculation : framework.D6RegimeCalculation) :
    framework.ReliableBelow
        .perturbativeSYM .d6 framework.d6SYMUpperThreshold ∧
      framework.ReliableBetween
        .typeIIAD6 .d6
          framework.d6SYMUpperThreshold framework.d6IIAUpperThreshold ∧
        framework.ReliableAbove
          .aleMTheory .d6 framework.d6IIAUpperThreshold :=
  calculation.2

/-- Massive trajectories reach the second, eleven-dimensional asymptotic region. -/
def D6MassiveEscapeCalculation
    (framework : PaperFramework) : Prop :=
  (framework.d6AsymptoticGeometryReadout
    |>.RetainsPrintedALEGeometryAndMassiveEscape) ∧
    framework.d6AsymptoticGeometryReadout.rankValue = framework.rank ∧
      framework.massiveGeodesicCanReachAsymptoticBulk .d6

/-- The non-extremal uplift radiates into that asymptotic bulk region. -/
def D6ThermalRadiationCalculation
    (framework : PaperFramework) : Prop :=
  framework.D6MassiveEscapeCalculation →
    (framework.d6ThermalEmissionReadout
      |>.RetainsPrintedNonextremalHorizonTemperatureAndFlux) ∧
      framework.d6ThermalEmissionReadout.rankValue =
          framework.d6AsymptoticGeometryReadout.rankValue ∧
        framework.d6ThermalEmissionReadout.planckLengthValue =
            framework.d6AsymptoticGeometryReadout.planckLengthValue ∧
          framework.hawkingRadiationReachesAsymptoticBulk .d6

/-- Actual radiation output obtained by applying the thermal calculation. -/
def D6ThermalRadiation
    (framework : PaperFramework) : Prop :=
  (framework.d6ThermalEmissionReadout
    |>.RetainsPrintedNonextremalHorizonTemperatureAndFlux) ∧
    framework.d6ThermalEmissionReadout.rankValue =
        framework.d6AsymptoticGeometryReadout.rankValue ∧
      framework.d6ThermalEmissionReadout.planckLengthValue =
          framework.d6AsymptoticGeometryReadout.planckLengthValue ∧
        framework.hawkingRadiationReachesAsymptoticBulk .d6

theorem d6_escape_and_thermal_radiation_calculation_establish_radiation
    (framework : PaperFramework)
    (escape : framework.D6MassiveEscapeCalculation)
    (calculation : framework.D6ThermalRadiationCalculation) :
    framework.D6ThermalRadiation :=
  calculation escape

theorem d6_escape_retains_flat_ale_orbifold_and_massive_geodesic
    (framework : PaperFramework)
    (escape : framework.D6MassiveEscapeCalculation) :
    (framework.d6AsymptoticGeometryReadout
      |>.RetainsPrintedALEGeometryAndMassiveEscape) ∧
      framework.d6AsymptoticGeometryReadout.rankValue = framework.rank :=
  ⟨escape.1, escape.2.1⟩

theorem d6_radiation_retains_nonextremal_horizon_temperature_and_bulk_flux
    (framework : PaperFramework)
    (escape : framework.D6MassiveEscapeCalculation)
    (calculation : framework.D6ThermalRadiationCalculation) :
    (framework.d6ThermalEmissionReadout
      |>.RetainsPrintedNonextremalHorizonTemperatureAndFlux) ∧
      framework.d6ThermalEmissionReadout.rankValue =
        framework.d6AsymptoticGeometryReadout.rankValue := by
  have radiation := calculation escape
  exact ⟨radiation.1, radiation.2.1⟩

/--
Paper-local physical bridge: energy transport into the asymptotic bulk
obstructs a closed, decoupled D6 worldvolume theory.
-/
def AsymptoticRadiationObstructsD6Decoupling
    (framework : PaperFramework) : Prop :=
  framework.hawkingRadiationReachesAsymptoticBulk .d6 →
    ¬framework.hasDecoupledWorldvolumeLimit .d6

theorem d6_thermal_radiation_and_obstruction_prevent_decoupling
    (framework : PaperFramework)
    (radiation : framework.D6ThermalRadiation)
    (obstruction : framework.AsymptoticRadiationObstructsD6Decoupling) :
    ¬framework.hasDecoupledWorldvolumeLimit .d6 :=
  obstruction radiation.2.2.2

theorem d6_thermal_radiation_prevents_a_decoupled_worldvolume_limit
    (framework : PaperFramework)
    (escape : framework.D6MassiveEscapeCalculation)
    (radiation : framework.D6ThermalRadiationCalculation)
    (obstruction : framework.AsymptoticRadiationObstructsD6Decoupling) :
    ¬framework.hasDecoupledWorldvolumeLimit .d6 :=
  framework.d6_thermal_radiation_and_obstruction_prevent_decoupling
    (framework.d6_escape_and_thermal_radiation_calculation_establish_radiation
      escape radiation)
    obstruction

namespace Countermodels

structure ReducedDpValidityReadout where
  effectiveCouplingValue : Real
  perturbativeValidityBoundValue : Real
  supergravityCurvatureControlValue : Real
  descriptionIdentificationResidualValue : Real

def ReducedDpValidityReadout.HasWeakEffectiveCoupling
    (readout : ReducedDpValidityReadout) : Prop :=
  0 < readout.effectiveCouplingValue ∧
    readout.effectiveCouplingValue < readout.perturbativeValidityBoundValue

def ReducedDpValidityReadout.HasIdentifiedSupergravityDescription
    (readout : ReducedDpValidityReadout) : Prop :=
  readout.descriptionIdentificationResidualValue = 0

def ReducedDpValidityReadout.HasControlledSupergravityCurvature
    (readout : ReducedDpValidityReadout) : Prop :=
  readout.supergravityCurvatureControlValue < 1

def weakCouplingWithoutSupergravityIdentification : ReducedDpValidityReadout where
  effectiveCouplingValue := 1 / 2
  perturbativeValidityBoundValue := 1
  supergravityCurvatureControlValue := 2
  descriptionIdentificationResidualValue := 1

theorem weak_effective_coupling_does_not_by_itself_identify_a_description :
    weakCouplingWithoutSupergravityIdentification.HasWeakEffectiveCoupling ∧
      ¬ReducedDpValidityReadout.HasIdentifiedSupergravityDescription
        weakCouplingWithoutSupergravityIdentification := by
  norm_num [ReducedDpValidityReadout.HasWeakEffectiveCoupling,
    ReducedDpValidityReadout.HasIdentifiedSupergravityDescription,
    weakCouplingWithoutSupergravityIdentification]

theorem perturbative_reliability_does_not_supply_supergravity_reliability :
    weakCouplingWithoutSupergravityIdentification.HasWeakEffectiveCoupling ∧
      ¬ReducedDpValidityReadout.HasControlledSupergravityCurvature
        weakCouplingWithoutSupergravityIdentification := by
  norm_num [ReducedDpValidityReadout.HasWeakEffectiveCoupling,
    ReducedDpValidityReadout.HasControlledSupergravityCurvature,
    weakCouplingWithoutSupergravityIdentification]

structure ReducedD6EscapeRadiationReadout where
  escapingModeEnergyValue : Real
  asymptoticEscapeFluxValue : Real
  hawkingEmissionRateValue : Real
  thermalOccupationValue : Real

def ReducedD6EscapeRadiationReadout.HasMassiveEscape
    (readout : ReducedD6EscapeRadiationReadout) : Prop :=
  0 < readout.escapingModeEnergyValue ∧
    0 < readout.asymptoticEscapeFluxValue

def ReducedD6EscapeRadiationReadout.HasHawkingRadiation
    (readout : ReducedD6EscapeRadiationReadout) : Prop :=
  0 < readout.hawkingEmissionRateValue ∧
    0 < readout.thermalOccupationValue

def massiveEscapeWithoutThermalEmission : ReducedD6EscapeRadiationReadout where
  escapingModeEnergyValue := 1
  asymptoticEscapeFluxValue := 1
  hawkingEmissionRateValue := 0
  thermalOccupationValue := 0

theorem massive_escape_does_not_logically_supply_hawking_radiation :
    massiveEscapeWithoutThermalEmission.HasMassiveEscape ∧
      ¬massiveEscapeWithoutThermalEmission.HasHawkingRadiation := by
  norm_num [ReducedD6EscapeRadiationReadout.HasMassiveEscape,
    ReducedD6EscapeRadiationReadout.HasHawkingRadiation,
    massiveEscapeWithoutThermalEmission]

/-- Actual D2 crossover values rather than a possibly empty regime label. -/
structure ReducedD2RegimeWindowReadout where
  rankValue : Nat
  yangMillsCouplingSquaredValue : Real
  localizationThresholdValue : Real
  typeIIALowerThresholdValue : Real
  typeIIAUpperThresholdValue : Real

def ReducedD2RegimeWindowReadout.HasPrintedD2Thresholds
    (readout : ReducedD2RegimeWindowReadout) : Prop :=
  0 < readout.rankValue ∧
    0 < readout.yangMillsCouplingSquaredValue ∧
      readout.localizationThresholdValue =
          readout.yangMillsCouplingSquaredValue ∧
        readout.typeIIALowerThresholdValue =
            readout.yangMillsCouplingSquaredValue *
              Real.rpow (readout.rankValue : Real) (1 / 5 : Real) ∧
          readout.typeIIAUpperThresholdValue =
            readout.yangMillsCouplingSquaredValue * readout.rankValue

def ReducedD2RegimeWindowReadout.HasInhabitedIIAWindow
    (readout : ReducedD2RegimeWindowReadout) : Prop :=
  ∃ energy,
    readout.typeIIALowerThresholdValue < energy ∧
      energy < readout.typeIIAUpperThresholdValue

def rankOneD2Regime : ReducedD2RegimeWindowReadout where
  rankValue := 1
  yangMillsCouplingSquaredValue := 1
  localizationThresholdValue := 1
  typeIIALowerThresholdValue := 1
  typeIIAUpperThresholdValue := 1

theorem printed_d2_thresholds_at_rank_one_do_not_supply_a_supergravity_region :
    rankOneD2Regime.HasPrintedD2Thresholds ∧
      ¬rankOneD2Regime.HasInhabitedIIAWindow := by
  constructor
  · norm_num [ReducedD2RegimeWindowReadout.HasPrintedD2Thresholds,
      rankOneD2Regime, Real.rpow_eq_pow]
  · rintro ⟨energy, lower, upper⟩
    change (1 : Real) < energy at lower
    change energy < (1 : Real) at upper
    linarith

noncomputable def largeRankD2Regime : ReducedD2RegimeWindowReadout where
  rankValue := 32
  yangMillsCouplingSquaredValue := 1
  localizationThresholdValue := 1
  typeIIALowerThresholdValue := Real.rpow 32 (1 / 5 : Real)
  typeIIAUpperThresholdValue := 32

theorem large_rank_d2_thresholds_realize_a_genuinely_inhabited_iia_region :
    largeRankD2Regime.HasPrintedD2Thresholds ∧
      largeRankD2Regime.HasInhabitedIIAWindow := by
  constructor
  · norm_num [ReducedD2RegimeWindowReadout.HasPrintedD2Thresholds,
      largeRankD2Regime]
  · have lower :
        Real.rpow (32 : Real) (1 / 5 : Real) < 32 := by
      change (32 : Real) ^ (1 / 5 : Real) < 32
      exact Real.rpow_lt_self_of_one_lt (by norm_num) (by norm_num)
    refine ⟨(Real.rpow (32 : Real) (1 / 5 : Real) + 32) / 2, ?_, ?_⟩
    · change Real.rpow (32 : Real) (1 / 5 : Real) < _
      linarith
    · change _ < (32 : Real)
      linarith

def wrongD6UpperBound : DpSupergravityValidityReadout :=
  { DpSupergravityValidityReadout.physicalD6SupergravityWindow with
    supergravityUpperBoundValue := 80 }

def HasPositiveRankCouplingAndEnergy
    (readout : DpSupergravityValidityReadout) : Prop :=
  1 < readout.rankValue ∧
    0 < readout.yangMillsCouplingSquaredValue ∧
      0 < readout.radialEnergyValue

theorem positive_large_rank_and_coupling_do_not_supply_the_printed_upper_bound :
    HasPositiveRankCouplingAndEnergy wrongD6UpperBound ∧
      ¬wrongD6UpperBound.RetainsPrintedEffectiveCouplingCurvatureAndDilaton := by
  constructor
  · norm_num [HasPositiveRankCouplingAndEnergy, wrongD6UpperBound,
      DpSupergravityValidityReadout.physicalD6SupergravityWindow]
  · intro wrong
    have correct :=
      DpSupergravityValidityReadout.d6_witness_realizes_printed_coupling_curvature_dilaton_and_window
    have correctBound := correct.1.2.2.2.2.2.1
    have wrongBound := wrong.2.2.2.2.2.1
    change (81 : Real) = Real.rpow 3 (4 / (7 - (6 : Real))) at correctBound
    change (80 : Real) = Real.rpow 3 (4 / (7 - (6 : Real))) at wrongBound
    linarith

def weakDilatonLargeCurvature : DpSupergravityValidityReadout where
  rankValue := 4
  spatialDimensionValue := 5
  yangMillsCouplingSquaredValue := 1 / 16
  radialEnergyValue := 1
  effectiveCouplingSquaredValue := 1 / 4
  stringCurvatureValue := 2
  localStringCouplingValue := 1 / 8
  supergravityUpperBoundValue := 16

theorem a_small_local_string_coupling_does_not_control_string_curvature :
    weakDilatonLargeCurvature.HasSmallLocalStringCoupling ∧
      ¬weakDilatonLargeCurvature.HasSmallStringCurvature := by
  norm_num [DpSupergravityValidityReadout.HasSmallLocalStringCoupling,
    DpSupergravityValidityReadout.HasSmallStringCurvature,
    weakDilatonLargeCurvature]

def strongCouplingAtD6UpperBoundary : DpSupergravityValidityReadout where
  rankValue := 3
  spatialDimensionValue := 6
  yangMillsCouplingSquaredValue := 27 / 8
  radialEnergyValue := 2
  effectiveCouplingSquaredValue := 81
  stringCurvatureValue := 1 / 9
  localStringCouplingValue := 1
  supergravityUpperBoundValue := 81

theorem small_string_curvature_does_not_control_the_local_dilaton :
    strongCouplingAtD6UpperBoundary.HasSmallStringCurvature ∧
      ¬strongCouplingAtD6UpperBoundary.HasSmallLocalStringCoupling := by
  norm_num [DpSupergravityValidityReadout.HasSmallStringCurvature,
    DpSupergravityValidityReadout.HasSmallLocalStringCoupling,
    strongCouplingAtD6UpperBoundary]

theorem the_printed_upper_window_endpoint_is_not_a_controlled_type_ii_region :
    strongCouplingAtD6UpperBoundary.HasSmallStringCurvature ∧
      ¬strongCouplingAtD6UpperBoundary.IsInsidePrintedTypeIIWindow := by
  norm_num [DpSupergravityValidityReadout.HasSmallStringCurvature,
    DpSupergravityValidityReadout.IsInsidePrintedTypeIIWindow,
    strongCouplingAtD6UpperBoundary]

def unitCouplingAtD6LowerBoundary : DpSupergravityValidityReadout :=
  { DpSupergravityValidityReadout.physicalD6SupergravityWindow with
    yangMillsCouplingSquaredValue := 1 / 24
    effectiveCouplingSquaredValue := 1
    stringCurvatureValue := 1
    localStringCouplingValue := 1 / 3 }

theorem the_unit_effective_coupling_endpoint_is_not_a_type_ii_region :
    HasPositiveRankCouplingAndEnergy unitCouplingAtD6LowerBoundary ∧
      ¬unitCouplingAtD6LowerBoundary.IsInsidePrintedTypeIIWindow := by
  norm_num [HasPositiveRankCouplingAndEnergy,
    DpSupergravityValidityReadout.IsInsidePrintedTypeIIWindow,
    unitCouplingAtD6LowerBoundary,
    DpSupergravityValidityReadout.physicalD6SupergravityWindow]

def fixedScalesWithoutStringLimit : DpFieldTheoryScalingProfile where
  alphaPrime := fun _ => 1
  stringCoupling := fun _ => 1
  radialSeparation := fun _ => 1
  fieldTheoryEnergyAt := fun _ => 1
  radialEnergyScale := 1
  fieldTheoryEnergy := 1

theorem fixed_radial_and_field_theory_scales_do_not_imply_alpha_prime_limit :
    fixedScalesWithoutStringLimit.PositiveStringScale ∧
      fixedScalesWithoutStringLimit.FixedRadialEnergyScale ∧
        fixedScalesWithoutStringLimit.FixedFieldTheoryEnergy ∧
          ¬fixedScalesWithoutStringLimit.AlphaPrimeTendsToZero := by
  refine ⟨by norm_num [DpFieldTheoryScalingProfile.PositiveStringScale,
    fixedScalesWithoutStringLimit],
    by norm_num [DpFieldTheoryScalingProfile.FixedRadialEnergyScale,
      fixedScalesWithoutStringLimit],
    by norm_num [DpFieldTheoryScalingProfile.FixedFieldTheoryEnergy,
      fixedScalesWithoutStringLimit], ?_⟩
  intro limit
  have oneLimit :
      Filter.Tendsto (fun _ : Nat => (1 : Real)) Filter.atTop (nhds 1) :=
    tendsto_const_nhds
  have equality := tendsto_nhds_unique oneLimit limit
  norm_num [fixedScalesWithoutStringLimit,
    DpFieldTheoryScalingProfile.AlphaPrimeTendsToZero] at equality

def collapsedStringScaleProfile : DpFieldTheoryScalingProfile where
  alphaPrime := fun _ => 0
  stringCoupling := fun _ => 0
  radialSeparation := fun _ => 0
  fieldTheoryEnergyAt := fun _ => 1
  radialEnergyScale := 1
  fieldTheoryEnergy := 1

theorem a_zero_string_scale_limit_does_not_supply_positive_string_scales :
    collapsedStringScaleProfile.AlphaPrimeTendsToZero ∧
      ¬collapsedStringScaleProfile.PositiveStringScale := by
  constructor
  · exact tendsto_const_nhds
  · intro positive
    have atZero := positive 0
    norm_num [collapsedStringScaleProfile] at atZero

def finiteLengthThroat : D5InfiniteThroatReadout :=
  { D5InfiniteThroatReadout.physicalInfiniteThroat with
    properThroatLengthAt := fun _ => 1 }

def HasEscapingModeAndSmallThroatCurvature
    (readout : D5InfiniteThroatReadout) : Prop :=
  readout.stringCurvatureValue < 1 ∧
    readout.escapeThresholdValue < readout.escapingModeEnergyValue

theorem an_escaping_mode_and_small_curvature_do_not_make_the_throat_infinite :
    HasEscapingModeAndSmallThroatCurvature finiteLengthThroat ∧
      ¬finiteLengthThroat.RetainsPrintedInfiniteThroat := by
  constructor
  · norm_num [HasEscapingModeAndSmallThroatCurvature, finiteLengthThroat,
      D5InfiniteThroatReadout.physicalInfiniteThroat]
  · intro infinite
    have atTwo := infinite.2.2.2.2.2.2 2
    norm_num [finiteLengthThroat,
      D5InfiniteThroatReadout.physicalInfiniteThroat] at atTwo

def trappedModeInInfiniteThroat : D5InfiniteThroatReadout :=
  { D5InfiniteThroatReadout.physicalInfiniteThroat with
    escapingModeEnergyValue := 1 / 4 }

def HasUnboundedThroatLength
    (readout : D5InfiniteThroatReadout) : Prop :=
  ∀ bound : Real, ∃ step, bound < readout.properThroatLengthAt step

def HasAboveThresholdEscapingMode
    (readout : D5InfiniteThroatReadout) : Prop :=
  readout.escapeThresholdValue < readout.escapingModeEnergyValue

theorem an_infinite_ns5_throat_does_not_make_every_mode_energetic_enough_to_escape :
    HasUnboundedThroatLength trappedModeInInfiniteThroat ∧
      ¬HasAboveThresholdEscapingMode trappedModeInInfiniteThroat := by
  constructor
  · intro bound
    obtain ⟨step, larger⟩ := exists_nat_gt bound
    exact ⟨step, larger⟩
  · norm_num [HasAboveThresholdEscapingMode, trappedModeInInfiniteThroat,
      D5InfiniteThroatReadout.physicalInfiniteThroat]

def HasFlatALEOrbifold
    (readout : D6AsymptoticGeometryReadout) : Prop :=
  readout.riemannCurvatureValue = 0 ∧
    readout.normalizedOrbifoldPeriodValue * readout.rankValue = 1

def HasClosedWorldvolumeEnergy
    (readout : D6AsymptoticGeometryReadout) : Prop :=
  readout.asymptoticEscapeFluxValue = 0

theorem flat_ale_curvature_does_not_supply_a_decoupled_d6_worldvolume :
    HasFlatALEOrbifold
        D6AsymptoticGeometryReadout.physicalD6ALEGeometry ∧
      ¬HasClosedWorldvolumeEnergy
        D6AsymptoticGeometryReadout.physicalD6ALEGeometry := by
  norm_num [HasFlatALEOrbifold, HasClosedWorldvolumeEnergy,
    D6AsymptoticGeometryReadout.physicalD6ALEGeometry]

def wrongD6OrbifoldPeriod : D6AsymptoticGeometryReadout :=
  { D6AsymptoticGeometryReadout.physicalD6ALEGeometry with
    normalizedOrbifoldPeriodValue := 1 / 2 }

theorem flat_asymptotic_curvature_does_not_supply_the_ale_identification :
    wrongD6OrbifoldPeriod.riemannCurvatureValue = 0 ∧
      ¬wrongD6OrbifoldPeriod.RetainsPrintedALEGeometryAndMassiveEscape := by
  constructor
  · rfl
  · intro geometry
    have period := geometry.2.2.2.2.2.1
    norm_num [wrongD6OrbifoldPeriod,
      D6AsymptoticGeometryReadout.physicalD6ALEGeometry] at period

def masslessEscapeOnly : D6AsymptoticGeometryReadout :=
  { D6AsymptoticGeometryReadout.physicalD6ALEGeometry with
    massiveGeodesicRestMassValue := 0 }

theorem positive_asymptotic_flux_does_not_supply_an_escaping_massive_geodesic :
    0 < masslessEscapeOnly.asymptoticEscapeFluxValue ∧
      ¬masslessEscapeOnly.RetainsPrintedALEGeometryAndMassiveEscape := by
  constructor
  · norm_num [masslessEscapeOnly,
      D6AsymptoticGeometryReadout.physicalD6ALEGeometry]
  · intro geometry
    have massive := geometry.2.2.2.2.2.2.2.1
    norm_num [masslessEscapeOnly,
      D6AsymptoticGeometryReadout.physicalD6ALEGeometry] at massive

def positiveTemperatureWithoutEmission : D6ThermalEmissionReadout :=
  { D6ThermalEmissionReadout.physicalNonextremalD6Emission with
    asymptoticHawkingFluxValue := 0
    worldvolumeEnergyLeakageValue := 0 }

def HasPositiveHawkingTemperature
    (readout : D6ThermalEmissionReadout) : Prop :=
  0 < readout.hawkingTemperatureValue

def HasAsymptoticHawkingFlux
    (readout : D6ThermalEmissionReadout) : Prop :=
  0 < readout.asymptoticHawkingFluxValue

theorem a_positive_hawking_temperature_does_not_supply_bulk_emission :
    HasPositiveHawkingTemperature positiveTemperatureWithoutEmission ∧
      ¬HasAsymptoticHawkingFlux positiveTemperatureWithoutEmission := by
  norm_num [HasPositiveHawkingTemperature, HasAsymptoticHawkingFlux,
    positiveTemperatureWithoutEmission,
    D6ThermalEmissionReadout.physicalNonextremalD6Emission]

def emissionWithoutWorldvolumeLeakage : D6ThermalEmissionReadout :=
  { D6ThermalEmissionReadout.physicalNonextremalD6Emission with
    worldvolumeEnergyLeakageValue := 0 }

def HawkingFluxAccountsForWorldvolumeLeakage
    (readout : D6ThermalEmissionReadout) : Prop :=
  readout.worldvolumeEnergyLeakageValue =
    readout.asymptoticHawkingFluxValue

theorem asymptotic_emission_requires_a_separate_worldvolume_energy_bridge :
    HasAsymptoticHawkingFlux emissionWithoutWorldvolumeLeakage ∧
      ¬HawkingFluxAccountsForWorldvolumeLeakage
        emissionWithoutWorldvolumeLeakage := by
  norm_num [HasAsymptoticHawkingFlux,
    HawkingFluxAccountsForWorldvolumeLeakage,
    emissionWithoutWorldvolumeLeakage,
    D6ThermalEmissionReadout.physicalNonextremalD6Emission]

def wrongNonextremalHorizonRadius : D6ThermalEmissionReadout :=
  { D6ThermalEmissionReadout.physicalNonextremalD6Emission with
    horizonRadiusValue := 2 }

theorem a_positive_temperature_does_not_supply_the_printed_horizon_radius :
    HasPositiveHawkingTemperature wrongNonextremalHorizonRadius ∧
      ¬(wrongNonextremalHorizonRadius
        |>.RetainsPrintedNonextremalHorizonTemperatureAndFlux) := by
  constructor
  · norm_num [HasPositiveHawkingTemperature,
      wrongNonextremalHorizonRadius,
      D6ThermalEmissionReadout.physicalNonextremalD6Emission]
  · intro source
    have horizon := source.2.2.2.2.2.1
    norm_num [wrongNonextremalHorizonRadius,
      D6ThermalEmissionReadout.physicalNonextremalD6Emission] at horizon
    change (4 : Real) = 9 at horizon
    norm_num at horizon

structure ReducedBraneSectorSeparationReadout where
  d2WorldvolumeFluxValue : Real
  d2BulkFluxValue : Real
  d6WorldvolumeFluxValue : Real
  d6BulkFluxValue : Real

def ReducedBraneSectorSeparationReadout.HasDecoupledD2Sectors
    (readout : ReducedBraneSectorSeparationReadout) : Prop :=
  readout.d2WorldvolumeFluxValue = 0 ∧
    readout.d2BulkFluxValue = 0

def ReducedBraneSectorSeparationReadout.HasDecoupledD6Sectors
    (readout : ReducedBraneSectorSeparationReadout) : Prop :=
  readout.d6WorldvolumeFluxValue = 0 ∧
    readout.d6BulkFluxValue = 0

def d2DecoupledD6Radiating : ReducedBraneSectorSeparationReadout where
  d2WorldvolumeFluxValue := 0
  d2BulkFluxValue := 0
  d6WorldvolumeFluxValue := 2
  d6BulkFluxValue := 2

theorem decoupled_d2_worldvolume_does_not_imply_decoupled_d6_worldvolume :
    d2DecoupledD6Radiating.HasDecoupledD2Sectors ∧
      ¬d2DecoupledD6Radiating.HasDecoupledD6Sectors := by
  norm_num [ReducedBraneSectorSeparationReadout.HasDecoupledD2Sectors,
    ReducedBraneSectorSeparationReadout.HasDecoupledD6Sectors,
    d2DecoupledD6Radiating]

theorem nondecoupled_d6_bulk_does_not_destroy_the_d2_worldvolume_limit :
    ¬d2DecoupledD6Radiating.HasDecoupledD6Sectors ∧
      d2DecoupledD6Radiating.HasDecoupledD2Sectors := by
  exact
    ⟨decoupled_d2_worldvolume_does_not_imply_decoupled_d6_worldvolume.2,
      decoupled_d2_worldvolume_does_not_imply_decoupled_d6_worldvolume.1⟩

end Countermodels

end PaperFramework

end PhysicsLogic.Papers.ItzhakiMaldacenaSonnenscheinYankielowicz1998
