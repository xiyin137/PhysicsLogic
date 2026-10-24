import PhysicsLogic.Framework.HolographicRegionEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Ryu-Takayanagi 2006

This module parses the original arXiv v1 paper `hep-th/0603001`. It separates
the definition of subregion entanglement entropy, the proposed static
minimal-area prescription, the exact AdS3/CFT2 checks, the higher-dimensional
area calculations, the qualitative strong/free comparison, and the
finite-temperature horizon interpretation.

Geodesic lengths, minimal-surface areas, central-charge relations, cutoff
maps, and field-theory entropy formulas remain explicit proposition-valued
calculation hypotheses. The area rule is retained as the paper's proposal;
the successful checks do not turn it into a proof for every dimension or
regime.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.RyuTakayanagi2006

open PhysicsLogic.Framework

universe u

inductive Description where
  | boundaryQuantumFieldTheory
  | classicalAntiDeSitterGravity
deriving DecidableEq, Repr

inductive Regime where
  | ads3VacuumLargeCutoff
  | ads3Thermal
  | massiveDeformation
  | higherDimensionalStrongCoupling
  | finiteTemperatureStrongCoupling
  | timeDependentCovariant
deriving DecidableEq, Repr

structure RTTypes where
  Region : Type u
  RegionBoundary : Type u
  Surface : Type u
  Observable : Type u
  State : Type u
  DensityMatrix : Type u
  AreaValue : Type u
  EntropyValue : Type u

/--
Selected real-valued content of the original AdS3/CFT2 checks. The readout
keeps the vacuum and BTZ interval formulas local to Ryu-Takayanagi rather
than letting named geodesic calculations stand in for them. The two control
values retain the source's large-cutoff and long-system regimes without
choosing a universal numerical meaning for much-greater or much-less.
-/
structure AdS3IntervalFormulaReadout where
  adsRadiusValue : Real
  threeDimensionalNewtonConstantValue : Real
  centralChargeValue : Real
  systemLengthValue : Real
  intervalLengthValue : Real
  boundaryUVCutoffValue : Real
  vacuumRadialCutoffValue : Real
  vacuumLargeCutoffLowerBoundValue : Real
  vacuumCutoffMatchingFactorValue : Real
  vacuumGeodesicLengthValue : Real
  vacuumEntropyLargeCutoffValue : Real
  thermalInverseTemperatureValue : Real
  thermalSmallRatioUpperBoundValue : Real
  btzHorizonRadiusValue : Real
  thermalRadialCutoffValue : Real
  thermalCutoffMatchingFactorValue : Real
  thermalGeodesicLengthValue : Real
  thermalEntropyValue : Real

namespace AdS3IntervalFormulaReadout

def FormulaDomainAt
    (readout : AdS3IntervalFormulaReadout) : Prop :=
  0 < readout.adsRadiusValue /\
    0 < readout.threeDimensionalNewtonConstantValue /\
      0 < readout.systemLengthValue /\
        0 < readout.intervalLengthValue /\
          readout.intervalLengthValue < readout.systemLengthValue /\
            0 < readout.boundaryUVCutoffValue

def VacuumFormulaDomainAt
    (readout : AdS3IntervalFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    1 < readout.vacuumLargeCutoffLowerBoundValue /\
      0 < readout.vacuumCutoffMatchingFactorValue /\
        0 < Real.sin
          (Real.pi * readout.intervalLengthValue /
            readout.systemLengthValue)

def ThermalFormulaDomainAt
    (readout : AdS3IntervalFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    0 < readout.thermalInverseTemperatureValue /\
      0 < readout.thermalSmallRatioUpperBoundValue /\
        readout.thermalSmallRatioUpperBoundValue < 1 /\
          0 < readout.btzHorizonRadiusValue /\
            0 < readout.thermalCutoffMatchingFactorValue /\
              0 < Real.sinh
                (Real.pi * readout.intervalLengthValue /
                  readout.thermalInverseTemperatureValue)

/--
Original TeX lines 303-352: Brown-Henneaux central charge, the regulated
global-AdS3 interval geodesic, the explicit large-cutoff regime, the cutoff
map up to a positive numerical factor, and the large-cutoff entropy
expression.
-/
def VacuumGeodesicAndEntropyFormulaAt
    (readout : AdS3IntervalFormulaReadout) : Prop :=
  readout.VacuumFormulaDomainAt /\
    readout.centralChargeValue =
        3 * readout.adsRadiusValue /
          (2 * readout.threeDimensionalNewtonConstantValue) /\
      readout.vacuumLargeCutoffLowerBoundValue <
          Real.exp readout.vacuumRadialCutoffValue /\
        Real.exp readout.vacuumRadialCutoffValue =
            readout.vacuumCutoffMatchingFactorValue *
              readout.systemLengthValue / readout.boundaryUVCutoffValue /\
          Real.cosh
              (readout.vacuumGeodesicLengthValue /
                readout.adsRadiusValue) =
            1 +
              2 * Real.sinh readout.vacuumRadialCutoffValue ^ 2 *
                Real.sin
                  (Real.pi * readout.intervalLengthValue /
                    readout.systemLengthValue) ^ 2 /\
            readout.vacuumEntropyLargeCutoffValue =
                readout.adsRadiusValue /
                    (4 * readout.threeDimensionalNewtonConstantValue) *
                  Real.log
                    (Real.exp (2 * readout.vacuumRadialCutoffValue) *
                      Real.sin
                        (Real.pi * readout.intervalLengthValue /
                          readout.systemLengthValue) ^ 2) /\
              readout.vacuumEntropyLargeCutoffValue =
                readout.centralChargeValue / 3 *
                  Real.log
                    (Real.exp readout.vacuumRadialCutoffValue *
                      Real.sin
                        (Real.pi * readout.intervalLengthValue /
                          readout.systemLengthValue))

/--
Original TeX lines 398-435: the BTZ/CFT temperature dictionary, long-system
temperature regime, thermal geodesic, thermal cutoff map up to a positive
numerical factor, and the finite-temperature interval entropy formula.
-/
def ThermalBTZGeodesicAndEntropyFormulaAt
    (readout : AdS3IntervalFormulaReadout) : Prop :=
  readout.ThermalFormulaDomainAt /\
    readout.thermalInverseTemperatureValue /
        readout.systemLengthValue =
      readout.adsRadiusValue / readout.btzHorizonRadiusValue /\
      readout.thermalInverseTemperatureValue /
          readout.systemLengthValue <
        readout.thermalSmallRatioUpperBoundValue /\
        Real.exp readout.thermalRadialCutoffValue =
            readout.thermalCutoffMatchingFactorValue *
              readout.thermalInverseTemperatureValue /
                readout.boundaryUVCutoffValue /\
          Real.cosh
              (readout.thermalGeodesicLengthValue /
                readout.adsRadiusValue) =
            1 +
              2 * Real.cosh readout.thermalRadialCutoffValue ^ 2 *
                Real.sinh
                  (Real.pi * readout.intervalLengthValue /
                    readout.thermalInverseTemperatureValue) ^ 2 /\
            readout.thermalEntropyValue =
              readout.centralChargeValue / 3 *
                Real.log
                  (readout.thermalInverseTemperatureValue /
                      (Real.pi * readout.boundaryUVCutoffValue) *
                    Real.sinh
                      (Real.pi * readout.intervalLengthValue /
                        readout.thermalInverseTemperatureValue))

namespace Countermodels

def NamedAdS3IntervalOutputsAt
    (readout : AdS3IntervalFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedOutputs : AdS3IntervalFormulaReadout where
  adsRadiusValue := 1
  threeDimensionalNewtonConstantValue := 1
  centralChargeValue := 0
  systemLengthValue := 2
  intervalLengthValue := 1
  boundaryUVCutoffValue := 1
  vacuumRadialCutoffValue := 0
  vacuumLargeCutoffLowerBoundValue := 2
  vacuumCutoffMatchingFactorValue := 1
  vacuumGeodesicLengthValue := 0
  vacuumEntropyLargeCutoffValue := 0
  thermalInverseTemperatureValue := 1
  thermalSmallRatioUpperBoundValue := 1
  btzHorizonRadiusValue := 1
  thermalRadialCutoffValue := 0
  thermalCutoffMatchingFactorValue := 1
  thermalGeodesicLengthValue := 0
  thermalEntropyValue := 0

theorem named_ads3_interval_outputs_do_not_supply_source_formulas :
    NamedAdS3IntervalOutputsAt wrongNamedOutputs /\
      ¬wrongNamedOutputs.VacuumGeodesicAndEntropyFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedAdS3IntervalOutputsAt, FormulaDomainAt,
      wrongNamedOutputs]
  intro formulas
  have centralCharge := formulas.2.1
  norm_num [wrongNamedOutputs] at centralCharge

end Countermodels

end AdS3IntervalFormulaReadout

structure EntanglementFramework (T : RTTypes) where
  totalState : T.State
  reducedState : T.Region → T.DensityMatrix

  vacuumInterval : T.Region
  thermalInterval : T.Region
  massiveRegion : T.Region
  higherDimensionalBelt : T.Region
  higherDimensionalDisk : T.Region
  finiteTemperatureBelt : T.Region
  completeThermalSystem : T.Region
  thermalComplement : T.Region

  vacuumBoundary : T.RegionBoundary
  thermalBoundary : T.RegionBoundary
  massiveBoundary : T.RegionBoundary
  beltBoundary : T.RegionBoundary
  diskBoundary : T.RegionBoundary
  completeBoundary : T.RegionBoundary

  vacuumGeodesic : T.Surface
  thermalGeodesic : T.Surface
  massiveCappedGeodesic : T.Surface
  beltMinimalSurface : T.Surface
  diskMinimalSurface : T.Surface
  finiteTemperatureSurface : T.Surface
  fullHorizonSurface : T.Surface

  vacuumAreaValue : T.AreaValue
  thermalAreaValue : T.AreaValue
  massiveAreaValue : T.AreaValue
  beltAreaValue : T.AreaValue
  diskAreaValue : T.AreaValue
  finiteTemperatureAreaValue : T.AreaValue
  fullHorizonAreaValue : T.AreaValue

  vacuumEntropyValue : T.EntropyValue
  thermalEntropyValue : T.EntropyValue
  massiveEntropyValue : T.EntropyValue
  beltEntropyValue : T.EntropyValue
  diskEntropyValue : T.EntropyValue
  finiteTemperatureEntropyValue : T.EntropyValue
  blackHoleEntropyValue : T.EntropyValue

  newtonConstantValueAt : Regime → Real
  areaMagnitudeValueAt : T.AreaValue → Real
  entropyMagnitudeValueAt : T.EntropyValue → Real
  ads3IntervalFormulaReadout : AdS3IntervalFormulaReadout
  formulaAdSRadiusRepresentsAt : Real -> Prop
  formulaCentralChargeRepresentsAt : Real -> Prop
  formulaSystemLengthRepresentsAt : Real -> T.Region -> Prop
  formulaIntervalLengthRepresentsAt : Real -> T.Region -> Prop
  formulaBoundaryUVCutoffRepresentsAt : Real -> Prop
  formulaVacuumGeodesicLengthRepresentsAt : Real -> T.Surface -> Prop
  formulaVacuumEntropyMagnitudeRepresentsAt : Real -> T.EntropyValue -> Prop
  formulaThermalInverseTemperatureRepresentsAt : Real -> T.Region -> Prop
  formulaBTZHorizonRadiusRepresentsAt : Real -> Prop
  formulaThermalGeodesicLengthRepresentsAt : Real -> T.Surface -> Prop
  formulaThermalEntropyMagnitudeRepresentsAt : Real -> T.EntropyValue -> Prop

  boundaryDescriptionValidAt : Regime → Prop
  bulkDescriptionValidAt : Regime → Prop
  physicallyDual : Description → Description → Regime → Prop
  observableIn : Description → T.Observable → Regime → Prop
  predicts :
    Description → T.Observable → T.EntropyValue → Regime → Prop
  translateObservable :
    Description → Description → T.Observable → T.Observable
  boundaryEntropyObservable : T.Region → T.Observable
  bulkAreaEntropyObservable : T.Surface → T.Observable

  boundaryOfRegion : T.Region → T.RegionBoundary → Prop
  surfaceAnchoredOn : T.Surface → T.RegionBoundary → Prop
  codimensionTwo : T.Surface → Prop
  surfaceSelectedForRegionAt :
    T.Region → T.Surface → Regime → Prop
  staticSurface : T.Surface → Prop
  minimalSurface : T.Surface → Prop
  surfaceArea : T.Surface → T.AreaValue
  regionEntropy : T.Region → T.EntropyValue
  entropyFromArea : T.AreaValue → T.EntropyValue

  pureState : T.State → Prop
  partialTraceOverComplement :
    T.State → T.Region → T.DensityMatrix → Prop
  vonNeumannEntropy :
    T.DensityMatrix → T.EntropyValue
  knownBoundaryEntropy :
    T.Region → T.EntropyValue

  centralChargeRadiusRelationUsed : Regime → Prop
  radialCutoffMatchesBoundaryUV : Regime → Prop
  vacuumGeodesicLengthCalculated : T.Surface → Regime → Prop
  thermalBTZGeodesicLengthCalculated : T.Surface → Regime → Prop
  massiveIRCapUsed : T.Surface → Regime → Prop

  ultravioletDivergenceProportionalToBoundaryArea :
    T.Region → Prop
  cutoffIndependentUniversalTerm : T.Region → Prop
  sameScaleDependenceAsFreeTheory : T.Region → Prop
  roughCoefficientAgreement : T.Region → Prop
  exactStrongCouplingCoefficientEstablished : T.Region → Prop
  strongCouplingBoundaryEntropyKnown : T.Region → Prop

  surfaceWrapsHorizonPart : T.Surface → Prop
  surfaceWrapsCompleteHorizon : T.Surface → Prop
  thermalEntropyContribution : T.Region → Prop
  mixedThermalState : T.State → Prop
  complementaryPureStateEntropyEquality : T.Region → T.Region → Prop

  proposalProvedForAllDimensions : Description → Prop
  timeDependentPrescriptionEstablished : Regime → Prop

namespace EntanglementFramework

variable {T : RTTypes}

def validityContext
    (framework : EntanglementFramework T) :
    PhysicsLogic.Paradigm.ScaleAndRegime.ValidityContext
      Description Regime where
  validAt
    | .boundaryQuantumFieldTheory, regime =>
        framework.boundaryDescriptionValidAt regime
    | .classicalAntiDeSitterGravity, regime =>
        framework.bulkDescriptionValidAt regime

def toHolographicRegionEntropyContext
    (framework : EntanglementFramework T)
    (region : T.Region)
    (boundary : T.RegionBoundary)
    (surface : T.Surface)
    (regime : Regime)
    (areaValue : T.AreaValue)
    (entropyValue : T.EntropyValue) :
    HolographicRegionEntropyContext
      Description Regime T.Region T.RegionBoundary T.Surface
        T.AreaValue T.EntropyValue T.Observable where
  boundaryDescription := .boundaryQuantumFieldTheory
  bulkDescription := .classicalAntiDeSitterGravity
  selectedRegion := region
  selectedBoundary := boundary
  selectedSurface := surface
  selectedRegime := regime
  selectedAreaValue := areaValue
  selectedEntropyValue := entropyValue
  validity := framework.validityContext
  duality :=
    { observableIn := framework.observableIn
      predicts := framework.predicts
      translateObservable := framework.translateObservable
      physicallyDual := framework.physicallyDual }
  boundaryEntropyObservable := framework.boundaryEntropyObservable
  bulkAreaEntropyObservable := framework.bulkAreaEntropyObservable
  boundaryOfRegion := framework.boundaryOfRegion
  surfaceAnchoredOn := framework.surfaceAnchoredOn
  codimensionTwo := framework.codimensionTwo
  surfaceSelectedForRegionAt := framework.surfaceSelectedForRegionAt
  minimalOrExtremal := framework.minimalSurface
  surfaceArea := framework.surfaceArea
  regionEntropy := framework.regionEntropy
  entropyFromArea := framework.entropyFromArea

def EntanglementEntropySetupAt
    (framework : EntanglementFramework T)
    (region : T.Region) : Prop :=
  framework.pureState framework.totalState ∧
    framework.partialTraceOverComplement
      framework.totalState region (framework.reducedState region) ∧
      framework.regionEntropy region =
        framework.vonNeumannEntropy (framework.reducedState region)

def HolographicSetupAt
    (framework : EntanglementFramework T)
    (region : T.Region)
    (boundary : T.RegionBoundary)
    (surface : T.Surface)
    (regime : Regime) : Prop :=
  (framework.toHolographicRegionEntropyContext
      region boundary surface regime
      (framework.surfaceArea surface) (framework.regionEntropy region))
    |>.HolographicRegionSetupAt region boundary surface regime

def holographicEntropyModelAt
    (framework : EntanglementFramework T)
    (region : T.Region)
    (boundary : T.RegionBoundary)
    (surface : T.Surface)
    (regime : Regime)
    (areaValue : T.AreaValue)
    (entropyValue : T.EntropyValue) :
    HolographicEntropyModel
      Description Regime T.Region T.RegionBoundary T.Surface T.AreaValue
        T.EntropyValue T.Observable :=
  (framework.toHolographicRegionEntropyContext
    region boundary surface regime areaValue entropyValue).selectedModel

theorem holographic_entropy_model_retains_paper_semantics
    (framework : EntanglementFramework T)
    (region : T.Region)
    (boundary : T.RegionBoundary)
    (surface : T.Surface)
    (regime : Regime)
    (areaValue : T.AreaValue)
    (entropyValue : T.EntropyValue) :
    (framework.toHolographicRegionEntropyContext
      region boundary surface regime areaValue entropyValue)
      |>.SelectedHolographicRegionEntropySemanticsAt
        (framework.holographicEntropyModelAt
          region boundary surface regime areaValue entropyValue) :=
  rfl

/-- The paper's declared static holographic data select the shared setup. -/
theorem rt_inputs_realize_selected_holographic_region_setup
    (framework : EntanglementFramework T)
    {region : T.Region} {boundary : T.RegionBoundary}
    {surface : T.Surface} {regime : Regime}
    {areaValue : T.AreaValue} {entropyValue : T.EntropyValue}
    (setup : framework.HolographicSetupAt region boundary surface regime) :
    (framework.toHolographicRegionEntropyContext
      region boundary surface regime areaValue entropyValue)
      |>.SelectedHolographicRegionSetupAt
        (framework.holographicEntropyModelAt
          region boundary surface regime areaValue entropyValue) := by
  let shared := framework.toHolographicRegionEntropyContext
    region boundary surface regime areaValue entropyValue
  exact shared.selected_semantics_and_context_setup_establish_model_setup
    (framework.holographic_entropy_model_retains_paper_semantics
      region boundary surface regime areaValue entropyValue)
    setup

/--
The selected bulk-area calculation as a model of the Ryu-Takayanagi
entanglement framework and represented boundary region.
-/
def toHolographicRegionEntropyInterpretation
    (framework : EntanglementFramework T)
    (region : T.Region)
    (boundary : T.RegionBoundary)
    (surface : T.Surface)
    (regime : Regime)
    (areaValue : T.AreaValue)
    (entropyValue : T.EntropyValue) :
    HolographicRegionEntropyInterpretation
      (EntanglementFramework T) T.Region Description Regime T.Region
        T.RegionBoundary T.Surface T.AreaValue T.EntropyValue T.Observable where
  theoryUsesEntropyModel := fun theory _ =>
    theory = framework
  entropyModelRepresentsWorld := fun model world =>
    world = model.region
  theoryEntropyClaim := fun theory model claim =>
    (theory.toHolographicRegionEntropyContext
      region boundary surface regime areaValue entropyValue)
      |>.HolographicEntropyClaimHoldsAt model claim
  physicalEntropyClaim := fun _world model claim =>
    (framework.toHolographicRegionEntropyContext
      region boundary surface regime areaValue entropyValue)
      |>.HolographicEntropyClaimHoldsAt model claim

/--
The printed central relation at TeX lines 259-265. Newton's constant is
regime-indexed because the paper writes `G_N^(d+2)`; the mathematical
meaning of area and entropy magnitudes remains explicit imported data.
-/
def PrintedStaticAreaEntropyFormulaAt
    (framework : EntanglementFramework T)
    (region : T.Region) (surface : T.Surface) (regime : Regime) : Prop :=
  let newtonConstant := framework.newtonConstantValueAt regime
  let area := framework.areaMagnitudeValueAt (framework.surfaceArea surface)
  let entropy := framework.entropyMagnitudeValueAt (framework.regionEntropy region)
  0 < newtonConstant ∧
    0 ≤ area ∧
      entropy = area / (4 * newtonConstant)

def AllPrintedStaticAreaEntropyFormulas
    (framework : EntanglementFramework T) : Prop :=
  ∀ region boundary surface regime,
    framework.HolographicSetupAt region boundary surface regime →
      framework.PrintedStaticAreaEntropyFormulaAt region surface regime

/--
The central proposal of the paper. It is a rule for a declared static
holographic setup, not a theorem generated from anchoring alone. The abstract
`entropyFromArea` bridge and the printed `Area/(4 G_N)` value
relation are both retained.
-/
def StaticMinimalAreaProposal
    (framework : EntanglementFramework T) : Prop :=
  ∀ region boundary surface regime,
    framework.HolographicSetupAt region boundary surface regime →
      framework.staticSurface surface ∧
        framework.minimalSurface surface ∧
          framework.regionEntropy region =
            framework.entropyFromArea (framework.surfaceArea surface) ∧
            framework.PrintedStaticAreaEntropyFormulaAt
              region surface regime

theorem static_minimal_area_proposal_retains_printed_area_entropy_formula
    (framework : EntanglementFramework T)
    (proposal : framework.StaticMinimalAreaProposal) :
    framework.AllPrintedStaticAreaEntropyFormulas := by
  intro region boundary surface regime setup
  exact (proposal region boundary surface regime setup).2.2.2

def SelectedAreaCalculation
    (framework : EntanglementFramework T)
    (surface : T.Surface) (areaValue : T.AreaValue) : Prop :=
  framework.surfaceArea surface = areaValue

def SelectedAreaNormalization
    (framework : EntanglementFramework T)
    (areaValue : T.AreaValue) (entropyValue : T.EntropyValue) : Prop :=
  framework.entropyFromArea areaValue = entropyValue

/--
Typed provenance for the original static minimal-area proposal together with
one selected area and normalization calculation. The token carries no proof.
-/
inductive RTHolographicEntropyDerivation where
  | staticMinimalAreaProposalAndSelectedAreaCalculation
deriving DecidableEq, Repr

/--
The source token obtains exactly when the paper-local static proposal,
selected region/surface setup, area calculation, and normalization are
available.
-/
def rtHolographicEntropyDerivationObtains
    (framework : EntanglementFramework T)
    (region : T.Region) (boundary : T.RegionBoundary)
    (surface : T.Surface) (regime : Regime)
    (areaValue : T.AreaValue) (entropyValue : T.EntropyValue) :
    RTHolographicEntropyDerivation -> Prop
  | .staticMinimalAreaProposalAndSelectedAreaCalculation =>
      framework.StaticMinimalAreaProposal /\
        framework.HolographicSetupAt region boundary surface regime /\
        framework.SelectedAreaCalculation surface areaValue /\
        framework.SelectedAreaNormalization areaValue entropyValue

theorem proposal_realizes_shared_surface_selection
    (framework : EntanglementFramework T)
    (proposal : framework.StaticMinimalAreaProposal)
    (region : T.Region) (boundary : T.RegionBoundary)
    (surface : T.Surface) (regime : Regime)
    (areaValue : T.AreaValue) (entropyValue : T.EntropyValue) :
    (framework.toHolographicRegionEntropyContext
      region boundary surface regime areaValue entropyValue)
      |>.SurfaceSelectionBridgeAt
      (framework.holographicEntropyModelAt
        region boundary surface regime areaValue entropyValue) := by
  intro setup
  have paperSetup :=
    (framework.toHolographicRegionEntropyContext
      region boundary surface regime areaValue entropyValue)
      |>.selected_model_setup_exposes_context_setup setup
  exact (proposal region boundary surface regime paperSetup).2.1

theorem proposal_realizes_shared_area_entropy_bridge
    (framework : EntanglementFramework T)
    (proposal : framework.StaticMinimalAreaProposal)
    (region : T.Region) (boundary : T.RegionBoundary)
    (surface : T.Surface) (regime : Regime)
    (areaValue : T.AreaValue) (entropyValue : T.EntropyValue) :
    (framework.toHolographicRegionEntropyContext
      region boundary surface regime areaValue entropyValue)
      |>.AreaEntropyBridgeAt
      (framework.holographicEntropyModelAt
        region boundary surface regime areaValue entropyValue) := by
  intro setup _minimal
  have paperSetup :=
    (framework.toHolographicRegionEntropyContext
      region boundary surface regime areaValue entropyValue)
      |>.selected_model_setup_exposes_context_setup setup
  exact (proposal region boundary surface regime paperSetup).2.2.1

theorem rt_inputs_make_shared_holographic_entropy_calculation_applicable
    (framework : EntanglementFramework T)
    (proposal : framework.StaticMinimalAreaProposal)
    {region : T.Region} {boundary : T.RegionBoundary}
    {surface : T.Surface} {regime : Regime}
    {areaValue : T.AreaValue} {entropyValue : T.EntropyValue}
    (setup : framework.HolographicSetupAt region boundary surface regime)
    (areaCalculation :
      framework.SelectedAreaCalculation surface areaValue)
    (normalization :
      framework.SelectedAreaNormalization areaValue entropyValue) :
    (framework.toHolographicRegionEntropyContext
      region boundary surface regime areaValue entropyValue)
      |>.HolographicEntropyCalculationApplicableAt
        (framework.holographicEntropyModelAt
          region boundary surface regime areaValue entropyValue) := by
  let shared := framework.toHolographicRegionEntropyContext
    region boundary surface regime areaValue entropyValue
  let model :=
    framework.holographicEntropyModelAt
      region boundary surface regime areaValue entropyValue
  have sharedSetup : shared.SelectedHolographicRegionSetupAt model :=
    framework.rt_inputs_realize_selected_holographic_region_setup setup
  exact
    ⟨shared.setup_and_bridges_make_entropy_route_applicable
        sharedSetup
        (framework.proposal_realizes_shared_surface_selection
          proposal region boundary surface regime areaValue entropyValue)
        (framework.proposal_realizes_shared_area_entropy_bridge
          proposal region boundary surface regime areaValue entropyValue),
      areaCalculation,
      normalization⟩

/--
The original static proposal and selected area calculation realize the shared
structural explanation directly, without consuming the established entropy
endpoint or its model-native terminal outputs.
-/
theorem rt_area_calculation_realizes_structural_holographic_entropy_explanation
    (framework : EntanglementFramework T)
    (proposal : framework.StaticMinimalAreaProposal)
    {region : T.Region} {boundary : T.RegionBoundary}
    {surface : T.Surface} {regime : Regime}
    {areaValue : T.AreaValue} {entropyValue : T.EntropyValue}
    (setup : framework.HolographicSetupAt region boundary surface regime)
    (areaCalculation :
      framework.SelectedAreaCalculation surface areaValue)
    (normalization :
      framework.SelectedAreaNormalization areaValue entropyValue) :
    (framework.toHolographicRegionEntropyContext
      region boundary surface regime areaValue entropyValue)
      |>.RouteStructuralHolographicEntropyExplanationAt
        (framework.holographicEntropyModelAt
          region boundary surface regime areaValue entropyValue) := by
  let shared := framework.toHolographicRegionEntropyContext
    region boundary surface regime areaValue entropyValue
  apply shared.applicable_calculation_realizes_structural_holographic_entropy_explanation
  exact
    framework.rt_inputs_make_shared_holographic_entropy_calculation_applicable
      proposal setup areaCalculation normalization

theorem
    rt_source_derivation_makes_shared_holographic_entropy_calculation_applicable
    (framework : EntanglementFramework T)
    {region : T.Region} {boundary : T.RegionBoundary}
    {surface : T.Surface} {regime : Regime}
    {areaValue : T.AreaValue} {entropyValue : T.EntropyValue}
    (derivation : RTHolographicEntropyDerivation)
    (source :
      framework.rtHolographicEntropyDerivationObtains
        region boundary surface regime areaValue entropyValue derivation) :
    (framework.toHolographicRegionEntropyContext
      region boundary surface regime areaValue entropyValue)
      |>.HolographicEntropyCalculationApplicableAt
        (framework.holographicEntropyModelAt
          region boundary surface regime areaValue entropyValue) := by
  cases derivation
  rcases source with
    ⟨proposal, setup, areaCalculation, normalization⟩
  exact
    framework.rt_inputs_make_shared_holographic_entropy_calculation_applicable
      proposal setup areaCalculation normalization

theorem
    rt_area_calculation_realizes_source_structural_holographic_entropy_explanation
    (framework : EntanglementFramework T)
    (proposal : framework.StaticMinimalAreaProposal)
    {region : T.Region} {boundary : T.RegionBoundary}
    {surface : T.Surface} {regime : Regime}
    {areaValue : T.AreaValue} {entropyValue : T.EntropyValue}
    (setup : framework.HolographicSetupAt region boundary surface regime)
    (areaCalculation :
      framework.SelectedAreaCalculation surface areaValue)
    (normalization :
      framework.SelectedAreaNormalization areaValue entropyValue) :
    (framework.toHolographicRegionEntropyContext
      region boundary surface regime areaValue entropyValue)
      |>.RouteSourceStructuralHolographicEntropyExplanationAt
        (framework.holographicEntropyModelAt
          region boundary surface regime areaValue entropyValue)
        RTHolographicEntropyDerivation.staticMinimalAreaProposalAndSelectedAreaCalculation
        (framework.rtHolographicEntropyDerivationObtains
          region boundary surface regime areaValue entropyValue) := by
  let shared := framework.toHolographicRegionEntropyContext
    region boundary surface regime areaValue entropyValue
  apply
    shared
      |>.source_derivation_and_applicable_calculation_realize_source_structural_holographic_entropy_explanation
        (framework.holographicEntropyModelAt
          region boundary surface regime areaValue entropyValue)
        RTHolographicEntropyDerivation.staticMinimalAreaProposalAndSelectedAreaCalculation
        (framework.rtHolographicEntropyDerivationObtains
          region boundary surface regime areaValue entropyValue)
  · exact ⟨proposal, setup, areaCalculation, normalization⟩
  · exact
      framework.rt_inputs_make_shared_holographic_entropy_calculation_applicable
        proposal setup areaCalculation normalization

theorem rt_area_route_realizes_shared_holographic_region_entropy
    (framework : EntanglementFramework T)
    (proposal : framework.StaticMinimalAreaProposal)
    {region : T.Region} {boundary : T.RegionBoundary}
    {surface : T.Surface} {regime : Regime}
    {areaValue : T.AreaValue} {entropyValue : T.EntropyValue}
    (setup : framework.HolographicSetupAt region boundary surface regime)
    (areaCalculation :
      framework.SelectedAreaCalculation surface areaValue)
    (normalization :
      framework.SelectedAreaNormalization areaValue entropyValue) :
    (framework.toHolographicRegionEntropyContext
      region boundary surface regime areaValue entropyValue)
      |>.EstablishedHolographicRegionEntropyAt
        (framework.holographicEntropyModelAt
          region boundary surface regime areaValue entropyValue) := by
  let shared := framework.toHolographicRegionEntropyContext
    region boundary surface regime areaValue entropyValue
  exact
    shared.calculated_area_establishes_region_entropy
      (framework
        |>.rt_inputs_make_shared_holographic_entropy_calculation_applicable
          proposal setup areaCalculation normalization)

theorem rt_area_route_exhibits_nonvacuous_shared_holographic_region_entropy
    (framework : EntanglementFramework T)
    (proposal : framework.StaticMinimalAreaProposal)
    {region : T.Region} {boundary : T.RegionBoundary}
    {surface : T.Surface} {regime : Regime}
    {areaValue : T.AreaValue} {entropyValue : T.EntropyValue}
    (setup : framework.HolographicSetupAt region boundary surface regime)
    (areaCalculation :
      framework.SelectedAreaCalculation surface areaValue)
    (normalization :
      framework.SelectedAreaNormalization areaValue entropyValue) :
    HolographicEntropyModel.NonvacuousHolographicRegionEntropyAt
      (framework.holographicEntropyModelAt
        region boundary surface regime areaValue entropyValue) := by
  let shared := framework.toHolographicRegionEntropyContext
    region boundary surface regime areaValue entropyValue
  exact
    shared.established_entropy_exhibits_nonvacuous_holographic_region_entropy
      (framework.rt_area_route_realizes_shared_holographic_region_entropy
        proposal setup areaCalculation normalization)

/--
The RT calculation supplies an inhabited translated entropy observable and a
common selected entropy prediction.  It does not assert preservation of every
prediction made by the two descriptions.
-/
theorem rt_area_route_realizes_selected_mapped_entropy_prediction_agreement
    (framework : EntanglementFramework T)
    (proposal : framework.StaticMinimalAreaProposal)
    {region : T.Region} {boundary : T.RegionBoundary}
    {surface : T.Surface} {regime : Regime}
    {areaValue : T.AreaValue} {entropyValue : T.EntropyValue}
    (setup : framework.HolographicSetupAt region boundary surface regime)
    (areaCalculation :
      framework.SelectedAreaCalculation surface areaValue)
    (normalization :
      framework.SelectedAreaNormalization areaValue entropyValue) :
    (framework.holographicEntropyModelAt
      region boundary surface regime areaValue entropyValue)
      |>.DirectSelectedMappedEntropyPredictionAgreementAt := by
  let shared := framework.toHolographicRegionEntropyContext
    region boundary surface regime areaValue entropyValue
  exact
    shared.established_entropy_realizes_selected_mapped_prediction_agreement
      (framework.rt_area_route_realizes_shared_holographic_region_entropy
        proposal setup areaCalculation normalization)

theorem rt_entropy_model_inputs_establish_theory_model_grounding
    (framework : EntanglementFramework T)
    {region : T.Region} {boundary : T.RegionBoundary}
    {surface : T.Surface} {regime : Regime}
    {areaValue : T.AreaValue} {entropyValue : T.EntropyValue}
    (setup : framework.HolographicSetupAt region boundary surface regime) :
    (framework.toHolographicRegionEntropyContext
      region boundary surface regime areaValue entropyValue)
      |>.TheoryModelGroundingAt
        (framework.toHolographicRegionEntropyInterpretation
          region boundary surface regime areaValue entropyValue)
        framework region
        (framework.holographicEntropyModelAt
          region boundary surface regime areaValue entropyValue) := by
  let shared := framework.toHolographicRegionEntropyContext
    region boundary surface regime areaValue entropyValue
  apply shared.theory_model_inputs_establish_grounding
    (framework.toHolographicRegionEntropyInterpretation
      region boundary surface regime areaValue entropyValue)
  · exact framework.rt_inputs_realize_selected_holographic_region_setup setup
  · rfl
  · rfl
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem rt_area_route_establishes_theory_model_grounded_holographic_entropy
    (framework : EntanglementFramework T)
    (proposal : framework.StaticMinimalAreaProposal)
    {region : T.Region} {boundary : T.RegionBoundary}
    {surface : T.Surface} {regime : Regime}
    {areaValue : T.AreaValue} {entropyValue : T.EntropyValue}
    (setup : framework.HolographicSetupAt region boundary surface regime)
    (areaCalculation :
      framework.SelectedAreaCalculation surface areaValue)
    (normalization :
      framework.SelectedAreaNormalization areaValue entropyValue) :
    (framework.toHolographicRegionEntropyContext
      region boundary surface regime areaValue entropyValue)
      |>.TheoryModelGroundedHolographicRegionEntropyAt
        (framework.toHolographicRegionEntropyInterpretation
          region boundary surface regime areaValue entropyValue)
        framework region
        (framework.holographicEntropyModelAt
          region boundary surface regime areaValue entropyValue) := by
  let shared := framework.toHolographicRegionEntropyContext
    region boundary surface regime areaValue entropyValue
  let model :=
    framework.holographicEntropyModelAt
      region boundary surface regime areaValue entropyValue
  have established :=
    framework.rt_area_route_realizes_shared_holographic_region_entropy
      proposal setup areaCalculation normalization
  exact
    shared.established_entropy_and_grounding_establish_theory_model_grounded_entropy
      (framework.toHolographicRegionEntropyInterpretation
        region boundary surface regime areaValue entropyValue)
      framework region model established
      (framework.rt_entropy_model_inputs_establish_theory_model_grounding
        setup)

theorem grounded_rt_entropy_transfers_every_shared_claim
    (framework : EntanglementFramework T)
    {region : T.Region} {boundary : T.RegionBoundary}
    {surface : T.Surface} {regime : Regime}
    {areaValue : T.AreaValue} {entropyValue : T.EntropyValue}
    (grounded :
      (framework.toHolographicRegionEntropyContext
        region boundary surface regime areaValue entropyValue)
        |>.TheoryModelGroundedHolographicRegionEntropyAt
          (framework.toHolographicRegionEntropyInterpretation
            region boundary surface regime areaValue entropyValue)
          framework region
          (framework.holographicEntropyModelAt
            region boundary surface regime areaValue entropyValue)) :
    ∀ claim,
      (((framework.toHolographicRegionEntropyContext
          region boundary surface regime areaValue entropyValue)
        |>.toTheoryModelContext
          (framework.toHolographicRegionEntropyInterpretation
            region boundary surface regime areaValue entropyValue))
        |>.theoryEntails
          ((framework.toHolographicRegionEntropyContext
            region boundary surface regime areaValue entropyValue)
            |>.entropyTheoryAt
            framework
              (framework.holographicEntropyModelAt
                region boundary surface regime areaValue entropyValue))
          claim ()) ∧
        (((framework.toHolographicRegionEntropyContext
            region boundary surface regime areaValue entropyValue)
          |>.toTheoryModelContext
            (framework.toHolographicRegionEntropyInterpretation
              region boundary surface regime areaValue entropyValue))
          |>.trueIn
            ((framework.toHolographicRegionEntropyContext
              region boundary surface regime areaValue entropyValue)
              |>.entropyWorldAt
              region
                (framework.holographicEntropyModelAt
                  region boundary surface regime areaValue entropyValue))
            claim ()) :=
  (framework.toHolographicRegionEntropyContext
    region boundary surface regime areaValue entropyValue)
    |>.grounded_entropy_transfers_all_shared_claims
      (framework.toHolographicRegionEntropyInterpretation
        region boundary surface regime areaValue entropyValue) grounded

/--
The vacuum interval readout is attached to the selected AdS3 regime,
interval, geodesic, cutoff, and entropy value. The positive cutoff factor
preserves the source's approximate UV matching instead of upgrading it to an
exact unit-normalized equality.
-/
def VacuumAdS3FormulaReadoutRepresentsSelectedPhysicsAt
    (framework : EntanglementFramework T) : Prop :=
  let readout := framework.ads3IntervalFormulaReadout
  readout.threeDimensionalNewtonConstantValue =
      framework.newtonConstantValueAt .ads3VacuumLargeCutoff /\
    framework.formulaAdSRadiusRepresentsAt readout.adsRadiusValue /\
      framework.formulaCentralChargeRepresentsAt
        readout.centralChargeValue /\
        framework.formulaSystemLengthRepresentsAt
          readout.systemLengthValue framework.vacuumInterval /\
          framework.formulaIntervalLengthRepresentsAt
            readout.intervalLengthValue framework.vacuumInterval /\
            framework.formulaBoundaryUVCutoffRepresentsAt
              readout.boundaryUVCutoffValue /\
              framework.formulaVacuumGeodesicLengthRepresentsAt
                readout.vacuumGeodesicLengthValue framework.vacuumGeodesic /\
                readout.vacuumEntropyLargeCutoffValue =
                    framework.entropyMagnitudeValueAt
                      framework.vacuumEntropyValue /\
                  framework.formulaVacuumEntropyMagnitudeRepresentsAt
                    readout.vacuumEntropyLargeCutoffValue
                      framework.vacuumEntropyValue

def VacuumAdS3FormulaAt
    (framework : EntanglementFramework T) : Prop :=
  framework.VacuumAdS3FormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.ads3IntervalFormulaReadout.VacuumGeodesicAndEntropyFormulaAt

/--
The thermal interval readout is attached separately to the BTZ regime,
thermal interval, thermal geodesic, inverse temperature, horizon scale, and
entropy value. It shares only the literal readout data that the source uses.
-/
def ThermalAdS3FormulaReadoutRepresentsSelectedPhysicsAt
    (framework : EntanglementFramework T) : Prop :=
  let readout := framework.ads3IntervalFormulaReadout
  readout.threeDimensionalNewtonConstantValue =
      framework.newtonConstantValueAt .ads3Thermal /\
    framework.formulaAdSRadiusRepresentsAt readout.adsRadiusValue /\
      framework.formulaCentralChargeRepresentsAt
        readout.centralChargeValue /\
        framework.formulaSystemLengthRepresentsAt
          readout.systemLengthValue framework.thermalInterval /\
          framework.formulaIntervalLengthRepresentsAt
            readout.intervalLengthValue framework.thermalInterval /\
            framework.formulaBoundaryUVCutoffRepresentsAt
              readout.boundaryUVCutoffValue /\
              framework.formulaThermalInverseTemperatureRepresentsAt
                readout.thermalInverseTemperatureValue
                  framework.thermalInterval /\
                framework.formulaBTZHorizonRadiusRepresentsAt
                  readout.btzHorizonRadiusValue /\
                  framework.formulaThermalGeodesicLengthRepresentsAt
                    readout.thermalGeodesicLengthValue
                      framework.thermalGeodesic /\
                    readout.thermalEntropyValue =
                        framework.entropyMagnitudeValueAt
                          framework.thermalEntropyValue /\
                      framework.formulaThermalEntropyMagnitudeRepresentsAt
                        readout.thermalEntropyValue
                          framework.thermalEntropyValue

def ThermalAdS3FormulaAt
    (framework : EntanglementFramework T) : Prop :=
  framework.ThermalAdS3FormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.ads3IntervalFormulaReadout.ThermalBTZGeodesicAndEntropyFormulaAt

def AdS3VacuumSetup
    (framework : EntanglementFramework T) : Prop :=
  framework.EntanglementEntropySetupAt framework.vacuumInterval ∧
    framework.HolographicSetupAt
      framework.vacuumInterval framework.vacuumBoundary
      framework.vacuumGeodesic .ads3VacuumLargeCutoff ∧
    framework.centralChargeRadiusRelationUsed .ads3VacuumLargeCutoff ∧
    framework.radialCutoffMatchesBoundaryUV .ads3VacuumLargeCutoff

def AdS3VacuumCalculation
    (framework : EntanglementFramework T) : Prop :=
  framework.vacuumGeodesicLengthCalculated
      framework.vacuumGeodesic .ads3VacuumLargeCutoff ∧
    framework.SelectedAreaCalculation
      framework.vacuumGeodesic framework.vacuumAreaValue ∧
    framework.SelectedAreaNormalization
      framework.vacuumAreaValue framework.vacuumEntropyValue ∧
    framework.knownBoundaryEntropy framework.vacuumInterval =
      framework.vacuumEntropyValue ∧
    framework.VacuumAdS3FormulaAt

def ExactAdS3VacuumAgreement
    (framework : EntanglementFramework T) : Prop :=
  framework.regionEntropy framework.vacuumInterval =
    framework.knownBoundaryEntropy framework.vacuumInterval

theorem ads3_vacuum_geodesic_check_reproduces_boundary_entropy
    (framework : EntanglementFramework T)
    (proposal : framework.StaticMinimalAreaProposal)
    (setup : framework.AdS3VacuumSetup)
    (calculation : framework.AdS3VacuumCalculation) :
    framework.ExactAdS3VacuumAgreement := by
  have established :=
    framework.rt_area_route_realizes_shared_holographic_region_entropy
      proposal setup.2.1 calculation.2.1 calculation.2.2.1
  have entropyValue :=
    (framework.toHolographicRegionEntropyContext
      framework.vacuumInterval framework.vacuumBoundary
      framework.vacuumGeodesic .ads3VacuumLargeCutoff
      framework.vacuumAreaValue framework.vacuumEntropyValue)
      |>.established_entropy_exposes_region_entropy_value established
  exact entropyValue.trans calculation.2.2.2.1.symm

theorem ads3_vacuum_calculation_retains_source_formula
    (framework : EntanglementFramework T)
    (_setup : framework.AdS3VacuumSetup)
    (calculation : framework.AdS3VacuumCalculation) :
    framework.VacuumAdS3FormulaAt :=
  calculation.2.2.2.2

def ThermalAndMassiveSetup
    (framework : EntanglementFramework T) : Prop :=
  framework.HolographicSetupAt
      framework.thermalInterval framework.thermalBoundary
      framework.thermalGeodesic .ads3Thermal ∧
    framework.HolographicSetupAt
      framework.massiveRegion framework.massiveBoundary
      framework.massiveCappedGeodesic .massiveDeformation

def ThermalAndMassiveCalculation
    (framework : EntanglementFramework T) : Prop :=
  framework.thermalBTZGeodesicLengthCalculated
      framework.thermalGeodesic .ads3Thermal ∧
    framework.massiveIRCapUsed
      framework.massiveCappedGeodesic .massiveDeformation ∧
    framework.SelectedAreaCalculation
      framework.thermalGeodesic framework.thermalAreaValue ∧
    framework.SelectedAreaNormalization
      framework.thermalAreaValue framework.thermalEntropyValue ∧
    framework.knownBoundaryEntropy framework.thermalInterval =
      framework.thermalEntropyValue ∧
    framework.SelectedAreaCalculation
      framework.massiveCappedGeodesic framework.massiveAreaValue ∧
    framework.SelectedAreaNormalization
      framework.massiveAreaValue framework.massiveEntropyValue ∧
    framework.knownBoundaryEntropy framework.massiveRegion =
      framework.massiveEntropyValue ∧
    framework.ThermalAdS3FormulaAt

theorem thermal_and_massive_geodesic_checks_reproduce_boundary_results
    (framework : EntanglementFramework T)
    (proposal : framework.StaticMinimalAreaProposal)
    (setup : framework.ThermalAndMassiveSetup)
    (calculation : framework.ThermalAndMassiveCalculation) :
    framework.regionEntropy framework.thermalInterval =
        framework.knownBoundaryEntropy framework.thermalInterval ∧
      framework.regionEntropy framework.massiveRegion =
        framework.knownBoundaryEntropy framework.massiveRegion := by
  have thermal :=
    framework.rt_area_route_realizes_shared_holographic_region_entropy
      proposal setup.1 calculation.2.2.1 calculation.2.2.2.1
  have massive :=
    framework.rt_area_route_realizes_shared_holographic_region_entropy
      proposal setup.2 calculation.2.2.2.2.2.1
        calculation.2.2.2.2.2.2.1
  let thermalShared := framework.toHolographicRegionEntropyContext
    framework.thermalInterval framework.thermalBoundary
    framework.thermalGeodesic .ads3Thermal
    framework.thermalAreaValue framework.thermalEntropyValue
  let massiveShared := framework.toHolographicRegionEntropyContext
    framework.massiveRegion framework.massiveBoundary
    framework.massiveCappedGeodesic .massiveDeformation
    framework.massiveAreaValue framework.massiveEntropyValue
  have thermalEntropy :=
    thermalShared.established_entropy_exposes_region_entropy_value thermal
  have massiveEntropy :=
    massiveShared.established_entropy_exposes_region_entropy_value massive
  exact
    ⟨thermalEntropy.trans calculation.2.2.2.2.1.symm,
      massiveEntropy.trans calculation.2.2.2.2.2.2.2.1.symm⟩

theorem thermal_ads3_calculation_retains_source_formula
    (framework : EntanglementFramework T)
    (_setup : framework.ThermalAndMassiveSetup)
    (calculation : framework.ThermalAndMassiveCalculation) :
    framework.ThermalAdS3FormulaAt :=
  calculation.2.2.2.2.2.2.2.2

def HigherDimensionalSetup
    (framework : EntanglementFramework T) : Prop :=
  framework.HolographicSetupAt
      framework.higherDimensionalBelt framework.beltBoundary
      framework.beltMinimalSurface .higherDimensionalStrongCoupling ∧
    framework.HolographicSetupAt
      framework.higherDimensionalDisk framework.diskBoundary
      framework.diskMinimalSurface .higherDimensionalStrongCoupling

def HigherDimensionalAreaCalculation
    (framework : EntanglementFramework T) : Prop :=
  framework.SelectedAreaCalculation
      framework.beltMinimalSurface framework.beltAreaValue ∧
    framework.SelectedAreaNormalization
      framework.beltAreaValue framework.beltEntropyValue ∧
    framework.SelectedAreaCalculation
      framework.diskMinimalSurface framework.diskAreaValue ∧
    framework.SelectedAreaNormalization
      framework.diskAreaValue framework.diskEntropyValue ∧
    framework.ultravioletDivergenceProportionalToBoundaryArea
      framework.higherDimensionalBelt ∧
    framework.ultravioletDivergenceProportionalToBoundaryArea
      framework.higherDimensionalDisk ∧
    framework.cutoffIndependentUniversalTerm
      framework.higherDimensionalBelt ∧
    framework.cutoffIndependentUniversalTerm
      framework.higherDimensionalDisk

def HigherDimensionalEntropyStructure
    (framework : EntanglementFramework T) : Prop :=
  framework.regionEntropy framework.higherDimensionalBelt =
      framework.beltEntropyValue ∧
    framework.regionEntropy framework.higherDimensionalDisk =
      framework.diskEntropyValue ∧
    framework.ultravioletDivergenceProportionalToBoundaryArea
      framework.higherDimensionalBelt ∧
    framework.ultravioletDivergenceProportionalToBoundaryArea
      framework.higherDimensionalDisk ∧
    framework.cutoffIndependentUniversalTerm
      framework.higherDimensionalBelt ∧
    framework.cutoffIndependentUniversalTerm
      framework.higherDimensionalDisk

theorem higher_dimensional_surfaces_give_area_divergence_and_universal_terms
    (framework : EntanglementFramework T)
    (proposal : framework.StaticMinimalAreaProposal)
    (setup : framework.HigherDimensionalSetup)
    (calculation : framework.HigherDimensionalAreaCalculation) :
    framework.HigherDimensionalEntropyStructure := by
  have belt :=
    framework.rt_area_route_realizes_shared_holographic_region_entropy
      proposal setup.1 calculation.1 calculation.2.1
  have disk :=
    framework.rt_area_route_realizes_shared_holographic_region_entropy
      proposal setup.2 calculation.2.2.1 calculation.2.2.2.1
  let beltShared := framework.toHolographicRegionEntropyContext
    framework.higherDimensionalBelt framework.beltBoundary
    framework.beltMinimalSurface .higherDimensionalStrongCoupling
    framework.beltAreaValue framework.beltEntropyValue
  let diskShared := framework.toHolographicRegionEntropyContext
    framework.higherDimensionalDisk framework.diskBoundary
    framework.diskMinimalSurface .higherDimensionalStrongCoupling
    framework.diskAreaValue framework.diskEntropyValue
  have beltEntropy :=
    beltShared.established_entropy_exposes_region_entropy_value belt
  have diskEntropy :=
    diskShared.established_entropy_exposes_region_entropy_value disk
  exact
    ⟨beltEntropy, diskEntropy, calculation.2.2.2.2.1,
      calculation.2.2.2.2.2.1, calculation.2.2.2.2.2.2.1,
      calculation.2.2.2.2.2.2.2⟩

def QualitativeStrongFreeComparison
    (framework : EntanglementFramework T) : Prop :=
  framework.sameScaleDependenceAsFreeTheory
      framework.higherDimensionalBelt ∧
    framework.roughCoefficientAgreement
      framework.higherDimensionalBelt ∧
    ¬framework.strongCouplingBoundaryEntropyKnown
      framework.higherDimensionalBelt ∧
    ¬framework.exactStrongCouplingCoefficientEstablished
      framework.higherDimensionalBelt

def StrongFreeComparisonCalculation
    (framework : EntanglementFramework T) : Prop :=
  framework.HigherDimensionalEntropyStructure →
    framework.QualitativeStrongFreeComparison

theorem strong_free_comparison_is_qualitative_not_an_exact_check
    (framework : EntanglementFramework T)
    (higher : framework.HigherDimensionalEntropyStructure)
    (calculation : framework.StrongFreeComparisonCalculation) :
    framework.QualitativeStrongFreeComparison :=
  calculation higher

def FiniteTemperatureSetup
    (framework : EntanglementFramework T) : Prop :=
  framework.HolographicSetupAt
      framework.finiteTemperatureBelt framework.beltBoundary
      framework.finiteTemperatureSurface
      .finiteTemperatureStrongCoupling ∧
    framework.HolographicSetupAt
      framework.completeThermalSystem framework.completeBoundary
      framework.fullHorizonSurface
      .finiteTemperatureStrongCoupling

def FiniteTemperatureHorizonCalculation
    (framework : EntanglementFramework T) : Prop :=
  framework.SelectedAreaCalculation
      framework.finiteTemperatureSurface
      framework.finiteTemperatureAreaValue ∧
    framework.SelectedAreaNormalization
      framework.finiteTemperatureAreaValue
      framework.finiteTemperatureEntropyValue ∧
    framework.SelectedAreaCalculation
      framework.fullHorizonSurface framework.fullHorizonAreaValue ∧
    framework.SelectedAreaNormalization
      framework.fullHorizonAreaValue framework.blackHoleEntropyValue ∧
    framework.surfaceWrapsHorizonPart
      framework.finiteTemperatureSurface ∧
    framework.surfaceWrapsCompleteHorizon
      framework.fullHorizonSurface ∧
    framework.thermalEntropyContribution
      framework.finiteTemperatureBelt ∧
    framework.mixedThermalState framework.totalState ∧
    framework.regionEntropy framework.finiteTemperatureBelt ≠
      framework.regionEntropy framework.thermalComplement

theorem finite_temperature_surface_recovers_thermal_and_black_hole_entropy
    (framework : EntanglementFramework T)
    (proposal : framework.StaticMinimalAreaProposal)
    (setup : framework.FiniteTemperatureSetup)
    (calculation : framework.FiniteTemperatureHorizonCalculation) :
    framework.regionEntropy framework.finiteTemperatureBelt =
        framework.finiteTemperatureEntropyValue ∧
      framework.regionEntropy framework.completeThermalSystem =
        framework.blackHoleEntropyValue ∧
      framework.surfaceWrapsHorizonPart
        framework.finiteTemperatureSurface ∧
      framework.surfaceWrapsCompleteHorizon
        framework.fullHorizonSurface ∧
      framework.thermalEntropyContribution
        framework.finiteTemperatureBelt ∧
      framework.regionEntropy framework.finiteTemperatureBelt ≠
        framework.regionEntropy framework.thermalComplement := by
  have belt :=
    framework.rt_area_route_realizes_shared_holographic_region_entropy
      proposal setup.1 calculation.1 calculation.2.1
  have complete :=
    framework.rt_area_route_realizes_shared_holographic_region_entropy
      proposal setup.2 calculation.2.2.1 calculation.2.2.2.1
  let beltShared := framework.toHolographicRegionEntropyContext
    framework.finiteTemperatureBelt framework.beltBoundary
    framework.finiteTemperatureSurface .finiteTemperatureStrongCoupling
    framework.finiteTemperatureAreaValue framework.finiteTemperatureEntropyValue
  let completeShared := framework.toHolographicRegionEntropyContext
    framework.completeThermalSystem framework.completeBoundary
    framework.fullHorizonSurface .finiteTemperatureStrongCoupling
    framework.fullHorizonAreaValue framework.blackHoleEntropyValue
  have beltEntropy :=
    beltShared.established_entropy_exposes_region_entropy_value belt
  have completeEntropy :=
    completeShared.established_entropy_exposes_region_entropy_value complete
  exact
    ⟨beltEntropy, completeEntropy, calculation.2.2.2.2.1,
      calculation.2.2.2.2.2.1, calculation.2.2.2.2.2.2.1,
      calculation.2.2.2.2.2.2.2.2⟩

def ScopeAssessment
    (framework : EntanglementFramework T) : Prop :=
  ¬framework.proposalProvedForAllDimensions
      .classicalAntiDeSitterGravity ∧
    ¬framework.timeDependentPrescriptionEstablished
      .timeDependentCovariant

def QualifiedProposalScope
    (framework : EntanglementFramework T) : Prop :=
  framework.ExactAdS3VacuumAgreement ∧
    framework.QualitativeStrongFreeComparison ∧
      ¬framework.proposalProvedForAllDimensions
          .classicalAntiDeSitterGravity ∧
        ¬framework.timeDependentPrescriptionEstablished
          .timeDependentCovariant

theorem paper_scope_preserves_proposal_and_check_status
    (framework : EntanglementFramework T)
    (vacuum : framework.ExactAdS3VacuumAgreement)
    (comparison : framework.QualitativeStrongFreeComparison)
    (scope : framework.ScopeAssessment) :
    framework.QualifiedProposalScope :=
  ⟨vacuum, comparison, scope.1, scope.2⟩

namespace Countermodels

structure ReducedAreaEntropyModel where
  newtonConstant : Real
  area : Real
  entropy : Real

def hasNamedStaticAreaProposal
    (model : ReducedAreaEntropyModel) : Prop :=
  0 < model.newtonConstant ∧
    0 ≤ model.area

def realizesPrintedAreaEntropyFormula
    (model : ReducedAreaEntropyModel) : Prop :=
  0 < model.newtonConstant ∧
    0 ≤ model.area ∧
      model.entropy = model.area / (4 * model.newtonConstant)

def wrongPrintedAreaEntropyModel : ReducedAreaEntropyModel where
  newtonConstant := 1
  area := 4
  entropy := 0

theorem named_static_area_proposal_does_not_supply_area_over_four_g :
    hasNamedStaticAreaProposal wrongPrintedAreaEntropyModel ∧
      ¬realizesPrintedAreaEntropyFormula wrongPrintedAreaEntropyModel := by
  norm_num [hasNamedStaticAreaProposal,
    realizesPrintedAreaEntropyFormula, wrongPrintedAreaEntropyModel]

end Countermodels

end EntanglementFramework

end PhysicsLogic.Papers.RyuTakayanagi2006
