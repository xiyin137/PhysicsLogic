import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import PhysicsLogic.Framework.BlackHoleMicrostateEntropy
import PhysicsLogic.Framework.ProtectedIndexTransport
import PhysicsLogic.Paradigm.LargeParameterLimit
import PhysicsLogic.Paradigm.ProtectedPredictionTransfer

/-!
# Formal Logic of Strominger and Vafa 1996

This module parses the argument of *Microscopic Origin of the
Bekenstein-Hawking Entropy*.  It keeps four deductions distinct:

1. the five-dimensional extremal black-hole area and entropy calculation;
2. the weak-coupling D-brane BPS state-counting calculation;
3. transport of the elliptic-genus growth across coupling regimes;
4. leading large-charge agreement of microscopic and macroscopic entropy.

The supergravity solution, D-brane sigma-model identification, elliptic-genus
calculation, Cardy asymptotics, and large-charge comparison are explicit
theorem hypotheses with exact outputs.  Lean checks their logical
composition; it does not recreate those mathematical calculations.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.StromingerVafa1996

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.LargeParameterLimit
open PhysicsLogic.Paradigm.ProtectedPredictionTransfer

/--
The paper's two integral charge combinations.  `electricChargeSquaredHalf`
represents `Q_F^2 / 2`, the integer entering both the horizon formula and the
symmetric-product copy number.
-/
structure ChargeSector where
  axionCharge : Nat
  electricChargeSquaredHalf : Nat
deriving DecidableEq, Repr

inductive Description where
  | dbraneBoundState
  | extremalBlackHole
deriving DecidableEq, Repr

inductive CouplingRegime where
  | weakDbrane
  | strongBlackHole
deriving DecidableEq, Repr

inductive IndexedObservable where
  | ellipticGenusGrowth
deriving DecidableEq, Repr

/-- The two terms in the source's actual `Q_F^2 / 2 + 1` copy number. -/
inductive ElectricChargeEntropyContribution where
  | leadingElectricCharge
  | symmetricProductOffset
deriving DecidableEq, Repr

inductive Theory where
  | typeIIOnK3TimesCircle
deriving DecidableEq, Repr

inductive World where
  | selectedChargeSector
deriving DecidableEq, Repr

/--
Typed token for the paper's weighted elliptic-genus calculation and its
protected transport from the weak D-brane description to strong coupling.
-/
inductive StromingerVafaProtectedIndexTransportDerivation where
  | weightedEllipticGenusCardyGrowthAndProtectedWeakStrongTransport
deriving DecidableEq, Repr

/-- The BPS bound-state, protected-index, and large-charge entropy route. -/
inductive StromingerVafaMicrostateEntropyDerivation where
  | bpsBoundStateIndexGrowthAndProtectedLargeChargeComparison

def ChargeSector.BothChargesNonzero (sector : ChargeSector) : Prop :=
  sector.axionCharge ≠ 0 ∧ sector.electricChargeSquaredHalf ≠ 0

def ChargeSector.LargeChargeRegime (sector : ChargeSector) : Prop :=
  1 < sector.axionCharge ∧ 1 < sector.electricChargeSquaredHalf

def macroscopicEntropyFormula (sector : ChargeSector) : Real :=
  2 * Real.pi *
    Real.sqrt
      ((sector.axionCharge : Real) *
        (sector.electricChargeSquaredHalf : Real))

def microscopicEntropyFormula (sector : ChargeSector) : Real :=
  2 * Real.pi *
    Real.sqrt
      ((sector.axionCharge : Real) *
        ((sector.electricChargeSquaredHalf : Real) + 1))

def horizonAreaFormula (sector : ChargeSector) : Real :=
  4 * macroscopicEntropyFormula sector

def symmetricProductCopyNumber (sector : ChargeSector) : Nat :=
  sector.electricChargeSquaredHalf + 1

def cardyCentralCharge (sector : ChargeSector) : Nat :=
  6 * symmetricProductCopyNumber sector

/-- Original v1 p. 7, equation for the logarithm of Cardy's asymptotic
degeneracy, before substituting the selected charge-sector values for
n and c. -/
def cardyLogDegeneracyFormula
    (level centralCharge : Nat) : Real :=
  2 * Real.pi *
    Real.sqrt
      ((level : Real) * (centralCharge : Real) / 6)

/--
Paper-local physical data and proposition-valued relations.  No field stores
a proof of a setup, calculation, protected transfer, or entropy match.
-/
structure Framework where
  selectedSector : ChargeSector

  horizonArea : ChargeSector → Real
  blackHoleEntropy : ChargeSector → Real
  statisticalEntropy : ChargeSector → Real
  indexedGrowthAt : CouplingRegime → ChargeSector → Real
  worldvolumeCentralCharge : ChargeSector → Nat
  leftMovingLevel : ChargeSector → Nat
  statisticalEntropyRepresentsLogDegeneracy : ChargeSector → Prop

  typeIICompactificationOnK3TimesCircle : ChargeSector → Prop
  fiveNoncompactDimensions : ChargeSector → Prop
  quarterBPSChargeSector : ChargeSector → Prop
  extremalBlackHoleSolution : ChargeSector → Prop
  constantNearHorizonDilaton : ChargeSector → Prop
  nearHorizonModuliFixedByCharges : ChargeSector → Prop
  semiclassicalBlackHoleReliable : ChargeSector → Prop

  wrappedD1D3D5Configuration : ChargeSector → Prop
  worldvolumeBPSStatesCorrespondToSpacetimeBPSStates :
    ChargeSector → Prop
  symmetricProductSigmaModelDescription : ChargeSector → Prop
  symmetricProductIdentificationConjecturedGenerally :
    ChargeSector → Prop
  symmetricProductIdentificationVerifiedInSelectedCases :
    ChargeSector → Prop
  selectedSymmetricProductDimensionGrowthSufficesForCounting :
    ChargeSector → Prop
  rightMoversInGroundState : ChargeSector → Prop
  leftMoversCarryMomentum : ChargeSector → Prop
  momentumEqualsAxionCharge : ChargeSector → Prop
  ellipticGenusIsWeightedBPSCount : ChargeSector → Prop
  ellipticGenusModuliIndependent : ChargeSector → Prop
  actualBPSDegeneracyMayDependOnModuli : ChargeSector → Prop
  weightedAndUnweightedCountsHaveSameLeadingGrowth :
    ChargeSector → Prop
  cardyAsymptoticsApplicable : ChargeSector → Prop
  weakDbraneDescriptionReliable : ChargeSector → Prop

  weakToStrongCouplingConnection : ChargeSector → Prop
  ellipticGenusProtectedAcrossConnection : ChargeSector → Prop
  weakAndStrongPerturbativeDescriptionsDoNotOverlap :
    ChargeSector → Prop

  leadingLargeChargeAgreement : ChargeSector → Real → Real → Prop
  finiteChargeExactEqualityNotClaimed : ChargeSector → Prop
  informationPuzzleResolutionOpen : ChargeSector → Prop
  otherCompactificationCountsOpen : ChargeSector → Prop

namespace Framework

variable (framework : Framework)

def MacroscopicBlackHoleSetup (sector : ChargeSector) : Prop :=
  sector.BothChargesNonzero ∧
    framework.typeIICompactificationOnK3TimesCircle sector ∧
      framework.fiveNoncompactDimensions sector ∧
        framework.quarterBPSChargeSector sector ∧
          framework.extremalBlackHoleSolution sector ∧
            framework.constantNearHorizonDilaton sector

def NearHorizonCalculation (sector : ChargeSector) : Prop :=
  framework.MacroscopicBlackHoleSetup sector →
    framework.nearHorizonModuliFixedByCharges sector

def HorizonAreaCalculation (sector : ChargeSector) : Prop :=
  framework.MacroscopicBlackHoleSetup sector →
    framework.horizonArea sector = horizonAreaFormula sector

def BekensteinHawkingCalculation (sector : ChargeSector) : Prop :=
  framework.MacroscopicBlackHoleSetup sector →
    framework.horizonArea sector = horizonAreaFormula sector →
      framework.blackHoleEntropy sector =
        macroscopicEntropyFormula sector

def MacroscopicEntropyRouteApplicableAt
    (sector : ChargeSector) : Prop :=
  framework.MacroscopicBlackHoleSetup sector ∧
    framework.NearHorizonCalculation sector ∧
      framework.HorizonAreaCalculation sector ∧
        framework.BekensteinHawkingCalculation sector ∧
          sector.LargeChargeRegime ∧
            framework.semiclassicalBlackHoleReliable sector

def EstablishedMacroscopicEntropyAt (sector : ChargeSector) : Prop :=
  framework.MacroscopicEntropyRouteApplicableAt sector ∧
    framework.nearHorizonModuliFixedByCharges sector ∧
      framework.horizonArea sector = horizonAreaFormula sector ∧
        framework.blackHoleEntropy sector =
          macroscopicEntropyFormula sector

theorem macroscopic_inputs_establish_black_hole_entropy
    {sector : ChargeSector}
    (route : framework.MacroscopicEntropyRouteApplicableAt sector) :
    framework.EstablishedMacroscopicEntropyAt sector := by
  have nearHorizon := route.2.1 route.1
  have area := route.2.2.1 route.1
  have entropy := route.2.2.2.1 route.1 area
  exact ⟨route, nearHorizon, area, entropy⟩

def DbraneBPSSetup (sector : ChargeSector) : Prop :=
  sector.BothChargesNonzero ∧
    framework.typeIICompactificationOnK3TimesCircle sector ∧
      framework.quarterBPSChargeSector sector ∧
        framework.wrappedD1D3D5Configuration sector ∧
          framework.worldvolumeBPSStatesCorrespondToSpacetimeBPSStates
            sector ∧
            framework.rightMoversInGroundState sector ∧
              framework.leftMoversCarryMomentum sector

def SelectedSymmetricProductCountingInput (sector : ChargeSector) : Prop :=
  framework.symmetricProductSigmaModelDescription sector ∧
    framework.symmetricProductIdentificationVerifiedInSelectedCases sector ∧
      framework.selectedSymmetricProductDimensionGrowthSufficesForCounting
        sector

def GeneralSymmetricProductConjecture (sector : ChargeSector) : Prop :=
  framework.symmetricProductIdentificationConjecturedGenerally sector

def MicroscopicDataCalculation (sector : ChargeSector) : Prop :=
  framework.DbraneBPSSetup sector →
    framework.SelectedSymmetricProductCountingInput sector →
      framework.momentumEqualsAxionCharge sector →
        framework.worldvolumeCentralCharge sector =
            cardyCentralCharge sector ∧
          framework.leftMovingLevel sector = sector.axionCharge

/-- Original v1 p. 7, equations for Cardy's asymptotic degeneracy and the
substitution c = 6(Q_F^2/2+1), n = Q_H. The last equality is the
paper's selected charge-sector simplification, kept separate from the
weighted elliptic-genus interpretation that follows. -/
def CardyAsymptoticFormulaAt (sector : ChargeSector) : Prop :=
  framework.statisticalEntropyRepresentsLogDegeneracy sector ∧
    framework.statisticalEntropy sector =
      cardyLogDegeneracyFormula
        (framework.leftMovingLevel sector)
          (framework.worldvolumeCentralCharge sector) ∧
      framework.worldvolumeCentralCharge sector =
        cardyCentralCharge sector ∧
        framework.leftMovingLevel sector = sector.axionCharge ∧
          framework.statisticalEntropy sector =
            microscopicEntropyFormula sector

def CardyGrowthCalculation (sector : ChargeSector) : Prop :=
  framework.DbraneBPSSetup sector →
    framework.SelectedSymmetricProductCountingInput sector →
      framework.worldvolumeCentralCharge sector =
          cardyCentralCharge sector →
        framework.leftMovingLevel sector = sector.axionCharge →
          framework.cardyAsymptoticsApplicable sector →
            framework.CardyAsymptoticFormulaAt sector

def EllipticGenusCalculation (sector : ChargeSector) : Prop :=
  framework.DbraneBPSSetup sector →
    framework.ellipticGenusIsWeightedBPSCount sector →
      framework.ellipticGenusModuliIndependent sector →
        framework.statisticalEntropy sector =
            microscopicEntropyFormula sector →
          framework.indexedGrowthAt .weakDbrane sector =
            microscopicEntropyFormula sector

def MicroscopicIndexRouteApplicableAt
    (sector : ChargeSector) : Prop :=
  framework.DbraneBPSSetup sector ∧
    framework.SelectedSymmetricProductCountingInput sector ∧
      framework.momentumEqualsAxionCharge sector ∧
        framework.ellipticGenusIsWeightedBPSCount sector ∧
          framework.ellipticGenusModuliIndependent sector ∧
            framework.weightedAndUnweightedCountsHaveSameLeadingGrowth
              sector ∧
              framework.cardyAsymptoticsApplicable sector ∧
                framework.weakDbraneDescriptionReliable sector ∧
                  framework.MicroscopicDataCalculation sector ∧
                    framework.CardyGrowthCalculation sector ∧
                      framework.EllipticGenusCalculation sector

def EstablishedMicroscopicIndexGrowthAt
    (sector : ChargeSector) : Prop :=
  framework.MicroscopicIndexRouteApplicableAt sector ∧
    framework.worldvolumeCentralCharge sector =
        cardyCentralCharge sector ∧
      framework.leftMovingLevel sector = sector.axionCharge ∧
        framework.statisticalEntropy sector =
            microscopicEntropyFormula sector ∧
          framework.indexedGrowthAt .weakDbrane sector =
            microscopicEntropyFormula sector

theorem microscopic_inputs_establish_indexed_bps_growth
    {sector : ChargeSector}
    (route : framework.MicroscopicIndexRouteApplicableAt sector) :
    framework.EstablishedMicroscopicIndexGrowthAt sector := by
  have data :=
    route.2.2.2.2.2.2.2.2.1 route.1 route.2.1 route.2.2.1
  have cardyFormula :=
    route.2.2.2.2.2.2.2.2.2.1
      route.1 route.2.1 data.1 data.2 route.2.2.2.2.2.2.1
  have entropy := cardyFormula.2.2.2.2
  have indexed :=
    route.2.2.2.2.2.2.2.2.2.2
      route.1 route.2.2.2.1 route.2.2.2.2.1 entropy
  exact ⟨route, data.1, data.2, entropy, indexed⟩

theorem microscopic_growth_retains_selected_case_counting_input
    {sector : ChargeSector}
    (growth : framework.EstablishedMicroscopicIndexGrowthAt sector) :
    framework.SelectedSymmetricProductCountingInput sector :=
  growth.1.2.1

/-- The established microscopic route retains the actual Cardy
log-degeneracy formula and charge substitution, not only the final named
indexed-growth value. -/
theorem microscopic_growth_retains_cardy_asymptotic_formula
    {sector : ChargeSector}
    (growth : framework.EstablishedMicroscopicIndexGrowthAt sector) :
    framework.CardyAsymptoticFormulaAt sector := by
  rcases growth with ⟨route, _central, _level, _entropy, _indexed⟩
  have data :=
    route.2.2.2.2.2.2.2.2.1 route.1 route.2.1 route.2.2.1
  exact
    route.2.2.2.2.2.2.2.2.2.1
      route.1 route.2.1 data.1 data.2 route.2.2.2.2.2.2.1

def protectedIndexContext (sector : ChargeSector) :
    ProtectedIndexTransportContext
      Description ChargeSector CouplingRegime IndexedObservable Real where
  selectedSourceDescription := .dbraneBoundState
  selectedTargetDescription := .extremalBlackHole
  selectedSystem := sector
  selectedSourceRegime := .weakDbrane
  selectedTargetRegime := .strongBlackHole
  selectedObservable := .ellipticGenusGrowth
  selectedValue := microscopicEntropyFormula sector
  validity :=
    { validAt := fun description regime =>
        (description = .dbraneBoundState ∧ regime = .weakDbrane) ∨
          (description = .extremalBlackHole ∧
            regime = .strongBlackHole) }
  prediction :=
    { observableIn := fun observable regime =>
        observable = .ellipticGenusGrowth ∧
          (regime = .weakDbrane ∨ regime = .strongBlackHole)
      predicts := fun regime observable value =>
        observable = .ellipticGenusGrowth ∧
          framework.indexedGrowthAt regime sector = value
      admissiblyConnected := fun source target =>
        source = .weakDbrane ∧ target = .strongBlackHole ∧
          framework.weakToStrongCouplingConnection sector
      protectedAlong := fun observable source target =>
        observable = .ellipticGenusGrowth ∧
          source = .weakDbrane ∧ target = .strongBlackHole ∧
            framework.ellipticGenusProtectedAcrossConnection sector ∧
              framework.indexedGrowthAt source sector =
                framework.indexedGrowthAt target sector }
  describes := fun description selectedSector regime =>
    selectedSector = sector ∧
      ((description = .dbraneBoundState ∧ regime = .weakDbrane ∧
          framework.DbraneBPSSetup selectedSector ∧
            framework.weakDbraneDescriptionReliable selectedSector) ∨
        (description = .extremalBlackHole ∧
          regime = .strongBlackHole ∧
            selectedSector.LargeChargeRegime ∧
            framework.semiclassicalBlackHoleReliable selectedSector))
  sourceCalculable := fun description selectedSector regime =>
    selectedSector = sector ∧ description = .dbraneBoundState ∧
      regime = .weakDbrane ∧
        framework.DbraneBPSSetup selectedSector ∧
          framework.weakDbraneDescriptionReliable selectedSector
  selectedTarget := fun description selectedSector regime =>
    selectedSector = sector ∧ description = .extremalBlackHole ∧
      regime = .strongBlackHole ∧
        selectedSector.LargeChargeRegime ∧
          framework.semiclassicalBlackHoleReliable selectedSector
  indexedObservableFor := fun selectedSector observable =>
    selectedSector = sector ∧ observable = .ellipticGenusGrowth

def protectedIndexModel (sector : ChargeSector) :
    ProtectedIndexCalculationModel
      Description ChargeSector CouplingRegime IndexedObservable Real :=
  (framework.protectedIndexContext sector).modelAt
    .dbraneBoundState .extremalBlackHole sector
      .weakDbrane .strongBlackHole .ellipticGenusGrowth
        (microscopicEntropyFormula sector)

theorem protected_index_model_retains_paper_semantics
    (sector : ChargeSector) :
    (framework.protectedIndexContext sector)
      |>.SelectedProtectedIndexSemanticsAt
        (framework.protectedIndexModel sector) :=
  rfl

theorem paper_inputs_realize_selected_protected_index_setup
    {sector : ChargeSector}
    (dbraneSetup : framework.DbraneBPSSetup sector)
    (weakReliability : framework.weakDbraneDescriptionReliable sector)
    (macroscopicReliability :
      sector.LargeChargeRegime ∧
        framework.semiclassicalBlackHoleReliable sector) :
    (framework.protectedIndexContext sector)
      |>.SelectedSetupAt (framework.protectedIndexModel sector) := by
  apply
    (framework.protectedIndexContext sector)
      |>.selected_semantics_and_setup_make_selected_setup_at
  · exact framework.protected_index_model_retains_paper_semantics sector
  · exact
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩,
        ⟨rfl, Or.inl ⟨rfl, rfl, dbraneSetup, weakReliability⟩⟩,
        ⟨rfl, Or.inr
          ⟨rfl, rfl, macroscopicReliability.1,
            macroscopicReliability.2⟩⟩,
        ⟨rfl, rfl, rfl, dbraneSetup, weakReliability⟩,
        ⟨rfl, rfl, rfl, macroscopicReliability.1,
          macroscopicReliability.2⟩,
        ⟨rfl, rfl⟩, ⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr rfl⟩⟩

theorem elliptic_genus_equality_realizes_protected_prediction_bridge
    (sector : ChargeSector) :
    (framework.protectedIndexContext sector)
      |>.prediction.ProtectedTransferBridge := by
  intro source target observable value _connected protectionProof prediction
  exact
    ⟨prediction.1,
      (protectionProof.2.2.2.2).symm.trans prediction.2⟩

theorem elliptic_genus_equality_realizes_transfer_calculation
    (sector : ChargeSector) :
    (framework.protectedIndexContext sector).TransferCalculation := by
  intro sourceCalculation connection
  exact
    framework.elliptic_genus_equality_realizes_protected_prediction_bridge
      sector .weakDbrane .strongBlackHole .ellipticGenusGrowth
        (microscopicEntropyFormula sector) connection.1 connection.2
          sourceCalculation.2

theorem paper_inputs_make_shared_protected_index_route_applicable
    {sector : ChargeSector}
    (microscopic :
      framework.EstablishedMicroscopicIndexGrowthAt sector)
    (macroscopicReliability :
      sector.LargeChargeRegime ∧
        framework.semiclassicalBlackHoleReliable sector)
    (connection :
      framework.weakToStrongCouplingConnection sector)
    (protection :
      framework.ellipticGenusProtectedAcrossConnection sector)
    (growthEquality :
      framework.indexedGrowthAt .weakDbrane sector =
        framework.indexedGrowthAt .strongBlackHole sector) :
    (framework.protectedIndexContext sector)
      |>.ProtectedIndexRouteApplicableAt
        (framework.protectedIndexModel sector) := by
  exact
    ⟨framework.paper_inputs_realize_selected_protected_index_setup
        microscopic.1.1 microscopic.1.2.2.2.2.2.2.2.1
          macroscopicReliability,
      ⟨⟨rfl, Or.inl rfl⟩, ⟨rfl, microscopic.2.2.2.2⟩⟩,
      ⟨⟨rfl, rfl, connection⟩,
        ⟨rfl, rfl, rfl, protection, growthEquality⟩⟩,
      framework.elliptic_genus_equality_realizes_transfer_calculation
        sector⟩

/-!
Original v1 pp. 6-7 use right-moving BPS ground states, the symmetric-product
sigma-model data, Cardy growth, and the weighted elliptic genus at weak
coupling. The elliptic genus is moduli independent even though the actual
unweighted BPS degeneracy may vary; only their leading growth is identified.
The weak D-brane and strong black-hole descriptions need not overlap
perturbatively, so a separate protected weak/strong connection transports the
indexed growth. This raw relation contains neither the shared route nor the
black-hole entropy comparison.
-/
def stromingerVafaProtectedIndexTransportDerivationObtains
    (framework : Framework) (sector : ChargeSector) :
    StromingerVafaProtectedIndexTransportDerivation -> Prop
  | .weightedEllipticGenusCardyGrowthAndProtectedWeakStrongTransport =>
      framework.MicroscopicIndexRouteApplicableAt sector ∧
        framework.actualBPSDegeneracyMayDependOnModuli sector ∧
          framework.weakToStrongCouplingConnection sector ∧
            framework.ellipticGenusProtectedAcrossConnection sector ∧
              framework.weakAndStrongPerturbativeDescriptionsDoNotOverlap
                  sector ∧
                sector.LargeChargeRegime ∧
                  framework.semiclassicalBlackHoleReliable sector ∧
                    framework.indexedGrowthAt .weakDbrane sector =
                      framework.indexedGrowthAt .strongBlackHole sector

/--
The raw source contracts calculate the weak-coupling indexed growth while
retaining the weighted/unweighted and moduli-dependence distinctions.
-/
theorem
    strominger_vafa_source_derivation_exposes_weighted_moduli_independent_weak_growth
    (framework : Framework) (sector : ChargeSector)
    (source : framework.stromingerVafaProtectedIndexTransportDerivationObtains
      sector
        .weightedEllipticGenusCardyGrowthAndProtectedWeakStrongTransport) :
    framework.ellipticGenusIsWeightedBPSCount sector ∧
      framework.ellipticGenusModuliIndependent sector ∧
        framework.actualBPSDegeneracyMayDependOnModuli sector ∧
          framework.weightedAndUnweightedCountsHaveSameLeadingGrowth sector ∧
            framework.indexedGrowthAt .weakDbrane sector =
              microscopicEntropyFormula sector := by
  rcases source with
    ⟨route, actualMayVary, _connection, _protection, _nonoverlap,
      _largeCharge, _reliable, _growthEquality⟩
  have dataCalculation : framework.MicroscopicDataCalculation sector :=
    route.2.2.2.2.2.2.2.2.1
  have cardyCalculation : framework.CardyGrowthCalculation sector :=
    route.2.2.2.2.2.2.2.2.2.1
  have ellipticCalculation : framework.EllipticGenusCalculation sector :=
    route.2.2.2.2.2.2.2.2.2.2
  have data :=
    dataCalculation route.1 route.2.1 route.2.2.1
  have cardyFormula :=
    cardyCalculation
      route.1 route.2.1 data.1 data.2 route.2.2.2.2.2.2.1
  have entropy := cardyFormula.2.2.2.2
  have indexed :=
    ellipticCalculation
      route.1 route.2.2.2.1 route.2.2.2.2.1 entropy
  exact
    ⟨route.2.2.2.1, route.2.2.2.2.1, actualMayVary,
      route.2.2.2.2.2.1, indexed⟩

/--
The typed source preserves the distinction between the protected weighted
index and the potentially moduli-dependent unweighted count.
-/
theorem
    strominger_vafa_source_derivation_exposes_weighted_count_distinction
    (framework : Framework) (sector : ChargeSector)
    (source : framework.stromingerVafaProtectedIndexTransportDerivationObtains
      sector
        .weightedEllipticGenusCardyGrowthAndProtectedWeakStrongTransport) :
    framework.ellipticGenusIsWeightedBPSCount sector ∧
      framework.ellipticGenusModuliIndependent sector ∧
        framework.actualBPSDegeneracyMayDependOnModuli sector ∧
          framework.weightedAndUnweightedCountsHaveSameLeadingGrowth sector ∧
            framework.weakAndStrongPerturbativeDescriptionsDoNotOverlap
              sector := by
  have weakGrowth :=
    framework
      |>.strominger_vafa_source_derivation_exposes_weighted_moduli_independent_weak_growth
        sector source
  rcases source with
    ⟨_microscopicRoute, _actualMayVary, _connection, _protection,
      nonoverlap, _largeCharge, _reliable, _growthEquality⟩
  exact
    ⟨weakGrowth.1, weakGrowth.2.1, weakGrowth.2.2.1,
      weakGrowth.2.2.2.1, nonoverlap⟩

/-- The raw weighted-index source constructs the shared protected route. -/
theorem
    strominger_vafa_source_derivation_makes_shared_protected_index_route_applicable
    (framework : Framework) (sector : ChargeSector)
    (source : framework.stromingerVafaProtectedIndexTransportDerivationObtains
      sector
        .weightedEllipticGenusCardyGrowthAndProtectedWeakStrongTransport) :
    (framework.protectedIndexContext sector)
      |>.ProtectedIndexRouteApplicableAt
        (framework.protectedIndexModel sector) := by
  have weakGrowth :=
    framework
      |>.strominger_vafa_source_derivation_exposes_weighted_moduli_independent_weak_growth
        sector source
  rcases source with
    ⟨microscopicRoute, _actualMayVary, connection, protection,
      _nonoverlap, largeCharge, reliability, growthEquality⟩
  exact
    ⟨framework.paper_inputs_realize_selected_protected_index_setup
        microscopicRoute.1 microscopicRoute.2.2.2.2.2.2.2.1
          ⟨largeCharge, reliability⟩,
      ⟨⟨rfl, Or.inl rfl⟩, ⟨rfl, weakGrowth.2.2.2.2⟩⟩,
      ⟨⟨rfl, rfl, connection⟩,
        ⟨rfl, rfl, rfl, protection, growthEquality⟩⟩,
      framework.elliptic_genus_equality_realizes_transfer_calculation
        sector⟩

/--
The weighted elliptic-genus/Cardy calculation and protected weak/strong
connection source-sensitively explain the strong-coupling indexed growth.
-/
theorem
    strominger_vafa_source_derivation_realizes_source_structural_protected_index_explanation
    (framework : Framework) (sector : ChargeSector)
    (source : framework.stromingerVafaProtectedIndexTransportDerivationObtains
      sector
        .weightedEllipticGenusCardyGrowthAndProtectedWeakStrongTransport) :
    (framework.protectedIndexContext sector)
      |>.DirectSourceStructuralProtectedIndexTransportExplanationAt
        (framework.protectedIndexModel sector)
        .weightedEllipticGenusCardyGrowthAndProtectedWeakStrongTransport
        (framework.stromingerVafaProtectedIndexTransportDerivationObtains
          sector) :=
  framework.protectedIndexContext sector
    |>.source_derivation_and_applicable_route_realize_source_structural_protected_index_transport_explanation
      .weightedEllipticGenusCardyGrowthAndProtectedWeakStrongTransport
      (framework.stromingerVafaProtectedIndexTransportDerivationObtains sector)
      source
      (framework
        |>.strominger_vafa_source_derivation_makes_shared_protected_index_route_applicable
          sector source)

/--
The weak D-brane indexed-growth calculation and protected weak/strong
connection structurally explain the selected strong-description indexed
growth. This does not identify the weighted elliptic genus with the
moduli-dependent unweighted BPS count or with black-hole entropy.
-/
theorem paper_inputs_realize_structural_protected_index_explanation
    {sector : ChargeSector}
    (microscopic :
      framework.EstablishedMicroscopicIndexGrowthAt sector)
    (macroscopicReliability :
      sector.LargeChargeRegime ∧
        framework.semiclassicalBlackHoleReliable sector)
    (connection :
      framework.weakToStrongCouplingConnection sector)
    (protection :
      framework.ellipticGenusProtectedAcrossConnection sector)
    (growthEquality :
      framework.indexedGrowthAt .weakDbrane sector =
        framework.indexedGrowthAt .strongBlackHole sector) :
    (framework.protectedIndexContext sector)
      |>.DirectStructuralProtectedIndexTransportExplanationAt
        (framework.protectedIndexModel sector) :=
  framework.protectedIndexContext sector
    |>.applicable_route_realizes_structural_protected_index_transport_explanation
      (framework.paper_inputs_make_shared_protected_index_route_applicable
        microscopic macroscopicReliability connection protection
          growthEquality)

theorem paper_inputs_realize_shared_protected_index_transport
    {sector : ChargeSector}
    (microscopic :
      framework.EstablishedMicroscopicIndexGrowthAt sector)
    (macroscopicReliability :
      sector.LargeChargeRegime ∧
        framework.semiclassicalBlackHoleReliable sector)
    (connection :
      framework.weakToStrongCouplingConnection sector)
    (protection :
      framework.ellipticGenusProtectedAcrossConnection sector)
    (growthEquality :
      framework.indexedGrowthAt .weakDbrane sector =
        framework.indexedGrowthAt .strongBlackHole sector) :
    (framework.protectedIndexContext sector)
      |>.EstablishedProtectedIndexPredictionAt
        (framework.protectedIndexModel sector) :=
  (framework.protectedIndexContext sector
    |>.applicable_route_establishes_protected_target_prediction)
      (framework.paper_inputs_make_shared_protected_index_route_applicable
        microscopic macroscopicReliability connection protection growthEquality)

/--
The original v1 pp. 6-7 treats elliptic-genus growth as a protected weighted
quantity that can be calculated in the reliable weak D-brane description and
used for the strong black-hole comparison. The actual BPS count may vary with
moduli, so this adapter transports only the explicitly assumed indexed-growth
equality and records the direct target conclusion after that paper-local
weak/strong route has been consumed.
-/
theorem
    paper_inputs_exhibit_nonvacuous_shared_protected_index_transport
    {sector : ChargeSector}
    (microscopic :
      framework.EstablishedMicroscopicIndexGrowthAt sector)
    (macroscopicReliability :
      sector.LargeChargeRegime ∧
        framework.semiclassicalBlackHoleReliable sector)
    (connection :
      framework.weakToStrongCouplingConnection sector)
    (protection :
      framework.ellipticGenusProtectedAcrossConnection sector)
    (growthEquality :
      framework.indexedGrowthAt .weakDbrane sector =
        framework.indexedGrowthAt .strongBlackHole sector) :
    framework.protectedIndexModel sector
      |>.NonvacuousProtectedIndexTransportAt := by
  exact
    framework.protectedIndexContext sector
      |>.established_transport_exhibits_nonvacuous_protected_index_transport
        (framework.paper_inputs_realize_shared_protected_index_transport
          microscopic macroscopicReliability connection protection
            growthEquality)

def protectedIndexInterpretation (sector : ChargeSector) :
    ProtectedIndexInterpretation
      Theory World Description ChargeSector CouplingRegime
        IndexedObservable Real where
  theoryUsesProtectedIndexModel := fun theory model =>
    theory = .typeIIOnK3TimesCircle ∧
      model = framework.protectedIndexModel sector
  protectedIndexModelRepresentsWorld := fun model world =>
    world = .selectedChargeSector ∧
      model = framework.protectedIndexModel sector
  theoryClaim := fun _theory model claim =>
    (framework.protectedIndexContext sector)
      |>.ProtectedIndexClaimHoldsAt model claim
  physicalClaim := fun _world model claim =>
    (framework.protectedIndexContext sector)
      |>.ProtectedIndexClaimHoldsAt model claim

theorem protected_index_model_inputs_establish_theory_model_grounding
    (sector : ChargeSector)
    (dbraneSetup : framework.DbraneBPSSetup sector)
    (weakReliability : framework.weakDbraneDescriptionReliable sector)
    (macroscopicReliability :
      sector.LargeChargeRegime ∧
        framework.semiclassicalBlackHoleReliable sector) :
    (framework.protectedIndexContext sector)
      |>.TheoryModelGroundingAt
        (framework.protectedIndexInterpretation sector)
        .typeIIOnK3TimesCircle .selectedChargeSector
        (framework.protectedIndexModel sector) := by
  apply
    (framework.protectedIndexContext sector)
      |>.theory_model_inputs_establish_grounding
        (framework.protectedIndexInterpretation sector)
  · exact
      framework.paper_inputs_realize_selected_protected_index_setup
        dbraneSetup weakReliability macroscopicReliability
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem paper_inputs_establish_grounded_shared_protected_transport
    {sector : ChargeSector}
    (microscopic :
      framework.EstablishedMicroscopicIndexGrowthAt sector)
    (macroscopicReliability :
      sector.LargeChargeRegime ∧
        framework.semiclassicalBlackHoleReliable sector)
    (connection :
      framework.weakToStrongCouplingConnection sector)
    (protection :
      framework.ellipticGenusProtectedAcrossConnection sector)
    (growthEquality :
      framework.indexedGrowthAt .weakDbrane sector =
        framework.indexedGrowthAt .strongBlackHole sector) :
    (framework.protectedIndexContext sector)
      |>.TheoryModelGroundedProtectedIndexPredictionAt
        (framework.protectedIndexInterpretation sector)
        .typeIIOnK3TimesCircle .selectedChargeSector
        (framework.protectedIndexModel sector) := by
  have established :=
    framework.paper_inputs_realize_shared_protected_index_transport
      microscopic macroscopicReliability connection protection growthEquality
  exact
    (framework.protectedIndexContext sector
      |>.established_transport_and_grounding_establish_grounded_transport)
      established
      (framework
        |>.protected_index_model_inputs_establish_theory_model_grounding
          sector microscopic.1.1 microscopic.1.2.2.2.2.2.2.2.1
            macroscopicReliability)

theorem grounded_protected_transport_transfers_every_shared_claim
    {sector : ChargeSector}
    (grounded :
      (framework.protectedIndexContext sector)
        |>.TheoryModelGroundedProtectedIndexPredictionAt
          (framework.protectedIndexInterpretation sector)
          .typeIIOnK3TimesCircle .selectedChargeSector
          (framework.protectedIndexModel sector)) :
    ∀ claim : ProtectedIndexClaim,
      (framework.protectedIndexContext sector
        |>.toTheoryModelContext
          (framework.protectedIndexInterpretation sector)
        |>.theoryEntails
          (ProtectedIndexTransportContext.protectedIndexTheoryAt
            Theory.typeIIOnK3TimesCircle
              (framework.protectedIndexModel sector))
          claim ()) ∧
        (framework.protectedIndexContext sector
          |>.toTheoryModelContext
            (framework.protectedIndexInterpretation sector)
          |>.trueIn
            (ProtectedIndexTransportContext.protectedIndexWorldAt
              World.selectedChargeSector
                (framework.protectedIndexModel sector))
            claim ()) :=
  framework.protectedIndexContext sector
    |>.grounded_transport_transfers_all_claims_to_theory_and_world grounded

def LeadingEntropyAgreementCalculation
    (sector : ChargeSector) : Prop :=
  sector.LargeChargeRegime →
    framework.blackHoleEntropy sector =
        macroscopicEntropyFormula sector →
      framework.indexedGrowthAt .strongBlackHole sector =
          microscopicEntropyFormula sector →
        framework.leadingLargeChargeAgreement sector
          (framework.blackHoleEntropy sector)
          (framework.indexedGrowthAt .strongBlackHole sector)

def EntropyMatchRouteApplicableAt
    (sector : ChargeSector) : Prop :=
  framework.EstablishedMacroscopicEntropyAt sector ∧
    framework.EstablishedMicroscopicIndexGrowthAt sector ∧
      ((framework.protectedIndexContext sector)
        |>.EstablishedProtectedIndexPredictionAt
          (framework.protectedIndexModel sector)) ∧
        framework.LeadingEntropyAgreementCalculation sector

def EstablishedMicroscopicOriginAt (sector : ChargeSector) : Prop :=
  framework.EntropyMatchRouteApplicableAt sector ∧
    framework.leadingLargeChargeAgreement sector
      (framework.blackHoleEntropy sector)
      (framework.indexedGrowthAt .strongBlackHole sector)

/--
Vary the actual electric-charge integer while retaining the selected axion
charge. The observable is the source's weighted BPS growth, not an arbitrary
quantity or a claim of finite-charge entropy equality.
-/
def toElectricChargeLargeParameterContext :
    LargeParameterContext
      Nat ChargeSector CouplingRegime IndexedObservable where
  family := fun electricChargeSquaredHalf =>
    { axionCharge := framework.selectedSector.axionCharge
      electricChargeSquaredHalf := electricChargeSquaredHalf }
  observableIn := fun observable regime =>
    observable = .ellipticGenusGrowth ∧
      regime = .strongBlackHole ∧
        framework.selectedSector.LargeChargeRegime ∧
          framework.weightedAndUnweightedCountsHaveSameLeadingGrowth
              framework.selectedSector ∧
            framework.cardyAsymptoticsApplicable framework.selectedSector

/-- The nonleading contribution is exactly the paper's symmetric-product `+1`. -/
def toElectricChargeAsymptoticContributionContext :
    AsymptoticContributionContext
      Nat ChargeSector CouplingRegime IndexedObservable
        ElectricChargeEntropyContribution where
  largeParameter := framework.toElectricChargeLargeParameterContext
  relevantAt := fun _contribution regime observable =>
    regime = .strongBlackHole ∧
      observable = .ellipticGenusGrowth ∧
        symmetricProductCopyNumber framework.selectedSector =
            framework.selectedSector.electricChargeSquaredHalf + 1 ∧
          framework.blackHoleEntropy framework.selectedSector =
              macroscopicEntropyFormula framework.selectedSector ∧
            framework.statisticalEntropy framework.selectedSector =
              microscopicEntropyFormula framework.selectedSector
  leadingAt := fun contribution _regime _observable =>
    contribution = .leadingElectricCharge
  suppressedAtLargeParameter := fun contribution regime observable =>
    contribution = .symmetricProductOffset ∧
      regime = .strongBlackHole ∧
        observable = .ellipticGenusGrowth ∧
          1 < framework.selectedSector.electricChargeSquaredHalf ∧
            framework.leadingLargeChargeAgreement framework.selectedSector
              (framework.blackHoleEntropy framework.selectedSector)
              (framework.indexedGrowthAt
                .strongBlackHole framework.selectedSector)

/-- The actual electric-charge family varies and its selected BPS sector is inhabited. -/
theorem electric_charge_family_realizes_nonvacuous_large_parameter_setup
    (origin : framework.EstablishedMicroscopicOriginAt framework.selectedSector) :
    framework.toElectricChargeLargeParameterContext
      |>.LargeParameterSetupAt .strongBlackHole
        (fun observable => observable = .ellipticGenusGrowth) := by
  have microscopic := origin.1.2.1
  refine ⟨⟨0, 1, ?_⟩, ?_⟩
  · intro equal
    have electricChargeEqual :=
      congrArg ChargeSector.electricChargeSquaredHalf equal
    exact Nat.zero_ne_one electricChargeEqual
  · exact
      ⟨.ellipticGenusGrowth, rfl, rfl, rfl,
        origin.1.1.1.2.2.2.2.1,
        microscopic.1.2.2.2.2.2.1,
        microscopic.1.2.2.2.2.2.2.1⟩

/-- The `+1` offset is a real nonleading contribution, not a vacuous suppression law. -/
theorem symmetric_product_offset_realizes_nonleading_entropy_contribution
    (origin : framework.EstablishedMicroscopicOriginAt framework.selectedSector) :
    framework.toElectricChargeAsymptoticContributionContext
      |>.HasRelevantNonleadingContributionAt .strongBlackHole
        (fun observable => observable = .ellipticGenusGrowth) := by
  refine
    ⟨.symmetricProductOffset, .ellipticGenusGrowth, rfl, ?_, ?_, ?_⟩
  · exact
      ⟨rfl, rfl, origin.1.1.1.2.2.2.2.1,
        origin.1.2.1.1.2.2.2.2.2.1,
        origin.1.2.1.1.2.2.2.2.2.2.1⟩
  · exact
      ⟨rfl, rfl, rfl, origin.1.1.2.2.2,
        origin.1.2.1.2.2.2.1⟩
  · exact ElectricChargeEntropyContribution.noConfusion

/--
Leading large-charge agreement suppresses the actual unit offset but does not
turn the microscopic formula into an exact finite-charge equality.
-/
theorem leading_entropy_match_realizes_shared_large_charge_organization
    (origin : framework.EstablishedMicroscopicOriginAt framework.selectedSector) :
    framework.toElectricChargeAsymptoticContributionContext
      |>.AsymptoticallyOrganizedAt .strongBlackHole
        (fun observable => observable = .ellipticGenusGrowth) := by
  apply
    setup_witness_and_suppression_establish_asymptotic_organization
      framework.toElectricChargeAsymptoticContributionContext
        .strongBlackHole
          (fun observable => observable = .ellipticGenusGrowth)
  · exact
      framework.electric_charge_family_realizes_nonvacuous_large_parameter_setup
        origin
  · exact
      framework.symmetric_product_offset_realizes_nonleading_entropy_contribution
        origin
  · intro contribution observable _selected observableIn _relevant notLeading
    cases contribution with
    | leadingElectricCharge => exact False.elim (notLeading rfl)
    | symmetricProductOffset =>
      exact ⟨rfl, rfl, observableIn.1, observableIn.2.2.1.2, origin.2⟩

theorem protected_index_and_black_hole_calculations_establish_leading_match
    {sector : ChargeSector}
    (route : framework.EntropyMatchRouteApplicableAt sector) :
    framework.EstablishedMicroscopicOriginAt sector := by
  have targetGrowth :=
    (framework.protectedIndexContext sector)
      |>.established_transport_exposes_target_prediction route.2.2.1
  exact
    ⟨route,
      route.2.2.2 route.1.1.2.2.2.2.1 route.1.2.2.2
        targetGrowth.2⟩

def ScopeQualificationsAt (sector : ChargeSector) : Prop :=
  framework.GeneralSymmetricProductConjecture sector ∧
    framework.actualBPSDegeneracyMayDependOnModuli sector ∧
      framework.ellipticGenusModuliIndependent sector ∧
        framework.weightedAndUnweightedCountsHaveSameLeadingGrowth sector ∧
          framework.weakAndStrongPerturbativeDescriptionsDoNotOverlap sector ∧
            framework.finiteChargeExactEqualityNotClaimed sector ∧
              framework.informationPuzzleResolutionOpen sector ∧
                framework.otherCompactificationCountsOpen sector

theorem complete_argument_retains_scope_qualifications
    {sector : ChargeSector}
    (origin : framework.EstablishedMicroscopicOriginAt sector)
    (scope : framework.ScopeQualificationsAt sector) :
    framework.EstablishedMicroscopicOriginAt sector ∧
      framework.ScopeQualificationsAt sector :=
  ⟨origin, scope⟩

theorem scoped_conclusion_retains_general_symmetric_product_conjecture
    {sector : ChargeSector}
    (complete :
      framework.EstablishedMicroscopicOriginAt sector ∧
        framework.ScopeQualificationsAt sector) :
    framework.GeneralSymmetricProductConjecture sector :=
  complete.2.1

/--
The source-native input boundary for comparing the extremal black-hole and
D-brane descriptions. Both descriptions are physically available in the
selected nonzero-charge sector before either entropy, protected transport,
or large-charge agreement is calculated.
-/
def SelectedExtremalBlackHoleMicrostateEntropySetup
    (sector : ChargeSector) : Prop :=
  framework.MacroscopicBlackHoleSetup sector ∧
    framework.DbraneBPSSetup sector

def microstateEntropyContext (sector : ChargeSector) :
    BlackHoleMicrostateEntropyContext
      Description Description ChargeSector Real CouplingRegime where
  selectedMacroscopicDescription := .extremalBlackHole
  selectedMicroscopicDescription := .dbraneBoundState
  selectedSector := sector
  selectedMacroscopicRegime := .strongBlackHole
  selectedMicroscopicRegime := .weakDbrane
  selectedMacroscopicEntropy := macroscopicEntropyFormula sector
  selectedMicroscopicEntropy := microscopicEntropyFormula sector
  macroscopicValidity :=
    { validAt := fun description regime =>
        description = .extremalBlackHole ∧
          regime = .strongBlackHole ∧
            framework.MacroscopicBlackHoleSetup sector }
  microscopicValidity :=
    { validAt := fun description regime =>
        description = .dbraneBoundState ∧
          regime = .weakDbrane ∧
            framework.DbraneBPSSetup sector }
  macroscopicDescriptionRepresentsSector := fun description selected regime =>
    description = .extremalBlackHole ∧
      regime = .strongBlackHole ∧
        selected = sector ∧ sector.BothChargesNonzero
  microscopicDescriptionRepresentsSector := fun description selected regime =>
    description = .dbraneBoundState ∧
      regime = .weakDbrane ∧
        selected = sector ∧ sector.BothChargesNonzero
  descriptionsRepresentSameConservedSector :=
    fun macroscopicDescription microscopicDescription selected =>
    macroscopicDescription = .extremalBlackHole ∧
      microscopicDescription = .dbraneBoundState ∧
        selected = sector
  macroscopicEntropyCalculated := fun description selected regime value =>
    description = .extremalBlackHole ∧
      selected = sector ∧
        regime = .strongBlackHole ∧
          framework.blackHoleEntropy selected = value
  microscopicEntropyCalculated := fun description selected regime value =>
    description = .dbraneBoundState ∧
      selected = sector ∧
        regime = .weakDbrane ∧
          framework.indexedGrowthAt .weakDbrane selected = value
  comparisonControlled :=
    fun macroscopicDescription microscopicDescription selected
        macroscopicRegime microscopicRegime =>
    macroscopicDescription = .extremalBlackHole ∧
      microscopicDescription = .dbraneBoundState ∧
        selected = sector ∧
          macroscopicRegime = .strongBlackHole ∧
            microscopicRegime = .weakDbrane ∧
              ((framework.protectedIndexContext sector)
                |>.EstablishedProtectedIndexPredictionAt
                  (framework.protectedIndexModel sector))
  entropyAgreementCalculated := fun selected macroEntropy microEntropy =>
    selected = sector ∧
      framework.leadingLargeChargeAgreement selected macroEntropy
        (framework.indexedGrowthAt .strongBlackHole selected) ∧
      microEntropy =
        framework.indexedGrowthAt .strongBlackHole selected

def sharedMicrostateEntropyModel
    (sector : ChargeSector) :
    BlackHoleMicrostateEntropyModel
      Description Description ChargeSector Real CouplingRegime :=
  (framework.microstateEntropyContext sector).selectedModel

theorem microstate_entropy_model_retains_paper_semantics
    (sector : ChargeSector) :
    (framework.microstateEntropyContext sector)
      |>.SelectedBlackHoleMicrostateEntropySemanticsAt
        (framework.sharedMicrostateEntropyModel sector) :=
  rfl

theorem paper_setup_makes_shared_selected_entropy_comparison_setup
    {sector : ChargeSector}
    (setup : framework.SelectedExtremalBlackHoleMicrostateEntropySetup sector) :
    (framework.microstateEntropyContext sector)
      |>.SelectedEntropyComparisonSetupAt
        (framework.sharedMicrostateEntropyModel sector) := by
  rcases setup with ⟨macroscopicSetup, microscopicSetup⟩
  exact
    ⟨framework.microstate_entropy_model_retains_paper_semantics sector,
      ⟨⟨rfl, rfl, macroscopicSetup⟩,
        ⟨rfl, rfl, microscopicSetup⟩,
        ⟨rfl, rfl, rfl, macroscopicSetup.1⟩,
        ⟨rfl, rfl, rfl, microscopicSetup.1⟩,
        ⟨rfl, rfl, rfl⟩⟩⟩

theorem established_shared_match_exposes_selected_source_setup
    {sector : ChargeSector}
    (established :
      (framework.microstateEntropyContext sector)
        |>.EstablishedBlackHoleMicrostateEntropyMatchAt
          (framework.sharedMicrostateEntropyModel sector)) :
    framework.SelectedExtremalBlackHoleMicrostateEntropySetup sector := by
  have setup :=
    (framework.microstateEntropyContext sector)
      |>.established_match_exposes_setup established
  exact ⟨setup.1.2.2, setup.2.1.2.2⟩

/-!
The source relation retains the black-hole area route, the selected
symmetric-product BPS count, protected index transport, and the leading
large-charge comparison calculation. It contains no established entropy,
transport result, microscopic-origin result, or shared entropy match.
-/
def stromingerVafaMicrostateEntropyDerivationObtains
    (sector : ChargeSector) :
    StromingerVafaMicrostateEntropyDerivation -> Prop
  | .bpsBoundStateIndexGrowthAndProtectedLargeChargeComparison =>
      framework.MacroscopicEntropyRouteApplicableAt sector ∧
        framework.MicroscopicIndexRouteApplicableAt sector ∧
          framework.weakToStrongCouplingConnection sector ∧
            framework.ellipticGenusProtectedAcrossConnection sector ∧
              framework.indexedGrowthAt .weakDbrane sector =
                framework.indexedGrowthAt .strongBlackHole sector ∧
                framework.LeadingEntropyAgreementCalculation sector

theorem paper_inputs_make_shared_microstate_entropy_route_applicable
    {sector : ChargeSector}
    (macroscopic :
      framework.EstablishedMacroscopicEntropyAt sector)
    (microscopic :
      framework.EstablishedMicroscopicIndexGrowthAt sector)
    (transport :
      (framework.protectedIndexContext sector)
        |>.EstablishedProtectedIndexPredictionAt
          (framework.protectedIndexModel sector))
    (growthEquality :
      framework.indexedGrowthAt .weakDbrane sector =
        framework.indexedGrowthAt .strongBlackHole sector)
    (origin : framework.EstablishedMicroscopicOriginAt sector) :
    (framework.microstateEntropyContext sector)
      |>.BlackHoleMicrostateEntropyRouteApplicableAt
        (framework.sharedMicrostateEntropyModel sector) := by
  have sourceSetup :
      framework.SelectedExtremalBlackHoleMicrostateEntropySetup sector :=
    ⟨macroscopic.1.1, microscopic.1.1⟩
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
    exact ⟨rfl, rfl, rfl, macroscopic.2.2.2⟩
  · intro _
    exact ⟨rfl, rfl, rfl, microscopic.2.2.2.2⟩
  · intro _ _ _
    exact ⟨rfl, rfl, rfl, rfl, rfl, transport⟩
  · intro _ _ _ _
    exact
      ⟨rfl, by simpa [macroscopic.2.2.2] using origin.2,
        microscopic.2.2.2.2.symm.trans growthEquality⟩

/--
The original v1 pp. 6-7 state-counting and protected large-charge comparison
directly realize entropy-level derivational reduction. This does not identify
the elliptic genus with the finite-charge degeneracy or reduce black-hole
dynamics to the D-brane description.
-/
theorem paper_inputs_realize_microstate_entropy_derivational_reduction
    {sector : ChargeSector}
    (macroscopic :
      framework.EstablishedMacroscopicEntropyAt sector)
    (microscopic :
      framework.EstablishedMicroscopicIndexGrowthAt sector)
    (transport :
      (framework.protectedIndexContext sector)
        |>.EstablishedProtectedIndexPredictionAt
          (framework.protectedIndexModel sector))
    (growthEquality :
      framework.indexedGrowthAt .weakDbrane sector =
        framework.indexedGrowthAt .strongBlackHole sector)
    (origin : framework.EstablishedMicroscopicOriginAt sector) :
    (framework.sharedMicrostateEntropyModel sector)
      |>.DirectMicrostateEntropyDerivationalReductionAt :=
  (framework.microstateEntropyContext sector)
    |>.applicable_route_realizes_microstate_entropy_derivational_reduction
      (framework.paper_inputs_make_shared_microstate_entropy_route_applicable
        macroscopic microscopic transport growthEquality origin)

/-!
The original v1 pp. 6-7 state-counting and protected large-charge comparison
also structurally explain the selected scoped entropy agreement directly from
the raw shared route, without consuming an established match or reduction.
-/
theorem paper_inputs_realize_structural_microstate_entropy_explanation
    {sector : ChargeSector}
    (macroscopic :
      framework.EstablishedMacroscopicEntropyAt sector)
    (microscopic :
      framework.EstablishedMicroscopicIndexGrowthAt sector)
    (transport :
      (framework.protectedIndexContext sector)
        |>.EstablishedProtectedIndexPredictionAt
          (framework.protectedIndexModel sector))
    (growthEquality :
      framework.indexedGrowthAt .weakDbrane sector =
        framework.indexedGrowthAt .strongBlackHole sector)
    (origin : framework.EstablishedMicroscopicOriginAt sector) :
    (framework.microstateEntropyContext sector)
      |>.DirectStructuralBlackHoleMicrostateEntropyExplanationAt
        (framework.sharedMicrostateEntropyModel sector) :=
  (framework.microstateEntropyContext sector)
    |>.applicable_route_realizes_structural_black_hole_microstate_entropy_explanation
      (framework.paper_inputs_make_shared_microstate_entropy_route_applicable
        macroscopic microscopic transport growthEquality origin)

/-!
Original v1 pp. 3-7: the horizon calculation, selected symmetric-product BPS
count, Cardy/elliptic-genus growth, protected weak/strong transport, and
leading large-charge comparison realize the source-sensitive reduction from
raw paper inputs.
-/
theorem
    paper_inputs_realize_source_microstate_entropy_derivational_reduction
    {sector : ChargeSector}
    (macroscopicRoute :
      framework.MacroscopicEntropyRouteApplicableAt sector)
    (microscopicRoute :
      framework.MicroscopicIndexRouteApplicableAt sector)
    (connection : framework.weakToStrongCouplingConnection sector)
    (protection : framework.ellipticGenusProtectedAcrossConnection sector)
    (growthEquality :
      framework.indexedGrowthAt .weakDbrane sector =
        framework.indexedGrowthAt .strongBlackHole sector)
    (agreementCalculation :
      framework.LeadingEntropyAgreementCalculation sector) :
    (framework.sharedMicrostateEntropyModel sector)
      |>.DirectSourceMicrostateEntropyDerivationalReductionAt
        .bpsBoundStateIndexGrowthAndProtectedLargeChargeComparison
        (framework.stromingerVafaMicrostateEntropyDerivationObtains sector) := by
  have macroscopic :=
    framework.macroscopic_inputs_establish_black_hole_entropy macroscopicRoute
  have microscopic :=
    framework.microscopic_inputs_establish_indexed_bps_growth microscopicRoute
  have macroscopicReliability :
      sector.LargeChargeRegime ∧
        framework.semiclassicalBlackHoleReliable sector :=
    ⟨macroscopicRoute.2.2.2.2.1, macroscopicRoute.2.2.2.2.2⟩
  have transport :=
    framework.paper_inputs_realize_shared_protected_index_transport
      microscopic macroscopicReliability connection protection growthEquality
  have origin :=
    framework.protected_index_and_black_hole_calculations_establish_leading_match
      ⟨macroscopic, microscopic, transport, agreementCalculation⟩
  have route :=
    framework.paper_inputs_make_shared_microstate_entropy_route_applicable
      macroscopic microscopic transport growthEquality origin
  exact
    (framework.microstateEntropyContext sector)
      |>.source_derivation_and_applicable_route_realize_source_microstate_entropy_derivational_reduction
        (framework.sharedMicrostateEntropyModel sector)
        .bpsBoundStateIndexGrowthAndProtectedLargeChargeComparison
        (framework.stromingerVafaMicrostateEntropyDerivationObtains sector)
        ⟨macroscopicRoute, microscopicRoute, connection, protection,
          growthEquality, agreementCalculation⟩
        route

/-!
Original v1 pp. 3-7: the same raw horizon, BPS-counting, protected-transport,
and leading-comparison inputs source-sensitively explain the scoped entropy
agreement while retaining the selected microscopic derivation.
-/
theorem
    paper_inputs_realize_source_structural_microstate_entropy_explanation
    {sector : ChargeSector}
    (macroscopicRoute :
      framework.MacroscopicEntropyRouteApplicableAt sector)
    (microscopicRoute :
      framework.MicroscopicIndexRouteApplicableAt sector)
    (connection : framework.weakToStrongCouplingConnection sector)
    (protection : framework.ellipticGenusProtectedAcrossConnection sector)
    (growthEquality :
      framework.indexedGrowthAt .weakDbrane sector =
        framework.indexedGrowthAt .strongBlackHole sector)
    (agreementCalculation :
      framework.LeadingEntropyAgreementCalculation sector) :
    (framework.microstateEntropyContext sector)
      |>.DirectSourceStructuralBlackHoleMicrostateEntropyExplanationAt
        (framework.sharedMicrostateEntropyModel sector)
        .bpsBoundStateIndexGrowthAndProtectedLargeChargeComparison
        (framework.stromingerVafaMicrostateEntropyDerivationObtains sector) := by
  have macroscopic :=
    framework.macroscopic_inputs_establish_black_hole_entropy macroscopicRoute
  have microscopic :=
    framework.microscopic_inputs_establish_indexed_bps_growth microscopicRoute
  have macroscopicReliability :
      sector.LargeChargeRegime ∧
        framework.semiclassicalBlackHoleReliable sector :=
    ⟨macroscopicRoute.2.2.2.2.1, macroscopicRoute.2.2.2.2.2⟩
  have transport :=
    framework.paper_inputs_realize_shared_protected_index_transport
      microscopic macroscopicReliability connection protection growthEquality
  have origin :=
    framework.protected_index_and_black_hole_calculations_establish_leading_match
      ⟨macroscopic, microscopic, transport, agreementCalculation⟩
  have route :=
    framework.paper_inputs_make_shared_microstate_entropy_route_applicable
      macroscopic microscopic transport growthEquality origin
  exact
    (framework.microstateEntropyContext sector)
      |>.source_derivation_and_applicable_route_realize_source_structural_black_hole_microstate_entropy_explanation
        (framework.sharedMicrostateEntropyModel sector)
        .bpsBoundStateIndexGrowthAndProtectedLargeChargeComparison
        (framework.stromingerVafaMicrostateEntropyDerivationObtains sector)
        ⟨macroscopicRoute, microscopicRoute, connection, protection,
          growthEquality, agreementCalculation⟩
        route

theorem paper_inputs_realize_shared_microstate_entropy_match
    {sector : ChargeSector}
    (macroscopic :
      framework.EstablishedMacroscopicEntropyAt sector)
    (microscopic :
      framework.EstablishedMicroscopicIndexGrowthAt sector)
    (transport :
      (framework.protectedIndexContext sector)
        |>.EstablishedProtectedIndexPredictionAt
          (framework.protectedIndexModel sector))
    (growthEquality :
      framework.indexedGrowthAt .weakDbrane sector =
        framework.indexedGrowthAt .strongBlackHole sector)
    (origin : framework.EstablishedMicroscopicOriginAt sector) :
    (framework.microstateEntropyContext sector)
      |>.EstablishedBlackHoleMicrostateEntropyMatchAt
        (framework.sharedMicrostateEntropyModel sector) :=
  (framework.microstateEntropyContext sector)
    |>.applicable_route_establishes_microstate_entropy_match
      (framework.paper_inputs_make_shared_microstate_entropy_route_applicable
        macroscopic microscopic transport growthEquality origin)

/-
Source: original v1 PDF pp. 6-7. The D-brane states carry the black-hole
charges, and their asymptotic entropy agrees at leading large charge.
-/
theorem paper_inputs_exhibit_nonvacuous_shared_microstate_entropy_match
    {sector : ChargeSector}
    (macroscopic :
      framework.EstablishedMacroscopicEntropyAt sector)
    (microscopic :
      framework.EstablishedMicroscopicIndexGrowthAt sector)
    (transport :
      (framework.protectedIndexContext sector)
        |>.EstablishedProtectedIndexPredictionAt
          (framework.protectedIndexModel sector))
    (growthEquality :
      framework.indexedGrowthAt .weakDbrane sector =
        framework.indexedGrowthAt .strongBlackHole sector)
    (origin : framework.EstablishedMicroscopicOriginAt sector) :
    (framework.sharedMicrostateEntropyModel sector)
      |>.NonvacuousBlackHoleMicrostateEntropyMatchAt := by
  exact
    (framework.microstateEntropyContext sector)
      |>.established_match_exhibits_nonvacuous_microstate_entropy_match
        (paper_inputs_realize_shared_microstate_entropy_match
          framework macroscopic microscopic transport growthEquality origin)

def microstateEntropyInterpretation (sector : ChargeSector) :
    BlackHoleMicrostateEntropyInterpretation
      Theory World Description Description ChargeSector Real CouplingRegime where
  theoryUsesEntropyModel := fun theory model =>
    theory = .typeIIOnK3TimesCircle ∧
      model = framework.sharedMicrostateEntropyModel sector
  entropyModelRepresentsWorld := fun model world =>
    world = .selectedChargeSector ∧
      model = framework.sharedMicrostateEntropyModel sector
  theoryClaim := fun _theory model claim =>
    (framework.microstateEntropyContext sector).ClaimHoldsAt model claim
  physicalClaim := fun _world model claim =>
    (framework.microstateEntropyContext sector).ClaimHoldsAt model claim

/--
The v1 abstract and Introduction select type II theory on `K3 × S1` and the
fixed two-charge sector before either entropy is calculated. The source-native
setup additionally retains the extremal black-hole and D-brane BPS inputs.
Together with model use, world representation, and conditional claim transfer,
it grounds the selected model without consuming the entropy-match outputs.
-/
theorem microstate_entropy_model_inputs_establish_grounding
    (sector : ChargeSector)
    (setup : framework.SelectedExtremalBlackHoleMicrostateEntropySetup sector) :
    (framework.microstateEntropyContext sector)
      |>.TheoryModelGroundingAt
        (framework.microstateEntropyInterpretation sector)
        .typeIIOnK3TimesCircle .selectedChargeSector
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
        .typeIIOnK3TimesCircle .selectedChargeSector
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
          .typeIIOnK3TimesCircle .selectedChargeSector
          (framework.sharedMicrostateEntropyModel sector)) :
    ∀ claim,
      ((framework.microstateEntropyContext sector
          |>.toTheoryModelContext
            (framework.microstateEntropyInterpretation sector))
          |>.theoryEntails
            (BlackHoleMicrostateEntropyContext.entropyTheoryAt
              Theory.typeIIOnK3TimesCircle
              (framework.sharedMicrostateEntropyModel sector))
            claim ()) ∧
        ((framework.microstateEntropyContext sector
          |>.toTheoryModelContext
            (framework.microstateEntropyInterpretation sector))
          |>.trueIn
            (BlackHoleMicrostateEntropyContext.entropyWorldAt
              World.selectedChargeSector
              (framework.sharedMicrostateEntropyModel sector))
            claim ()) :=
  (framework.microstateEntropyContext sector)
    |>.grounded_match_transfers_all_claims_to_theory_and_world grounded

namespace Countermodels

structure ReducedStromingerVafaEntropyReadout where
  electricChargeSquaredHalfValue : Nat
  axionChargeValue : Nat
  symmetricProductCopyNumberValue : Nat
  cardyCentralChargeValue : Nat
  cardyLevelValue : Nat
  entropyNormalizationSquaredValue : Real
  displayedLogDegeneracySquaredValue : Real
  statisticalEntropySquaredValue : Real
  protectedIndexGrowthSquaredValue : Real
  macroscopicEntropySquaredValue : Real
  weightedIndexAtFirstModulusValue : Int
  weightedIndexAtSecondModulusValue : Int
  actualDegeneracyAtFirstModulusValue : Nat
  actualDegeneracyAtSecondModulusValue : Nat
  weakCouplingValue : Real
  weakValidityUpperBoundValue : Real
  strongCouplingValue : Real
  strongValidityLowerBoundValue : Real
  largeChargeThresholdValue : Nat
  selectedDegeneracyValue : Nat
  comparisonElectricChargeSquaredHalfValue : Nat
  comparisonAxionChargeValue : Nat
  generalSymmetricProductResidualValue : Real
  selectedCaseCountingResidualValue : Real
  cardyFormulaResidualValue : Real
  couplingConnectionResidualValue : Real
  indexProtectionResidualValue : Real
  macroscopicEntropyResidualValue : Real
  leadingComparisonResidualValue : Real
  microscopicCountResidualValue : Real
  comparisonSectorMatchResidualValue : Real

def ReducedStromingerVafaEntropyReadout.HasNamedCardyGrowthAt
    (readout : ReducedStromingerVafaEntropyReadout) : Prop :=
  0 < readout.cardyCentralChargeValue ∧
    0 < readout.cardyLevelValue ∧
      0 < readout.statisticalEntropySquaredValue

def ReducedStromingerVafaEntropyReadout.HasGeneralSymmetricProductConjectureAt
    (readout : ReducedStromingerVafaEntropyReadout) : Prop :=
  readout.generalSymmetricProductResidualValue = 0

def ReducedStromingerVafaEntropyReadout.HasSelectedCaseCountingInputAt
    (readout : ReducedStromingerVafaEntropyReadout) : Prop :=
  readout.symmetricProductCopyNumberValue =
      readout.electricChargeSquaredHalfValue + 1 ∧
    readout.cardyCentralChargeValue =
        6 * readout.symmetricProductCopyNumberValue ∧
      readout.cardyLevelValue = readout.axionChargeValue ∧
        readout.selectedCaseCountingResidualValue = 0

def ReducedStromingerVafaEntropyReadout.HasDisplayedCardyFormulaAt
    (readout : ReducedStromingerVafaEntropyReadout) : Prop :=
  0 < readout.entropyNormalizationSquaredValue ∧
    readout.HasSelectedCaseCountingInputAt ∧
      readout.displayedLogDegeneracySquaredValue =
          readout.entropyNormalizationSquaredValue *
              (readout.cardyLevelValue : Real) *
              (readout.cardyCentralChargeValue : Real) / 6 +
            readout.cardyFormulaResidualValue ∧
        readout.statisticalEntropySquaredValue =
          readout.displayedLogDegeneracySquaredValue ∧
          readout.cardyFormulaResidualValue = 0

def ReducedStromingerVafaEntropyReadout.HasModuliIndependentIndexAt
    (readout : ReducedStromingerVafaEntropyReadout) : Prop :=
  readout.weightedIndexAtFirstModulusValue =
      readout.weightedIndexAtSecondModulusValue ∧
    readout.indexProtectionResidualValue = 0

def ReducedStromingerVafaEntropyReadout.HasModuliIndependentDegeneracyAt
    (readout : ReducedStromingerVafaEntropyReadout) : Prop :=
  readout.actualDegeneracyAtFirstModulusValue =
    readout.actualDegeneracyAtSecondModulusValue

def ReducedStromingerVafaEntropyReadout.HasProtectedIndexGrowthAt
    (readout : ReducedStromingerVafaEntropyReadout) : Prop :=
  readout.HasDisplayedCardyFormulaAt ∧
    readout.HasModuliIndependentIndexAt ∧
      readout.couplingConnectionResidualValue = 0 ∧
        readout.protectedIndexGrowthSquaredValue =
          readout.statisticalEntropySquaredValue

def ReducedStromingerVafaEntropyReadout.HasStrongDescriptionReliabilityAt
    (readout : ReducedStromingerVafaEntropyReadout) : Prop :=
  0 < readout.largeChargeThresholdValue ∧
    readout.largeChargeThresholdValue <
      readout.electricChargeSquaredHalfValue ∧
      readout.strongValidityLowerBoundValue < readout.strongCouplingValue

def ReducedStromingerVafaEntropyReadout.HasMacroscopicEntropyAt
    (readout : ReducedStromingerVafaEntropyReadout) : Prop :=
  readout.macroscopicEntropySquaredValue =
      readout.entropyNormalizationSquaredValue *
          (readout.axionChargeValue : Real) *
          (readout.electricChargeSquaredHalfValue : Real) +
        readout.macroscopicEntropyResidualValue ∧
    readout.macroscopicEntropyResidualValue = 0

def ReducedStromingerVafaEntropyReadout.HasProtectedEntropyEqualityAt
    (readout : ReducedStromingerVafaEntropyReadout) : Prop :=
  readout.HasMacroscopicEntropyAt ∧
    readout.protectedIndexGrowthSquaredValue =
      readout.macroscopicEntropySquaredValue

def ReducedStromingerVafaEntropyReadout.HasLeadingLargeChargeAgreementAt
    (readout : ReducedStromingerVafaEntropyReadout) : Prop :=
  readout.HasStrongDescriptionReliabilityAt ∧
    readout.HasDisplayedCardyFormulaAt ∧
      readout.HasMacroscopicEntropyAt ∧
        readout.leadingComparisonResidualValue = 0

def ReducedStromingerVafaEntropyReadout.HasExactFiniteChargeEqualityAt
    (readout : ReducedStromingerVafaEntropyReadout) : Prop :=
  readout.statisticalEntropySquaredValue =
    readout.macroscopicEntropySquaredValue

def ReducedStromingerVafaEntropyReadout.HasWeakDescriptionValidityAt
    (readout : ReducedStromingerVafaEntropyReadout) : Prop :=
  0 < readout.weakCouplingValue ∧
    readout.weakCouplingValue < readout.weakValidityUpperBoundValue

def ReducedStromingerVafaEntropyReadout.HasOverlappingValidityAt
    (readout : ReducedStromingerVafaEntropyReadout) : Prop :=
  readout.strongValidityLowerBoundValue <
    readout.weakValidityUpperBoundValue

def ReducedStromingerVafaEntropyReadout.HasMicroscopicOriginAt
    (readout : ReducedStromingerVafaEntropyReadout) : Prop :=
  readout.HasMacroscopicEntropyAt ∧
    0 < readout.selectedDegeneracyValue ∧
      readout.microscopicCountResidualValue = 0

def ReducedStromingerVafaEntropyReadout.HasUniversalBlackHoleAccountAt
    (readout : ReducedStromingerVafaEntropyReadout) : Prop :=
  0 < readout.comparisonElectricChargeSquaredHalfValue ∧
    0 < readout.comparisonAxionChargeValue ∧
      readout.comparisonSectorMatchResidualValue = 0

def completeReducedStromingerVafaEntropyReadout :
    ReducedStromingerVafaEntropyReadout where
  electricChargeSquaredHalfValue := 100
  axionChargeValue := 1
  symmetricProductCopyNumberValue := 101
  cardyCentralChargeValue := 606
  cardyLevelValue := 1
  entropyNormalizationSquaredValue := 1
  displayedLogDegeneracySquaredValue := 101
  statisticalEntropySquaredValue := 101
  protectedIndexGrowthSquaredValue := 101
  macroscopicEntropySquaredValue := 100
  weightedIndexAtFirstModulusValue := 1
  weightedIndexAtSecondModulusValue := 1
  actualDegeneracyAtFirstModulusValue := 2
  actualDegeneracyAtSecondModulusValue := 2
  weakCouplingValue := 1 / 2
  weakValidityUpperBoundValue := 1
  strongCouplingValue := 3
  strongValidityLowerBoundValue := 2
  largeChargeThresholdValue := 10
  selectedDegeneracyValue := 2
  comparisonElectricChargeSquaredHalfValue := 1
  comparisonAxionChargeValue := 1
  generalSymmetricProductResidualValue := 0
  selectedCaseCountingResidualValue := 0
  cardyFormulaResidualValue := 0
  couplingConnectionResidualValue := 0
  indexProtectionResidualValue := 0
  macroscopicEntropyResidualValue := 0
  leadingComparisonResidualValue := 0
  microscopicCountResidualValue := 0
  comparisonSectorMatchResidualValue := 1

def namedCardyGrowthWithoutDisplayedFormula :
    ReducedStromingerVafaEntropyReadout :=
  { completeReducedStromingerVafaEntropyReadout with
    cardyFormulaResidualValue := 1 }

def generalConjectureWithoutSelectedCaseInput :
    ReducedStromingerVafaEntropyReadout :=
  { completeReducedStromingerVafaEntropyReadout with
    selectedCaseCountingResidualValue := 1 }

def protectedIndexWithModuliDependentDegeneracy :
    ReducedStromingerVafaEntropyReadout :=
  { completeReducedStromingerVafaEntropyReadout with
    actualDegeneracyAtSecondModulusValue := 3 }

def strongReliabilityWithoutMacroscopicEntropy :
    ReducedStromingerVafaEntropyReadout :=
  { completeReducedStromingerVafaEntropyReadout with
    macroscopicEntropyResidualValue := 1 }

def macroscopicEntropyWithoutMicroscopicOrigin :
    ReducedStromingerVafaEntropyReadout :=
  { completeReducedStromingerVafaEntropyReadout with
    microscopicCountResidualValue := 1 }

theorem complete_reduced_strominger_vafa_readout_realizes_source_boundaries :
    ReducedStromingerVafaEntropyReadout.HasSelectedCaseCountingInputAt
        completeReducedStromingerVafaEntropyReadout ∧
      ReducedStromingerVafaEntropyReadout.HasDisplayedCardyFormulaAt
          completeReducedStromingerVafaEntropyReadout ∧
        ReducedStromingerVafaEntropyReadout.HasProtectedIndexGrowthAt
            completeReducedStromingerVafaEntropyReadout ∧
          ReducedStromingerVafaEntropyReadout.HasMacroscopicEntropyAt
              completeReducedStromingerVafaEntropyReadout ∧
            ReducedStromingerVafaEntropyReadout.HasLeadingLargeChargeAgreementAt
              completeReducedStromingerVafaEntropyReadout := by
  norm_num [ReducedStromingerVafaEntropyReadout.HasSelectedCaseCountingInputAt,
    ReducedStromingerVafaEntropyReadout.HasDisplayedCardyFormulaAt,
    ReducedStromingerVafaEntropyReadout.HasProtectedIndexGrowthAt,
    ReducedStromingerVafaEntropyReadout.HasModuliIndependentIndexAt,
    ReducedStromingerVafaEntropyReadout.HasMacroscopicEntropyAt,
    ReducedStromingerVafaEntropyReadout.HasLeadingLargeChargeAgreementAt,
    ReducedStromingerVafaEntropyReadout.HasStrongDescriptionReliabilityAt,
    completeReducedStromingerVafaEntropyReadout]
  all_goals rfl

/-- A named Cardy-growth output does not itself retain the displayed
2 pi sqrt(n c / 6) logarithmic degeneracy formula and charge substitution. -/
theorem named_cardy_growth_does_not_supply_log_degeneracy_formula :
    namedCardyGrowthWithoutDisplayedFormula.HasNamedCardyGrowthAt ∧
      ¬namedCardyGrowthWithoutDisplayedFormula.HasDisplayedCardyFormulaAt := by
  norm_num [ReducedStromingerVafaEntropyReadout.HasNamedCardyGrowthAt,
    ReducedStromingerVafaEntropyReadout.HasDisplayedCardyFormulaAt,
    ReducedStromingerVafaEntropyReadout.HasSelectedCaseCountingInputAt,
    namedCardyGrowthWithoutDisplayedFormula,
    completeReducedStromingerVafaEntropyReadout]

theorem general_symmetric_product_conjecture_does_not_supply_selected_case_input :
    ReducedStromingerVafaEntropyReadout.HasGeneralSymmetricProductConjectureAt
        generalConjectureWithoutSelectedCaseInput ∧
      ¬ReducedStromingerVafaEntropyReadout.HasSelectedCaseCountingInputAt
        generalConjectureWithoutSelectedCaseInput := by
  norm_num [ReducedStromingerVafaEntropyReadout.HasGeneralSymmetricProductConjectureAt,
    ReducedStromingerVafaEntropyReadout.HasSelectedCaseCountingInputAt,
    generalConjectureWithoutSelectedCaseInput,
    completeReducedStromingerVafaEntropyReadout]

theorem moduli_independent_index_does_not_make_actual_degeneracy_invariant :
    ReducedStromingerVafaEntropyReadout.HasModuliIndependentIndexAt
        protectedIndexWithModuliDependentDegeneracy ∧
      ¬ReducedStromingerVafaEntropyReadout.HasModuliIndependentDegeneracyAt
        protectedIndexWithModuliDependentDegeneracy := by
  norm_num [ReducedStromingerVafaEntropyReadout.HasModuliIndependentIndexAt,
    ReducedStromingerVafaEntropyReadout.HasModuliIndependentDegeneracyAt,
    protectedIndexWithModuliDependentDegeneracy,
    completeReducedStromingerVafaEntropyReadout]

theorem protected_index_growth_does_not_by_itself_equal_black_hole_entropy :
    completeReducedStromingerVafaEntropyReadout.HasProtectedIndexGrowthAt ∧
      ¬ReducedStromingerVafaEntropyReadout.HasProtectedEntropyEqualityAt
        completeReducedStromingerVafaEntropyReadout := by
  norm_num [ReducedStromingerVafaEntropyReadout.HasProtectedIndexGrowthAt,
    ReducedStromingerVafaEntropyReadout.HasDisplayedCardyFormulaAt,
    ReducedStromingerVafaEntropyReadout.HasSelectedCaseCountingInputAt,
    ReducedStromingerVafaEntropyReadout.HasModuliIndependentIndexAt,
    ReducedStromingerVafaEntropyReadout.HasProtectedEntropyEqualityAt,
    ReducedStromingerVafaEntropyReadout.HasMacroscopicEntropyAt,
    completeReducedStromingerVafaEntropyReadout]
  all_goals rfl

theorem strong_description_reliability_does_not_supply_macroscopic_entropy :
    ReducedStromingerVafaEntropyReadout.HasStrongDescriptionReliabilityAt
        strongReliabilityWithoutMacroscopicEntropy ∧
      ¬strongReliabilityWithoutMacroscopicEntropy.HasMacroscopicEntropyAt := by
  norm_num [ReducedStromingerVafaEntropyReadout.HasStrongDescriptionReliabilityAt,
    ReducedStromingerVafaEntropyReadout.HasMacroscopicEntropyAt,
    strongReliabilityWithoutMacroscopicEntropy,
    completeReducedStromingerVafaEntropyReadout]

theorem leading_large_charge_agreement_does_not_imply_finite_charge_equality :
    ReducedStromingerVafaEntropyReadout.HasLeadingLargeChargeAgreementAt
        completeReducedStromingerVafaEntropyReadout ∧
      ¬ReducedStromingerVafaEntropyReadout.HasExactFiniteChargeEqualityAt
        completeReducedStromingerVafaEntropyReadout := by
  norm_num [ReducedStromingerVafaEntropyReadout.HasLeadingLargeChargeAgreementAt,
    ReducedStromingerVafaEntropyReadout.HasStrongDescriptionReliabilityAt,
    ReducedStromingerVafaEntropyReadout.HasDisplayedCardyFormulaAt,
    ReducedStromingerVafaEntropyReadout.HasSelectedCaseCountingInputAt,
    ReducedStromingerVafaEntropyReadout.HasMacroscopicEntropyAt,
    ReducedStromingerVafaEntropyReadout.HasExactFiniteChargeEqualityAt,
    completeReducedStromingerVafaEntropyReadout]
  all_goals rfl

theorem distinct_weak_and_strong_descriptions_need_not_share_validity_regime :
    completeReducedStromingerVafaEntropyReadout.HasWeakDescriptionValidityAt ∧
      ReducedStromingerVafaEntropyReadout.HasStrongDescriptionReliabilityAt
          completeReducedStromingerVafaEntropyReadout ∧
        ¬ReducedStromingerVafaEntropyReadout.HasOverlappingValidityAt
          completeReducedStromingerVafaEntropyReadout := by
  norm_num [ReducedStromingerVafaEntropyReadout.HasWeakDescriptionValidityAt,
    ReducedStromingerVafaEntropyReadout.HasStrongDescriptionReliabilityAt,
    ReducedStromingerVafaEntropyReadout.HasOverlappingValidityAt,
    completeReducedStromingerVafaEntropyReadout]

theorem macroscopic_entropy_without_microscopic_count_does_not_establish_origin :
    macroscopicEntropyWithoutMicroscopicOrigin.HasMacroscopicEntropyAt ∧
      ¬macroscopicEntropyWithoutMicroscopicOrigin.HasMicroscopicOriginAt := by
  norm_num [ReducedStromingerVafaEntropyReadout.HasMacroscopicEntropyAt,
    ReducedStromingerVafaEntropyReadout.HasMicroscopicOriginAt,
    macroscopicEntropyWithoutMicroscopicOrigin,
    completeReducedStromingerVafaEntropyReadout]

theorem one_charge_sector_match_does_not_establish_all_black_holes :
    ReducedStromingerVafaEntropyReadout.HasLeadingLargeChargeAgreementAt
        completeReducedStromingerVafaEntropyReadout ∧
      ¬ReducedStromingerVafaEntropyReadout.HasUniversalBlackHoleAccountAt
        completeReducedStromingerVafaEntropyReadout := by
  norm_num [ReducedStromingerVafaEntropyReadout.HasLeadingLargeChargeAgreementAt,
    ReducedStromingerVafaEntropyReadout.HasStrongDescriptionReliabilityAt,
    ReducedStromingerVafaEntropyReadout.HasDisplayedCardyFormulaAt,
    ReducedStromingerVafaEntropyReadout.HasSelectedCaseCountingInputAt,
    ReducedStromingerVafaEntropyReadout.HasMacroscopicEntropyAt,
    ReducedStromingerVafaEntropyReadout.HasUniversalBlackHoleAccountAt,
    completeReducedStromingerVafaEntropyReadout]
  all_goals rfl

end Countermodels

end Framework

end PhysicsLogic.Papers.StromingerVafa1996
