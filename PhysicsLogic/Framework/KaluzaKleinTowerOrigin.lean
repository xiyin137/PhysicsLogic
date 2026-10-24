import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ReductionAndEmergence
import PhysicsLogic.Paradigm.ScaleAndRegime

/-!
# Kaluza-Klein Tower Evidence for a Higher-Dimensional Origin

Townsend 1995 and Witten 1995 independently use the same narrow inference.
A lower-dimensional description contains a quantized nonperturbative tower
whose protected masses are calculated. A candidate higher-dimensional
compactification has a Kaluza-Klein tower with the same charges and masses.
Only a paper-local state-identification bridge and a separate origin-
interpretation bridge let that match support a compactified higher-dimensional
origin. A source-sensitive reduction additionally retains which paper-local
derivation produced the shared tower semantics; completed tower outputs alone
do not reconstruct that provenance.

This component does not define a supermembrane, M-theory, a BPS algebra,
black holes, p-branes, a compactification metric, or strong-coupling
decompactification.  In particular, Witten's coupling-radius calculation and
large-coupling limit remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uSystem uState uCharge uMass uCompactification uRegime
  uTheory uWorld uDerivation

/-- The selected compactified higher-dimensional description. -/
structure CompactifiedHigherDimensionalDescription
    (Description : Type uDescription)
    (System : Type uSystem)
    (Compactification : Type uCompactification)
    (Regime : Type uRegime) where
  description : Description
  system : System
  compactification : Compactification
  regime : Regime

/-!
The source-sensitive reduction retains the selected compactified description
together with one typed paper-local tower derivation and its proposition-valued
realization relation. It stores no tower, matching, or state-identity proof.
-/
structure KaluzaKleinTowerDerivationSourceConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Compactification : Type uCompactification)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  compactifiedHigherDimensional :
    CompactifiedHigherDimensionalDescription
      Description System Compactification Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- The lower-dimensional description carrying the protected tower. -/
structure LowerDimensionalTowerDescription
    (Description : Type uDescription)
    (System : Type uSystem)
    (Regime : Type uRegime) where
  description : Description
  system : System
  regime : Regime

/--
The charge-indexed state and mass data compared by the compactification
argument. This record stores no matching or identity proof.
-/
structure KaluzaKleinTowerBehavior
    (State : Type uState) (Charge : Type uCharge) (Mass : Type uMass) where
  lowerStateAt : Charge -> State
  higherStateAt : Charge -> State
  massAt : Charge -> Mass

/-- Proof-free data selected by one tower-identification argument. -/
structure KaluzaKleinTowerModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Charge : Type uCharge)
    (Mass : Type uMass)
    (Compactification : Type uCompactification)
    (Regime : Type uRegime) where
  lowerDescription : Description
  higherDescription : Description
  system : System
  compactification : Compactification
  lowerRegime : Regime
  higherRegime : Regime
  lowerStateAt : Charge -> State
  kaluzaKleinStateAt : Charge -> State
  massAt : Charge -> Mass
  validAt : Description -> Regime -> Prop
  describes : Description -> System -> Regime -> Prop
  compactifiesTo :
    Description -> Compactification -> Description -> Regime -> Prop
  chargeQuantizedFor : System -> Charge -> Prop
  nonperturbativeStateIn : State -> System -> Regime -> Prop
  carriesCharge : State -> Charge -> Prop
  protectedMassAt : State -> Mass -> Regime -> Prop
  lowerMassCalculatedAt : State -> Mass -> Regime -> Prop
  kaluzaKleinModeAt :
    State -> Description -> Compactification -> Charge -> Regime -> Prop
  kaluzaKleinMassCalculatedAt :
    State -> Mass -> Compactification -> Regime -> Prop
  sameChargeAndMassData : State -> State -> Charge -> Mass -> Prop
  identifiedAsSamePhysicalState : State -> State -> Prop
  supportsCompactifiedOrigin :
    Description -> Description -> Compactification -> System -> Prop

/--
Proof-free constraint selecting one exact Kaluza-Klein tower-origin model. It
stores no setup, tower, matching, identification, origin, or route proof.
-/
structure KaluzaKleinTowerOriginConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Charge : Type uCharge)
    (Mass : Type uMass)
    (Compactification : Type uCompactification)
    (Regime : Type uRegime) where
  model :
    KaluzaKleinTowerModel
      Description System State Charge Mass Compactification Regime

/--
The selected origin constraint together with one typed paper-local derivation
of the supported compactified origin. This is distinct from the narrower
reduction source constraint, which deliberately omits origin interpretation.
-/
structure KaluzaKleinTowerOriginDerivationConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Charge : Type uCharge)
    (Mass : Type uMass)
    (Compactification : Type uCompactification)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  originConstraint :
    KaluzaKleinTowerOriginConstraint
      Description System State Charge Mass Compactification Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The situated compactified-origin phenomenon explained by one complete tower
route. Its fields are selected physical data, not a proof of origin support.
-/
structure SupportedCompactifiedOriginPhenomenon
    (Description : Type uDescription)
    (System : Type uSystem)
    (Compactification : Type uCompactification)
    (Regime : Type uRegime) where
  lowerDescription : Description
  higherDescription : Description
  system : System
  compactification : Compactification
  lowerRegime : Regime
  higherRegime : Regime

namespace KaluzaKleinTowerModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {State : Type uState}
  {Charge : Type uCharge}
  {Mass : Type uMass}
  {Compactification : Type uCompactification}
  {Regime : Type uRegime}
  (model :
    KaluzaKleinTowerModel
      Description System State Charge Mass Compactification Regime)

/--
The model-native compactification setup. It retains both valid descriptions,
their common represented system, and the actual compactification relation
without requiring equality to a context-selected record.
-/
def CompactificationSetupData : Prop :=
  model.validAt model.lowerDescription model.lowerRegime ∧
    model.validAt model.higherDescription model.higherRegime ∧
      model.describes
          model.lowerDescription model.system model.lowerRegime ∧
        model.describes
            model.higherDescription model.system model.higherRegime ∧
          model.compactifiesTo model.higherDescription
            model.compactification model.lowerDescription model.higherRegime

/-- The model-native protected lower-dimensional tower calculation. -/
def ProtectedNonperturbativeTowerCalculation : Prop :=
  ∀ charge,
    model.chargeQuantizedFor model.system charge ∧
      model.nonperturbativeStateIn
          (model.lowerStateAt charge) model.system model.lowerRegime ∧
        model.carriesCharge (model.lowerStateAt charge) charge ∧
          model.protectedMassAt
              (model.lowerStateAt charge) (model.massAt charge)
                model.lowerRegime ∧
            model.lowerMassCalculatedAt
              (model.lowerStateAt charge) (model.massAt charge)
                model.lowerRegime

/-- The calculated lower-dimensional tower after charge quantization is used. -/
def CalculatedProtectedTower : Prop :=
  ∀ charge,
    model.nonperturbativeStateIn
        (model.lowerStateAt charge) model.system model.lowerRegime ∧
      model.carriesCharge (model.lowerStateAt charge) charge ∧
        model.protectedMassAt
            (model.lowerStateAt charge) (model.massAt charge)
              model.lowerRegime ∧
          model.lowerMassCalculatedAt
            (model.lowerStateAt charge) (model.massAt charge)
              model.lowerRegime

/-- The model-native Kaluza-Klein tower calculation. -/
def KaluzaKleinTowerCalculation : Prop :=
  ∀ charge,
    model.kaluzaKleinModeAt
        (model.kaluzaKleinStateAt charge) model.higherDescription
          model.compactification charge model.higherRegime ∧
      model.carriesCharge (model.kaluzaKleinStateAt charge) charge ∧
        model.kaluzaKleinMassCalculatedAt
          (model.kaluzaKleinStateAt charge) (model.massAt charge)
            model.compactification model.higherRegime

/-- The calculated Kaluza-Klein tower after its charge labels are used. -/
def CalculatedKaluzaKleinTower : Prop :=
  ∀ charge,
    model.kaluzaKleinModeAt
        (model.kaluzaKleinStateAt charge) model.higherDescription
          model.compactification charge model.higherRegime ∧
      model.kaluzaKleinMassCalculatedAt
        (model.kaluzaKleinStateAt charge) (model.massAt charge)
          model.compactification model.higherRegime

/-- The model-native calculation matching charge and mass data towerwise. -/
def TowerMatchingCalculation : Prop :=
  ∀ charge,
    model.sameChargeAndMassData
      (model.lowerStateAt charge) (model.kaluzaKleinStateAt charge)
        charge (model.massAt charge)

/-- The model-native conclusion that both towers name the same states. -/
def IdentifiedTower : Prop :=
  ∀ charge,
    model.identifiedAsSamePhysicalState
      (model.lowerStateAt charge) (model.kaluzaKleinStateAt charge)

/--
Matching all charges and masses does not identify physical states by itself.
The bridge remains an explicit paper-supplied implication, now stated directly
on one model rather than on a context-selected equality.
-/
def TowerIdentificationBridge : Prop :=
  model.CompactificationSetupData ->
    model.CalculatedProtectedTower ->
      model.CalculatedKaluzaKleinTower ->
        model.TowerMatchingCalculation ->
          model.IdentifiedTower

/--
Even an identified tower supports a compactified origin only through a further
paper-local physical interpretation.
-/
def OriginInterpretationBridge : Prop :=
  model.IdentifiedTower ->
    model.supportsCompactifiedOrigin model.lowerDescription
      model.higherDescription model.compactification model.system

/--
Direct physical content of one completed Kaluza-Klein origin argument. Unlike
exact selected-record semantics, this endpoint drops model equality and the
two implication-valued bridges. It retains the actual setup, both tower
calculations, matching, the identified tower, and the supported origin at one
model.
-/
def NonvacuousKaluzaKleinTowerOriginEvidenceAt : Prop :=
  model.CompactificationSetupData ∧
    model.ProtectedNonperturbativeTowerCalculation ∧
      model.KaluzaKleinTowerCalculation ∧
        model.TowerMatchingCalculation ∧
          model.CalculatedProtectedTower ∧
            model.CalculatedKaluzaKleinTower ∧
              model.IdentifiedTower ∧
                model.supportsCompactifiedOrigin model.lowerDescription
                  model.higherDescription model.compactification model.system

/-- The selected higher-dimensional side of the compactification. -/
def selectedHigherDimensionalDescription :
    CompactifiedHigherDimensionalDescription
      Description System Compactification Regime where
  description := model.higherDescription
  system := model.system
  compactification := model.compactification
  regime := model.higherRegime

/-- The exact source-sensitive compactification derivation selected here. -/
def selectedKaluzaKleinTowerDerivationSourceConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    KaluzaKleinTowerDerivationSourceConstraint
      Description System Compactification Regime Derivation where
  compactifiedHigherDimensional :=
    model.selectedHigherDimensionalDescription
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected lower-dimensional side of the compactification. -/
def selectedLowerDimensionalDescription :
    LowerDimensionalTowerDescription Description System Regime where
  description := model.lowerDescription
  system := model.system
  regime := model.lowerRegime

/-- The exact charge-indexed tower data retained by the selected model. -/
def selectedTowerBehavior :
    KaluzaKleinTowerBehavior State Charge Mass where
  lowerStateAt := model.lowerStateAt
  higherStateAt := model.kaluzaKleinStateAt
  massAt := model.massAt

/-- The proof-free compactified-origin constraint selected by one model. -/
def selectedKaluzaKleinTowerOriginConstraint :
    KaluzaKleinTowerOriginConstraint
      Description System State Charge Mass Compactification Regime where
  model := model

/-- The selected origin constraint together with one typed source relation. -/
def selectedKaluzaKleinTowerOriginDerivationConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    KaluzaKleinTowerOriginDerivationConstraint
      Description System State Charge Mass Compactification Regime Derivation where
  originConstraint := model.selectedKaluzaKleinTowerOriginConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free situated compactified-origin phenomenon selected here. -/
def selectedSupportedCompactifiedOriginPhenomenon :
    SupportedCompactifiedOriginPhenomenon
      Description System Compactification Regime where
  lowerDescription := model.lowerDescription
  higherDescription := model.higherDescription
  system := model.system
  compactification := model.compactification
  lowerRegime := model.lowerRegime
  higherRegime := model.higherRegime

/--
Scoped derivational semantics for compactification. Realization is the actual
higher-to-lower compactification setup. Micro support is the calculated
higher-dimensional Kaluza-Klein tower together with charge-and-mass matching.
Macro exhibition is the calculated protected lower-dimensional tower together
with physical state identification. The further origin-support interpretation
is intentionally absent.
-/
def toCompactificationReductionContext :
    RealizationContext
      (CompactifiedHigherDimensionalDescription
        Description System Compactification Regime)
      (LowerDimensionalTowerDescription Description System Regime)
      (KaluzaKleinTowerBehavior State Charge Mass) where
  realizes := fun micro macroDescription =>
    micro = model.selectedHigherDimensionalDescription ∧
      macroDescription = model.selectedLowerDimensionalDescription ∧
        model.CompactificationSetupData
  microSupports := fun micro behavior =>
    micro = model.selectedHigherDimensionalDescription ∧
      behavior = model.selectedTowerBehavior ∧
        model.KaluzaKleinTowerCalculation ∧
          model.TowerMatchingCalculation
  macroExhibits := fun macroDescription behavior =>
    macroDescription = model.selectedLowerDimensionalDescription ∧
      behavior = model.selectedTowerBehavior ∧
        model.ProtectedNonperturbativeTowerCalculation ∧
          model.IdentifiedTower

/--
The nonvacuous compactification-reduction result for one selected tower. It
requires the universal bridge and one actual realized, supported, and
exhibited higher/lower pair.
-/
def DirectCompactificationTowerDerivationalReductionAt : Prop :=
  model.toCompactificationReductionContext.DerivationBridge ∧
    model.toCompactificationReductionContext.realizes
        model.selectedHigherDimensionalDescription
          model.selectedLowerDimensionalDescription ∧
      model.toCompactificationReductionContext.microSupports
          model.selectedHigherDimensionalDescription
            model.selectedTowerBehavior ∧
        model.toCompactificationReductionContext.macroExhibits
          model.selectedLowerDimensionalDescription
            model.selectedTowerBehavior

/-!
The source-sensitive projection replaces the ordinary compactified
description by a typed derivation constraint. The identified lower-dimensional
tower and charge-indexed behavior remain unchanged, so shared tower data do
not identify the paper-local route that produced them.
-/
def toSourceSensitiveCompactificationReductionContext
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    RealizationContext
      (KaluzaKleinTowerDerivationSourceConstraint
        Description System Compactification Regime Derivation)
      (LowerDimensionalTowerDescription Description System Regime)
      (KaluzaKleinTowerBehavior State Charge Mass) where
  realizes := fun sourceDescription lowerDescription =>
    sourceDescription =
        model.selectedKaluzaKleinTowerDerivationSourceConstraint
          sourceDerivation derivationObtains ∧
      lowerDescription = model.selectedLowerDimensionalDescription ∧
        model.CompactificationSetupData
  microSupports := fun sourceDescription behavior =>
    sourceDescription =
        model.selectedKaluzaKleinTowerDerivationSourceConstraint
          sourceDerivation derivationObtains ∧
      behavior = model.selectedTowerBehavior ∧
        derivationObtains sourceDerivation ∧
          model.KaluzaKleinTowerCalculation ∧
            model.TowerMatchingCalculation
  macroExhibits := fun lowerDescription behavior =>
    lowerDescription = model.selectedLowerDimensionalDescription ∧
      behavior = model.selectedTowerBehavior ∧
        model.ProtectedNonperturbativeTowerCalculation ∧
          model.IdentifiedTower

/-- One source-sensitive compactification-tower derivational reduction. -/
def DirectSourceCompactificationTowerDerivationalReductionAt
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  let sourceContext :=
    model.toSourceSensitiveCompactificationReductionContext
      sourceDerivation derivationObtains
  sourceContext.DerivationBridge ∧
    sourceContext.realizes
        (model.selectedKaluzaKleinTowerDerivationSourceConstraint
          sourceDerivation derivationObtains)
        model.selectedLowerDimensionalDescription ∧
      sourceContext.microSupports
          (model.selectedKaluzaKleinTowerDerivationSourceConstraint
            sourceDerivation derivationObtains)
          model.selectedTowerBehavior ∧
        sourceContext.macroExhibits
          model.selectedLowerDimensionalDescription model.selectedTowerBehavior

theorem
    nonvacuous_tower_origin_evidence_realizes_compactification_derivational_reduction
    (result : model.NonvacuousKaluzaKleinTowerOriginEvidenceAt) :
    model.DirectCompactificationTowerDerivationalReductionAt := by
  rcases result with
    ⟨setup, protectedCalculation, kaluzaKleinCalculation,
      matchingCalculation, _protectedTower, _kaluzaKleinTower,
      identified, _origin⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro micro macroDescription behavior realizes supports
    exact
      ⟨realizes.2.1, supports.2.1, protectedCalculation, identified⟩
  · exact ⟨rfl, rfl, setup⟩
  · exact ⟨rfl, rfl, kaluzaKleinCalculation, matchingCalculation⟩
  · exact ⟨rfl, rfl, protectedCalculation, identified⟩

end KaluzaKleinTowerModel

structure KaluzaKleinTowerTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Charge : Type uCharge)
    (Mass : Type uMass)
    (Compactification : Type uCompactification)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    KaluzaKleinTowerModel
      Description System State Charge Mass Compactification Regime

structure KaluzaKleinTowerWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Charge : Type uCharge)
    (Mass : Type uMass)
    (Compactification : Type uCompactification)
    (Regime : Type uRegime) where
  world : World
  model :
    KaluzaKleinTowerModel
      Description System State Charge Mass Compactification Regime

inductive KaluzaKleinTowerClaim where
  | selectedKaluzaKleinTowerSemantics
  | selectedCompactificationSetup
  | protectedNonperturbativeTowerCalculation
  | calculatedProtectedTower
  | kaluzaKleinTowerCalculation
  | calculatedKaluzaKleinTower
  | towerMatchingCalculation
  | towerIdentificationBridge
  | identifiedTower
  | originInterpretationBridge
  | routeApplicable
  | compactifiedOriginSupported
  | establishedKaluzaKleinTowerOriginEvidence
  | nonvacuousKaluzaKleinTowerOriginEvidence
deriving DecidableEq, Repr

structure KaluzaKleinTowerInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Charge : Type uCharge)
    (Mass : Type uMass)
    (Compactification : Type uCompactification)
    (Regime : Type uRegime) where
  theoryUsesKaluzaKleinTowerModel :
    Theory ->
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime -> Prop
  kaluzaKleinTowerModelRepresentsWorld :
    KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime ->
      KaluzaKleinTowerClaim -> Prop
  physicalClaim :
    World ->
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime ->
      KaluzaKleinTowerClaim -> Prop

/-- Shared relational vocabulary for the repeated tower-matching route. -/
structure KaluzaKleinTowerContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Charge : Type uCharge)
    (Mass : Type uMass)
    (Compactification : Type uCompactification)
    (Regime : Type uRegime) where
  selectedLowerDescription : Description
  selectedHigherDescription : Description
  selectedSystem : System
  selectedCompactification : Compactification
  selectedLowerRegime : Regime
  selectedHigherRegime : Regime
  selectedLowerStateAt : Charge -> State
  selectedKaluzaKleinStateAt : Charge -> State
  selectedMassAt : Charge -> Mass
  validity : ValidityContext Description Regime
  describes : Description -> System -> Regime -> Prop
  compactifiesTo :
    Description -> Compactification -> Description -> Regime -> Prop
  chargeQuantizedFor : System -> Charge -> Prop
  nonperturbativeStateIn : State -> System -> Regime -> Prop
  carriesCharge : State -> Charge -> Prop
  protectedMassAt : State -> Mass -> Regime -> Prop
  lowerMassCalculatedAt : State -> Mass -> Regime -> Prop
  kaluzaKleinModeAt :
    State -> Description -> Compactification -> Charge -> Regime -> Prop
  kaluzaKleinMassCalculatedAt :
    State -> Mass -> Compactification -> Regime -> Prop
  sameChargeAndMassData : State -> State -> Charge -> Mass -> Prop
  identifiedAsSamePhysicalState : State -> State -> Prop
  supportsCompactifiedOrigin :
    Description -> Description -> Compactification -> System -> Prop

namespace KaluzaKleinTowerContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {State : Type uState}
  {Charge : Type uCharge}
  {Mass : Type uMass}
  {Compactification : Type uCompactification}
  {Regime : Type uRegime}
  (context :
    KaluzaKleinTowerContext
      Description System State Charge Mass Compactification Regime)

def modelAt :
    KaluzaKleinTowerModel
      Description System State Charge Mass Compactification Regime :=
  {
    lowerDescription := context.selectedLowerDescription
    higherDescription := context.selectedHigherDescription
    system := context.selectedSystem
    compactification := context.selectedCompactification
    lowerRegime := context.selectedLowerRegime
    higherRegime := context.selectedHigherRegime
    lowerStateAt := context.selectedLowerStateAt
    kaluzaKleinStateAt := context.selectedKaluzaKleinStateAt
    massAt := context.selectedMassAt
    validAt := context.validity.validAt
    describes := context.describes
    compactifiesTo := context.compactifiesTo
    chargeQuantizedFor := context.chargeQuantizedFor
    nonperturbativeStateIn := context.nonperturbativeStateIn
    carriesCharge := context.carriesCharge
    protectedMassAt := context.protectedMassAt
    lowerMassCalculatedAt := context.lowerMassCalculatedAt
    kaluzaKleinModeAt := context.kaluzaKleinModeAt
    kaluzaKleinMassCalculatedAt := context.kaluzaKleinMassCalculatedAt
    sameChargeAndMassData := context.sameChargeAndMassData
    identifiedAsSamePhysicalState := context.identifiedAsSamePhysicalState
    supportsCompactifiedOrigin := context.supportsCompactifiedOrigin
  }

def SelectedKaluzaKleinTowerSemanticsAt
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) : Prop :=
  model = context.modelAt

def CompactificationSetupDataAt
    (_context :
      KaluzaKleinTowerContext
        Description System State Charge Mass Compactification Regime)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) : Prop :=
  model.CompactificationSetupData

def SelectedCompactificationSetupAt
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) : Prop :=
  context.SelectedKaluzaKleinTowerSemanticsAt model ∧
    context.CompactificationSetupDataAt model

def ProtectedNonperturbativeTowerCalculationAt
    (_context :
      KaluzaKleinTowerContext
        Description System State Charge Mass Compactification Regime)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) : Prop :=
  model.ProtectedNonperturbativeTowerCalculation

def CalculatedProtectedTowerAt
    (_context :
      KaluzaKleinTowerContext
        Description System State Charge Mass Compactification Regime)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) : Prop :=
  model.CalculatedProtectedTower

def KaluzaKleinTowerCalculationAt
    (_context :
      KaluzaKleinTowerContext
        Description System State Charge Mass Compactification Regime)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) : Prop :=
  model.KaluzaKleinTowerCalculation

def CalculatedKaluzaKleinTowerAt
    (_context :
      KaluzaKleinTowerContext
        Description System State Charge Mass Compactification Regime)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) : Prop :=
  model.CalculatedKaluzaKleinTower

def TowerMatchingCalculationAt
    (_context :
      KaluzaKleinTowerContext
        Description System State Charge Mass Compactification Regime)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) : Prop :=
  model.TowerMatchingCalculation

def IdentifiedTowerAt
    (_context :
      KaluzaKleinTowerContext
        Description System State Charge Mass Compactification Regime)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) : Prop :=
  model.IdentifiedTower

/-- Matching all selected charges and masses does not identify physical
states by itself. Each paper must supply its own bridge from the completed
tower calculations and matching result to state identity. -/
def TowerIdentificationBridgeAt
    (_context :
      KaluzaKleinTowerContext
        Description System State Charge Mass Compactification Regime)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) : Prop :=
  model.TowerIdentificationBridge

/-- Even an identified tower supports a compactified origin only through the
paper's further physical interpretation. -/
def OriginInterpretationBridgeAt
    (_context :
      KaluzaKleinTowerContext
        Description System State Charge Mass Compactification Regime)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) : Prop :=
  model.OriginInterpretationBridge

def KaluzaKleinTowerRouteApplicableAt
    (context :
      KaluzaKleinTowerContext
        Description System State Charge Mass Compactification Regime)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) : Prop :=
  context.SelectedCompactificationSetupAt model ∧
    context.ProtectedNonperturbativeTowerCalculationAt model ∧
      context.KaluzaKleinTowerCalculationAt model ∧
        context.TowerMatchingCalculationAt model ∧
          context.TowerIdentificationBridgeAt model ∧
            context.OriginInterpretationBridgeAt model

def EstablishedKaluzaKleinTowerOriginEvidenceAt
    (context :
      KaluzaKleinTowerContext
        Description System State Charge Mass Compactification Regime)
    (model :
      KaluzaKleinTowerModel
      Description System State Charge Mass Compactification Regime) : Prop :=
  context.SelectedCompactificationSetupAt model ∧
    model.NonvacuousKaluzaKleinTowerOriginEvidenceAt

/-!
Ordinary structural semantics for one complete tower-origin route. The
constraint is proof-free and satisfaction requires the full raw route,
including the paper-local origin-interpretation bridge. The explained
phenomenon is situated compactified-origin support, not the narrower
higher-to-lower derivational reduction.
-/
def toStructuralExplanationContext
    (context :
      KaluzaKleinTowerContext
        Description System State Charge Mass Compactification Regime)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) :
    StructuralExplanationContext
      (KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime)
      (KaluzaKleinTowerOriginConstraint
        Description System State Charge Mass Compactification Regime)
      (SupportedCompactifiedOriginPhenomenon
        Description System Compactification Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedKaluzaKleinTowerOriginConstraint ∧
        scope = () ∧
          context.KaluzaKleinTowerRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedSupportedCompactifiedOriginPhenomenon ∧
        scope = () ∧
          candidate.NonvacuousKaluzaKleinTowerOriginEvidenceAt

/-- Ordinary structural explanation of one selected compactified origin. -/
def DirectStructuralKaluzaKleinTowerOriginExplanationAt
    (context :
      KaluzaKleinTowerContext
        Description System State Charge Mass Compactification Regime)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedSupportedCompactifiedOriginPhenomenon ()

/-!
Source-sensitive structural semantics retains one realized typed paper-local
origin derivation while keeping the same complete ordinary route constraint.
It is intentionally stronger than source-sensitive compactification reduction,
whose source relation stops before origin interpretation.
-/
def toSourceSensitiveStructuralExplanationContext
    (context :
      KaluzaKleinTowerContext
        Description System State Charge Mass Compactification Regime)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime)
      (KaluzaKleinTowerOriginDerivationConstraint
        Description System State Charge Mass Compactification Regime
          Derivation)
      (SupportedCompactifiedOriginPhenomenon
        Description System Compactification Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedKaluzaKleinTowerOriginDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedKaluzaKleinTowerOriginConstraint scope
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive structural explanation of one selected compactified origin. -/
def DirectSourceStructuralKaluzaKleinTowerOriginExplanationAt
    (context :
      KaluzaKleinTowerContext
        Description System State Charge Mass Compactification Regime)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedSupportedCompactifiedOriginPhenomenon ()

def SharedClaimHoldsAt
    (context :
      KaluzaKleinTowerContext
        Description System State Charge Mass Compactification Regime)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) :
    KaluzaKleinTowerClaim -> Prop
  | .selectedKaluzaKleinTowerSemantics =>
      context.SelectedKaluzaKleinTowerSemanticsAt model
  | .selectedCompactificationSetup =>
      context.SelectedCompactificationSetupAt model
  | .protectedNonperturbativeTowerCalculation =>
      context.ProtectedNonperturbativeTowerCalculationAt model
  | .calculatedProtectedTower =>
      context.CalculatedProtectedTowerAt model
  | .kaluzaKleinTowerCalculation =>
      context.KaluzaKleinTowerCalculationAt model
  | .calculatedKaluzaKleinTower =>
      context.CalculatedKaluzaKleinTowerAt model
  | .towerMatchingCalculation => context.TowerMatchingCalculationAt model
  | .towerIdentificationBridge =>
      context.TowerIdentificationBridgeAt model
  | .identifiedTower => context.IdentifiedTowerAt model
  | .originInterpretationBridge =>
      context.OriginInterpretationBridgeAt model
  | .routeApplicable => context.KaluzaKleinTowerRouteApplicableAt model
  | .compactifiedOriginSupported =>
      model.supportsCompactifiedOrigin model.lowerDescription
        model.higherDescription model.compactification model.system
  | .establishedKaluzaKleinTowerOriginEvidence =>
      context.EstablishedKaluzaKleinTowerOriginEvidenceAt model
  | .nonvacuousKaluzaKleinTowerOriginEvidence =>
      model.NonvacuousKaluzaKleinTowerOriginEvidenceAt

def kaluzaKleinTowerTheoryAt
    {Theory : Type uTheory} (theory : Theory)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) :
    KaluzaKleinTowerTheory Theory Description System State Charge Mass
      Compactification Regime :=
  ⟨theory, model⟩

def kaluzaKleinTowerWorldAt
    {World : Type uWorld} (world : World)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) :
    KaluzaKleinTowerWorld World Description System State Charge Mass
      Compactification Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      KaluzaKleinTowerInterpretation Theory World Description System State
        Charge Mass Compactification Regime) :
    TheoryModelContext
      (KaluzaKleinTowerWorld World Description System State Charge Mass
        Compactification Regime)
      (KaluzaKleinTowerTheory Theory Description System State Charge Mass
        Compactification Regime)
      (KaluzaKleinTowerModel Description System State Charge Mass
        Compactification Regime)
      KaluzaKleinTowerClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedCompactificationSetupAt model ∧
        interpretation.theoryUsesKaluzaKleinTowerModel
          theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedCompactificationSetupAt model ∧
        interpretation.kaluzaKleinTowerModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ := context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesKaluzaKleinTowerModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.kaluzaKleinTowerModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      KaluzaKleinTowerInterpretation Theory World Description System State
        Charge Mass Compactification Regime)
    (theory : Theory) (world : World)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) : Prop :=
  let theoryUse := kaluzaKleinTowerTheoryAt theory model
  let representedWorld := kaluzaKleinTowerWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedKaluzaKleinTowerOriginEvidenceAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      KaluzaKleinTowerInterpretation Theory World Description System State
        Charge Mass Compactification Regime)
    (theory : Theory) (world : World)
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime) : Prop :=
  context.EstablishedKaluzaKleinTowerOriginEvidenceAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculations_and_bridges_make_kaluza_klein_tower_route_applicable
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime}
    (setup : context.SelectedCompactificationSetupAt model)
    (protectedCalculation :
      context.ProtectedNonperturbativeTowerCalculationAt model)
    (kaluzaKleinCalculation : context.KaluzaKleinTowerCalculationAt model)
    (matching : context.TowerMatchingCalculationAt model)
    (identificationBridge : context.TowerIdentificationBridgeAt model)
    (originBridge : context.OriginInterpretationBridgeAt model) :
    context.KaluzaKleinTowerRouteApplicableAt model :=
  ⟨setup, protectedCalculation, kaluzaKleinCalculation,
    matching, identificationBridge, originBridge⟩

/--
The compactification reduction needs the selected setup, the two calculated
towers, their charge-and-mass matching, and physical state identification. It
does not need the stronger paper-local interpretation that the identified
tower supports a higher-dimensional origin.
-/
theorem
    selected_setup_calculations_and_identification_realize_compactification_derivational_reduction
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime}
    (setup : context.SelectedCompactificationSetupAt model)
    (protectedCalculation :
      context.ProtectedNonperturbativeTowerCalculationAt model)
    (kaluzaKleinCalculation : context.KaluzaKleinTowerCalculationAt model)
    (matching : context.TowerMatchingCalculationAt model)
    (identificationBridge : context.TowerIdentificationBridgeAt model) :
    model.DirectCompactificationTowerDerivationalReductionAt := by
  have protectedTower : context.CalculatedProtectedTowerAt model := by
    intro charge
    have result := protectedCalculation charge
    exact
      ⟨result.2.1, result.2.2.1, result.2.2.2.1,
        result.2.2.2.2⟩
  have kaluzaKleinTower : context.CalculatedKaluzaKleinTowerAt model := by
    intro charge
    have result := kaluzaKleinCalculation charge
    exact ⟨result.1, result.2.2⟩
  have identified : context.IdentifiedTowerAt model :=
    identificationBridge setup.2 protectedTower kaluzaKleinTower matching
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro micro macroDescription behavior realizes supports
    exact
      ⟨realizes.2.1, supports.2.1, protectedCalculation, identified⟩
  · exact ⟨rfl, rfl, setup.2⟩
  · exact ⟨rfl, rfl, kaluzaKleinCalculation, matching⟩
  · exact ⟨rfl, rfl, protectedCalculation, identified⟩

/--
A realized paper-local tower derivation and the complete raw shared route
establish the source-sensitive reduction without consuming the ordinary
reduction, an established origin endpoint, or a nonvacuous wrapper.
-/
theorem
    source_derivation_and_selected_setup_calculations_and_identification_realize_source_compactification_derivational_reduction
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (setup : context.SelectedCompactificationSetupAt model)
    (protectedCalculation :
      context.ProtectedNonperturbativeTowerCalculationAt model)
    (kaluzaKleinCalculation : context.KaluzaKleinTowerCalculationAt model)
    (matching : context.TowerMatchingCalculationAt model)
    (identificationBridge : context.TowerIdentificationBridgeAt model) :
    model.DirectSourceCompactificationTowerDerivationalReductionAt
      sourceDerivation derivationObtains := by
  have protectedTower : context.CalculatedProtectedTowerAt model := by
    intro charge
    have result := protectedCalculation charge
    exact
      ⟨result.2.1, result.2.2.1, result.2.2.2.1,
        result.2.2.2.2⟩
  have kaluzaKleinTower : context.CalculatedKaluzaKleinTowerAt model := by
    intro charge
    have result := kaluzaKleinCalculation charge
    exact ⟨result.1, result.2.2⟩
  have identified : context.IdentifiedTowerAt model :=
    identificationBridge setup.2 protectedTower kaluzaKleinTower matching
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sourceDescription lowerDescription behavior realizes supports
    exact
      ⟨realizes.2.1, supports.2.1, protectedCalculation, identified⟩
  · exact ⟨rfl, rfl, setup.2⟩
  · exact
      ⟨rfl, rfl, sourceRealized, kaluzaKleinCalculation, matching⟩
  · exact ⟨rfl, rfl, protectedCalculation, identified⟩

/-- A source-sensitive reduction exposes its paper-local derivation relation. -/
theorem
    source_compactification_tower_derivational_reduction_exposes_source_derivation
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      model.DirectSourceCompactificationTowerDerivationalReductionAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation :=
  reduction.2.2.1.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary
compactification-tower derivational reduction.
-/
theorem
    source_compactification_tower_derivational_reduction_entails_ordinary_reduction
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (sourceReduction :
      model.DirectSourceCompactificationTowerDerivationalReductionAt
        sourceDerivation derivationObtains) :
    model.DirectCompactificationTowerDerivationalReductionAt := by
  rcases sourceReduction with
    ⟨sourceBridge, sourceRealizes, sourceSupports, sourceExhibits⟩
  rcases sourceRealizes with
    ⟨_selectedSource, _selectedTarget, setup⟩
  rcases sourceSupports with
    ⟨_selectedSourceAgain, _selectedBehavior, sourceRealized,
      kaluzaKleinCalculation, matching⟩
  refine
    ⟨?_, ⟨rfl, rfl, setup⟩,
      ⟨rfl, rfl, kaluzaKleinCalculation, matching⟩,
      sourceExhibits⟩
  intro micro macroDescription behavior realizes supports
  rcases realizes with
    ⟨_ordinarySource, targetEq, candidateSetup⟩
  rcases supports with
    ⟨_ordinarySourceAgain, behaviorEq, candidateKaluzaKleinCalculation,
      candidateMatching⟩
  exact
    sourceBridge
      (model.selectedKaluzaKleinTowerDerivationSourceConstraint
        sourceDerivation derivationObtains)
      macroDescription behavior
      ⟨rfl, targetEq, candidateSetup⟩
      ⟨rfl, behaviorEq, sourceRealized, candidateKaluzaKleinCalculation,
        candidateMatching⟩

theorem applicable_route_establishes_kaluza_klein_tower_origin_evidence
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime}
    (applicable : context.KaluzaKleinTowerRouteApplicableAt model) :
    context.EstablishedKaluzaKleinTowerOriginEvidenceAt model := by
  rcases applicable with
    ⟨setup, protectedCalculation, kaluzaKleinCalculation,
      matchingCalculation, identificationBridge, originBridge⟩
  have protectedTower : context.CalculatedProtectedTowerAt model := by
    intro charge
    have result := protectedCalculation charge
    exact ⟨result.2.1, result.2.2.1, result.2.2.2.1, result.2.2.2.2⟩
  have kkTower : context.CalculatedKaluzaKleinTowerAt model := by
    intro charge
    have result := kaluzaKleinCalculation charge
    exact ⟨result.1, result.2.2⟩
  have identified : context.IdentifiedTowerAt model := by
    exact identificationBridge setup.2 protectedTower kkTower matchingCalculation
  have origin := originBridge identified
  exact
    ⟨setup, setup.2, protectedCalculation, kaluzaKleinCalculation,
      matchingCalculation, protectedTower, kkTower, identified, origin⟩

/-!
The complete raw tower route structurally explains the selected supported
compactified origin without consuming an established endpoint or the narrower
compactification derivational reduction.
-/
theorem
    applicable_route_realizes_structural_kaluza_klein_tower_origin_explanation
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime}
    (applicable : context.KaluzaKleinTowerRouteApplicableAt model) :
    context.DirectStructuralKaluzaKleinTowerOriginExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedKaluzaKleinTowerOriginConstraint
      model.selectedSupportedCompactifiedOriginPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedScope, candidateRoute⟩
    rcases candidateRoute with
      ⟨setup, protectedCalculation, kaluzaKleinCalculation,
        matchingCalculation, identificationBridge, originBridge⟩
    have protectedTower : context.CalculatedProtectedTowerAt candidate := by
      intro charge
      have result := protectedCalculation charge
      exact ⟨result.2.1, result.2.2.1, result.2.2.2.1, result.2.2.2.2⟩
    have kkTower : context.CalculatedKaluzaKleinTowerAt candidate := by
      intro charge
      have result := kaluzaKleinCalculation charge
      exact ⟨result.1, result.2.2⟩
    have identified : context.IdentifiedTowerAt candidate :=
      identificationBridge setup.2 protectedTower kkTower matchingCalculation
    have origin := originBridge identified
    exact
      ⟨rfl, rfl, rfl,
        ⟨setup.2, protectedCalculation, kaluzaKleinCalculation,
          matchingCalculation, protectedTower, kkTower, identified, origin⟩⟩

/-!
A realized typed paper-local origin derivation and complete raw tower route
source-sensitively explain compactified origin without consuming an endpoint,
ordinary explanation, or either compactification reduction wrapper.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_kaluza_klein_tower_origin_explanation
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.KaluzaKleinTowerRouteApplicableAt model) :
    context.DirectSourceStructuralKaluzaKleinTowerOriginExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedKaluzaKleinTowerOriginDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedSupportedCompactifiedOriginPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceScope, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryScope, candidateRoute⟩
    rcases candidateRoute with
      ⟨setup, protectedCalculation, kaluzaKleinCalculation,
        matchingCalculation, identificationBridge, originBridge⟩
    have protectedTower : context.CalculatedProtectedTowerAt candidate := by
      intro charge
      have result := protectedCalculation charge
      exact ⟨result.2.1, result.2.2.1, result.2.2.2.1, result.2.2.2.2⟩
    have kkTower : context.CalculatedKaluzaKleinTowerAt candidate := by
      intro charge
      have result := kaluzaKleinCalculation charge
      exact ⟨result.1, result.2.2⟩
    have identified : context.IdentifiedTowerAt candidate :=
      identificationBridge setup.2 protectedTower kkTower matchingCalculation
    have origin := originBridge identified
    exact
      ⟨rfl, rfl, rfl,
        ⟨setup.2, protectedCalculation, kaluzaKleinCalculation,
          matchingCalculation, protectedTower, kkTower, identified, origin⟩⟩

/-- Source-sensitive origin explanation exposes its typed paper derivation. -/
theorem
    source_structural_kaluza_klein_tower_origin_explanation_exposes_derivation
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralKaluzaKleinTowerOriginExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary origin explanation. -/
theorem
    source_structural_kaluza_klein_tower_origin_explanation_entails_ordinary_explanation
    (model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralKaluzaKleinTowerOriginExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralKaluzaKleinTowerOriginExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_kaluza_klein_tower_origin_explanation
        satisfies.2.2.2.2.2.2.2

/-- Structural explanation exposes the selected nonvacuous origin evidence. -/
theorem
    structural_kaluza_klein_tower_origin_explanation_exposes_nonvacuous_evidence
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime}
    (explanation :
      context.DirectStructuralKaluzaKleinTowerOriginExplanationAt model) :
    model.NonvacuousKaluzaKleinTowerOriginEvidenceAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedSupportedCompactifiedOriginPhenomenon () explanation
  exact obtains.2.2.2

/-- Structural explanation retains enough raw route data to establish origin. -/
theorem
    structural_kaluza_klein_tower_origin_explanation_entails_established_evidence
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime}
    (explanation :
      context.DirectStructuralKaluzaKleinTowerOriginExplanationAt model) :
    context.EstablishedKaluzaKleinTowerOriginEvidenceAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context.applicable_route_establishes_kaluza_klein_tower_origin_evidence
      satisfies.2.2.2

theorem established_tower_origin_evidence_iff_selected_setup_and_nonvacuous
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime} :
    context.EstablishedKaluzaKleinTowerOriginEvidenceAt model ↔
      context.SelectedCompactificationSetupAt model ∧
        model.NonvacuousKaluzaKleinTowerOriginEvidenceAt :=
  Iff.rfl

/--
After the implication-valued identification and origin bridges have been
consumed, established evidence exposes the complete direct model-native
Kaluza-Klein origin argument.
-/
theorem
    established_tower_origin_evidence_exhibits_nonvacuous_kaluza_klein_tower_origin
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime}
    (established :
      context.EstablishedKaluzaKleinTowerOriginEvidenceAt model) :
    model.NonvacuousKaluzaKleinTowerOriginEvidenceAt :=
  established.2

/--
An established tower-origin route also realizes the narrower compactification
derivation of the identified lower-dimensional tower.
-/
theorem
    established_tower_origin_evidence_realizes_compactification_derivational_reduction
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime}
    (established :
      context.EstablishedKaluzaKleinTowerOriginEvidenceAt model) :
    model.DirectCompactificationTowerDerivationalReductionAt :=
  model
    |>.nonvacuous_tower_origin_evidence_realizes_compactification_derivational_reduction
      established.2

theorem established_tower_origin_evidence_exposes_complete_route
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime}
    (established :
      context.EstablishedKaluzaKleinTowerOriginEvidenceAt model) :
    context.KaluzaKleinTowerRouteApplicableAt model := by
  rcases established.2 with
    ⟨_setupData, protectedCalculation, kaluzaKleinCalculation,
      matchingCalculation, _protectedTower, _kaluzaKleinTower,
      identified, origin⟩
  exact
    ⟨established.1, protectedCalculation, kaluzaKleinCalculation,
      matchingCalculation,
      (fun _setup _protected _kaluzaKlein _matching => identified),
      (fun _identified => origin)⟩

theorem established_tower_origin_evidence_exposes_matching_and_bridges
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime}
    (established :
      context.EstablishedKaluzaKleinTowerOriginEvidenceAt model) :
    context.TowerMatchingCalculationAt model ∧
      context.TowerIdentificationBridgeAt model ∧
        context.OriginInterpretationBridgeAt model :=
  let route :=
    context.established_tower_origin_evidence_exposes_complete_route
      established
  ⟨route.2.2.2.1, route.2.2.2.2.1, route.2.2.2.2.2⟩

theorem established_tower_origin_evidence_exposes_towers_and_interpretation
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime}
    (established :
      context.EstablishedKaluzaKleinTowerOriginEvidenceAt model) :
    context.CalculatedProtectedTowerAt model ∧
      context.CalculatedKaluzaKleinTowerAt model ∧
        context.IdentifiedTowerAt model ∧
          model.supportsCompactifiedOrigin model.lowerDescription
            model.higherDescription model.compactification model.system := by
  rcases established.2 with
    ⟨_setupData, _protectedCalculation, _kaluzaKleinCalculation,
      _matchingCalculation, protectedTower, kaluzaKleinTower,
      identified, origin⟩
  exact ⟨protectedTower, kaluzaKleinTower, identified, origin⟩

theorem established_tower_origin_evidence_realizes_every_shared_claim
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime}
    (established :
      context.EstablishedKaluzaKleinTowerOriginEvidenceAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  have applicable :=
    context.established_tower_origin_evidence_exposes_complete_route
      established
  rcases applicable with
    ⟨setup, protectedCalculation, kkCalculation,
      matchingCalculation, identificationBridge, originBridge⟩
  rcases established.2 with
    ⟨_setupData, _protectedCalculation, _kkCalculation,
      _matchingCalculation, protectedTower, kkTower, identified, origin⟩
  intro claim
  cases claim with
  | selectedKaluzaKleinTowerSemantics => exact setup.1
  | selectedCompactificationSetup => exact setup
  | protectedNonperturbativeTowerCalculation => exact protectedCalculation
  | calculatedProtectedTower => exact protectedTower
  | kaluzaKleinTowerCalculation => exact kkCalculation
  | calculatedKaluzaKleinTower => exact kkTower
  | towerMatchingCalculation => exact matchingCalculation
  | towerIdentificationBridge => exact identificationBridge
  | identifiedTower => exact identified
  | originInterpretationBridge => exact originBridge
  | routeApplicable =>
      exact
        ⟨setup, protectedCalculation, kkCalculation,
          matchingCalculation, identificationBridge, originBridge⟩
  | compactifiedOriginSupported => exact origin
  | establishedKaluzaKleinTowerOriginEvidence =>
      exact established
  | nonvacuousKaluzaKleinTowerOriginEvidence =>
      exact established.2

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      KaluzaKleinTowerInterpretation Theory World Description System State
        Charge Mass Compactification Regime)
    {theory : Theory} {world : World}
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime}
    (selectedSetup : context.SelectedCompactificationSetupAt model)
    (theoryUse :
      interpretation.theoryUsesKaluzaKleinTowerModel theory model)
    (worldRepresentation :
      interpretation.kaluzaKleinTowerModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (kaluzaKleinTowerTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (kaluzaKleinTowerWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim⟩

theorem theory_model_grounding_exposes_selected_compactification_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      KaluzaKleinTowerInterpretation Theory World Description System State
        Charge Mass Compactification Regime}
    {theory : Theory} {world : World}
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedCompactificationSetupAt model :=
  grounding.1.1.2.1

theorem established_tower_origin_evidence_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      KaluzaKleinTowerInterpretation Theory World Description System State
        Charge Mass Compactification Regime)
    {theory : Theory} {world : World}
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime}
    (established :
      context.EstablishedKaluzaKleinTowerOriginEvidenceAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedKaluzaKleinTowerOriginEvidenceAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_tower_origin_evidence_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      KaluzaKleinTowerInterpretation Theory World Description System State
        Charge Mass Compactification Regime)
    {theory : Theory} {world : World}
    {model :
      KaluzaKleinTowerModel
        Description System State Charge Mass Compactification Regime}
    (grounded :
      context.TheoryModelGroundedKaluzaKleinTowerOriginEvidenceAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (kaluzaKleinTowerTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (kaluzaKleinTowerWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_tower_origin_evidence_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

def completedContext :
    KaluzaKleinTowerContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedLowerDescription := ()
  selectedHigherDescription := ()
  selectedSystem := ()
  selectedCompactification := ()
  selectedLowerRegime := ()
  selectedHigherRegime := ()
  selectedLowerStateAt := fun _ => ()
  selectedKaluzaKleinStateAt := fun _ => ()
  selectedMassAt := fun _ => ()
  validity := { validAt := fun _ _ => True }
  describes := fun _ _ _ => True
  compactifiesTo := fun _ _ _ _ => True
  chargeQuantizedFor := fun _ _ => True
  nonperturbativeStateIn := fun _ _ _ => True
  carriesCharge := fun _ _ => True
  protectedMassAt := fun _ _ _ => True
  lowerMassCalculatedAt := fun _ _ _ => True
  kaluzaKleinModeAt := fun _ _ _ _ _ => True
  kaluzaKleinMassCalculatedAt := fun _ _ _ _ => True
  sameChargeAndMassData := fun _ _ _ _ => True
  identifiedAsSamePhysicalState := fun _ _ => True
  supportsCompactifiedOrigin := fun _ _ _ _ => True

def completedModel := completedContext.modelAt

def chargeWithoutProtectedMassContext :
    KaluzaKleinTowerContext
      Unit Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      protectedMassAt := fun _ _ _ => False
      lowerMassCalculatedAt := fun _ _ _ => False }

def chargeWithoutProtectedMassModel :=
  chargeWithoutProtectedMassContext.modelAt

/--
Quantized charged lower-dimensional states do not supply their protected
mass relation or its calculation. This finite model keeps the exact selected
compactification setup and the charge/state tower while deleting only the
protected-mass stage.
-/
theorem charge_quantization_does_not_supply_a_protected_mass_calculation :
    chargeWithoutProtectedMassContext.SelectedCompactificationSetupAt
        chargeWithoutProtectedMassModel ∧
      (∀ charge,
        chargeWithoutProtectedMassModel.chargeQuantizedFor
            chargeWithoutProtectedMassModel.system charge ∧
          chargeWithoutProtectedMassModel.nonperturbativeStateIn
              (chargeWithoutProtectedMassModel.lowerStateAt charge)
              chargeWithoutProtectedMassModel.system
              chargeWithoutProtectedMassModel.lowerRegime ∧
            chargeWithoutProtectedMassModel.carriesCharge
              (chargeWithoutProtectedMassModel.lowerStateAt charge) charge) ∧
        ¬chargeWithoutProtectedMassContext.ProtectedNonperturbativeTowerCalculationAt
            chargeWithoutProtectedMassModel ∧
          ¬chargeWithoutProtectedMassContext.CalculatedProtectedTowerAt
              chargeWithoutProtectedMassModel ∧
            ¬chargeWithoutProtectedMassContext.KaluzaKleinTowerRouteApplicableAt
                chargeWithoutProtectedMassModel ∧
              ¬chargeWithoutProtectedMassContext.EstablishedKaluzaKleinTowerOriginEvidenceAt
                chargeWithoutProtectedMassModel := by
  have setup :
      chargeWithoutProtectedMassContext.SelectedCompactificationSetupAt
        chargeWithoutProtectedMassModel := by
    simp [SelectedCompactificationSetupAt,
      SelectedKaluzaKleinTowerSemanticsAt, CompactificationSetupDataAt,
      KaluzaKleinTowerModel.CompactificationSetupData,
      chargeWithoutProtectedMassModel, chargeWithoutProtectedMassContext,
      completedContext, modelAt]
  have quantizedStates :
      ∀ charge,
        chargeWithoutProtectedMassModel.chargeQuantizedFor
            chargeWithoutProtectedMassModel.system charge ∧
          chargeWithoutProtectedMassModel.nonperturbativeStateIn
              (chargeWithoutProtectedMassModel.lowerStateAt charge)
              chargeWithoutProtectedMassModel.system
              chargeWithoutProtectedMassModel.lowerRegime ∧
            chargeWithoutProtectedMassModel.carriesCharge
              (chargeWithoutProtectedMassModel.lowerStateAt charge)
                charge := by
    intro _charge
    exact ⟨trivial, trivial, trivial⟩
  have noProtectedCalculation :
      ¬chargeWithoutProtectedMassContext.ProtectedNonperturbativeTowerCalculationAt
        chargeWithoutProtectedMassModel := by
    intro calculation
    exact (calculation ()).2.2.2.1
  have noProtectedTower :
      ¬chargeWithoutProtectedMassContext.CalculatedProtectedTowerAt
        chargeWithoutProtectedMassModel := by
    intro tower
    exact (tower ()).2.2.1
  have noRoute :
      ¬chargeWithoutProtectedMassContext.KaluzaKleinTowerRouteApplicableAt
        chargeWithoutProtectedMassModel := by
    intro route
    exact noProtectedCalculation route.2.1
  refine
    ⟨setup, quantizedStates, noProtectedCalculation, noProtectedTower,
      noRoute, ?_⟩
  intro established
  exact noRoute
    (chargeWithoutProtectedMassContext
      |>.established_tower_origin_evidence_exposes_complete_route
        established)

def matchingWithoutIdentificationContext :
    KaluzaKleinTowerContext
      Unit Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      identifiedAsSamePhysicalState := fun _ _ => False
      supportsCompactifiedOrigin := fun _ _ _ _ => False }

def matchingWithoutIdentificationModel :=
  matchingWithoutIdentificationContext.modelAt

theorem completed_tower_matching_does_not_supply_state_identification_bridge :
    matchingWithoutIdentificationContext.SelectedCompactificationSetupAt
        matchingWithoutIdentificationModel ∧
      matchingWithoutIdentificationContext.CalculatedProtectedTowerAt
        matchingWithoutIdentificationModel ∧
      matchingWithoutIdentificationContext.CalculatedKaluzaKleinTowerAt
        matchingWithoutIdentificationModel ∧
      matchingWithoutIdentificationContext.TowerMatchingCalculationAt
        matchingWithoutIdentificationModel ∧
      ¬matchingWithoutIdentificationContext.TowerIdentificationBridgeAt
        matchingWithoutIdentificationModel := by
  simp [SelectedCompactificationSetupAt, SelectedKaluzaKleinTowerSemanticsAt,
    CompactificationSetupDataAt, CalculatedProtectedTowerAt,
    CalculatedKaluzaKleinTowerAt, TowerMatchingCalculationAt,
    TowerIdentificationBridgeAt,
    KaluzaKleinTowerModel.CompactificationSetupData,
    KaluzaKleinTowerModel.CalculatedProtectedTower,
    KaluzaKleinTowerModel.CalculatedKaluzaKleinTower,
    KaluzaKleinTowerModel.TowerMatchingCalculation,
    KaluzaKleinTowerModel.TowerIdentificationBridge,
    KaluzaKleinTowerModel.IdentifiedTower,
    matchingWithoutIdentificationModel, matchingWithoutIdentificationContext,
    completedContext, modelAt]

/--
Calculated and matched higher-dimensional tower data still do not exhibit the
same protected lower-dimensional tower without physical state identification.
-/
theorem
    matched_higher_tower_without_state_identification_does_not_exhibit_lower_tower_reduction :
    matchingWithoutIdentificationModel.toCompactificationReductionContext.realizes
        matchingWithoutIdentificationModel.selectedHigherDimensionalDescription
          matchingWithoutIdentificationModel.selectedLowerDimensionalDescription ∧
      matchingWithoutIdentificationModel.toCompactificationReductionContext.microSupports
          matchingWithoutIdentificationModel.selectedHigherDimensionalDescription
            matchingWithoutIdentificationModel.selectedTowerBehavior ∧
        ¬(matchingWithoutIdentificationModel.toCompactificationReductionContext.macroExhibits
            matchingWithoutIdentificationModel.selectedLowerDimensionalDescription
              matchingWithoutIdentificationModel.selectedTowerBehavior) ∧
          ¬matchingWithoutIdentificationModel.DirectCompactificationTowerDerivationalReductionAt := by
  have realizes :
      matchingWithoutIdentificationModel.toCompactificationReductionContext.realizes
        matchingWithoutIdentificationModel.selectedHigherDimensionalDescription
          matchingWithoutIdentificationModel.selectedLowerDimensionalDescription :=
    ⟨rfl, rfl, trivial, trivial, trivial, trivial, trivial⟩
  have supports :
      matchingWithoutIdentificationModel.toCompactificationReductionContext.microSupports
        matchingWithoutIdentificationModel.selectedHigherDimensionalDescription
          matchingWithoutIdentificationModel.selectedTowerBehavior :=
    ⟨rfl, rfl, (fun _ => ⟨trivial, trivial, trivial⟩),
      (fun _ => trivial)⟩
  have noExhibition :
      ¬(matchingWithoutIdentificationModel.toCompactificationReductionContext.macroExhibits
        matchingWithoutIdentificationModel.selectedLowerDimensionalDescription
          matchingWithoutIdentificationModel.selectedTowerBehavior) := by
    intro exhibited
    exact exhibited.2.2.2 ()
  exact
    ⟨realizes, supports, noExhibition,
      fun reduction => noExhibition reduction.2.2.2⟩

def identifiedWithoutOriginContext :
    KaluzaKleinTowerContext
      Unit Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      supportsCompactifiedOrigin := fun _ _ _ _ => False }

def identifiedWithoutOriginModel := identifiedWithoutOriginContext.modelAt

theorem identified_tower_does_not_supply_origin_interpretation_bridge :
    identifiedWithoutOriginContext.IdentifiedTowerAt
        identifiedWithoutOriginModel ∧
      ¬identifiedWithoutOriginContext.OriginInterpretationBridgeAt
        identifiedWithoutOriginModel := by
  simp [IdentifiedTowerAt, OriginInterpretationBridgeAt,
    KaluzaKleinTowerModel.IdentifiedTower,
    KaluzaKleinTowerModel.OriginInterpretationBridge,
    identifiedWithoutOriginModel, identifiedWithoutOriginContext,
    completedContext, modelAt]

def completedResult :
    completedContext.EstablishedKaluzaKleinTowerOriginEvidenceAt
      completedModel := by
  apply
    completedContext
      |>.applicable_route_establishes_kaluza_klein_tower_origin_evidence
  apply
    completedContext
      |>.setup_calculations_and_bridges_make_kaluza_klein_tower_route_applicable
  · exact ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩
  · intro _charge
    exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  · intro _charge
    exact ⟨trivial, trivial, trivial⟩
  · intro _charge
    trivial
  · intro _setup _protectedTower _kaluzaKleinTower _matching _charge
    trivial
  · intro _identified
    trivial

/-!
A completed tower-origin result and its reconstructed route realize the
ordinary reduction but do not determine which paper-local derivation produced
the identified tower.
-/
theorem
    completed_tower_origin_and_route_without_source_derivation_have_no_source_sensitive_reduction :
    completedContext.EstablishedKaluzaKleinTowerOriginEvidenceAt
        completedModel ∧
      completedContext.KaluzaKleinTowerRouteApplicableAt completedModel ∧
        completedModel.DirectCompactificationTowerDerivationalReductionAt ∧
          ¬completedModel.DirectSourceCompactificationTowerDerivationalReductionAt
            () (fun _ : Unit => False) := by
  have route :=
    completedContext.established_tower_origin_evidence_exposes_complete_route
      completedResult
  have ordinary :=
    completedContext
      |>.selected_setup_calculations_and_identification_realize_compactification_derivational_reduction
        route.1 route.2.1 route.2.2.1 route.2.2.2.1
          route.2.2.2.2.1
  refine ⟨completedResult, route, ordinary, ?_⟩
  intro sourced
  exact sourced.2.2.1.2.2.1

theorem completed_route_realizes_structural_kaluza_klein_tower_origin_explanation :
    completedContext.DirectStructuralKaluzaKleinTowerOriginExplanationAt
      completedModel := by
  apply
    completedContext
      |>.applicable_route_realizes_structural_kaluza_klein_tower_origin_explanation
  exact
    completedContext.established_tower_origin_evidence_exposes_complete_route
      completedResult

/-!
A completed tower-origin result, reconstructed route, and ordinary structural
explanation do not manufacture the paper-local origin derivation that
produced the supported compactified-origin interpretation.
-/
theorem
    completed_tower_origin_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedContext.EstablishedKaluzaKleinTowerOriginEvidenceAt
        completedModel ∧
      completedContext.KaluzaKleinTowerRouteApplicableAt completedModel ∧
        completedContext.DirectStructuralKaluzaKleinTowerOriginExplanationAt
            completedModel ∧
          ¬(completedContext
            |>.DirectSourceStructuralKaluzaKleinTowerOriginExplanationAt
              completedModel () (fun _ : Unit => False)) := by
  have route :=
    completedContext.established_tower_origin_evidence_exposes_complete_route
      completedResult
  have ordinary :=
    completedContext
      |>.applicable_route_realizes_structural_kaluza_klein_tower_origin_explanation
        route
  refine ⟨completedResult, route, ordinary, ?_⟩
  intro sourced
  exact
    completedContext
      |>.source_structural_kaluza_klein_tower_origin_explanation_exposes_derivation
        completedModel sourced

def vacuousBridgesWithoutSetupContext :
    KaluzaKleinTowerContext
      Unit Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      validity := { validAt := fun _ _ => False }
      describes := fun _ _ _ => False
      compactifiesTo := fun _ _ _ _ => False
      identifiedAsSamePhysicalState := fun _ _ => False
      supportsCompactifiedOrigin := fun _ _ _ _ => False }

def vacuousBridgesWithoutSetupModel :=
  vacuousBridgesWithoutSetupContext.modelAt

/--
Implication-valued identification and origin bridges can both be true when
their antecedents are false. The direct endpoint rejects that vacuous route
because it separately requires the actual compactification setup and outputs.
-/
theorem
    implication_valued_tower_bridges_without_setup_are_not_directly_nonvacuous :
    vacuousBridgesWithoutSetupContext.TowerIdentificationBridgeAt
        vacuousBridgesWithoutSetupModel ∧
      vacuousBridgesWithoutSetupContext.OriginInterpretationBridgeAt
          vacuousBridgesWithoutSetupModel ∧
        ¬(vacuousBridgesWithoutSetupModel
          |>.NonvacuousKaluzaKleinTowerOriginEvidenceAt) := by
  constructor
  · intro setup
    exact False.elim setup.1
  constructor
  · intro identified
    exact False.elim (identified ())
  · intro direct
    exact direct.1.1

theorem completed_result_exhibits_nonvacuous_kaluza_klein_tower_origin :
    completedModel.NonvacuousKaluzaKleinTowerOriginEvidenceAt :=
  completedContext
    |>.established_tower_origin_evidence_exhibits_nonvacuous_kaluza_klein_tower_origin
      completedResult

def rejectingInterpretation :
    KaluzaKleinTowerInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesKaluzaKleinTowerModel := fun _ _ => False
  kaluzaKleinTowerModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_technical_route_does_not_supply_theory_model_grounding :
    completedContext.EstablishedKaluzaKleinTowerOriginEvidenceAt
        completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () completedModel := by
  refine ⟨completedResult, ?_⟩
  intro grounding
  have rejected := grounding.1.1
  simp [toTheoryModelContext, rejectingInterpretation,
    kaluzaKleinTowerTheoryAt] at rejected

def groundingWithoutRouteContext :
    KaluzaKleinTowerContext
      Unit Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      chargeQuantizedFor := fun _ _ => False
      nonperturbativeStateIn := fun _ _ _ => False
      carriesCharge := fun _ _ => False
      protectedMassAt := fun _ _ _ => False
      lowerMassCalculatedAt := fun _ _ _ => False
      kaluzaKleinModeAt := fun _ _ _ _ _ => False
      kaluzaKleinMassCalculatedAt := fun _ _ _ _ => False
      sameChargeAndMassData := fun _ _ _ _ => False
      identifiedAsSamePhysicalState := fun _ _ => False
      supportsCompactifiedOrigin := fun _ _ _ _ => False }

def groundingWithoutRouteModel := groundingWithoutRouteContext.modelAt

/--
The selected compactification can realize the higher/lower description pair
while no calculated higher-dimensional tower supports the reduction.
-/
theorem
    compactification_setup_without_higher_tower_support_does_not_realize_derivational_reduction :
    groundingWithoutRouteModel.toCompactificationReductionContext.realizes
        groundingWithoutRouteModel.selectedHigherDimensionalDescription
          groundingWithoutRouteModel.selectedLowerDimensionalDescription ∧
      ¬groundingWithoutRouteModel.DirectCompactificationTowerDerivationalReductionAt := by
  refine
    ⟨⟨rfl, rfl, trivial, trivial, trivial, trivial, trivial⟩, ?_⟩
  intro reduction
  exact ((reduction.2.2.1.2.2.1 ()).1)

def acceptingInterpretation :
    KaluzaKleinTowerInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesKaluzaKleinTowerModel := fun _ _ => True
  kaluzaKleinTowerModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def directOutputsAtUnselectedDescriptionContext :
    KaluzaKleinTowerContext
      Bool Unit Unit Unit Unit Unit Unit where
  selectedLowerDescription := false
  selectedHigherDescription := true
  selectedSystem := ()
  selectedCompactification := ()
  selectedLowerRegime := ()
  selectedHigherRegime := ()
  selectedLowerStateAt := fun _ => ()
  selectedKaluzaKleinStateAt := fun _ => ()
  selectedMassAt := fun _ => ()
  validity := { validAt := fun _ _ => True }
  describes := fun _ _ _ => True
  compactifiesTo := fun _ _ _ _ => True
  chargeQuantizedFor := fun _ _ => True
  nonperturbativeStateIn := fun _ _ _ => True
  carriesCharge := fun _ _ => True
  protectedMassAt := fun _ _ _ => True
  lowerMassCalculatedAt := fun _ _ _ => True
  kaluzaKleinModeAt := fun _ _ _ _ _ => True
  kaluzaKleinMassCalculatedAt := fun _ _ _ _ => True
  sameChargeAndMassData := fun _ _ _ _ => True
  identifiedAsSamePhysicalState := fun _ _ => True
  supportsCompactifiedOrigin := fun _ _ _ _ => True

def directOutputsOnUnselectedDescriptionModel :=
  { directOutputsAtUnselectedDescriptionContext.modelAt with
      lowerDescription := true }

def directOutputsAcceptingInterpretation :
    KaluzaKleinTowerInterpretation
      Unit Unit Bool Unit Unit Unit Unit Unit Unit where
  theoryUsesKaluzaKleinTowerModel := fun _ _ => True
  kaluzaKleinTowerModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem direct_tower_outputs_without_selected_setup_cannot_ground :
    KaluzaKleinTowerModel.NonvacuousKaluzaKleinTowerOriginEvidenceAt
        directOutputsOnUnselectedDescriptionModel ∧
      ¬directOutputsAtUnselectedDescriptionContext.SelectedCompactificationSetupAt
        directOutputsOnUnselectedDescriptionModel ∧
      (¬(directOutputsAtUnselectedDescriptionContext
        |>.EstablishedKaluzaKleinTowerOriginEvidenceAt
          directOutputsOnUnselectedDescriptionModel)) ∧
        ¬directOutputsAtUnselectedDescriptionContext.TheoryModelGroundingAt
          directOutputsAcceptingInterpretation () ()
            directOutputsOnUnselectedDescriptionModel := by
  have direct :
      KaluzaKleinTowerModel.NonvacuousKaluzaKleinTowerOriginEvidenceAt
        directOutputsOnUnselectedDescriptionModel := by
    simp [KaluzaKleinTowerModel.NonvacuousKaluzaKleinTowerOriginEvidenceAt,
      KaluzaKleinTowerModel.CompactificationSetupData,
      KaluzaKleinTowerModel.ProtectedNonperturbativeTowerCalculation,
      KaluzaKleinTowerModel.KaluzaKleinTowerCalculation,
      KaluzaKleinTowerModel.TowerMatchingCalculation,
      KaluzaKleinTowerModel.CalculatedProtectedTower,
      KaluzaKleinTowerModel.CalculatedKaluzaKleinTower,
      KaluzaKleinTowerModel.IdentifiedTower,
      directOutputsOnUnselectedDescriptionModel,
      directOutputsAtUnselectedDescriptionContext, modelAt]
  have noSetup :
      ¬directOutputsAtUnselectedDescriptionContext.SelectedCompactificationSetupAt
        directOutputsOnUnselectedDescriptionModel := by
    intro setup
    have lowerDescriptionEquality :=
      congrArg (fun model => model.lowerDescription) setup.1
    simp [directOutputsOnUnselectedDescriptionModel,
      directOutputsAtUnselectedDescriptionContext, modelAt]
      at lowerDescriptionEquality
  refine ⟨direct, noSetup, (fun established => noSetup established.1), ?_⟩
  intro grounding
  exact noSetup
    (directOutputsAtUnselectedDescriptionContext
      |>.theory_model_grounding_exposes_selected_compactification_setup
        grounding)

def groundingWithoutTechnicalRoute :
    groundingWithoutRouteContext.TheoryModelGroundingAt
      acceptingInterpretation () () groundingWithoutRouteModel :=
  groundingWithoutRouteContext.theory_model_inputs_establish_grounding
    acceptingInterpretation
      ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩ trivial trivial
      (fun _ _ => trivial) (fun _ _ => trivial)

theorem theory_model_grounding_does_not_supply_the_tower_route :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        acceptingInterpretation () () groundingWithoutRouteModel ∧
      ¬groundingWithoutRouteContext.KaluzaKleinTowerRouteApplicableAt
        groundingWithoutRouteModel := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact (route.2.1 ()).1

theorem theory_and_world_claims_do_not_reconstruct_the_tower_route :
    (∀ claim,
      acceptingInterpretation.theoryClaim
        () groundingWithoutRouteModel claim ∧
      acceptingInterpretation.physicalClaim
        () groundingWithoutRouteModel claim) ∧
      ¬groundingWithoutRouteContext.KaluzaKleinTowerRouteApplicableAt
        groundingWithoutRouteModel := by
  refine ⟨fun _ => ⟨trivial, trivial⟩, ?_⟩
  exact theory_model_grounding_does_not_supply_the_tower_route.2

def compactificationActivityContext :
    KaluzaKleinTowerContext
      Unit Unit Unit Unit Unit Bool Unit where
  selectedLowerDescription := ()
  selectedHigherDescription := ()
  selectedSystem := ()
  selectedCompactification := false
  selectedLowerRegime := ()
  selectedHigherRegime := ()
  selectedLowerStateAt := fun _ => ()
  selectedKaluzaKleinStateAt := fun _ => ()
  selectedMassAt := fun _ => ()
  validity := { validAt := fun _ _ => True }
  describes := fun _ _ _ => True
  compactifiesTo := fun _ compactification _ _ => compactification = false
  chargeQuantizedFor := fun _ _ => True
  nonperturbativeStateIn := fun _ _ _ => True
  carriesCharge := fun _ _ => True
  protectedMassAt := fun _ _ _ => True
  lowerMassCalculatedAt := fun _ _ _ => True
  kaluzaKleinModeAt :=
    fun _ _ compactification _ _ => compactification = false
  kaluzaKleinMassCalculatedAt :=
    fun _ _ compactification _ => compactification = false
  sameChargeAndMassData := fun _ _ _ _ => True
  identifiedAsSamePhysicalState := fun _ _ => True
  supportsCompactifiedOrigin :=
    fun _ _ compactification _ => compactification = false

def compactificationActivityModel := compactificationActivityContext.modelAt

def changedCompactificationModel :
    KaluzaKleinTowerModel Unit Unit Unit Unit Unit Bool Unit :=
  { compactificationActivityModel with compactification := true }

/-- The selected compactification is consumed by the physical setup, the
Kaluza-Klein calculation, and the origin conclusion; it is not a nominal
route label retained only by exact model equality. -/
theorem selected_compactification_is_semantically_active :
    compactificationActivityContext.CompactificationSetupDataAt
        compactificationActivityModel ∧
      compactificationActivityContext.KaluzaKleinTowerCalculationAt
          compactificationActivityModel ∧
        compactificationActivityModel.supportsCompactifiedOrigin
            compactificationActivityModel.lowerDescription
            compactificationActivityModel.higherDescription
            compactificationActivityModel.compactification
            compactificationActivityModel.system ∧
          ¬compactificationActivityContext.CompactificationSetupDataAt
            changedCompactificationModel ∧
          ¬compactificationActivityContext.KaluzaKleinTowerCalculationAt
            changedCompactificationModel ∧
          ¬changedCompactificationModel.supportsCompactifiedOrigin
            changedCompactificationModel.lowerDescription
            changedCompactificationModel.higherDescription
            changedCompactificationModel.compactification
            changedCompactificationModel.system := by
  simp [CompactificationSetupDataAt, KaluzaKleinTowerCalculationAt,
    KaluzaKleinTowerModel.CompactificationSetupData,
    KaluzaKleinTowerModel.KaluzaKleinTowerCalculation,
    compactificationActivityModel, changedCompactificationModel,
    compactificationActivityContext, modelAt]

namespace ModelSensitivity

def sensitivityContext :
    KaluzaKleinTowerContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedLowerDescription := false
  selectedHigherDescription := false
  selectedSystem := false
  selectedCompactification := false
  selectedLowerRegime := false
  selectedHigherRegime := false
  selectedLowerStateAt := fun _ => false
  selectedKaluzaKleinStateAt := fun _ => false
  selectedMassAt := fun _ => false
  validity := {
    validAt := fun description regime =>
      description = false ∧ regime = false
  }
  describes := fun description system regime =>
    description = false ∧ system = false ∧ regime = false
  compactifiesTo := fun higher compactification lower regime =>
    higher = false ∧ compactification = false ∧ lower = false ∧
      regime = false
  chargeQuantizedFor := fun system _charge => system = false
  nonperturbativeStateIn := fun state system regime =>
    state = false ∧ system = false ∧ regime = false
  carriesCharge := fun state _charge => state = false
  protectedMassAt := fun state mass regime =>
    state = false ∧ mass = false ∧ regime = false
  lowerMassCalculatedAt := fun state mass regime =>
    state = false ∧ mass = false ∧ regime = false
  kaluzaKleinModeAt := fun state higher compactification _charge regime =>
    state = false ∧ higher = false ∧ compactification = false ∧
      regime = false
  kaluzaKleinMassCalculatedAt := fun state mass compactification regime =>
    state = false ∧ mass = false ∧ compactification = false ∧
      regime = false
  sameChargeAndMassData := fun lowerState kaluzaKleinState _charge mass =>
    lowerState = false ∧ kaluzaKleinState = false ∧ mass = false
  identifiedAsSamePhysicalState := fun lowerState kaluzaKleinState =>
    lowerState = false ∧ kaluzaKleinState = false
  supportsCompactifiedOrigin :=
    fun lower higher compactification system =>
      lower = false ∧ higher = false ∧ compactification = false ∧
        system = false

def sensitivityModel := sensitivityContext.modelAt

inductive IndexMutation where
  | lowerDescription
  | higherDescription
  | system
  | compactification
  | lowerRegime
  | higherRegime
  | lowerStateAt
  | kaluzaKleinStateAt
  | massAt
deriving DecidableEq, Repr

def mutateIndex : IndexMutation ->
    KaluzaKleinTowerModel Bool Bool Bool Bool Bool Bool Bool
  | .lowerDescription => { sensitivityModel with lowerDescription := true }
  | .higherDescription => { sensitivityModel with higherDescription := true }
  | .system => { sensitivityModel with system := true }
  | .compactification => { sensitivityModel with compactification := true }
  | .lowerRegime => { sensitivityModel with lowerRegime := true }
  | .higherRegime => { sensitivityModel with higherRegime := true }
  | .lowerStateAt =>
      { sensitivityModel with lowerStateAt := fun _ => true }
  | .kaluzaKleinStateAt =>
      { sensitivityModel with kaluzaKleinStateAt := fun _ => true }
  | .massAt => { sensitivityModel with massAt := fun _ => true }

theorem every_selected_index_is_semantically_observable :
    ∀ mutation,
      ¬sensitivityContext.SelectedKaluzaKleinTowerSemanticsAt
        (mutateIndex mutation) := by
  intro mutation selected
  change mutateIndex mutation = sensitivityModel at selected
  cases mutation with
  | lowerDescription =>
      have h := congrArg KaluzaKleinTowerModel.lowerDescription selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | higherDescription =>
      have h := congrArg KaluzaKleinTowerModel.higherDescription selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | system =>
      have h := congrArg KaluzaKleinTowerModel.system selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | compactification =>
      have h := congrArg KaluzaKleinTowerModel.compactification selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | lowerRegime =>
      have h := congrArg KaluzaKleinTowerModel.lowerRegime selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | higherRegime =>
      have h := congrArg KaluzaKleinTowerModel.higherRegime selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | lowerStateAt =>
      have h := congrArg (fun model => model.lowerStateAt false) selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | kaluzaKleinStateAt =>
      have h := congrArg (fun model => model.kaluzaKleinStateAt false) selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h
  | massAt =>
      have h := congrArg (fun model => model.massAt false) selected
      simp [mutateIndex, sensitivityModel, sensitivityContext, modelAt] at h

inductive RelationMutation where
  | validAt
  | describes
  | compactifiesTo
  | chargeQuantizedFor
  | nonperturbativeStateIn
  | carriesCharge
  | protectedMassAt
  | lowerMassCalculatedAt
  | kaluzaKleinModeAt
  | kaluzaKleinMassCalculatedAt
  | sameChargeAndMassData
  | identifiedAsSamePhysicalState
  | supportsCompactifiedOrigin
deriving DecidableEq, Repr

def mutateRelation : RelationMutation ->
    KaluzaKleinTowerModel Bool Bool Bool Bool Bool Bool Bool
  | .validAt => { sensitivityModel with validAt := fun _ _ => False }
  | .describes => { sensitivityModel with describes := fun _ _ _ => False }
  | .compactifiesTo =>
      { sensitivityModel with compactifiesTo := fun _ _ _ _ => False }
  | .chargeQuantizedFor =>
      { sensitivityModel with chargeQuantizedFor := fun _ _ => False }
  | .nonperturbativeStateIn =>
      { sensitivityModel with nonperturbativeStateIn := fun _ _ _ => False }
  | .carriesCharge =>
      { sensitivityModel with carriesCharge := fun _ _ => False }
  | .protectedMassAt =>
      { sensitivityModel with protectedMassAt := fun _ _ _ => False }
  | .lowerMassCalculatedAt =>
      { sensitivityModel with lowerMassCalculatedAt := fun _ _ _ => False }
  | .kaluzaKleinModeAt =>
      { sensitivityModel with kaluzaKleinModeAt := fun _ _ _ _ _ => False }
  | .kaluzaKleinMassCalculatedAt =>
      { sensitivityModel with
          kaluzaKleinMassCalculatedAt := fun _ _ _ _ => False }
  | .sameChargeAndMassData =>
      { sensitivityModel with sameChargeAndMassData := fun _ _ _ _ => False }
  | .identifiedAsSamePhysicalState =>
      { sensitivityModel with
          identifiedAsSamePhysicalState := fun _ _ => False }
  | .supportsCompactifiedOrigin =>
      { sensitivityModel with
          supportsCompactifiedOrigin := fun _ _ _ _ => False }

theorem every_route_relation_is_semantically_observable :
    ∀ mutation,
      ¬sensitivityContext.SelectedKaluzaKleinTowerSemanticsAt
        (mutateRelation mutation) := by
  intro mutation selected
  change mutateRelation mutation = sensitivityModel at selected
  cases mutation with
  | validAt =>
      have h := congrArg (fun model => model.validAt false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | describes =>
      have h := congrArg (fun model => model.describes false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | compactifiesTo =>
      have h :=
        congrArg (fun model => model.compactifiesTo false false false false)
          selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | chargeQuantizedFor =>
      have h :=
        congrArg (fun model => model.chargeQuantizedFor false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | nonperturbativeStateIn =>
      have h :=
        congrArg (fun model => model.nonperturbativeStateIn false false false)
          selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | carriesCharge =>
      have h := congrArg (fun model => model.carriesCharge false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | protectedMassAt =>
      have h :=
        congrArg (fun model => model.protectedMassAt false false false) selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | lowerMassCalculatedAt =>
      have h :=
        congrArg (fun model => model.lowerMassCalculatedAt false false false)
          selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | kaluzaKleinModeAt =>
      have h :=
        congrArg
          (fun model => model.kaluzaKleinModeAt false false false false false)
          selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | kaluzaKleinMassCalculatedAt =>
      have h :=
        congrArg
          (fun model =>
            model.kaluzaKleinMassCalculatedAt false false false false)
          selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | sameChargeAndMassData =>
      have h :=
        congrArg
          (fun model => model.sameChargeAndMassData false false false false)
          selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | identifiedAsSamePhysicalState =>
      have h :=
        congrArg
          (fun model => model.identifiedAsSamePhysicalState false false)
          selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h
  | supportsCompactifiedOrigin =>
      have h :=
        congrArg
          (fun model => model.supportsCompactifiedOrigin false false false false)
          selected
      simp [mutateRelation, sensitivityModel, sensitivityContext, modelAt] at h

/--
Each selected datum is consumed by the direct physical endpoint, not merely
retained by exact equality to the context-selected record.
-/
theorem every_selected_index_directly_changes_nonvacuous_tower_origin :
    ∀ mutation,
      sensitivityModel.NonvacuousKaluzaKleinTowerOriginEvidenceAt ∧
        ¬(mutateIndex mutation
          |>.NonvacuousKaluzaKleinTowerOriginEvidenceAt) := by
  intro mutation
  cases mutation <;>
    simp [KaluzaKleinTowerModel.NonvacuousKaluzaKleinTowerOriginEvidenceAt,
      KaluzaKleinTowerModel.CompactificationSetupData,
      KaluzaKleinTowerModel.ProtectedNonperturbativeTowerCalculation,
      KaluzaKleinTowerModel.KaluzaKleinTowerCalculation,
      KaluzaKleinTowerModel.TowerMatchingCalculation,
      KaluzaKleinTowerModel.CalculatedProtectedTower,
      KaluzaKleinTowerModel.CalculatedKaluzaKleinTower,
      KaluzaKleinTowerModel.IdentifiedTower,
      mutateIndex, sensitivityModel, sensitivityContext, modelAt]

/--
Each relation family is likewise consumed by the direct endpoint. Replacing
any one family by a false relation breaks completed tower-origin evidence.
-/
theorem every_route_relation_directly_changes_nonvacuous_tower_origin :
    ∀ mutation,
      sensitivityModel.NonvacuousKaluzaKleinTowerOriginEvidenceAt ∧
        ¬(mutateRelation mutation
          |>.NonvacuousKaluzaKleinTowerOriginEvidenceAt) := by
  intro mutation
  cases mutation <;>
    simp [KaluzaKleinTowerModel.NonvacuousKaluzaKleinTowerOriginEvidenceAt,
      KaluzaKleinTowerModel.CompactificationSetupData,
      KaluzaKleinTowerModel.ProtectedNonperturbativeTowerCalculation,
      KaluzaKleinTowerModel.KaluzaKleinTowerCalculation,
      KaluzaKleinTowerModel.TowerMatchingCalculation,
      KaluzaKleinTowerModel.CalculatedProtectedTower,
      KaluzaKleinTowerModel.CalculatedKaluzaKleinTower,
      KaluzaKleinTowerModel.IdentifiedTower,
      mutateRelation, sensitivityModel, sensitivityContext, modelAt]

end ModelSensitivity

inductive PhysicalKaluzaKleinTowerSource where
  | townsend1995RegularMagneticSixbrane
  | witten1995StrongCouplingRRParticles
deriving DecidableEq, Repr

structure PhysicalKaluzaKleinTowerReadout where
  source : PhysicalKaluzaKleinTowerSource
  lowerSpacetimeDimension : Nat
  liftedSpacetimeDimension : Nat
  selectedModeNumber : Nat
  selectedRRChargeUnits : Nat
  compactificationRadius : Nat
  selectedMassNumerator : Nat
  selectedMassDenominator : Nat
  stringCoupling : Nat
  bpsMassCoefficient : Nat
  weakStringCoupling : Nat
  weakCouplingMassNumerator : Nat
  weakCouplingMassDenominator : Nat
  strongStringCoupling : Nat
  strongCouplingMassNumerator : Nat
  strongCouplingMassDenominator : Nat
  sixbraneFiberParameter : Nat
  sixbraneFiberPeriod : Nat
  regularElevenDimensionalMagneticSixbraneSelected : Bool
  explicitTowerIdentificationAssumptionRetained : Bool
  identificationProvedFromChargeAndMassAlone : Bool
  couplingRadiusScalingDerivedInsideTowerComponent : Bool
  decompactificationProvedFromTowerAlone : Bool

def physicalTownsend1995MagneticSixbraneTower :
    PhysicalKaluzaKleinTowerReadout where
  source := .townsend1995RegularMagneticSixbrane
  lowerSpacetimeDimension := 10
  liftedSpacetimeDimension := 11
  selectedModeNumber := 2
  selectedRRChargeUnits := 2
  compactificationRadius := 2
  selectedMassNumerator := 1
  selectedMassDenominator := 1
  stringCoupling := 2
  bpsMassCoefficient := 1
  weakStringCoupling := 1
  weakCouplingMassNumerator := 2
  weakCouplingMassDenominator := 1
  strongStringCoupling := 4
  strongCouplingMassNumerator := 1
  strongCouplingMassDenominator := 2
  sixbraneFiberParameter := 1
  sixbraneFiberPeriod := 4
  regularElevenDimensionalMagneticSixbraneSelected := true
  explicitTowerIdentificationAssumptionRetained := true
  identificationProvedFromChargeAndMassAlone := false
  couplingRadiusScalingDerivedInsideTowerComponent := false
  decompactificationProvedFromTowerAlone := false

def physicalWitten1995StrongCouplingRRTower :
    PhysicalKaluzaKleinTowerReadout where
  source := .witten1995StrongCouplingRRParticles
  lowerSpacetimeDimension := 10
  liftedSpacetimeDimension := 11
  selectedModeNumber := 4
  selectedRRChargeUnits := 4
  compactificationRadius := 4
  selectedMassNumerator := 1
  selectedMassDenominator := 1
  stringCoupling := 8
  bpsMassCoefficient := 2
  weakStringCoupling := 2
  weakCouplingMassNumerator := 4
  weakCouplingMassDenominator := 1
  strongStringCoupling := 16
  strongCouplingMassNumerator := 1
  strongCouplingMassDenominator := 2
  sixbraneFiberParameter := 0
  sixbraneFiberPeriod := 0
  regularElevenDimensionalMagneticSixbraneSelected := false
  explicitTowerIdentificationAssumptionRetained := true
  identificationProvedFromChargeAndMassAlone := false
  couplingRadiusScalingDerivedInsideTowerComponent := false
  decompactificationProvedFromTowerAlone := false

def PhysicalIdentifiedKaluzaKleinTowerAt
    (readout : PhysicalKaluzaKleinTowerReadout) : Prop :=
  readout.lowerSpacetimeDimension = 10 ∧
    readout.liftedSpacetimeDimension = 11 ∧
      readout.selectedModeNumber > 0 ∧
        readout.selectedModeNumber = readout.selectedRRChargeUnits ∧
          readout.compactificationRadius > 0 ∧
            readout.selectedMassDenominator > 0 ∧
              readout.selectedMassNumerator *
                  readout.compactificationRadius =
                readout.selectedModeNumber *
                  readout.selectedMassDenominator ∧
                readout.selectedMassNumerator * readout.stringCoupling =
                    readout.bpsMassCoefficient *
                      readout.selectedRRChargeUnits *
                        readout.selectedMassDenominator ∧
                  readout.explicitTowerIdentificationAssumptionRetained =
                      true ∧
                    readout.identificationProvedFromChargeAndMassAlone =
                        false ∧
                      readout.couplingRadiusScalingDerivedInsideTowerComponent =
                          false ∧
                        readout.decompactificationProvedFromTowerAlone =
                          false

def PhysicalTownsendMagneticSixbraneTowerAt
    (readout : PhysicalKaluzaKleinTowerReadout) : Prop :=
  readout.source = .townsend1995RegularMagneticSixbrane ∧
    PhysicalIdentifiedKaluzaKleinTowerAt readout ∧
      readout.regularElevenDimensionalMagneticSixbraneSelected = true ∧
        readout.sixbraneFiberParameter > 0 ∧
          readout.sixbraneFiberPeriod = 4 * readout.sixbraneFiberParameter

def PhysicalWittenStrongCouplingRRTowerAt
    (readout : PhysicalKaluzaKleinTowerReadout) : Prop :=
  readout.source = .witten1995StrongCouplingRRParticles ∧
    PhysicalIdentifiedKaluzaKleinTowerAt readout ∧
      readout.weakStringCoupling < readout.stringCoupling ∧
        readout.stringCoupling < readout.strongStringCoupling ∧
          readout.weakCouplingMassDenominator > 0 ∧
            readout.strongCouplingMassDenominator > 0 ∧
              readout.weakCouplingMassNumerator *
                  readout.weakStringCoupling =
                readout.bpsMassCoefficient *
                  readout.selectedRRChargeUnits *
                    readout.weakCouplingMassDenominator ∧
                readout.strongCouplingMassNumerator *
                    readout.strongStringCoupling =
                  readout.bpsMassCoefficient *
                    readout.selectedRRChargeUnits *
                      readout.strongCouplingMassDenominator ∧
                  readout.weakCouplingMassNumerator *
                      readout.selectedMassDenominator >
                    readout.selectedMassNumerator *
                      readout.weakCouplingMassDenominator ∧
                    readout.selectedMassNumerator *
                        readout.strongCouplingMassDenominator >
                      readout.strongCouplingMassNumerator *
                        readout.selectedMassDenominator

theorem physical_townsend_magnetic_sixbrane_tower_is_nonvacuous :
    PhysicalTownsendMagneticSixbraneTowerAt
      physicalTownsend1995MagneticSixbraneTower := by
  simp [PhysicalTownsendMagneticSixbraneTowerAt,
    PhysicalIdentifiedKaluzaKleinTowerAt,
    physicalTownsend1995MagneticSixbraneTower]

theorem physical_witten_strong_coupling_rr_tower_is_nonvacuous :
    PhysicalWittenStrongCouplingRRTowerAt
      physicalWitten1995StrongCouplingRRTower := by
  simp [PhysicalWittenStrongCouplingRRTowerAt,
    PhysicalIdentifiedKaluzaKleinTowerAt,
    physicalWitten1995StrongCouplingRRTower]

def physicalTownsendWrongMagneticFiberPeriod :
    PhysicalKaluzaKleinTowerReadout :=
  { physicalTownsend1995MagneticSixbraneTower with
    sixbraneFiberPeriod := 2 }

def physicalWittenWrongRRKaluzaKleinMass :
    PhysicalKaluzaKleinTowerReadout :=
  { physicalWitten1995StrongCouplingRRTower with
    selectedMassNumerator := 2 }

def physicalWittenIdentificationWithoutBridge :
    PhysicalKaluzaKleinTowerReadout :=
  { physicalWitten1995StrongCouplingRRTower with
    explicitTowerIdentificationAssumptionRetained := false }

def physicalWittenTowerDecompactificationOverclaim :
    PhysicalKaluzaKleinTowerReadout :=
  { physicalWitten1995StrongCouplingRRTower with
    decompactificationProvedFromTowerAlone := true }

theorem physical_kk_towers_reject_wrong_masses_fiber_periods_and_scope :
    ¬PhysicalTownsendMagneticSixbraneTowerAt
        physicalTownsendWrongMagneticFiberPeriod ∧
      ¬PhysicalWittenStrongCouplingRRTowerAt
        physicalWittenWrongRRKaluzaKleinMass ∧
        ¬PhysicalWittenStrongCouplingRRTowerAt
          physicalWittenIdentificationWithoutBridge ∧
          ¬PhysicalWittenStrongCouplingRRTowerAt
            physicalWittenTowerDecompactificationOverclaim := by
  simp [PhysicalTownsendMagneticSixbraneTowerAt,
    PhysicalWittenStrongCouplingRRTowerAt,
    PhysicalIdentifiedKaluzaKleinTowerAt,
    physicalTownsendWrongMagneticFiberPeriod,
    physicalWittenWrongRRKaluzaKleinMass,
    physicalWittenIdentificationWithoutBridge,
    physicalWittenTowerDecompactificationOverclaim,
    physicalTownsend1995MagneticSixbraneTower,
    physicalWitten1995StrongCouplingRRTower]

theorem
    kk_towers_distinguish_regular_sixbrane_fibers_inverse_coupling_masses_and_scope :
    PhysicalTownsendMagneticSixbraneTowerAt
        physicalTownsend1995MagneticSixbraneTower ∧
      PhysicalWittenStrongCouplingRRTowerAt
        physicalWitten1995StrongCouplingRRTower ∧
        physicalTownsend1995MagneticSixbraneTower.sixbraneFiberPeriod = 4 ∧
          physicalWitten1995StrongCouplingRRTower.selectedModeNumber = 4 ∧
            physicalWitten1995StrongCouplingRRTower.stringCoupling = 8 ∧
              physicalWitten1995StrongCouplingRRTower.weakCouplingMassNumerator =
                  4 ∧
                physicalWitten1995StrongCouplingRRTower.strongCouplingMassDenominator =
                    2 ∧
                  ¬PhysicalTownsendMagneticSixbraneTowerAt
                    physicalTownsendWrongMagneticFiberPeriod ∧
                    ¬PhysicalWittenStrongCouplingRRTowerAt
                      physicalWittenTowerDecompactificationOverclaim := by
  simp [PhysicalTownsendMagneticSixbraneTowerAt,
    PhysicalWittenStrongCouplingRRTowerAt,
    PhysicalIdentifiedKaluzaKleinTowerAt,
    physicalTownsendWrongMagneticFiberPeriod,
    physicalWittenTowerDecompactificationOverclaim,
    physicalTownsend1995MagneticSixbraneTower,
    physicalWitten1995StrongCouplingRRTower]

end Countermodels

end KaluzaKleinTowerContext

end PhysicsLogic.Framework
