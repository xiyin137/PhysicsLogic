import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ReductionAndEmergence
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Black-Hole Microstate Entropy

Strominger-Vafa 1996, Callan-Maldacena 1996, and Horowitz-Strominger 1996
independently use one narrow logical pattern. A macroscopic gravitational
description and a microscopic state-counting description are valid in stated
regimes and represent the same conserved charge-and-energy sector. Separate
paper-local calculations produce their entropy values. A further paper-local
bridge controls comparison of the descriptions, and a final calculation
establishes the paper's stated kind of agreement.

The proof-free shared model retains the two descriptions, selected sector,
two regimes, two entropy values, and all nine proposition-valued relation
families used by that route. Thus matching values or labels cannot substitute
for the physical validity, sector-identification, calculation, comparison,
and agreement semantics supplied by the original paper.

The agreement relation remains abstract because the papers assert different
scopes: extremal equality, leading near-extremal equality, or leading
large-charge agreement. This module does not define a black hole, horizon,
D-brane, BPS state, Cardy formula, coupling interpolation, or information
loss. It also does not infer physical identity from numerical equality alone.
Theory/model/world grounding is established independently of the technical
entropy-match route and combined with that route only in the grounded result.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uMacroDescription uMicroDescription uSector uEntropy uRegime uTheory uWorld
  uDerivation

/-- The selected microscopic state-counting side of an entropy comparison. -/
structure MicroscopicStateCountingDescription
    (MicroDescription : Type uMicroDescription)
    (Sector : Type uSector)
    (Entropy : Type uEntropy)
    (Regime : Type uRegime) where
  description : MicroDescription
  sector : Sector
  entropy : Entropy
  regime : Regime

/-!
The source-sensitive reduction retains the selected microscopic counting
description together with one typed paper-local derivation and its
proposition-valued realization relation. It stores no entropy calculation,
comparison, or agreement proof.
-/
structure BlackHoleMicrostateEntropyDerivationSourceConstraint
    (MicroDescription : Type uMicroDescription)
    (Sector : Type uSector)
    (Entropy : Type uEntropy)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  microscopicStateCounting :
    MicroscopicStateCountingDescription
      MicroDescription Sector Entropy Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- The selected macroscopic black-hole side of an entropy comparison. -/
structure MacroscopicBlackHoleEntropyDescription
    (MacroDescription : Type uMacroDescription)
    (Sector : Type uSector)
    (Entropy : Type uEntropy)
    (Regime : Type uRegime) where
  description : MacroDescription
  sector : Sector
  entropy : Entropy
  regime : Regime

/-- The two-regime entropy agreement obtained for one conserved sector. -/
structure ScopedBlackHoleEntropyAgreement
    (Sector : Type uSector)
    (Entropy : Type uEntropy)
    (Regime : Type uRegime) where
  sector : Sector
  macroscopicEntropy : Entropy
  microscopicEntropy : Entropy
  macroscopicRegime : Regime
  microscopicRegime : Regime

/--
Proof-free data selected by one macroscopic/microscopic entropy match.

The model retains seven selected physical indices and all nine relation
families used by the shared route. It stores no proof of validity,
calculation, comparison control, agreement, or route applicability.
-/
structure BlackHoleMicrostateEntropyModel
    (MacroDescription : Type uMacroDescription)
    (MicroDescription : Type uMicroDescription)
    (Sector : Type uSector)
    (Entropy : Type uEntropy)
    (Regime : Type uRegime) where
  macroscopicDescription : MacroDescription
  microscopicDescription : MicroDescription
  sector : Sector
  macroscopicRegime : Regime
  microscopicRegime : Regime
  macroscopicEntropy : Entropy
  microscopicEntropy : Entropy
  macroscopicValidAt : MacroDescription → Regime → Prop
  microscopicValidAt : MicroDescription → Regime → Prop
  macroscopicDescriptionRepresentsSector :
    MacroDescription → Sector → Regime → Prop
  microscopicDescriptionRepresentsSector :
    MicroDescription → Sector → Regime → Prop
  descriptionsRepresentSameConservedSector :
    MacroDescription → MicroDescription → Sector → Prop
  macroscopicEntropyCalculated :
    MacroDescription → Sector → Regime → Entropy → Prop
  microscopicEntropyCalculated :
    MicroDescription → Sector → Regime → Entropy → Prop
  comparisonControlled :
    MacroDescription → MicroDescription → Sector → Regime → Regime → Prop
  entropyAgreementCalculated :
    Sector → Entropy → Entropy → Prop

/--
Proof-free constraint selecting one exact black-hole microstate entropy model.
It stores no validity, calculation, comparison, route, agreement, or
established-match proof.
-/
structure BlackHoleMicrostateEntropyMatchConstraint
    (MacroDescription : Type uMacroDescription)
    (MicroDescription : Type uMicroDescription)
    (Sector : Type uSector)
    (Entropy : Type uEntropy)
    (Regime : Type uRegime) where
  model :
    BlackHoleMicrostateEntropyModel
      MacroDescription MicroDescription Sector Entropy Regime

/--
The selected entropy-match constraint together with one typed paper-local
microscopic counting derivation. The source relation stores no proof and
keeps distinct microscopic constructions from collapsing into one anonymous
entropy route.
-/
structure BlackHoleMicrostateEntropyMatchDerivationConstraint
    (MacroDescription : Type uMacroDescription)
    (MicroDescription : Type uMicroDescription)
    (Sector : Type uSector)
    (Entropy : Type uEntropy)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  entropyConstraint :
    BlackHoleMicrostateEntropyMatchConstraint
      MacroDescription MicroDescription Sector Entropy Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/-- A paper-local theory together with the selected entropy-match model. -/
structure BlackHoleMicrostateEntropyTheory
    (Theory : Type uTheory)
    (MacroDescription : Type uMacroDescription)
    (MicroDescription : Type uMicroDescription)
    (Sector : Type uSector)
    (Entropy : Type uEntropy)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    BlackHoleMicrostateEntropyModel
      MacroDescription MicroDescription Sector Entropy Regime

/-- A represented world together with the selected entropy-match model. -/
structure BlackHoleMicrostateEntropyWorld
    (World : Type uWorld)
    (MacroDescription : Type uMacroDescription)
    (MicroDescription : Type uMicroDescription)
    (Sector : Type uSector)
    (Entropy : Type uEntropy)
    (Regime : Type uRegime) where
  world : World
  model :
    BlackHoleMicrostateEntropyModel
      MacroDescription MicroDescription Sector Entropy Regime

/-- Exactly the claims established by the repeated entropy-match route. -/
inductive BlackHoleMicrostateEntropyClaim where
  | selectedBlackHoleMicrostateEntropySemantics
  | selectedSameSectorDescriptions
  | macroscopicEntropyCalculation
  | macroscopicEntropyResult
  | microscopicEntropyCalculation
  | microscopicEntropyResult
  | comparisonControlCalculation
  | comparisonControl
  | entropyAgreementCalculation
  | scopedEntropyAgreement
  | routeApplicable
  | establishedMicrostateEntropyMatch
deriving DecidableEq, Repr

/-- Paper-local theory and world meanings for the shared entropy model. -/
structure BlackHoleMicrostateEntropyInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (MacroDescription : Type uMacroDescription)
    (MicroDescription : Type uMicroDescription)
    (Sector : Type uSector)
    (Entropy : Type uEntropy)
    (Regime : Type uRegime) where
  theoryUsesEntropyModel :
    Theory →
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime →
      Prop
  entropyModelRepresentsWorld :
    BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime →
      World → Prop
  theoryClaim :
    Theory →
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime →
      BlackHoleMicrostateEntropyClaim → Prop
  physicalClaim :
    World →
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime →
      BlackHoleMicrostateEntropyClaim → Prop

/--
The shared semantic boundary. Every physical identification, calculation,
and comparison remains an explicit proposition supplied by a paper-local
adapter.
-/
structure BlackHoleMicrostateEntropyContext
    (MacroDescription : Type uMacroDescription)
    (MicroDescription : Type uMicroDescription)
    (Sector : Type uSector)
    (Entropy : Type uEntropy)
    (Regime : Type uRegime) where
  selectedMacroscopicDescription : MacroDescription
  selectedMicroscopicDescription : MicroDescription
  selectedSector : Sector
  selectedMacroscopicRegime : Regime
  selectedMicroscopicRegime : Regime
  selectedMacroscopicEntropy : Entropy
  selectedMicroscopicEntropy : Entropy
  macroscopicValidity : ValidityContext MacroDescription Regime
  microscopicValidity : ValidityContext MicroDescription Regime
  macroscopicDescriptionRepresentsSector :
    MacroDescription → Sector → Regime → Prop
  microscopicDescriptionRepresentsSector :
    MicroDescription → Sector → Regime → Prop
  descriptionsRepresentSameConservedSector :
    MacroDescription → MicroDescription → Sector → Prop
  macroscopicEntropyCalculated :
    MacroDescription → Sector → Regime → Entropy → Prop
  microscopicEntropyCalculated :
    MicroDescription → Sector → Regime → Entropy → Prop
  /--
  The paper has stated enough control to make its own scoped comparison.
  This may be a protected transport theorem, a common controlled regime, or
  an explicitly qualified expectational bridge; the paper-local predicate
  must preserve which of these it is.
  -/
  comparisonControlled :
    MacroDescription → MicroDescription → Sector → Regime → Regime → Prop
  entropyAgreementCalculated :
    Sector → Entropy → Entropy → Prop

namespace BlackHoleMicrostateEntropyModel

variable
  {MacroDescription : Type uMacroDescription}
  {MicroDescription : Type uMicroDescription}
  {Sector : Type uSector}
  {Entropy : Type uEntropy}
  {Regime : Type uRegime}

def SelectedSameSectorDescriptions
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  model.macroscopicValidAt
      model.macroscopicDescription model.macroscopicRegime ∧
    model.microscopicValidAt
      model.microscopicDescription model.microscopicRegime ∧
    model.macroscopicDescriptionRepresentsSector
      model.macroscopicDescription model.sector model.macroscopicRegime ∧
    model.microscopicDescriptionRepresentsSector
      model.microscopicDescription model.sector model.microscopicRegime ∧
    model.descriptionsRepresentSameConservedSector
      model.macroscopicDescription model.microscopicDescription model.sector

def MacroscopicEntropyCalculation
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  model.SelectedSameSectorDescriptions →
    model.macroscopicEntropyCalculated
      model.macroscopicDescription model.sector
      model.macroscopicRegime model.macroscopicEntropy

def MicroscopicEntropyCalculation
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  model.SelectedSameSectorDescriptions →
    model.microscopicEntropyCalculated
      model.microscopicDescription model.sector
      model.microscopicRegime model.microscopicEntropy

def ComparisonControlCalculation
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  model.SelectedSameSectorDescriptions →
    model.macroscopicEntropyCalculated
        model.macroscopicDescription model.sector
          model.macroscopicRegime model.macroscopicEntropy →
      model.microscopicEntropyCalculated
          model.microscopicDescription model.sector
            model.microscopicRegime model.microscopicEntropy →
        model.comparisonControlled
          model.macroscopicDescription model.microscopicDescription
            model.sector model.macroscopicRegime model.microscopicRegime

def EntropyAgreementCalculation
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  model.SelectedSameSectorDescriptions →
    model.macroscopicEntropyCalculated
        model.macroscopicDescription model.sector
          model.macroscopicRegime model.macroscopicEntropy →
      model.microscopicEntropyCalculated
          model.microscopicDescription model.sector
            model.microscopicRegime model.microscopicEntropy →
        model.comparisonControlled
            model.macroscopicDescription model.microscopicDescription
              model.sector model.macroscopicRegime model.microscopicRegime →
          model.entropyAgreementCalculated
            model.sector model.macroscopicEntropy model.microscopicEntropy

def TechnicalRouteApplicable
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  model.SelectedSameSectorDescriptions ∧
    model.MacroscopicEntropyCalculation ∧
      model.MicroscopicEntropyCalculation ∧
        model.ComparisonControlCalculation ∧
          model.EntropyAgreementCalculation

/-
The direct physical content of a completed entropy comparison, without the
context-equality certificate or implication-valued calculation wrappers used
at paper boundaries. The same-sector setup and four outputs witness both
entropy calculations, comparison control, and the paper-scoped entropy
agreement at the selected indices.
-/
def NonvacuousBlackHoleMicrostateEntropyMatchAt
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  model.SelectedSameSectorDescriptions ∧
    model.macroscopicEntropyCalculated
        model.macroscopicDescription model.sector
          model.macroscopicRegime model.macroscopicEntropy ∧
      model.microscopicEntropyCalculated
          model.microscopicDescription model.sector
            model.microscopicRegime model.microscopicEntropy ∧
        model.comparisonControlled
            model.macroscopicDescription model.microscopicDescription
              model.sector model.macroscopicRegime model.microscopicRegime ∧
          model.entropyAgreementCalculated
            model.sector model.macroscopicEntropy model.microscopicEntropy

def selectedMicroscopicStateCountingDescription
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    MicroscopicStateCountingDescription
      MicroDescription Sector Entropy Regime where
  description := model.microscopicDescription
  sector := model.sector
  entropy := model.microscopicEntropy
  regime := model.microscopicRegime

/-- The exact source-sensitive microscopic derivation selected by this model. -/
def selectedBlackHoleMicrostateEntropyDerivationSourceConstraint
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    BlackHoleMicrostateEntropyDerivationSourceConstraint
      MicroDescription Sector Entropy Regime Derivation where
  microscopicStateCounting :=
    model.selectedMicroscopicStateCountingDescription
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedMacroscopicBlackHoleEntropyDescription
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    MacroscopicBlackHoleEntropyDescription
      MacroDescription Sector Entropy Regime where
  description := model.macroscopicDescription
  sector := model.sector
  entropy := model.macroscopicEntropy
  regime := model.macroscopicRegime

def selectedScopedBlackHoleEntropyAgreement
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    ScopedBlackHoleEntropyAgreement Sector Entropy Regime where
  sector := model.sector
  macroscopicEntropy := model.macroscopicEntropy
  microscopicEntropy := model.microscopicEntropy
  macroscopicRegime := model.macroscopicRegime
  microscopicRegime := model.microscopicRegime

/-- The proof-free entropy-match constraint selected by one model. -/
def selectedBlackHoleMicrostateEntropyMatchConstraint
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    BlackHoleMicrostateEntropyMatchConstraint
      MacroDescription MicroDescription Sector Entropy Regime where
  model := model

/-- The selected constraint together with one typed microscopic source. -/
def selectedBlackHoleMicrostateEntropyMatchDerivationConstraint
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    BlackHoleMicrostateEntropyMatchDerivationConstraint
      MacroDescription MicroDescription Sector Entropy Regime Derivation where
  entropyConstraint :=
    model.selectedBlackHoleMicrostateEntropyMatchConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-!
The realization projection is deliberately scoped to the entropy comparison.
Realization requires valid descriptions of the same sector and an admissible
cross-regime comparison. Microscopic support is the actual state-counting
entropy calculation. Macroscopic exhibition requires the independently
calculated black-hole entropy and the scoped agreement. It does not identify
the complete microscopic and macroscopic theories.
-/
def toMicrostateEntropyRealizationContext
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    RealizationContext
      (MicroscopicStateCountingDescription
        MicroDescription Sector Entropy Regime)
      (MacroscopicBlackHoleEntropyDescription
        MacroDescription Sector Entropy Regime)
      (ScopedBlackHoleEntropyAgreement Sector Entropy Regime) where
  realizes := fun microscopic macroscopic =>
    microscopic = model.selectedMicroscopicStateCountingDescription ∧
      macroscopic =
        model.selectedMacroscopicBlackHoleEntropyDescription ∧
        model.SelectedSameSectorDescriptions ∧
          model.comparisonControlled
            model.macroscopicDescription model.microscopicDescription
              model.sector model.macroscopicRegime model.microscopicRegime
  microSupports := fun microscopic behavior =>
    microscopic = model.selectedMicroscopicStateCountingDescription ∧
      behavior = model.selectedScopedBlackHoleEntropyAgreement ∧
        model.microscopicEntropyCalculated
          model.microscopicDescription model.sector
            model.microscopicRegime model.microscopicEntropy
  macroExhibits := fun macroscopic behavior =>
    macroscopic = model.selectedMacroscopicBlackHoleEntropyDescription ∧
      behavior = model.selectedScopedBlackHoleEntropyAgreement ∧
        model.macroscopicEntropyCalculated
            model.macroscopicDescription model.sector
              model.macroscopicRegime model.macroscopicEntropy ∧
          model.entropyAgreementCalculated
            model.sector model.macroscopicEntropy model.microscopicEntropy

/--
One actual state-counting/macroscopic pair, the derivation bridge, microscopic
support, and scoped entropy agreement. This is an entropy-level reduction,
not a reduction of dynamics or of the complete descriptions.
-/
def DirectMicrostateEntropyDerivationalReductionAt
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) : Prop :=
  model.toMicrostateEntropyRealizationContext.DerivationBridge ∧
    model.toMicrostateEntropyRealizationContext.realizes
        model.selectedMicroscopicStateCountingDescription
          model.selectedMacroscopicBlackHoleEntropyDescription ∧
      model.toMicrostateEntropyRealizationContext.microSupports
          model.selectedMicroscopicStateCountingDescription
            model.selectedScopedBlackHoleEntropyAgreement ∧
        model.toMicrostateEntropyRealizationContext.macroExhibits
          model.selectedMacroscopicBlackHoleEntropyDescription
            model.selectedScopedBlackHoleEntropyAgreement

/-!
The source-sensitive projection replaces the ordinary microscopic description
by a typed derivation constraint. The macroscopic description and scoped
agreement remain unchanged, so a common entropy value does not identify the
BPS bound-state, open-string, or left/right-moving effective-string count that
produced it.
-/
def toSourceSensitiveDerivationalReductionContext
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    RealizationContext
      (BlackHoleMicrostateEntropyDerivationSourceConstraint
        MicroDescription Sector Entropy Regime Derivation)
      (MacroscopicBlackHoleEntropyDescription
        MacroDescription Sector Entropy Regime)
      (ScopedBlackHoleEntropyAgreement Sector Entropy Regime) where
  realizes := fun sourceDescription macroscopicDescription =>
    sourceDescription =
        model.selectedBlackHoleMicrostateEntropyDerivationSourceConstraint
          sourceDerivation derivationObtains ∧
      macroscopicDescription =
        model.selectedMacroscopicBlackHoleEntropyDescription ∧
        model.SelectedSameSectorDescriptions ∧
          model.comparisonControlled
            model.macroscopicDescription model.microscopicDescription
              model.sector model.macroscopicRegime model.microscopicRegime
  microSupports := fun sourceDescription agreement =>
    sourceDescription =
        model.selectedBlackHoleMicrostateEntropyDerivationSourceConstraint
          sourceDerivation derivationObtains ∧
      agreement = model.selectedScopedBlackHoleEntropyAgreement ∧
        derivationObtains sourceDerivation ∧
          model.microscopicEntropyCalculated
            model.microscopicDescription model.sector
              model.microscopicRegime model.microscopicEntropy
  macroExhibits := fun macroscopicDescription agreement =>
    macroscopicDescription =
        model.selectedMacroscopicBlackHoleEntropyDescription ∧
      agreement = model.selectedScopedBlackHoleEntropyAgreement ∧
        model.macroscopicEntropyCalculated
            model.macroscopicDescription model.sector
              model.macroscopicRegime model.macroscopicEntropy ∧
          model.entropyAgreementCalculated
            model.sector model.macroscopicEntropy model.microscopicEntropy

/-- One source-sensitive microscopic-to-black-hole entropy reduction. -/
def DirectSourceMicrostateEntropyDerivationalReductionAt
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  let sourceContext :=
    model.toSourceSensitiveDerivationalReductionContext
      sourceDerivation derivationObtains
  sourceContext.DerivationBridge ∧
    sourceContext.realizes
        (model.selectedBlackHoleMicrostateEntropyDerivationSourceConstraint
          sourceDerivation derivationObtains)
        model.selectedMacroscopicBlackHoleEntropyDescription ∧
      sourceContext.microSupports
          (model.selectedBlackHoleMicrostateEntropyDerivationSourceConstraint
            sourceDerivation derivationObtains)
          model.selectedScopedBlackHoleEntropyAgreement ∧
        sourceContext.macroExhibits
          model.selectedMacroscopicBlackHoleEntropyDescription
            model.selectedScopedBlackHoleEntropyAgreement

end BlackHoleMicrostateEntropyModel

namespace BlackHoleMicrostateEntropyContext

variable
  {MacroDescription : Type uMacroDescription}
  {MicroDescription : Type uMicroDescription}
  {Sector : Type uSector}
  {Entropy : Type uEntropy}
  {Regime : Type uRegime}
  (context :
    BlackHoleMicrostateEntropyContext
      MacroDescription MicroDescription Sector Entropy Regime)

def modelAt
    (macroscopicDescription : MacroDescription)
    (microscopicDescription : MicroDescription)
    (sector : Sector)
    (macroscopicRegime microscopicRegime : Regime)
    (macroscopicEntropy microscopicEntropy : Entropy) :
    BlackHoleMicrostateEntropyModel
      MacroDescription MicroDescription Sector Entropy Regime :=
  {
    macroscopicDescription := macroscopicDescription
    microscopicDescription := microscopicDescription
    sector := sector
    macroscopicRegime := macroscopicRegime
    microscopicRegime := microscopicRegime
    macroscopicEntropy := macroscopicEntropy
    microscopicEntropy := microscopicEntropy
    macroscopicValidAt := context.macroscopicValidity.validAt
    microscopicValidAt := context.microscopicValidity.validAt
    macroscopicDescriptionRepresentsSector :=
      context.macroscopicDescriptionRepresentsSector
    microscopicDescriptionRepresentsSector :=
      context.microscopicDescriptionRepresentsSector
    descriptionsRepresentSameConservedSector :=
      context.descriptionsRepresentSameConservedSector
    macroscopicEntropyCalculated :=
      context.macroscopicEntropyCalculated
    microscopicEntropyCalculated :=
      context.microscopicEntropyCalculated
    comparisonControlled := context.comparisonControlled
    entropyAgreementCalculated := context.entropyAgreementCalculated
  }

/-- The unique seven-index entropy-comparison model selected by the context. -/
def selectedModel :
    BlackHoleMicrostateEntropyModel
      MacroDescription MicroDescription Sector Entropy Regime :=
  context.modelAt context.selectedMacroscopicDescription
    context.selectedMicroscopicDescription context.selectedSector
      context.selectedMacroscopicRegime context.selectedMicroscopicRegime
        context.selectedMacroscopicEntropy context.selectedMicroscopicEntropy

/--
The selected model is exactly the model induced by this context at all seven
declared indices. This equality retains all nine route-used relation families.
-/
def SelectedBlackHoleMicrostateEntropySemanticsAt
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  model = context.selectedModel

def SelectedSameSectorDescriptionsAt
    (_context :
      BlackHoleMicrostateEntropyContext
        MacroDescription MicroDescription Sector Entropy Regime)
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  model.SelectedSameSectorDescriptions

/--
The complete selected input boundary for grounding an entropy-comparison
model. It fixes the exact context-owned model and requires both descriptions
to be valid representations of the same conserved sector. Entropy results,
comparison control, and scoped agreement remain outside this setup.
-/
def SelectedEntropyComparisonSetupAt
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  context.SelectedBlackHoleMicrostateEntropySemanticsAt model ∧
    context.SelectedSameSectorDescriptionsAt model

def MacroscopicEntropyCalculationAt
    (_context :
      BlackHoleMicrostateEntropyContext
        MacroDescription MicroDescription Sector Entropy Regime)
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  model.MacroscopicEntropyCalculation

def MicroscopicEntropyCalculationAt
    (_context :
      BlackHoleMicrostateEntropyContext
        MacroDescription MicroDescription Sector Entropy Regime)
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  model.MicroscopicEntropyCalculation

def ComparisonControlCalculationAt
    (_context :
      BlackHoleMicrostateEntropyContext
        MacroDescription MicroDescription Sector Entropy Regime)
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  model.ComparisonControlCalculation

def EntropyAgreementCalculationAt
    (_context :
      BlackHoleMicrostateEntropyContext
        MacroDescription MicroDescription Sector Entropy Regime)
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  model.EntropyAgreementCalculation

def BlackHoleMicrostateEntropyRouteApplicableAt
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  context.SelectedBlackHoleMicrostateEntropySemanticsAt model ∧
    model.TechnicalRouteApplicable

def EstablishedBlackHoleMicrostateEntropyMatchAt
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  context.SelectedBlackHoleMicrostateEntropySemanticsAt model ∧
    model.NonvacuousBlackHoleMicrostateEntropyMatchAt

/-!
Ordinary structural semantics for one selected entropy-comparison route. The
constraint is proof-free and satisfaction requires the complete raw route;
the explained phenomenon is the selected scoped entropy agreement rather than
an equality of complete microscopic and macroscopic theories.
-/
def toStructuralExplanationContext
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    StructuralExplanationContext
      (BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime)
      (BlackHoleMicrostateEntropyMatchConstraint
        MacroDescription MicroDescription Sector Entropy Regime)
      (ScopedBlackHoleEntropyAgreement Sector Entropy Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedBlackHoleMicrostateEntropyMatchConstraint ∧
        scope = () ∧
          context.BlackHoleMicrostateEntropyRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedScopedBlackHoleEntropyAgreement ∧
        scope = () ∧
          candidate.NonvacuousBlackHoleMicrostateEntropyMatchAt

/-- Ordinary structural explanation of one selected entropy-comparison route. -/
def DirectStructuralBlackHoleMicrostateEntropyExplanationAt
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedScopedBlackHoleEntropyAgreement ()

/-!
Source-sensitive structural semantics adds one realized typed paper-local
microscopic counting derivation while retaining the same ordinary route
constraint and scoped entropy phenomenon.
-/
def toSourceSensitiveStructuralExplanationContext
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime)
      (BlackHoleMicrostateEntropyMatchDerivationConstraint
        MacroDescription MicroDescription Sector Entropy Regime Derivation)
      (ScopedBlackHoleEntropyAgreement Sector Entropy Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedBlackHoleMicrostateEntropyMatchDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedBlackHoleMicrostateEntropyMatchConstraint
                scope
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive structural explanation of one selected entropy route. -/
def DirectSourceStructuralBlackHoleMicrostateEntropyExplanationAt
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedScopedBlackHoleEntropyAgreement ()

theorem established_microstate_entropy_match_iff_selected_and_nonvacuous
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime} :
    context.EstablishedBlackHoleMicrostateEntropyMatchAt model ↔
      context.SelectedBlackHoleMicrostateEntropySemanticsAt model ∧
        model.NonvacuousBlackHoleMicrostateEntropyMatchAt := by
  rfl

/-- Backward-compatible name for the exact context-induced model. -/
def calculationModel
    (macroscopicDescription : MacroDescription)
    (microscopicDescription : MicroDescription)
    (sector : Sector)
    (macroscopicRegime microscopicRegime : Regime)
    (macroscopicEntropy microscopicEntropy : Entropy) :
    BlackHoleMicrostateEntropyModel
      MacroDescription MicroDescription Sector Entropy Regime :=
  context.modelAt
    macroscopicDescription microscopicDescription sector
    macroscopicRegime microscopicRegime
    macroscopicEntropy microscopicEntropy

def ClaimHoldsAt
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    BlackHoleMicrostateEntropyClaim → Prop
  | .selectedBlackHoleMicrostateEntropySemantics =>
      context.SelectedBlackHoleMicrostateEntropySemanticsAt model
  | .selectedSameSectorDescriptions =>
      context.SelectedSameSectorDescriptionsAt model
  | .macroscopicEntropyCalculation =>
      context.MacroscopicEntropyCalculationAt model
  | .macroscopicEntropyResult =>
      model.macroscopicEntropyCalculated
        model.macroscopicDescription model.sector
        model.macroscopicRegime model.macroscopicEntropy
  | .microscopicEntropyCalculation =>
      context.MicroscopicEntropyCalculationAt model
  | .microscopicEntropyResult =>
      model.microscopicEntropyCalculated
        model.microscopicDescription model.sector
        model.microscopicRegime model.microscopicEntropy
  | .comparisonControlCalculation =>
      context.ComparisonControlCalculationAt model
  | .comparisonControl =>
      model.comparisonControlled
        model.macroscopicDescription model.microscopicDescription
        model.sector model.macroscopicRegime model.microscopicRegime
  | .entropyAgreementCalculation =>
      context.EntropyAgreementCalculationAt model
  | .scopedEntropyAgreement =>
      model.entropyAgreementCalculated
        model.sector model.macroscopicEntropy model.microscopicEntropy
  | .routeApplicable =>
      context.BlackHoleMicrostateEntropyRouteApplicableAt model
  | .establishedMicrostateEntropyMatch =>
      context.EstablishedBlackHoleMicrostateEntropyMatchAt model

def entropyTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    BlackHoleMicrostateEntropyTheory
      Theory MacroDescription MicroDescription Sector Entropy Regime :=
  ⟨theory, model⟩

def entropyWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    BlackHoleMicrostateEntropyWorld
      World MacroDescription MicroDescription Sector Entropy Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BlackHoleMicrostateEntropyInterpretation
        Theory World MacroDescription MicroDescription Sector Entropy Regime) :
    TheoryModelContext
      (BlackHoleMicrostateEntropyWorld
        World MacroDescription MicroDescription Sector Entropy Regime)
      (BlackHoleMicrostateEntropyTheory
        Theory MacroDescription MicroDescription Sector Entropy Regime)
      (BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime)
      BlackHoleMicrostateEntropyClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedBlackHoleMicrostateEntropySemanticsAt model ∧
        context.SelectedEntropyComparisonSetupAt model ∧
          interpretation.theoryUsesEntropyModel theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedBlackHoleMicrostateEntropySemanticsAt model ∧
        context.SelectedEntropyComparisonSetupAt model ∧
          interpretation.entropyModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedBlackHoleMicrostateEntropySemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesEntropyModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.entropyModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BlackHoleMicrostateEntropyInterpretation
        Theory World MacroDescription MicroDescription Sector Entropy Regime)
    (theory : Theory)
    (world : World)
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (entropyTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (entropyWorldAt world model) ()

def TheoryModelGroundedBlackHoleMicrostateEntropyMatchAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BlackHoleMicrostateEntropyInterpretation
        Theory World MacroDescription MicroDescription Sector Entropy Regime)
    (theory : Theory)
    (world : World)
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime) :
    Prop :=
  context.EstablishedBlackHoleMicrostateEntropyMatchAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem inputs_make_microstate_entropy_route_applicable
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (selected :
      context.SelectedBlackHoleMicrostateEntropySemanticsAt model)
    (setup : context.SelectedSameSectorDescriptionsAt model)
    (macroscopicCalculation :
      context.MacroscopicEntropyCalculationAt model)
    (microscopicCalculation :
      context.MicroscopicEntropyCalculationAt model)
    (comparison :
      context.ComparisonControlCalculationAt model)
    (agreement :
      context.EntropyAgreementCalculationAt model) :
    context.BlackHoleMicrostateEntropyRouteApplicableAt model :=
  ⟨selected, setup, macroscopicCalculation, microscopicCalculation,
    comparison, agreement⟩

/--
The source-ordered same-sector, state-counting, black-hole entropy, comparison,
and agreement route directly realizes a scoped derivational reduction. The
proof does not consume the output-led established match.
-/
theorem applicable_route_realizes_microstate_entropy_derivational_reduction
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (route :
      context.BlackHoleMicrostateEntropyRouteApplicableAt model) :
    model.DirectMicrostateEntropyDerivationalReductionAt := by
  rcases route with
    ⟨_selected, setup, macroscopicCalculation, microscopicCalculation,
      comparisonCalculation, agreementCalculation⟩
  have macroscopicResult := macroscopicCalculation setup
  have microscopicResult := microscopicCalculation setup
  have comparisonResult :=
    comparisonCalculation setup macroscopicResult microscopicResult
  have agreementResult :=
    agreementCalculation setup macroscopicResult microscopicResult
      comparisonResult
  refine
    ⟨?_, ⟨rfl, rfl, setup, comparisonResult⟩,
      ⟨rfl, rfl, microscopicResult⟩,
      ⟨rfl, rfl, macroscopicResult, agreementResult⟩⟩
  intro microscopic macroscopic behavior realizes supports
  rcases realizes with
    ⟨rfl, rfl, candidateSetup, candidateComparison⟩
  rcases supports with ⟨_selectedMicroscopic, rfl, candidateMicroscopic⟩
  have candidateMacroscopic := macroscopicCalculation candidateSetup
  have candidateAgreement :=
    agreementCalculation candidateSetup candidateMacroscopic
      candidateMicroscopic candidateComparison
  exact ⟨rfl, rfl, candidateMacroscopic, candidateAgreement⟩

/--
A realized paper-local counting derivation and the complete raw entropy route
establish the source-sensitive reduction without consuming the ordinary
reduction, an established entropy match, or a nonvacuous wrapper.
-/
theorem
    source_derivation_and_applicable_route_realize_source_microstate_entropy_derivational_reduction
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.BlackHoleMicrostateEntropyRouteApplicableAt model) :
    model.DirectSourceMicrostateEntropyDerivationalReductionAt
      sourceDerivation derivationObtains := by
  rcases route with
    ⟨_selected, setup, macroscopicCalculation, microscopicCalculation,
      comparisonCalculation, agreementCalculation⟩
  have macroscopicResult := macroscopicCalculation setup
  have microscopicResult := microscopicCalculation setup
  have comparisonResult :=
    comparisonCalculation setup macroscopicResult microscopicResult
  have agreementResult :=
    agreementCalculation setup macroscopicResult microscopicResult
      comparisonResult
  refine
    ⟨?_, ⟨rfl, rfl, setup, comparisonResult⟩,
      ⟨rfl, rfl, sourceRealized, microscopicResult⟩,
      ⟨rfl, rfl, macroscopicResult, agreementResult⟩⟩
  intro sourceDescription macroscopicDescription agreement realizes supports
  rcases realizes with
    ⟨rfl, rfl, candidateSetup, candidateComparison⟩
  rcases supports with
    ⟨_selectedSource, rfl, _sourceRealized, candidateMicroscopic⟩
  have candidateMacroscopic := macroscopicCalculation candidateSetup
  have candidateAgreement :=
    agreementCalculation candidateSetup candidateMacroscopic
      candidateMicroscopic candidateComparison
  exact ⟨rfl, rfl, candidateMacroscopic, candidateAgreement⟩

/-- A source-sensitive reduction exposes its paper-local derivation relation. -/
theorem
    source_microstate_entropy_derivational_reduction_exposes_source_derivation
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      model.DirectSourceMicrostateEntropyDerivationalReductionAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation :=
  reduction.2.2.1.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary microstate-
entropy derivational reduction.
-/
theorem
    source_microstate_entropy_derivational_reduction_entails_ordinary_reduction
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (sourceReduction :
      model.DirectSourceMicrostateEntropyDerivationalReductionAt
        sourceDerivation derivationObtains) :
    model.DirectMicrostateEntropyDerivationalReductionAt := by
  rcases sourceReduction with
    ⟨sourceBridge, sourceRealizes, sourceSupports, sourceExhibits⟩
  rcases sourceRealizes with
    ⟨_selectedSource, _selectedTarget, setup, comparison⟩
  rcases sourceSupports with
    ⟨_selectedSourceAgain, _selectedBehavior, sourceRealized,
      microscopicResult⟩
  refine
    ⟨?_, ⟨rfl, rfl, setup, comparison⟩,
      ⟨rfl, rfl, microscopicResult⟩,
      sourceExhibits⟩
  intro microscopicDescription macroscopicDescription agreement
    realizes supports
  rcases realizes with
    ⟨_ordinarySource, targetEq, candidateSetup, candidateComparison⟩
  rcases supports with
    ⟨_ordinarySourceAgain, behaviorEq, candidateMicroscopic⟩
  exact
    sourceBridge
      (model.selectedBlackHoleMicrostateEntropyDerivationSourceConstraint
        sourceDerivation derivationObtains)
      macroscopicDescription agreement
      ⟨rfl, targetEq, candidateSetup, candidateComparison⟩
      ⟨rfl, behaviorEq, sourceRealized, candidateMicroscopic⟩

theorem applicable_route_establishes_microstate_entropy_match
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (route :
      context.BlackHoleMicrostateEntropyRouteApplicableAt model) :
    context.EstablishedBlackHoleMicrostateEntropyMatchAt model := by
  have macroscopicResult := route.2.2.1 route.2.1
  have microscopicResult := route.2.2.2.1 route.2.1
  have comparisonResult :=
    route.2.2.2.2.1 route.2.1 macroscopicResult microscopicResult
  have agreementResult :=
    route.2.2.2.2.2 route.2.1 macroscopicResult microscopicResult
      comparisonResult
  exact
    ⟨route.1,
      ⟨route.2.1, macroscopicResult, microscopicResult, comparisonResult,
        agreementResult⟩⟩

/-!
The complete raw entropy-comparison route structurally explains the selected
scoped agreement without consuming an established endpoint or a derivational-
reduction wrapper.
-/
theorem
    applicable_route_realizes_structural_black_hole_microstate_entropy_explanation
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (route : context.BlackHoleMicrostateEntropyRouteApplicableAt model) :
    context.DirectStructuralBlackHoleMicrostateEntropyExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedBlackHoleMicrostateEntropyMatchConstraint
      model.selectedScopedBlackHoleEntropyAgreement ()
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedScope, candidateRoute⟩
    have macroscopicResult := candidateRoute.2.2.1 candidateRoute.2.1
    have microscopicResult := candidateRoute.2.2.2.1 candidateRoute.2.1
    have comparisonResult :=
      candidateRoute.2.2.2.2.1 candidateRoute.2.1
        macroscopicResult microscopicResult
    have agreementResult :=
      candidateRoute.2.2.2.2.2 candidateRoute.2.1
        macroscopicResult microscopicResult comparisonResult
    exact
      ⟨rfl, rfl, rfl,
        ⟨candidateRoute.2.1, macroscopicResult, microscopicResult,
          comparisonResult, agreementResult⟩⟩

/-!
A realized typed microscopic counting derivation and complete raw entropy
route explain the selected scoped agreement without consuming an established
endpoint, ordinary explanation, or derivational-reduction wrapper.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_black_hole_microstate_entropy_explanation
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.BlackHoleMicrostateEntropyRouteApplicableAt model) :
    context.DirectSourceStructuralBlackHoleMicrostateEntropyExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedBlackHoleMicrostateEntropyMatchDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedScopedBlackHoleEntropyAgreement ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, route⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceScope, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryScope, candidateRoute⟩
    have macroscopicResult := candidateRoute.2.2.1 candidateRoute.2.1
    have microscopicResult := candidateRoute.2.2.2.1 candidateRoute.2.1
    have comparisonResult :=
      candidateRoute.2.2.2.2.1 candidateRoute.2.1
        macroscopicResult microscopicResult
    have agreementResult :=
      candidateRoute.2.2.2.2.2 candidateRoute.2.1
        macroscopicResult microscopicResult comparisonResult
    exact
      ⟨rfl, rfl, rfl,
        ⟨candidateRoute.2.1, macroscopicResult, microscopicResult,
          comparisonResult, agreementResult⟩⟩

/-- Source-sensitive explanation exposes its typed microscopic derivation. -/
theorem
    source_structural_black_hole_microstate_entropy_explanation_exposes_derivation
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralBlackHoleMicrostateEntropyExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary structural explanation. -/
theorem
    source_structural_black_hole_microstate_entropy_explanation_entails_ordinary_explanation
    (model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralBlackHoleMicrostateEntropyExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralBlackHoleMicrostateEntropyExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_black_hole_microstate_entropy_explanation
        satisfies.2.2.2.2.2.2.2

/-- Structural explanation exposes the selected scoped entropy agreement. -/
theorem
    structural_black_hole_microstate_entropy_explanation_exposes_scoped_agreement
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (explanation :
      context.DirectStructuralBlackHoleMicrostateEntropyExplanationAt model) :
    model.NonvacuousBlackHoleMicrostateEntropyMatchAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedScopedBlackHoleEntropyAgreement () explanation
  exact obtains.2.2.2

/-- Structural explanation retains enough raw route data to establish the match. -/
theorem
    structural_black_hole_microstate_entropy_explanation_entails_established_match
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (explanation :
      context.DirectStructuralBlackHoleMicrostateEntropyExplanationAt model) :
    context.EstablishedBlackHoleMicrostateEntropyMatchAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context.applicable_route_establishes_microstate_entropy_match
      satisfies.2.2.2

theorem established_match_exposes_selected_semantics
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (established :
      context.EstablishedBlackHoleMicrostateEntropyMatchAt model) :
    context.SelectedBlackHoleMicrostateEntropySemanticsAt model :=
  established.1

theorem established_match_exposes_complete_technical_route
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (established :
      context.EstablishedBlackHoleMicrostateEntropyMatchAt model) :
    context.BlackHoleMicrostateEntropyRouteApplicableAt model := by
  rcases established with
    ⟨selected, ⟨setup, macroscopicResult, microscopicResult,
      comparisonResult, agreementResult⟩⟩
  have macroscopicCalculation :
      context.MacroscopicEntropyCalculationAt model :=
    fun _setup => macroscopicResult
  have microscopicCalculation :
      context.MicroscopicEntropyCalculationAt model :=
    fun _setup => microscopicResult
  have comparisonCalculation :
      context.ComparisonControlCalculationAt model :=
    fun _setup _macroscopic _microscopic => comparisonResult
  have agreementCalculation :
      context.EntropyAgreementCalculationAt model :=
    fun _setup _macroscopic _microscopic _comparison => agreementResult
  exact
    ⟨selected, setup, macroscopicCalculation, microscopicCalculation,
      comparisonCalculation, agreementCalculation⟩

theorem established_match_exhibits_nonvacuous_microstate_entropy_match
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (established :
      context.EstablishedBlackHoleMicrostateEntropyMatchAt model) :
    model.NonvacuousBlackHoleMicrostateEntropyMatchAt :=
  established.2

theorem established_match_exposes_setup
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (established :
      context.EstablishedBlackHoleMicrostateEntropyMatchAt model) :
    context.SelectedSameSectorDescriptionsAt model :=
  established.2.1

theorem established_match_exposes_calculations_and_outputs
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (established :
      context.EstablishedBlackHoleMicrostateEntropyMatchAt model) :
    context.MacroscopicEntropyCalculationAt model ∧
      model.macroscopicEntropyCalculated
        model.macroscopicDescription model.sector
          model.macroscopicRegime model.macroscopicEntropy ∧
      context.MicroscopicEntropyCalculationAt model ∧
      model.microscopicEntropyCalculated
        model.microscopicDescription model.sector
          model.microscopicRegime model.microscopicEntropy ∧
      context.ComparisonControlCalculationAt model ∧
      model.comparisonControlled
        model.macroscopicDescription model.microscopicDescription
          model.sector model.macroscopicRegime model.microscopicRegime ∧
      context.EntropyAgreementCalculationAt model ∧
      model.entropyAgreementCalculated
        model.sector model.macroscopicEntropy model.microscopicEntropy := by
  rcases established.2 with
    ⟨setup, macroscopicResult, microscopicResult, comparisonResult,
      agreementResult⟩
  exact
    ⟨(fun _setup => macroscopicResult), macroscopicResult,
      (fun _setup => microscopicResult), microscopicResult,
      (fun _setup _macroscopic _microscopic => comparisonResult),
      comparisonResult,
      (fun _setup _macroscopic _microscopic _comparison => agreementResult),
      agreementResult⟩

theorem established_match_realizes_every_shared_claim
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (established :
      context.EstablishedBlackHoleMicrostateEntropyMatchAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  have route := context.established_match_exposes_complete_technical_route
    established
  rcases established with
    ⟨selected, ⟨setup, macroscopicResult, microscopicResult,
      comparisonResult, agreementResult⟩⟩
  intro claim
  cases claim with
  | selectedBlackHoleMicrostateEntropySemantics => exact selected
  | selectedSameSectorDescriptions => exact setup
  | macroscopicEntropyCalculation => exact route.2.2.1
  | macroscopicEntropyResult => exact macroscopicResult
  | microscopicEntropyCalculation => exact route.2.2.2.1
  | microscopicEntropyResult => exact microscopicResult
  | comparisonControlCalculation => exact route.2.2.2.2.1
  | comparisonControl => exact comparisonResult
  | entropyAgreementCalculation => exact route.2.2.2.2.2
  | scopedEntropyAgreement => exact agreementResult
  | routeApplicable => exact route
  | establishedMicrostateEntropyMatch =>
      exact
        ⟨selected,
          ⟨setup, macroscopicResult, microscopicResult, comparisonResult,
            agreementResult⟩⟩

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BlackHoleMicrostateEntropyInterpretation
        Theory World MacroDescription MicroDescription Sector Entropy Regime)
    (theory : Theory)
    (world : World)
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (selected :
      context.SelectedBlackHoleMicrostateEntropySemanticsAt model)
    (setup : context.SelectedEntropyComparisonSetupAt model)
    (theoryUses :
      interpretation.theoryUsesEntropyModel theory model)
    (represents :
      interpretation.entropyModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  dsimp only [TheoryModelGroundingAt]
  constructor
  · refine ⟨⟨rfl, selected, setup, theoryUses⟩, ?_⟩
    intro claim modelClaim
    exact ⟨theoryUses, theoryTransfer claim modelClaim.2⟩
  · refine ⟨⟨rfl, selected, setup, represents⟩, ?_⟩
    intro claim modelClaim
    exact ⟨represents, physicalTransfer claim modelClaim.2⟩

theorem established_match_and_grounding_establish_grounded_match
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BlackHoleMicrostateEntropyInterpretation
        Theory World MacroDescription MicroDescription Sector Entropy Regime}
    {theory : Theory}
    {world : World}
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (established :
      context.EstablishedBlackHoleMicrostateEntropyMatchAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedBlackHoleMicrostateEntropyMatchAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_match_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BlackHoleMicrostateEntropyInterpretation
        Theory World MacroDescription MicroDescription Sector Entropy Regime}
    {theory : Theory}
    {world : World}
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (grounded :
      context.TheoryModelGroundedBlackHoleMicrostateEntropyMatchAt
        interpretation theory world model) :
    context.BlackHoleMicrostateEntropyRouteApplicableAt model :=
  context.established_match_exposes_complete_technical_route grounded.1

theorem grounded_match_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BlackHoleMicrostateEntropyInterpretation
        Theory World MacroDescription MicroDescription Sector Entropy Regime}
    {theory : Theory}
    {world : World}
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (grounded :
      context.TheoryModelGroundedBlackHoleMicrostateEntropyMatchAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_match_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BlackHoleMicrostateEntropyInterpretation
        Theory World MacroDescription MicroDescription Sector Entropy Regime}
    {theory : Theory}
    {world : World}
    {model :
      BlackHoleMicrostateEntropyModel
        MacroDescription MicroDescription Sector Entropy Regime}
    (grounded :
      context.TheoryModelGroundedBlackHoleMicrostateEntropyMatchAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (entropyTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (entropyWorldAt world model) claim () := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨context.established_match_exposes_selected_semantics grounded.1,
      context.established_match_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

structure ReducedBlackHoleEntropyReadout where
  macroscopicChargeValue : Nat
  microscopicChargeValue : Nat
  macroscopicExcitationValue : Nat
  microscopicExcitationValue : Nat
  horizonAreaValue : Real
  newtonConstantValue : Real
  macroscopicEntropyValue : Real
  macroscopicEntropyResidualValue : Real
  microscopicDegeneracyValue : Nat
  logDegeneracyValue : Real
  microscopicEntropyValue : Real
  microscopicCountingResidualValue : Real
  macroscopicValidityResidualValue : Real
  microscopicValidityResidualValue : Real
  comparisonResidualValue : Real
  macroscopicLeadingCoefficientValue : Real
  microscopicLeadingCoefficientValue : Real
  leadingAgreementResidualValue : Real
  finiteSectorCorrectionValue : Real
  perturbativeUnitarityResidualValue : Real
  informationResolutionResidualValue : Real

def ReducedBlackHoleEntropyReadout.HasMacroscopicEntropyAt
    (readout : ReducedBlackHoleEntropyReadout) : Prop :=
  0 < readout.horizonAreaValue ∧
    0 < readout.newtonConstantValue ∧
      readout.macroscopicEntropyValue =
          readout.horizonAreaValue /
              (4 * readout.newtonConstantValue) +
            readout.macroscopicEntropyResidualValue ∧
        readout.macroscopicEntropyResidualValue = 0

def ReducedBlackHoleEntropyReadout.HasMicroscopicCountAt
    (readout : ReducedBlackHoleEntropyReadout) : Prop :=
  0 < readout.microscopicDegeneracyValue ∧
    0 ≤ readout.logDegeneracyValue ∧
      readout.microscopicEntropyValue =
          readout.logDegeneracyValue +
            readout.microscopicCountingResidualValue ∧
        readout.microscopicCountingResidualValue = 0

def ReducedBlackHoleEntropyReadout.HasSameConservedSectorAt
    (readout : ReducedBlackHoleEntropyReadout) : Prop :=
  readout.macroscopicChargeValue = readout.microscopicChargeValue ∧
    readout.macroscopicExcitationValue =
      readout.microscopicExcitationValue

def ReducedBlackHoleEntropyReadout.HasValidDescriptionsAt
    (readout : ReducedBlackHoleEntropyReadout) : Prop :=
  readout.macroscopicValidityResidualValue = 0 ∧
    readout.microscopicValidityResidualValue = 0

def ReducedBlackHoleEntropyReadout.HasComparisonControlAt
    (readout : ReducedBlackHoleEntropyReadout) : Prop :=
  readout.comparisonResidualValue = 0

def ReducedBlackHoleEntropyReadout.HasLeadingEntropyAgreementAt
    (readout : ReducedBlackHoleEntropyReadout) : Prop :=
  readout.macroscopicLeadingCoefficientValue =
      readout.microscopicLeadingCoefficientValue +
        readout.leadingAgreementResidualValue ∧
    readout.leadingAgreementResidualValue = 0

def ReducedBlackHoleEntropyReadout.HasNumericalEntropyAgreementAt
    (readout : ReducedBlackHoleEntropyReadout) : Prop :=
  readout.macroscopicEntropyValue = readout.microscopicEntropyValue

def ReducedBlackHoleEntropyReadout.HasScopedEntropyMatchAt
    (readout : ReducedBlackHoleEntropyReadout) : Prop :=
  readout.HasMacroscopicEntropyAt ∧
    readout.HasMicroscopicCountAt ∧
      readout.HasSameConservedSectorAt ∧
        readout.HasValidDescriptionsAt ∧
          readout.HasComparisonControlAt ∧
            readout.HasLeadingEntropyAgreementAt

def ReducedBlackHoleEntropyReadout.HasExactFiniteSectorEqualityAt
    (readout : ReducedBlackHoleEntropyReadout) : Prop :=
  readout.macroscopicEntropyValue = readout.microscopicEntropyValue ∧
    readout.finiteSectorCorrectionValue = 0

def ReducedBlackHoleEntropyReadout.HasPerturbativeUnitarityAt
    (readout : ReducedBlackHoleEntropyReadout) : Prop :=
  readout.perturbativeUnitarityResidualValue = 0

def ReducedBlackHoleEntropyReadout.HasInformationLossResolutionAt
    (readout : ReducedBlackHoleEntropyReadout) : Prop :=
  readout.perturbativeUnitarityResidualValue = 0 ∧
    readout.informationResolutionResidualValue = 0

def completeReducedBlackHoleEntropyReadout : ReducedBlackHoleEntropyReadout where
  macroscopicChargeValue := 1
  microscopicChargeValue := 1
  macroscopicExcitationValue := 1
  microscopicExcitationValue := 1
  horizonAreaValue := 4
  newtonConstantValue := 1
  macroscopicEntropyValue := 1
  macroscopicEntropyResidualValue := 0
  microscopicDegeneracyValue := 2
  logDegeneracyValue := 1
  microscopicEntropyValue := 1
  microscopicCountingResidualValue := 0
  macroscopicValidityResidualValue := 0
  microscopicValidityResidualValue := 0
  comparisonResidualValue := 0
  macroscopicLeadingCoefficientValue := 1
  microscopicLeadingCoefficientValue := 1
  leadingAgreementResidualValue := 0
  finiteSectorCorrectionValue := 0
  perturbativeUnitarityResidualValue := 0
  informationResolutionResidualValue := 0

def macroscopicEntropyWithoutMicroscopicCount :
    ReducedBlackHoleEntropyReadout :=
  { completeReducedBlackHoleEntropyReadout with
    microscopicDegeneracyValue := 0
    microscopicCountingResidualValue := 1 }

def entropyCalculationsAtDifferentSectors : ReducedBlackHoleEntropyReadout :=
  { completeReducedBlackHoleEntropyReadout with
    microscopicChargeValue := 2 }

def numericalAgreementWithoutValidDescriptions :
    ReducedBlackHoleEntropyReadout :=
  { completeReducedBlackHoleEntropyReadout with
    macroscopicValidityResidualValue := 1
    microscopicValidityResidualValue := 1 }

def sameSectorCalculationsWithoutComparisonControl :
    ReducedBlackHoleEntropyReadout :=
  { completeReducedBlackHoleEntropyReadout with
    comparisonResidualValue := 1 }

def scopedLeadingMatchWithoutFiniteEquality :
    ReducedBlackHoleEntropyReadout :=
  { completeReducedBlackHoleEntropyReadout with
    logDegeneracyValue := 2
    microscopicEntropyValue := 2
    finiteSectorCorrectionValue := 1 }

def scopedEntropyMatchWithoutInformationResolution :
    ReducedBlackHoleEntropyReadout :=
  { completeReducedBlackHoleEntropyReadout with
    informationResolutionResidualValue := 1 }

theorem complete_reduced_black_hole_entropy_readout_realizes_all_boundaries :
    completeReducedBlackHoleEntropyReadout.HasScopedEntropyMatchAt ∧
      completeReducedBlackHoleEntropyReadout.HasExactFiniteSectorEqualityAt ∧
        completeReducedBlackHoleEntropyReadout.HasInformationLossResolutionAt := by
  norm_num [ReducedBlackHoleEntropyReadout.HasScopedEntropyMatchAt,
    ReducedBlackHoleEntropyReadout.HasMacroscopicEntropyAt,
    ReducedBlackHoleEntropyReadout.HasMicroscopicCountAt,
    ReducedBlackHoleEntropyReadout.HasSameConservedSectorAt,
    ReducedBlackHoleEntropyReadout.HasValidDescriptionsAt,
    ReducedBlackHoleEntropyReadout.HasComparisonControlAt,
    ReducedBlackHoleEntropyReadout.HasLeadingEntropyAgreementAt,
    ReducedBlackHoleEntropyReadout.HasExactFiniteSectorEqualityAt,
    ReducedBlackHoleEntropyReadout.HasInformationLossResolutionAt,
    completeReducedBlackHoleEntropyReadout]

theorem a_macroscopic_entropy_does_not_supply_a_microstate_count :
    macroscopicEntropyWithoutMicroscopicCount.HasMacroscopicEntropyAt ∧
      ¬macroscopicEntropyWithoutMicroscopicCount.HasMicroscopicCountAt := by
  norm_num [ReducedBlackHoleEntropyReadout.HasMacroscopicEntropyAt,
    ReducedBlackHoleEntropyReadout.HasMicroscopicCountAt,
    macroscopicEntropyWithoutMicroscopicCount,
    completeReducedBlackHoleEntropyReadout]

theorem two_entropy_calculations_need_not_represent_the_same_sector :
    entropyCalculationsAtDifferentSectors.HasMacroscopicEntropyAt ∧
      entropyCalculationsAtDifferentSectors.HasMicroscopicCountAt ∧
        ¬entropyCalculationsAtDifferentSectors.HasSameConservedSectorAt := by
  norm_num [ReducedBlackHoleEntropyReadout.HasMacroscopicEntropyAt,
    ReducedBlackHoleEntropyReadout.HasMicroscopicCountAt,
    ReducedBlackHoleEntropyReadout.HasSameConservedSectorAt,
    entropyCalculationsAtDifferentSectors,
    completeReducedBlackHoleEntropyReadout]

theorem numerical_agreement_does_not_supply_description_validity :
    numericalAgreementWithoutValidDescriptions.HasNumericalEntropyAgreementAt ∧
      ¬numericalAgreementWithoutValidDescriptions.HasValidDescriptionsAt := by
  norm_num [ReducedBlackHoleEntropyReadout.HasNumericalEntropyAgreementAt,
    ReducedBlackHoleEntropyReadout.HasValidDescriptionsAt,
    numericalAgreementWithoutValidDescriptions,
    completeReducedBlackHoleEntropyReadout]

theorem same_sector_calculations_do_not_supply_comparison_control :
    sameSectorCalculationsWithoutComparisonControl.HasSameConservedSectorAt ∧
      sameSectorCalculationsWithoutComparisonControl.HasMacroscopicEntropyAt ∧
        sameSectorCalculationsWithoutComparisonControl.HasMicroscopicCountAt ∧
          ¬ReducedBlackHoleEntropyReadout.HasComparisonControlAt
            sameSectorCalculationsWithoutComparisonControl := by
  norm_num [ReducedBlackHoleEntropyReadout.HasSameConservedSectorAt,
    ReducedBlackHoleEntropyReadout.HasMacroscopicEntropyAt,
    ReducedBlackHoleEntropyReadout.HasMicroscopicCountAt,
    ReducedBlackHoleEntropyReadout.HasComparisonControlAt,
    sameSectorCalculationsWithoutComparisonControl,
    completeReducedBlackHoleEntropyReadout]

def outputsWithoutValidDescriptionsContext :
    BlackHoleMicrostateEntropyContext Unit Unit Unit Unit Unit where
  selectedMacroscopicDescription := ()
  selectedMicroscopicDescription := ()
  selectedSector := ()
  selectedMacroscopicRegime := ()
  selectedMicroscopicRegime := ()
  selectedMacroscopicEntropy := ()
  selectedMicroscopicEntropy := ()
  macroscopicValidity := { validAt := fun _ _ => False }
  microscopicValidity := { validAt := fun _ _ => False }
  macroscopicDescriptionRepresentsSector := fun _ _ _ => False
  microscopicDescriptionRepresentsSector := fun _ _ _ => False
  descriptionsRepresentSameConservedSector := fun _ _ _ => False
  macroscopicEntropyCalculated := fun _ _ _ _ => True
  microscopicEntropyCalculated := fun _ _ _ _ => True
  comparisonControlled := fun _ _ _ _ _ => True
  entropyAgreementCalculated := fun _ _ _ => True

def outputsWithoutValidDescriptionsModel :
    BlackHoleMicrostateEntropyModel Unit Unit Unit Unit Unit :=
  outputsWithoutValidDescriptionsContext.selectedModel

theorem implication_valued_calculations_without_setup_are_not_applicable :
    outputsWithoutValidDescriptionsContext.MacroscopicEntropyCalculationAt
        outputsWithoutValidDescriptionsModel ∧
      outputsWithoutValidDescriptionsContext.MicroscopicEntropyCalculationAt
        outputsWithoutValidDescriptionsModel ∧
      outputsWithoutValidDescriptionsContext.ComparisonControlCalculationAt
        outputsWithoutValidDescriptionsModel ∧
      outputsWithoutValidDescriptionsContext.EntropyAgreementCalculationAt
        outputsWithoutValidDescriptionsModel ∧
      ¬(outputsWithoutValidDescriptionsContext
        |>.BlackHoleMicrostateEntropyRouteApplicableAt
          outputsWithoutValidDescriptionsModel) ∧
      ¬(outputsWithoutValidDescriptionsModel
        |>.NonvacuousBlackHoleMicrostateEntropyMatchAt) ∧
      ¬(outputsWithoutValidDescriptionsContext
        |>.EstablishedBlackHoleMicrostateEntropyMatchAt
          outputsWithoutValidDescriptionsModel) := by
  simp [
    outputsWithoutValidDescriptionsContext,
    outputsWithoutValidDescriptionsModel,
    MacroscopicEntropyCalculationAt,
    MicroscopicEntropyCalculationAt,
    ComparisonControlCalculationAt,
    EntropyAgreementCalculationAt,
    BlackHoleMicrostateEntropyRouteApplicableAt,
    BlackHoleMicrostateEntropyModel.MacroscopicEntropyCalculation,
    BlackHoleMicrostateEntropyModel.MicroscopicEntropyCalculation,
    BlackHoleMicrostateEntropyModel.ComparisonControlCalculation,
    BlackHoleMicrostateEntropyModel.EntropyAgreementCalculation,
    BlackHoleMicrostateEntropyModel.TechnicalRouteApplicable,
    BlackHoleMicrostateEntropyModel.NonvacuousBlackHoleMicrostateEntropyMatchAt,
    BlackHoleMicrostateEntropyModel.SelectedSameSectorDescriptions,
    EstablishedBlackHoleMicrostateEntropyMatchAt,
    SelectedBlackHoleMicrostateEntropySemanticsAt, selectedModel, modelAt]

/--
Both entropy outputs and their scoped agreement may be declared while neither
description is valid. Microscopic support and macroscopic exhibition then
obtain, but no realization relation or derivational reduction does.
-/
theorem entropy_outputs_without_valid_descriptions_do_not_realize_reduction :
    let realization :=
      outputsWithoutValidDescriptionsModel
        |>.toMicrostateEntropyRealizationContext
    realization.microSupports
        (outputsWithoutValidDescriptionsModel
          |>.selectedMicroscopicStateCountingDescription)
        (outputsWithoutValidDescriptionsModel
          |>.selectedScopedBlackHoleEntropyAgreement) ∧
      realization.macroExhibits
          (outputsWithoutValidDescriptionsModel
            |>.selectedMacroscopicBlackHoleEntropyDescription)
          (outputsWithoutValidDescriptionsModel
            |>.selectedScopedBlackHoleEntropyAgreement) ∧
        ¬realization.realizes
            (outputsWithoutValidDescriptionsModel
              |>.selectedMicroscopicStateCountingDescription)
            (outputsWithoutValidDescriptionsModel
              |>.selectedMacroscopicBlackHoleEntropyDescription) ∧
          ¬(outputsWithoutValidDescriptionsModel
            |>.DirectMicrostateEntropyDerivationalReductionAt) := by
  simp [
    outputsWithoutValidDescriptionsContext,
    outputsWithoutValidDescriptionsModel,
    BlackHoleMicrostateEntropyModel.toMicrostateEntropyRealizationContext,
    BlackHoleMicrostateEntropyModel.selectedMicroscopicStateCountingDescription,
    BlackHoleMicrostateEntropyModel.selectedMacroscopicBlackHoleEntropyDescription,
    BlackHoleMicrostateEntropyModel.selectedScopedBlackHoleEntropyAgreement,
    BlackHoleMicrostateEntropyModel.SelectedSameSectorDescriptions,
    BlackHoleMicrostateEntropyModel.DirectMicrostateEntropyDerivationalReductionAt,
    selectedModel, modelAt]

def microCountWithoutMacroscopicEntropyContext :
    BlackHoleMicrostateEntropyContext Unit Unit Unit Unit Unit where
  selectedMacroscopicDescription := ()
  selectedMicroscopicDescription := ()
  selectedSector := ()
  selectedMacroscopicRegime := ()
  selectedMicroscopicRegime := ()
  selectedMacroscopicEntropy := ()
  selectedMicroscopicEntropy := ()
  macroscopicValidity := { validAt := fun _ _ => True }
  microscopicValidity := { validAt := fun _ _ => True }
  macroscopicDescriptionRepresentsSector := fun _ _ _ => True
  microscopicDescriptionRepresentsSector := fun _ _ _ => True
  descriptionsRepresentSameConservedSector := fun _ _ _ => True
  macroscopicEntropyCalculated := fun _ _ _ _ => False
  microscopicEntropyCalculated := fun _ _ _ _ => True
  comparisonControlled := fun _ _ _ _ _ => True
  entropyAgreementCalculated := fun _ _ _ => True

def microCountWithoutMacroscopicEntropyModel :
    BlackHoleMicrostateEntropyModel Unit Unit Unit Unit Unit :=
  microCountWithoutMacroscopicEntropyContext.selectedModel

/--
Same-sector identification and a microscopic state count do not establish the
scoped reduction when the macroscopic black-hole entropy has not been
calculated. In particular, an agreement label cannot replace that calculation.
-/
theorem microscopic_count_without_macroscopic_entropy_does_not_realize_reduction :
    let realization :=
      microCountWithoutMacroscopicEntropyModel
        |>.toMicrostateEntropyRealizationContext
    realization.realizes
        (microCountWithoutMacroscopicEntropyModel
          |>.selectedMicroscopicStateCountingDescription)
        (microCountWithoutMacroscopicEntropyModel
          |>.selectedMacroscopicBlackHoleEntropyDescription) ∧
      realization.microSupports
          (microCountWithoutMacroscopicEntropyModel
            |>.selectedMicroscopicStateCountingDescription)
          (microCountWithoutMacroscopicEntropyModel
            |>.selectedScopedBlackHoleEntropyAgreement) ∧
        ¬realization.macroExhibits
          (microCountWithoutMacroscopicEntropyModel
            |>.selectedMacroscopicBlackHoleEntropyDescription)
          (microCountWithoutMacroscopicEntropyModel
            |>.selectedScopedBlackHoleEntropyAgreement) ∧
          ¬(microCountWithoutMacroscopicEntropyModel
            |>.DirectMicrostateEntropyDerivationalReductionAt) := by
  simp [
    microCountWithoutMacroscopicEntropyContext,
    microCountWithoutMacroscopicEntropyModel,
    BlackHoleMicrostateEntropyModel.toMicrostateEntropyRealizationContext,
    BlackHoleMicrostateEntropyModel.selectedMicroscopicStateCountingDescription,
    BlackHoleMicrostateEntropyModel.selectedMacroscopicBlackHoleEntropyDescription,
    BlackHoleMicrostateEntropyModel.selectedScopedBlackHoleEntropyAgreement,
    BlackHoleMicrostateEntropyModel.SelectedSameSectorDescriptions,
    BlackHoleMicrostateEntropyModel.DirectMicrostateEntropyDerivationalReductionAt,
    selectedModel, modelAt]

theorem a_scoped_match_does_not_supply_exact_finite_sector_equality :
    scopedLeadingMatchWithoutFiniteEquality.HasScopedEntropyMatchAt ∧
      ¬ReducedBlackHoleEntropyReadout.HasExactFiniteSectorEqualityAt
        scopedLeadingMatchWithoutFiniteEquality := by
  norm_num [ReducedBlackHoleEntropyReadout.HasScopedEntropyMatchAt,
    ReducedBlackHoleEntropyReadout.HasMacroscopicEntropyAt,
    ReducedBlackHoleEntropyReadout.HasMicroscopicCountAt,
    ReducedBlackHoleEntropyReadout.HasSameConservedSectorAt,
    ReducedBlackHoleEntropyReadout.HasValidDescriptionsAt,
    ReducedBlackHoleEntropyReadout.HasComparisonControlAt,
    ReducedBlackHoleEntropyReadout.HasLeadingEntropyAgreementAt,
    ReducedBlackHoleEntropyReadout.HasExactFiniteSectorEqualityAt,
    scopedLeadingMatchWithoutFiniteEquality,
    completeReducedBlackHoleEntropyReadout]

theorem an_entropy_match_does_not_resolve_information_loss :
    scopedEntropyMatchWithoutInformationResolution.HasScopedEntropyMatchAt ∧
      ReducedBlackHoleEntropyReadout.HasPerturbativeUnitarityAt
          scopedEntropyMatchWithoutInformationResolution ∧
        ¬ReducedBlackHoleEntropyReadout.HasInformationLossResolutionAt
          scopedEntropyMatchWithoutInformationResolution := by
  norm_num [ReducedBlackHoleEntropyReadout.HasScopedEntropyMatchAt,
    ReducedBlackHoleEntropyReadout.HasMacroscopicEntropyAt,
    ReducedBlackHoleEntropyReadout.HasMicroscopicCountAt,
    ReducedBlackHoleEntropyReadout.HasSameConservedSectorAt,
    ReducedBlackHoleEntropyReadout.HasValidDescriptionsAt,
    ReducedBlackHoleEntropyReadout.HasComparisonControlAt,
    ReducedBlackHoleEntropyReadout.HasLeadingEntropyAgreementAt,
    ReducedBlackHoleEntropyReadout.HasPerturbativeUnitarityAt,
    ReducedBlackHoleEntropyReadout.HasInformationLossResolutionAt,
    scopedEntropyMatchWithoutInformationResolution,
    completeReducedBlackHoleEntropyReadout]

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def completedTechnicalEntropyContext :
    BlackHoleMicrostateEntropyContext Unit Unit Unit Unit Unit where
  selectedMacroscopicDescription := ()
  selectedMicroscopicDescription := ()
  selectedSector := ()
  selectedMacroscopicRegime := ()
  selectedMicroscopicRegime := ()
  selectedMacroscopicEntropy := ()
  selectedMicroscopicEntropy := ()
  macroscopicValidity := { validAt := fun _ _ => True }
  microscopicValidity := { validAt := fun _ _ => True }
  macroscopicDescriptionRepresentsSector := fun _ _ _ => True
  microscopicDescriptionRepresentsSector := fun _ _ _ => True
  descriptionsRepresentSameConservedSector := fun _ _ _ => True
  macroscopicEntropyCalculated := fun _ _ _ _ => True
  microscopicEntropyCalculated := fun _ _ _ _ => True
  comparisonControlled := fun _ _ _ _ _ => True
  entropyAgreementCalculated := fun _ _ _ => True

def completedTechnicalEntropyModel :
    BlackHoleMicrostateEntropyModel Unit Unit Unit Unit Unit :=
  completedTechnicalEntropyContext.selectedModel

def completedTechnicalEntropyMatch :
    completedTechnicalEntropyContext.EstablishedBlackHoleMicrostateEntropyMatchAt
      completedTechnicalEntropyModel := by
  apply
    completedTechnicalEntropyContext
      |>.applicable_route_establishes_microstate_entropy_match
  apply
    completedTechnicalEntropyContext
      |>.inputs_make_microstate_entropy_route_applicable
  · rfl
  · exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  · intro _setup
    trivial
  · intro _setup
    trivial
  · intro _setup _macroscopic _microscopic
    trivial
  · intro _setup _macroscopic _microscopic _comparison
    trivial

/-!
A completed entropy match and its reconstructed route realize the ordinary
reduction but do not determine which paper-local state-counting derivation
produced it.
-/
theorem
    completed_entropy_match_and_route_without_source_derivation_have_no_source_sensitive_reduction :
    completedTechnicalEntropyContext.EstablishedBlackHoleMicrostateEntropyMatchAt
        completedTechnicalEntropyModel ∧
      completedTechnicalEntropyContext.BlackHoleMicrostateEntropyRouteApplicableAt
          completedTechnicalEntropyModel ∧
        completedTechnicalEntropyModel.DirectMicrostateEntropyDerivationalReductionAt ∧
          ¬completedTechnicalEntropyModel.DirectSourceMicrostateEntropyDerivationalReductionAt
            () (fun _ : Unit => False) := by
  have route :=
    completedTechnicalEntropyContext
      |>.established_match_exposes_complete_technical_route
        completedTechnicalEntropyMatch
  have ordinary :=
    completedTechnicalEntropyContext
      |>.applicable_route_realizes_microstate_entropy_derivational_reduction
        route
  refine ⟨completedTechnicalEntropyMatch, route, ordinary, ?_⟩
  intro sourced
  exact sourced.2.2.1.2.2.1

theorem completed_technical_entropy_route_realizes_structural_explanation :
    completedTechnicalEntropyContext
      |>.DirectStructuralBlackHoleMicrostateEntropyExplanationAt
        completedTechnicalEntropyModel := by
  apply
    completedTechnicalEntropyContext
      |>.applicable_route_realizes_structural_black_hole_microstate_entropy_explanation
  exact
    completedTechnicalEntropyContext
      |>.established_match_exposes_complete_technical_route
        completedTechnicalEntropyMatch

/-!
A completed entropy match, its route, and ordinary structural explanation do
not manufacture the paper-local microscopic derivation that produced the
state count.
-/
theorem
    completed_entropy_match_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedTechnicalEntropyContext.EstablishedBlackHoleMicrostateEntropyMatchAt
        completedTechnicalEntropyModel ∧
      completedTechnicalEntropyContext.BlackHoleMicrostateEntropyRouteApplicableAt
          completedTechnicalEntropyModel ∧
        (completedTechnicalEntropyContext
            |>.DirectStructuralBlackHoleMicrostateEntropyExplanationAt
              completedTechnicalEntropyModel) ∧
          ¬(completedTechnicalEntropyContext
            |>.DirectSourceStructuralBlackHoleMicrostateEntropyExplanationAt
              completedTechnicalEntropyModel () (fun _ : Unit => False)) := by
  have route :=
    completedTechnicalEntropyContext
      |>.established_match_exposes_complete_technical_route
        completedTechnicalEntropyMatch
  have ordinary :=
    completedTechnicalEntropyContext
      |>.applicable_route_realizes_structural_black_hole_microstate_entropy_explanation
        route
  refine ⟨completedTechnicalEntropyMatch, route, ordinary, ?_⟩
  intro sourced
  exact
    completedTechnicalEntropyContext
      |>.source_structural_black_hole_microstate_entropy_explanation_exposes_derivation
        completedTechnicalEntropyModel sourced

def rejectingTechnicalEntropyInterpretation :
    BlackHoleMicrostateEntropyInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit where
  theoryUsesEntropyModel := fun _ _ => True
  entropyModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedMicrostateEntropyMatch
  physicalClaim := fun _ _ _ => True

theorem a_completed_technical_match_does_not_supply_grounding :
    completedTechnicalEntropyContext.EstablishedBlackHoleMicrostateEntropyMatchAt
        completedTechnicalEntropyModel ∧
      ¬completedTechnicalEntropyContext.TheoryModelGroundingAt
        rejectingTechnicalEntropyInterpretation
        TestTheory.selected TestWorld.selected
        completedTechnicalEntropyModel := by
  refine ⟨completedTechnicalEntropyMatch, ?_⟩
  intro grounding
  have modelClaim :
      (completedTechnicalEntropyContext.toTheoryModelContext
        rejectingTechnicalEntropyInterpretation).modelEntails
          completedTechnicalEntropyModel
          .establishedMicrostateEntropyMatch () :=
    ⟨completedTechnicalEntropyMatch.1,
      completedTechnicalEntropyContext
        |>.established_match_realizes_every_shared_claim
          completedTechnicalEntropyMatch
          .establishedMicrostateEntropyMatch⟩
  have transferred :=
    grounding.1.2 .establishedMicrostateEntropyMatch modelClaim
  exact transferred.2 rfl

def noMicrostateEntropyRoute :
    BlackHoleMicrostateEntropyContext Unit Unit Unit Unit Unit where
  selectedMacroscopicDescription := ()
  selectedMicroscopicDescription := ()
  selectedSector := ()
  selectedMacroscopicRegime := ()
  selectedMicroscopicRegime := ()
  selectedMacroscopicEntropy := ()
  selectedMicroscopicEntropy := ()
  macroscopicValidity := { validAt := fun _ _ => True }
  microscopicValidity := { validAt := fun _ _ => True }
  macroscopicDescriptionRepresentsSector := fun _ _ _ => True
  microscopicDescriptionRepresentsSector := fun _ _ _ => True
  descriptionsRepresentSameConservedSector := fun _ _ _ => True
  macroscopicEntropyCalculated := fun _ _ _ _ => False
  microscopicEntropyCalculated := fun _ _ _ _ => False
  comparisonControlled := fun _ _ _ _ _ => False
  entropyAgreementCalculated := fun _ _ _ => False

def noMicrostateEntropyRouteModel :
    BlackHoleMicrostateEntropyModel Unit Unit Unit Unit Unit :=
  noMicrostateEntropyRoute.selectedModel

def allMicrostateEntropyClaimsDeclaredTrue :
    BlackHoleMicrostateEntropyInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit where
  theoryUsesEntropyModel := fun _ _ => True
  entropyModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredClaimsGroundingWithoutEntropyRoute :
    noMicrostateEntropyRoute.TheoryModelGroundingAt
      allMicrostateEntropyClaimsDeclaredTrue
      TestTheory.selected TestWorld.selected
      noMicrostateEntropyRouteModel := by
  apply noMicrostateEntropyRoute.theory_model_inputs_establish_grounding
  · rfl
  · exact
      ⟨rfl, ⟨trivial, trivial, trivial, trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_entropy_match_route :
    noMicrostateEntropyRoute.TheoryModelGroundingAt
        allMicrostateEntropyClaimsDeclaredTrue
        TestTheory.selected TestWorld.selected
        noMicrostateEntropyRouteModel ∧
      ¬noMicrostateEntropyRoute.BlackHoleMicrostateEntropyRouteApplicableAt
        noMicrostateEntropyRouteModel :=
  ⟨declaredClaimsGroundingWithoutEntropyRoute,
    fun route => route.2.2.1 route.2.1⟩

theorem
    setup_bounded_grounding_does_not_exhibit_nonvacuous_microstate_entropy_match :
    noMicrostateEntropyRoute.TheoryModelGroundingAt
        allMicrostateEntropyClaimsDeclaredTrue
        TestTheory.selected TestWorld.selected
        noMicrostateEntropyRouteModel ∧
      ¬noMicrostateEntropyRouteModel.NonvacuousBlackHoleMicrostateEntropyMatchAt ∧
        ¬noMicrostateEntropyRoute.EstablishedBlackHoleMicrostateEntropyMatchAt
          noMicrostateEntropyRouteModel := by
  refine ⟨declaredClaimsGroundingWithoutEntropyRoute, ?_⟩
  have noDirect :
      ¬noMicrostateEntropyRouteModel.NonvacuousBlackHoleMicrostateEntropyMatchAt := by
    intro direct
    exact direct.2.1
  exact ⟨noDirect, fun established => noDirect established.2⟩

theorem theory_and_world_claims_do_not_reconstruct_entropy_match_route :
    let semantics :=
      noMicrostateEntropyRoute.toTheoryModelContext
        allMicrostateEntropyClaimsDeclaredTrue
    semantics.theoryEntails
        (entropyTheoryAt TestTheory.selected noMicrostateEntropyRouteModel)
        .establishedMicrostateEntropyMatch () ∧
      semantics.trueIn
          (entropyWorldAt TestWorld.selected noMicrostateEntropyRouteModel)
          .establishedMicrostateEntropyMatch () ∧
        ¬noMicrostateEntropyRoute.BlackHoleMicrostateEntropyRouteApplicableAt
          noMicrostateEntropyRouteModel := by
  exact
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
      fun route => route.2.2.1 route.2.1⟩

/- A finite inhabited model in which the complete comparison is active. -/
def routeActiveContext :
    BlackHoleMicrostateEntropyContext Bool Bool Bool Bool Bool where
  selectedMacroscopicDescription := false
  selectedMicroscopicDescription := true
  selectedSector := false
  selectedMacroscopicRegime := false
  selectedMicroscopicRegime := true
  selectedMacroscopicEntropy := false
  selectedMicroscopicEntropy := true
  macroscopicValidity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  microscopicValidity :=
    { validAt := fun description regime =>
        description = true ∧ regime = true }
  macroscopicDescriptionRepresentsSector :=
    fun description sector regime =>
      description = false ∧ sector = false ∧ regime = false
  microscopicDescriptionRepresentsSector :=
    fun description sector regime =>
      description = true ∧ sector = false ∧ regime = true
  descriptionsRepresentSameConservedSector :=
    fun macroscopic microscopic sector =>
      macroscopic = false ∧ microscopic = true ∧ sector = false
  macroscopicEntropyCalculated :=
    fun description sector regime entropy =>
      description = false ∧ sector = false ∧ regime = false ∧
        entropy = false
  microscopicEntropyCalculated :=
    fun description sector regime entropy =>
      description = true ∧ sector = false ∧ regime = true ∧
        entropy = true
  comparisonControlled :=
    fun macroscopic microscopic sector macroscopicRegime microscopicRegime =>
      macroscopic = false ∧ microscopic = true ∧ sector = false ∧
        macroscopicRegime = false ∧ microscopicRegime = true
  entropyAgreementCalculated :=
    fun sector macroscopicEntropy microscopicEntropy =>
      sector = false ∧ macroscopicEntropy = false ∧
        microscopicEntropy = true

def routeActiveModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  routeActiveContext.selectedModel

theorem route_active_model_realizes_nonvacuous_microstate_entropy_match :
    routeActiveModel.NonvacuousBlackHoleMicrostateEntropyMatchAt := by
  simp [
    BlackHoleMicrostateEntropyModel.NonvacuousBlackHoleMicrostateEntropyMatchAt,
    BlackHoleMicrostateEntropyModel.SelectedSameSectorDescriptions,
    routeActiveModel, routeActiveContext, selectedModel, modelAt]

inductive DirectBlackHoleMicrostateEntropyIndex where
  | macroscopicDescription
  | microscopicDescription
  | sector
  | macroscopicRegime
  | microscopicRegime
  | macroscopicEntropy
  | microscopicEntropy

def modelWithChangedDirectBlackHoleMicrostateEntropyIndex :
    DirectBlackHoleMicrostateEntropyIndex →
      BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool
  | .macroscopicDescription =>
      { routeActiveModel with macroscopicDescription := true }
  | .microscopicDescription =>
      { routeActiveModel with microscopicDescription := false }
  | .sector => { routeActiveModel with sector := true }
  | .macroscopicRegime =>
      { routeActiveModel with macroscopicRegime := true }
  | .microscopicRegime =>
      { routeActiveModel with microscopicRegime := false }
  | .macroscopicEntropy =>
      { routeActiveModel with macroscopicEntropy := true }
  | .microscopicEntropy =>
      { routeActiveModel with microscopicEntropy := false }

inductive DirectBlackHoleMicrostateEntropyRelation where
  | macroscopicValidity
  | microscopicValidity
  | macroscopicSectorRepresentation
  | microscopicSectorRepresentation
  | sameConservedSector
  | macroscopicEntropyCalculation
  | microscopicEntropyCalculation
  | comparisonControl
  | entropyAgreement

def modelWithChangedDirectBlackHoleMicrostateEntropyRelation :
    DirectBlackHoleMicrostateEntropyRelation →
      BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool
  | .macroscopicValidity =>
      { routeActiveModel with macroscopicValidAt := fun _ _ => False }
  | .microscopicValidity =>
      { routeActiveModel with microscopicValidAt := fun _ _ => False }
  | .macroscopicSectorRepresentation =>
      {
        routeActiveModel with
        macroscopicDescriptionRepresentsSector := fun _ _ _ => False
      }
  | .microscopicSectorRepresentation =>
      {
        routeActiveModel with
        microscopicDescriptionRepresentsSector := fun _ _ _ => False
      }
  | .sameConservedSector =>
      {
        routeActiveModel with
        descriptionsRepresentSameConservedSector := fun _ _ _ => False
      }
  | .macroscopicEntropyCalculation =>
      {
        routeActiveModel with
        macroscopicEntropyCalculated := fun _ _ _ _ => False
      }
  | .microscopicEntropyCalculation =>
      {
        routeActiveModel with
        microscopicEntropyCalculated := fun _ _ _ _ => False
      }
  | .comparisonControl =>
      { routeActiveModel with comparisonControlled := fun _ _ _ _ _ => False }
  | .entropyAgreement =>
      {
        routeActiveModel with
        entropyAgreementCalculated := fun _ _ _ => False
      }

theorem all_seven_black_hole_microstate_entropy_indices_are_directly_active :
    ∀ index : DirectBlackHoleMicrostateEntropyIndex,
      ¬BlackHoleMicrostateEntropyModel.NonvacuousBlackHoleMicrostateEntropyMatchAt
        (modelWithChangedDirectBlackHoleMicrostateEntropyIndex index) := by
  intro index
  cases index <;>
  simp [
    BlackHoleMicrostateEntropyModel.NonvacuousBlackHoleMicrostateEntropyMatchAt,
    BlackHoleMicrostateEntropyModel.SelectedSameSectorDescriptions,
    modelWithChangedDirectBlackHoleMicrostateEntropyIndex,
    routeActiveModel, routeActiveContext, selectedModel, modelAt]

theorem
    all_nine_black_hole_microstate_entropy_relation_families_are_directly_active :
    ∀ relation : DirectBlackHoleMicrostateEntropyRelation,
      ¬BlackHoleMicrostateEntropyModel.NonvacuousBlackHoleMicrostateEntropyMatchAt
        (modelWithChangedDirectBlackHoleMicrostateEntropyRelation relation) := by
  intro relation
  cases relation <;>
  simp [
    BlackHoleMicrostateEntropyModel.NonvacuousBlackHoleMicrostateEntropyMatchAt,
    BlackHoleMicrostateEntropyModel.SelectedSameSectorDescriptions,
    modelWithChangedDirectBlackHoleMicrostateEntropyRelation,
    routeActiveModel, routeActiveContext, selectedModel, modelAt]

theorem
    all_sixteen_black_hole_microstate_entropy_model_components_are_directly_active :
    (∀ index : DirectBlackHoleMicrostateEntropyIndex,
      ¬BlackHoleMicrostateEntropyModel.NonvacuousBlackHoleMicrostateEntropyMatchAt
        (modelWithChangedDirectBlackHoleMicrostateEntropyIndex index)) ∧
      ∀ relation : DirectBlackHoleMicrostateEntropyRelation,
        ¬BlackHoleMicrostateEntropyModel.NonvacuousBlackHoleMicrostateEntropyMatchAt
          (modelWithChangedDirectBlackHoleMicrostateEntropyRelation relation) :=
  ⟨all_seven_black_hole_microstate_entropy_indices_are_directly_active,
    all_nine_black_hole_microstate_entropy_relation_families_are_directly_active⟩

def selectedSemanticsContext :
    BlackHoleMicrostateEntropyContext Bool Bool Bool Bool Bool where
  selectedMacroscopicDescription := false
  selectedMicroscopicDescription := false
  selectedSector := false
  selectedMacroscopicRegime := false
  selectedMicroscopicRegime := false
  selectedMacroscopicEntropy := false
  selectedMicroscopicEntropy := false
  macroscopicValidity := { validAt := fun _ _ => False }
  microscopicValidity := { validAt := fun _ _ => False }
  macroscopicDescriptionRepresentsSector := fun _ _ _ => False
  microscopicDescriptionRepresentsSector := fun _ _ _ => False
  descriptionsRepresentSameConservedSector := fun _ _ _ => False
  macroscopicEntropyCalculated := fun _ _ _ _ => False
  microscopicEntropyCalculated := fun _ _ _ _ => False
  comparisonControlled := fun _ _ _ _ _ => False
  entropyAgreementCalculated := fun _ _ _ => False

def selectedSemanticsModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedMacroscopicDescriptionModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with macroscopicDescription := true }

def changedMicroscopicDescriptionModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with microscopicDescription := true }

def changedSectorModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with sector := true }

def changedMacroscopicRegimeModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with macroscopicRegime := true }

def changedMicroscopicRegimeModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with microscopicRegime := true }

def changedMacroscopicEntropyModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with macroscopicEntropy := true }

def changedMicroscopicEntropyModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with microscopicEntropy := true }

def changedMacroscopicValidityModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with macroscopicValidAt := fun _ _ => True }

def changedMicroscopicValidityModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with microscopicValidAt := fun _ _ => True }

def changedMacroscopicSectorRepresentationModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    macroscopicDescriptionRepresentsSector := fun _ _ _ => True
  }

def changedMicroscopicSectorRepresentationModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    microscopicDescriptionRepresentsSector := fun _ _ _ => True
  }

def changedSameConservedSectorModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    descriptionsRepresentSameConservedSector := fun _ _ _ => True
  }

def changedMacroscopicEntropyCalculationModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    macroscopicEntropyCalculated := fun _ _ _ _ => True
  }

def changedMicroscopicEntropyCalculationModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    microscopicEntropyCalculated := fun _ _ _ _ => True
  }

def changedComparisonControlModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    comparisonControlled := fun _ _ _ _ _ => True
  }

def changedEntropyAgreementModel :
    BlackHoleMicrostateEntropyModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    entropyAgreementCalculated := fun _ _ _ => True
  }

theorem selected_microstate_entropy_indices_are_distinct :
    (selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          selectedSemanticsModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMacroscopicDescriptionModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMicroscopicDescriptionModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedSectorModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMacroscopicRegimeModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMicroscopicRegimeModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMacroscopicEntropyModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMicroscopicEntropyModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed :=
      congrArg (fun model => model.macroscopicDescription) equal
    simp [
      changedMacroscopicDescriptionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.microscopicDescription) equal
    simp [
      changedMicroscopicDescriptionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.sector) equal
    simp [
      changedSectorModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.macroscopicRegime) equal
    simp [
      changedMacroscopicRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.microscopicRegime) equal
    simp [
      changedMicroscopicRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.macroscopicEntropy) equal
    simp [
      changedMacroscopicEntropyModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.microscopicEntropy) equal
    simp [
      changedMicroscopicEntropyModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem
    selected_microstate_entropy_relations_are_not_semantically_inert :
    (¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMacroscopicValidityModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMicroscopicValidityModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMacroscopicSectorRepresentationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMicroscopicSectorRepresentationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedSameConservedSectorModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMacroscopicEntropyCalculationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMicroscopicEntropyCalculationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedComparisonControlModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedEntropyAgreementModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg (fun model => model.macroscopicValidAt false false)
        selected
    simp [
      changedMacroscopicValidityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg (fun model => model.microscopicValidAt false false)
        selected
    simp [
      changedMicroscopicValidityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.macroscopicDescriptionRepresentsSector
            false false false)
        selected
    simp [
      changedMacroscopicSectorRepresentationModel,
      selectedSemanticsModel, selectedSemanticsContext,
      selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.microscopicDescriptionRepresentsSector
            false false false)
        selected
    simp [
      changedMicroscopicSectorRepresentationModel,
      selectedSemanticsModel, selectedSemanticsContext,
      selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.descriptionsRepresentSameConservedSector
            false false false)
        selected
    simp [
      changedSameConservedSectorModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.macroscopicEntropyCalculated
            false false false false)
        selected
    simp [
      changedMacroscopicEntropyCalculationModel,
      selectedSemanticsModel, selectedSemanticsContext,
      selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.microscopicEntropyCalculated
            false false false false)
        selected
    simp [
      changedMicroscopicEntropyCalculationModel,
      selectedSemanticsModel, selectedSemanticsContext,
      selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.comparisonControlled
            false false false false false)
        selected
    simp [
      changedComparisonControlModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.entropyAgreementCalculated false false false)
        selected
    simp [
      changedEntropyAgreementModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse

theorem
    selected_microstate_entropy_indices_and_relations_are_not_semantically_inert :
    ((selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          selectedSemanticsModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMacroscopicDescriptionModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMicroscopicDescriptionModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedSectorModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMacroscopicRegimeModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMicroscopicRegimeModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMacroscopicEntropyModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMicroscopicEntropyModel)) ∧
    ((¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMacroscopicValidityModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMicroscopicValidityModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMacroscopicSectorRepresentationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMicroscopicSectorRepresentationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedSameConservedSectorModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMacroscopicEntropyCalculationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedMicroscopicEntropyCalculationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedComparisonControlModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedBlackHoleMicrostateEntropySemanticsAt
          changedEntropyAgreementModel)) :=
  ⟨selected_microstate_entropy_indices_are_distinct,
    selected_microstate_entropy_relations_are_not_semantically_inert⟩

inductive PhysicalBlackHoleMicrostateSource where
  | stromingerVafa1996WeightedEllipticGenus
  | callanMaldacena1996ExtremalD1D5Momentum
  | horowitzStrominger1996NearExtremalBlackString
deriving DecidableEq, Repr

structure PhysicalBlackHoleMicrostateReadout where
  source : PhysicalBlackHoleMicrostateSource
  macroscopicChargeSector : Nat
  microscopicChargeSector : Nat
  d1Charge : Nat
  d5Charge : Nat
  momentumCharge : Nat
  electricChargeSquaredHalf : Nat
  symmetricProductCopyCount : Nat
  worldvolumeCentralCharge : Nat
  leftMovingMomentum : Nat
  rightMovingMomentum : Nat
  longitudinalMomentumQuantum : Nat
  newtonConstant : Nat
  horizonArea : Nat
  macroscopicEntropy : Nat
  microscopicLeadingEntropy : Nat
  finiteChargeMicroscopicRadicand : Nat
  macroscopicLeadingRadicand : Nat
  weightedProtectedIndexRatherThanRawDegeneracy : Bool
  actualBPSDegeneracyMayDependOnModuli : Bool
  lowDensityNearExtremalScopeRequired : Bool
  exactFiniteChargeEntropyAgreementEstablished : Bool
  evaporationInformationLossResolved : Bool

def physicalStromingerVafa1996WeightedMicrostateEntropy :
    PhysicalBlackHoleMicrostateReadout where
  source := .stromingerVafa1996WeightedEllipticGenus
  macroscopicChargeSector := 4
  microscopicChargeSector := 4
  d1Charge := 0
  d5Charge := 0
  momentumCharge := 9
  electricChargeSquaredHalf := 4
  symmetricProductCopyCount := 5
  worldvolumeCentralCharge := 30
  leftMovingMomentum := 9
  rightMovingMomentum := 0
  longitudinalMomentumQuantum := 0
  newtonConstant := 1
  horizonArea := 24
  macroscopicEntropy := 6
  microscopicLeadingEntropy := 6
  finiteChargeMicroscopicRadicand := 45
  macroscopicLeadingRadicand := 36
  weightedProtectedIndexRatherThanRawDegeneracy := true
  actualBPSDegeneracyMayDependOnModuli := true
  lowDensityNearExtremalScopeRequired := false
  exactFiniteChargeEntropyAgreementEstablished := false
  evaporationInformationLossResolved := false

def physicalCallanMaldacena1996ExtremalMicrostateEntropy :
    PhysicalBlackHoleMicrostateReadout where
  source := .callanMaldacena1996ExtremalD1D5Momentum
  macroscopicChargeSector := 14
  microscopicChargeSector := 14
  d1Charge := 1
  d5Charge := 4
  momentumCharge := 9
  electricChargeSquaredHalf := 0
  symmetricProductCopyCount := 0
  worldvolumeCentralCharge := 24
  leftMovingMomentum := 9
  rightMovingMomentum := 0
  longitudinalMomentumQuantum := 0
  newtonConstant := 1
  horizonArea := 24
  macroscopicEntropy := 6
  microscopicLeadingEntropy := 6
  finiteChargeMicroscopicRadicand := 36
  macroscopicLeadingRadicand := 36
  weightedProtectedIndexRatherThanRawDegeneracy := false
  actualBPSDegeneracyMayDependOnModuli := false
  lowDensityNearExtremalScopeRequired := false
  exactFiniteChargeEntropyAgreementEstablished := false
  evaporationInformationLossResolved := false

def physicalHorowitzStrominger1996ChiralBlackStringEntropy :
    PhysicalBlackHoleMicrostateReadout where
  source := .horowitzStrominger1996NearExtremalBlackString
  macroscopicChargeSector := 7
  microscopicChargeSector := 7
  d1Charge := 1
  d5Charge := 1
  momentumCharge := 5
  electricChargeSquaredHalf := 0
  symmetricProductCopyCount := 0
  worldvolumeCentralCharge := 6
  leftMovingMomentum := 4
  rightMovingMomentum := 9
  longitudinalMomentumQuantum := 5
  newtonConstant := 1
  horizonArea := 20
  macroscopicEntropy := 5
  microscopicLeadingEntropy := 5
  finiteChargeMicroscopicRadicand := 0
  macroscopicLeadingRadicand := 0
  weightedProtectedIndexRatherThanRawDegeneracy := false
  actualBPSDegeneracyMayDependOnModuli := false
  lowDensityNearExtremalScopeRequired := true
  exactFiniteChargeEntropyAgreementEstablished := false
  evaporationInformationLossResolved := false

def PhysicalStromingerVafaWeightedMicrostateEntropyAt
    (readout : PhysicalBlackHoleMicrostateReadout) : Prop :=
  readout.source = .stromingerVafa1996WeightedEllipticGenus ∧
    readout.macroscopicChargeSector = readout.microscopicChargeSector ∧
      readout.electricChargeSquaredHalf > 1 ∧
        readout.symmetricProductCopyCount =
            readout.electricChargeSquaredHalf + 1 ∧
          readout.worldvolumeCentralCharge =
              6 * readout.symmetricProductCopyCount ∧
            readout.finiteChargeMicroscopicRadicand =
                readout.momentumCharge *
                  readout.symmetricProductCopyCount ∧
              readout.macroscopicLeadingRadicand =
                  readout.momentumCharge *
                    readout.electricChargeSquaredHalf ∧
                readout.finiteChargeMicroscopicRadicand ≠
                    readout.macroscopicLeadingRadicand ∧
                  readout.horizonArea =
                      4 * readout.newtonConstant *
                        readout.macroscopicEntropy ∧
                    readout.weightedProtectedIndexRatherThanRawDegeneracy =
                        true ∧
                      readout.actualBPSDegeneracyMayDependOnModuli = true ∧
                        readout.exactFiniteChargeEntropyAgreementEstablished =
                            false ∧
                          readout.evaporationInformationLossResolved = false

def PhysicalCallanMaldacenaExtremalMicrostateEntropyAt
    (readout : PhysicalBlackHoleMicrostateReadout) : Prop :=
  readout.source = .callanMaldacena1996ExtremalD1D5Momentum ∧
    readout.macroscopicChargeSector = readout.microscopicChargeSector ∧
      readout.d1Charge > 0 ∧
        readout.d5Charge > 0 ∧
          readout.momentumCharge > 0 ∧
            readout.worldvolumeCentralCharge =
                6 * readout.d1Charge * readout.d5Charge ∧
              readout.macroscopicLeadingRadicand =
                  readout.d1Charge * readout.d5Charge *
                    readout.momentumCharge ∧
                readout.macroscopicEntropy ^ 2 =
                    readout.macroscopicLeadingRadicand ∧
                  readout.microscopicLeadingEntropy =
                      readout.macroscopicEntropy ∧
                    readout.horizonArea =
                        4 * readout.newtonConstant *
                          readout.macroscopicEntropy ∧
                      readout.exactFiniteChargeEntropyAgreementEstablished =
                          false ∧
                        readout.evaporationInformationLossResolved = false

def PhysicalHorowitzStromingerChiralBlackStringEntropyAt
    (readout : PhysicalBlackHoleMicrostateReadout) : Prop :=
  readout.source = .horowitzStrominger1996NearExtremalBlackString ∧
    readout.macroscopicChargeSector = readout.microscopicChargeSector ∧
      readout.d1Charge > 0 ∧
        readout.d5Charge > 0 ∧
          readout.leftMovingMomentum > 0 ∧
            readout.rightMovingMomentum > 0 ∧
              readout.leftMovingMomentum +
                  readout.longitudinalMomentumQuantum =
                readout.rightMovingMomentum ∧
                readout.leftMovingMomentum = 2 ^ 2 ∧
                  readout.rightMovingMomentum = 3 ^ 2 ∧
                    readout.macroscopicEntropy = 2 + 3 ∧
                      readout.microscopicLeadingEntropy =
                          readout.macroscopicEntropy ∧
                        readout.horizonArea =
                            4 * readout.newtonConstant *
                              readout.macroscopicEntropy ∧
                          readout.lowDensityNearExtremalScopeRequired = true ∧
                            readout.exactFiniteChargeEntropyAgreementEstablished =
                                false ∧
                              readout.evaporationInformationLossResolved = false

theorem physical_strominger_vafa_weighted_microstate_entropy_is_nonvacuous :
    PhysicalStromingerVafaWeightedMicrostateEntropyAt
      physicalStromingerVafa1996WeightedMicrostateEntropy := by
  norm_num [PhysicalStromingerVafaWeightedMicrostateEntropyAt,
    physicalStromingerVafa1996WeightedMicrostateEntropy]

theorem physical_callan_maldacena_extremal_microstate_entropy_is_nonvacuous :
    PhysicalCallanMaldacenaExtremalMicrostateEntropyAt
      physicalCallanMaldacena1996ExtremalMicrostateEntropy := by
  norm_num [PhysicalCallanMaldacenaExtremalMicrostateEntropyAt,
    physicalCallanMaldacena1996ExtremalMicrostateEntropy]

theorem physical_horowitz_strominger_chiral_black_string_entropy_is_nonvacuous :
    PhysicalHorowitzStromingerChiralBlackStringEntropyAt
      physicalHorowitzStrominger1996ChiralBlackStringEntropy := by
  norm_num [PhysicalHorowitzStromingerChiralBlackStringEntropyAt,
    physicalHorowitzStrominger1996ChiralBlackStringEntropy]

def physicalStromingerVafaMissingSymmetricProductCopy :
    PhysicalBlackHoleMicrostateReadout :=
  { physicalStromingerVafa1996WeightedMicrostateEntropy with
    symmetricProductCopyCount := 4 }

def physicalStromingerVafaFiniteChargeEqualityOverclaim :
    PhysicalBlackHoleMicrostateReadout :=
  { physicalStromingerVafa1996WeightedMicrostateEntropy with
    exactFiniteChargeEntropyAgreementEstablished := true }

def physicalCallanMaldacenaMismatchedChargeSector :
    PhysicalBlackHoleMicrostateReadout :=
  { physicalCallanMaldacena1996ExtremalMicrostateEntropy with
    microscopicChargeSector := 13 }

def physicalHorowitzStromingerWrongChiralMomentumDifference :
    PhysicalBlackHoleMicrostateReadout :=
  { physicalHorowitzStrominger1996ChiralBlackStringEntropy with
    longitudinalMomentumQuantum := 4 }

def physicalHorowitzStromingerInformationLossOverclaim :
    PhysicalBlackHoleMicrostateReadout :=
  { physicalHorowitzStrominger1996ChiralBlackStringEntropy with
    evaporationInformationLossResolved := true }

theorem physical_microstate_entropies_reject_wrong_offsets_sectors_and_scope :
    ¬PhysicalStromingerVafaWeightedMicrostateEntropyAt
        physicalStromingerVafaMissingSymmetricProductCopy ∧
      ¬PhysicalStromingerVafaWeightedMicrostateEntropyAt
        physicalStromingerVafaFiniteChargeEqualityOverclaim ∧
        ¬PhysicalCallanMaldacenaExtremalMicrostateEntropyAt
          physicalCallanMaldacenaMismatchedChargeSector ∧
          ¬PhysicalHorowitzStromingerChiralBlackStringEntropyAt
            physicalHorowitzStromingerWrongChiralMomentumDifference ∧
            ¬PhysicalHorowitzStromingerChiralBlackStringEntropyAt
              physicalHorowitzStromingerInformationLossOverclaim := by
  norm_num [PhysicalStromingerVafaWeightedMicrostateEntropyAt,
    PhysicalCallanMaldacenaExtremalMicrostateEntropyAt,
    PhysicalHorowitzStromingerChiralBlackStringEntropyAt,
    physicalStromingerVafaMissingSymmetricProductCopy,
    physicalStromingerVafaFiniteChargeEqualityOverclaim,
    physicalCallanMaldacenaMismatchedChargeSector,
    physicalHorowitzStromingerWrongChiralMomentumDifference,
    physicalHorowitzStromingerInformationLossOverclaim,
    physicalStromingerVafa1996WeightedMicrostateEntropy,
    physicalCallanMaldacena1996ExtremalMicrostateEntropy,
    physicalHorowitzStrominger1996ChiralBlackStringEntropy]

theorem
    microstate_entropies_distinguish_weighted_indices_d1d5p_counts_and_chiral_black_strings :
    PhysicalStromingerVafaWeightedMicrostateEntropyAt
        physicalStromingerVafa1996WeightedMicrostateEntropy ∧
      PhysicalCallanMaldacenaExtremalMicrostateEntropyAt
        physicalCallanMaldacena1996ExtremalMicrostateEntropy ∧
        PhysicalHorowitzStromingerChiralBlackStringEntropyAt
          physicalHorowitzStrominger1996ChiralBlackStringEntropy ∧
          physicalStromingerVafa1996WeightedMicrostateEntropy.symmetricProductCopyCount =
              5 ∧
            physicalStromingerVafa1996WeightedMicrostateEntropy.finiteChargeMicroscopicRadicand =
                45 ∧
              physicalStromingerVafa1996WeightedMicrostateEntropy.macroscopicLeadingRadicand =
                  36 ∧
                physicalCallanMaldacena1996ExtremalMicrostateEntropy.macroscopicEntropy =
                    6 ∧
                  physicalHorowitzStrominger1996ChiralBlackStringEntropy.macroscopicEntropy =
                      5 ∧
                    ¬PhysicalStromingerVafaWeightedMicrostateEntropyAt
                      physicalStromingerVafaFiniteChargeEqualityOverclaim ∧
                      ¬PhysicalHorowitzStromingerChiralBlackStringEntropyAt
                        physicalHorowitzStromingerInformationLossOverclaim := by
  norm_num [PhysicalStromingerVafaWeightedMicrostateEntropyAt,
    PhysicalCallanMaldacenaExtremalMicrostateEntropyAt,
    PhysicalHorowitzStromingerChiralBlackStringEntropyAt,
    physicalStromingerVafaFiniteChargeEqualityOverclaim,
    physicalHorowitzStromingerInformationLossOverclaim,
    physicalStromingerVafa1996WeightedMicrostateEntropy,
    physicalCallanMaldacena1996ExtremalMicrostateEntropy,
    physicalHorowitzStrominger1996ChiralBlackStringEntropy]

end Countermodels

end BlackHoleMicrostateEntropyContext

end PhysicsLogic.Framework
