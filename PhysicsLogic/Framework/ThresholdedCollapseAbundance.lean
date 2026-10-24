import PhysicsLogic.Framework.CosmologicalPerturbationCollapse
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.ProbabilityRoles
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ReductionAndEmergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Thresholded Collapse Abundance

Press-Schechter 1974 and Bond-Cole-Efstathiou-Kaiser 1991 independently use
the same narrow inference.

A statistical collapse-threshold setup licenses two separate paper-local
calculations: one yields a raw threshold-counted mass fraction, while another
supplies the material omitted by that raw count without consuming the raw
result as a premise. A final paper-local calculation consumes both outputs
and converts the completed count into a normalized differential mass spectrum.

The proof-free calculation model retains the selected field, population, raw
mass fraction, completed mass fraction, spectrum, and regime together with all
four relation families used by this route. Paper adapters must certify those
exact semantics before route applicability and must additionally supply the
actual threshold-counting setup before theory/world grounding can be used.

The generic shared route does not require Gaussian fields, filters, random
walks, absorbing barriers, spherical collapse, accretion, a factor of two,
halo finders, merger histories, or observational abundance. Separate
source-qualified physical readouts retain the original counting equations,
distinct factor-two mechanisms, sharp-k and correlated-filter behavior,
calibration qualifications, and merger premises without imposing any of those
source-specific ingredients on the generic route or proving their mathematics.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.ProbabilityRoles
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ReductionAndEmergence

universe
  uField uPopulation uSpectrum uFraction uRegime uTheory uWorld uDerivation
  uCollapseBackground uCollapsePerturbation uCollapseRegime

/-- The statistical ensemble selected by one threshold-counting model. -/
structure ThresholdCountingEnsemble
    (Field : Type uField) (Population : Type uPopulation) where
  field : Field
  population : Population

/-- The threshold-crossing event whose raw mass fraction is counted. -/
structure ThresholdCrossingEvent
    (Field : Type uField) (Population : Type uPopulation) where
  field : Field
  population : Population

/--
Proof-free source-side data for the threshold count and missing-mass
accounting. The candidate spectrum is retained because both original routes
tie their counting setup and mass accounting to the spectrum later obtained.
-/
structure ThresholdMassAccountingDescription
    (Field : Type uField) (Population : Type uPopulation)
    (Spectrum : Type uSpectrum) (Fraction : Type uFraction)
    (Regime : Type uRegime) where
  field : Field
  population : Population
  rawFraction : Fraction
  completedFraction : Fraction
  spectrum : Spectrum
  regime : Regime

/-!
The source-sensitive reduction and explanation projections retain the selected
threshold-accounting description together with one typed paper-local
derivation and its proposition-valued realization relation. It stores no
counting, accounting, or spectrum proof.
-/
structure ThresholdedAbundanceDerivationSourceConstraint
    (Field : Type uField) (Population : Type uPopulation)
    (Spectrum : Type uSpectrum) (Fraction : Type uFraction)
    (Regime : Type uRegime) (Derivation : Type uDerivation) where
  thresholdAccounting :
    ThresholdMassAccountingDescription
      Field Population Spectrum Fraction Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- The selected normalized differential-abundance description. -/
structure NormalizedCollapseAbundanceDescription
    (Field : Type uField) (Population : Type uPopulation)
    (Spectrum : Type uSpectrum) (Regime : Type uRegime) where
  field : Field
  population : Population
  spectrum : Spectrum
  regime : Regime

/--
The scoped normalized-spectrum behavior derived by the shared route. This is
not a halo-identification, galaxy-formation, or full cosmological-theory claim.
-/
structure ScopedNormalizedCollapseAbundance
    (Field : Type uField) (Population : Type uPopulation)
    (Spectrum : Type uSpectrum) (Fraction : Type uFraction)
    (Regime : Type uRegime) where
  field : Field
  population : Population
  completedFraction : Fraction
  spectrum : Spectrum
  regime : Regime

/--
Proof-free semantics selected by one thresholded-abundance calculation. The
model stores no proof of its setup, calculations, or abundance conclusion.
-/
structure ThresholdedCollapseAbundanceModel
    (Field : Type uField)
    (Population : Type uPopulation)
    (Spectrum : Type uSpectrum) where
  Fraction : Type uFraction
  Regime : Type uRegime
  field : Field
  population : Population
  rawFraction : Fraction
  completedFraction : Fraction
  spectrum : Spectrum
  regime : Regime
  thresholdCountingSetupFor :
    Field → Population → Regime → Spectrum → Prop
  rawThresholdFractionFor :
    Field → Population → Fraction → Regime → Spectrum → Prop
  missingMassAccountedFor :
    Field → Population → Fraction → Fraction → Regime → Spectrum → Prop
  normalizedDifferentialSpectrumFor :
    Field → Population → Fraction → Regime → Spectrum → Prop

namespace ThresholdedCollapseAbundanceModel

variable
  {Field : Type uField}
  {Population : Type uPopulation}
  {Spectrum : Type uSpectrum}

/-- The selected threshold-counting and mass-accounting data, without proofs. -/
def selectedThresholdMassAccountingDescription
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    ThresholdMassAccountingDescription
      Field Population Spectrum model.Fraction model.Regime where
  field := model.field
  population := model.population
  rawFraction := model.rawFraction
  completedFraction := model.completedFraction
  spectrum := model.spectrum
  regime := model.regime

/-- The exact source-sensitive constraint selected by this model. -/
def selectedThresholdedAbundanceDerivationSourceConstraint
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ThresholdedAbundanceDerivationSourceConstraint
      Field Population Spectrum model.Fraction model.Regime Derivation where
  thresholdAccounting := model.selectedThresholdMassAccountingDescription
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected target abundance description, without a spectrum proof. -/
def selectedNormalizedCollapseAbundanceDescription
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    NormalizedCollapseAbundanceDescription
      Field Population Spectrum model.Regime where
  field := model.field
  population := model.population
  spectrum := model.spectrum
  regime := model.regime

/-- The exact normalized-spectrum behavior compared by the reduction. -/
def selectedScopedNormalizedCollapseAbundance
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    ScopedNormalizedCollapseAbundance
      Field Population Spectrum model.Fraction model.Regime where
  field := model.field
  population := model.population
  completedFraction := model.completedFraction
  spectrum := model.spectrum
  regime := model.regime

/--
The complete inhabited thresholded-abundance route, stated directly on one
selected field, population, pair of fraction values, spectrum, and regime.
Unlike the implication-valued calculation bridges, the threshold setup, raw
count, missing-mass accounting, and normalized spectrum all hold at the same
model.
-/
def NonvacuousThresholdedCollapseAbundanceAt
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    Prop :=
  model.thresholdCountingSetupFor
      model.field model.population model.regime model.spectrum ∧
    model.rawThresholdFractionFor
        model.field model.population model.rawFraction model.regime
          model.spectrum ∧
      model.missingMassAccountedFor
          model.field model.population model.rawFraction
            model.completedFraction model.regime model.spectrum ∧
        model.normalizedDifferentialSpectrumFor
          model.field model.population model.completedFraction model.regime
            model.spectrum

end ThresholdedCollapseAbundanceModel

structure ThresholdedCollapseAbundanceTheory
    (Theory : Type uTheory)
    (Field : Type uField)
    (Population : Type uPopulation)
    (Spectrum : Type uSpectrum) where
  theory : Theory
  model : ThresholdedCollapseAbundanceModel Field Population Spectrum

structure ThresholdedCollapseAbundanceWorld
    (World : Type uWorld)
    (Field : Type uField)
    (Population : Type uPopulation)
    (Spectrum : Type uSpectrum) where
  world : World
  model : ThresholdedCollapseAbundanceModel Field Population Spectrum

inductive ThresholdedCollapseAbundanceClaim where
  | selectedThresholdedCollapseAbundanceSemantics
  | thresholdCountingSetup
  | rawThresholdCalculation
  | rawThresholdFraction
  | massAccountingCalculation
  | missingMassAccounted
  | normalizedSpectrumCalculation
  | routeApplicable
  | normalizedDifferentialSpectrum
  | establishedThresholdedAbundance
deriving DecidableEq, Repr

structure ThresholdedCollapseAbundanceInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Field : Type uField)
    (Population : Type uPopulation)
    (Spectrum : Type uSpectrum) where
  theoryUsesAbundanceModel :
    Theory →
      ThresholdedCollapseAbundanceModel Field Population Spectrum →
      Prop
  abundanceModelRepresentsWorld :
    ThresholdedCollapseAbundanceModel Field Population Spectrum →
      World → Prop
  theoryClaim :
    Theory →
      ThresholdedCollapseAbundanceModel Field Population Spectrum →
      ThresholdedCollapseAbundanceClaim → Prop
  physicalClaim :
    World →
      ThresholdedCollapseAbundanceModel Field Population Spectrum →
      ThresholdedCollapseAbundanceClaim → Prop

/--
Neutral semantics for the repeated threshold-count, missing-mass-accounting,
and normalized-spectrum route.
-/
structure ThresholdedCollapseAbundanceContext
    (Field : Type uField)
    (Population : Type uPopulation)
    (Spectrum : Type uSpectrum) where
  Fraction : Type uFraction
  Regime : Type uRegime
  selectedField : Field
  selectedPopulation : Population
  selectedRawFraction : Fraction
  selectedCompletedFraction : Fraction
  selectedSpectrum : Spectrum
  selectedRegime : Regime
  thresholdCountingSetupFor :
    Field → Population → Regime → Spectrum → Prop
  rawThresholdFractionFor :
    Field → Population → Fraction → Regime → Spectrum → Prop
  missingMassAccountedFor :
    Field → Population → Fraction → Fraction → Regime → Spectrum → Prop
  normalizedDifferentialSpectrumFor :
    Field → Population → Fraction → Regime → Spectrum → Prop

namespace ThresholdedCollapseAbundanceContext

variable
  {Field : Type uField}
  {Population : Type uPopulation}
  {Spectrum : Type uSpectrum}
  (context :
    ThresholdedCollapseAbundanceContext Field Population Spectrum)

/-- The exact proof-free model selected by this context. -/
def calculationModelAt
    (field : Field) (population : Population)
    (rawFraction completedFraction : context.Fraction)
    (spectrum : Spectrum) (regime : context.Regime) :
    ThresholdedCollapseAbundanceModel Field Population Spectrum where
  Fraction := context.Fraction
  Regime := context.Regime
  field := field
  population := population
  rawFraction := rawFraction
  completedFraction := completedFraction
  spectrum := spectrum
  regime := regime
  thresholdCountingSetupFor := context.thresholdCountingSetupFor
  rawThresholdFractionFor := context.rawThresholdFractionFor
  missingMassAccountedFor := context.missingMassAccountedFor
  normalizedDifferentialSpectrumFor :=
    context.normalizedDifferentialSpectrumFor

/-- Compatibility name for the context-selected calculation model. -/
def modelAt
    (field : Field) (population : Population)
    (rawFraction completedFraction : context.Fraction)
    (spectrum : Spectrum) (regime : context.Regime) :
    ThresholdedCollapseAbundanceModel Field Population Spectrum :=
  context.calculationModelAt field population rawFraction completedFraction
    spectrum regime

/-- The unique model fixed by the context's six selected physical values. -/
def selectedModel :
    ThresholdedCollapseAbundanceModel Field Population Spectrum :=
  context.calculationModelAt context.selectedField context.selectedPopulation
    context.selectedRawFraction context.selectedCompletedFraction
      context.selectedSpectrum context.selectedRegime

/--
The selected model retains all six physical values and all four relation
families exactly. This supplies no setup or calculation result.
-/
def SelectedThresholdedCollapseAbundanceSemanticsAt
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    Prop :=
  model = context.selectedModel

def ThresholdCountingSetupAt
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    Prop :=
  context.SelectedThresholdedCollapseAbundanceSemanticsAt model ∧
    model.thresholdCountingSetupFor
      model.field model.population model.regime model.spectrum

def RawThresholdCalculationAt
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    Prop :=
  context.ThresholdCountingSetupAt model →
    model.rawThresholdFractionFor
      model.field model.population model.rawFraction model.regime
        model.spectrum

/--
The missing-mass calculation is licensed by the selected setup, independently
of whether the raw threshold calculation has already been supplied. The final
spectrum conversion below is the first shared step that consumes both.
-/
def MassAccountingCalculationAt
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    Prop :=
  context.ThresholdCountingSetupAt model →
    model.missingMassAccountedFor
      model.field model.population model.rawFraction model.completedFraction
        model.regime model.spectrum

def NormalizedSpectrumCalculationAt
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    Prop :=
  context.ThresholdCountingSetupAt model →
    model.rawThresholdFractionFor
        model.field model.population model.rawFraction model.regime
          model.spectrum →
      model.missingMassAccountedFor
          model.field model.population model.rawFraction
            model.completedFraction model.regime model.spectrum →
        model.normalizedDifferentialSpectrumFor
          model.field model.population model.completedFraction model.regime
            model.spectrum

def ThresholdedAbundanceRouteApplicableAt
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    Prop :=
  context.ThresholdCountingSetupAt model ∧
    context.RawThresholdCalculationAt model ∧
      context.MassAccountingCalculationAt model ∧
        context.NormalizedSpectrumCalculationAt model

def EstablishedThresholdedCollapseAbundanceAt
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    Prop :=
  context.SelectedThresholdedCollapseAbundanceSemanticsAt model ∧
    model.NonvacuousThresholdedCollapseAbundanceAt

theorem established_abundance_iff_selected_and_nonvacuous
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum} :
    context.EstablishedThresholdedCollapseAbundanceAt model ↔
      context.SelectedThresholdedCollapseAbundanceSemanticsAt model ∧
        model.NonvacuousThresholdedCollapseAbundanceAt :=
  Iff.rfl

/-- The statistical field and population selected by this counting context. -/
def selectedThresholdCountingEnsemble :
    ThresholdCountingEnsemble Field Population where
  field := context.selectedField
  population := context.selectedPopulation

/-- The threshold-crossing event selected by this counting context. -/
def selectedThresholdCrossingEvent :
    ThresholdCrossingEvent Field Population where
  field := context.selectedField
  population := context.selectedPopulation

/--
The raw threshold-counted fraction in its ensemble-probability role. This
relation requires the actual selected setup and raw count. It does not identify
the completed mass fraction, normalized spectrum, or an observed frequency
with that raw probability.
-/
def toEnsembleProbabilityContext :
    EnsembleProbabilityContext
      (ThresholdCountingEnsemble Field Population)
      (ThresholdCrossingEvent Field Population)
      context.Fraction context.Regime where
  ensembleProbability := fun ensemble event fraction regime =>
    ensemble = context.selectedThresholdCountingEnsemble ∧
      event = context.selectedThresholdCrossingEvent ∧
        fraction = context.selectedRawFraction ∧
          regime = context.selectedRegime ∧
            context.ThresholdCountingSetupAt context.selectedModel ∧
              context.selectedModel.rawThresholdFractionFor
                context.selectedField context.selectedPopulation
                  context.selectedRawFraction context.selectedRegime
                    context.selectedSpectrum

def SelectedRawThresholdEnsembleProbability : Prop :=
  context.toEnsembleProbabilityContext.ensembleProbability
    context.selectedThresholdCountingEnsemble
      context.selectedThresholdCrossingEvent context.selectedRawFraction
        context.selectedRegime

/--
Ordinary structural semantics for one selected thresholded-abundance route.
The constraint is the proof-free threshold-counting and mass-accounting
description; satisfaction requires the complete raw route, while the
phenomenon is the direct normalized abundance at the same selected model.
-/
def toStructuralExplanationContext
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    StructuralExplanationContext
      (ThresholdedCollapseAbundanceModel Field Population Spectrum)
      (ThresholdMassAccountingDescription
        Field Population Spectrum model.Fraction model.Regime)
      (ScopedNormalizedCollapseAbundance
        Field Population Spectrum model.Fraction model.Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedThresholdMassAccountingDescription ∧
        scope = () ∧
          context.ThresholdedAbundanceRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedScopedNormalizedCollapseAbundance ∧
        scope = () ∧
          candidate.NonvacuousThresholdedCollapseAbundanceAt

/-- Ordinary structural explanation of one selected abundance route. -/
def DirectStructuralThresholdedCollapseAbundanceExplanationAt
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedScopedNormalizedCollapseAbundance ()

/--
Source-sensitive structural semantics for one selected abundance route.
The typed source constraint retains the paper-local derivation relation but
stores no established abundance, ordinary explanation, or reduction result.
-/
def toSourceStructuralExplanationContext
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ThresholdedCollapseAbundanceModel Field Population Spectrum)
      (ThresholdedAbundanceDerivationSourceConstraint
        Field Population Spectrum model.Fraction model.Regime Derivation)
      (ScopedNormalizedCollapseAbundance
        Field Population Spectrum model.Fraction model.Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedThresholdedAbundanceDerivationSourceConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            context.ThresholdedAbundanceRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedScopedNormalizedCollapseAbundance ∧
        scope = () ∧
          candidate.NonvacuousThresholdedCollapseAbundanceAt

/-- Source-sensitive structural explanation of one selected abundance route. -/
def DirectSourceStructuralThresholdedCollapseAbundanceExplanationAt
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedScopedNormalizedCollapseAbundance ()

/-!
The reduction projection follows the source order shared by both papers.
Realization fixes one inhabited threshold-counting setup. Source support
retains the actual raw count, missing-mass accounting, and the calculation
that converts their outputs into a differential spectrum. The target exhibits
only that selected normalized spectrum. This is a scoped derivational
reduction from one statistical counting description to one abundance result,
not a reduction of cosmological dynamics, halo identity, or galaxy formation.
-/
def toDerivationalReductionContext
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    RealizationContext
      (ThresholdMassAccountingDescription
        Field Population Spectrum model.Fraction model.Regime)
      (NormalizedCollapseAbundanceDescription
        Field Population Spectrum model.Regime)
      (ScopedNormalizedCollapseAbundance
        Field Population Spectrum model.Fraction model.Regime) where
  realizes := fun sourceDescription targetDescription =>
    sourceDescription =
        model.selectedThresholdMassAccountingDescription ∧
      targetDescription =
          model.selectedNormalizedCollapseAbundanceDescription ∧
        context.ThresholdCountingSetupAt model
  microSupports := fun sourceDescription behavior =>
    sourceDescription =
        model.selectedThresholdMassAccountingDescription ∧
      behavior = model.selectedScopedNormalizedCollapseAbundance ∧
        model.rawThresholdFractionFor
            model.field model.population model.rawFraction model.regime
              model.spectrum ∧
          model.missingMassAccountedFor
              model.field model.population model.rawFraction
                model.completedFraction model.regime model.spectrum ∧
            context.NormalizedSpectrumCalculationAt model
  macroExhibits := fun targetDescription behavior =>
    targetDescription =
        model.selectedNormalizedCollapseAbundanceDescription ∧
      behavior = model.selectedScopedNormalizedCollapseAbundance ∧
        model.normalizedDifferentialSpectrumFor
          model.field model.population model.completedFraction model.regime
            model.spectrum

/--
One actual threshold-counting/abundance pair, its derivation bridge, direct
source support, and the resulting normalized differential spectrum.
-/
def DirectThresholdedAbundanceDerivationalReductionAt
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    Prop :=
  (context.toDerivationalReductionContext model).DerivationBridge ∧
    (context.toDerivationalReductionContext model).realizes
        model.selectedThresholdMassAccountingDescription
          model.selectedNormalizedCollapseAbundanceDescription ∧
      (context.toDerivationalReductionContext model).microSupports
          model.selectedThresholdMassAccountingDescription
            model.selectedScopedNormalizedCollapseAbundance ∧
        (context.toDerivationalReductionContext model).macroExhibits
          model.selectedNormalizedCollapseAbundanceDescription
            model.selectedScopedNormalizedCollapseAbundance

/-!
The source-sensitive projection replaces the ordinary source description by
the typed derivation constraint. The normalized abundance and scoped behavior
remain unchanged, so a common mass spectrum cannot identify the
Press-Schechter accretion correction with Bond et al.'s first-crossing route.
-/
def toSourceSensitiveDerivationalReductionContext
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    RealizationContext
      (ThresholdedAbundanceDerivationSourceConstraint
        Field Population Spectrum model.Fraction model.Regime Derivation)
      (NormalizedCollapseAbundanceDescription
        Field Population Spectrum model.Regime)
      (ScopedNormalizedCollapseAbundance
        Field Population Spectrum model.Fraction model.Regime) where
  realizes := fun sourceDescription targetDescription =>
    sourceDescription =
        model.selectedThresholdedAbundanceDerivationSourceConstraint
          sourceDerivation derivationObtains ∧
      targetDescription =
          model.selectedNormalizedCollapseAbundanceDescription ∧
        context.ThresholdCountingSetupAt model
  microSupports := fun sourceDescription behavior =>
    sourceDescription =
        model.selectedThresholdedAbundanceDerivationSourceConstraint
          sourceDerivation derivationObtains ∧
      behavior = model.selectedScopedNormalizedCollapseAbundance ∧
        derivationObtains sourceDerivation ∧
          model.rawThresholdFractionFor
              model.field model.population model.rawFraction model.regime
                model.spectrum ∧
            model.missingMassAccountedFor
                model.field model.population model.rawFraction
                  model.completedFraction model.regime model.spectrum ∧
              context.NormalizedSpectrumCalculationAt model
  macroExhibits := fun targetDescription behavior =>
    targetDescription =
        model.selectedNormalizedCollapseAbundanceDescription ∧
      behavior = model.selectedScopedNormalizedCollapseAbundance ∧
        model.normalizedDifferentialSpectrumFor
          model.field model.population model.completedFraction model.regime
            model.spectrum

/-- One source-sensitive thresholded-abundance derivational reduction. -/
def DirectSourceThresholdedAbundanceDerivationalReductionAt
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  let sourceContext :=
    context.toSourceSensitiveDerivationalReductionContext
      model sourceDerivation derivationObtains
  sourceContext.DerivationBridge ∧
    sourceContext.realizes
        (model.selectedThresholdedAbundanceDerivationSourceConstraint
          sourceDerivation derivationObtains)
        model.selectedNormalizedCollapseAbundanceDescription ∧
      sourceContext.microSupports
          (model.selectedThresholdedAbundanceDerivationSourceConstraint
            sourceDerivation derivationObtains)
          model.selectedScopedNormalizedCollapseAbundance ∧
        sourceContext.macroExhibits
          model.selectedNormalizedCollapseAbundanceDescription
            model.selectedScopedNormalizedCollapseAbundance

def ClaimHoldsAt
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    ThresholdedCollapseAbundanceClaim → Prop
  | .selectedThresholdedCollapseAbundanceSemantics =>
      context.SelectedThresholdedCollapseAbundanceSemanticsAt model
  | .thresholdCountingSetup =>
      context.ThresholdCountingSetupAt model
  | .rawThresholdCalculation =>
      context.RawThresholdCalculationAt model
  | .rawThresholdFraction =>
      model.rawThresholdFractionFor
        model.field model.population model.rawFraction model.regime
          model.spectrum
  | .massAccountingCalculation =>
      context.MassAccountingCalculationAt model
  | .missingMassAccounted =>
      model.missingMassAccountedFor
        model.field model.population model.rawFraction
          model.completedFraction model.regime model.spectrum
  | .normalizedSpectrumCalculation =>
      context.NormalizedSpectrumCalculationAt model
  | .routeApplicable =>
      context.ThresholdedAbundanceRouteApplicableAt model
  | .normalizedDifferentialSpectrum =>
      model.normalizedDifferentialSpectrumFor
        model.field model.population model.completedFraction model.regime
          model.spectrum
  | .establishedThresholdedAbundance =>
      context.EstablishedThresholdedCollapseAbundanceAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ThresholdedCollapseAbundanceInterpretation
        Theory World Field Population Spectrum) :
    TheoryModelContext
      (ThresholdedCollapseAbundanceWorld
        World Field Population Spectrum)
      (ThresholdedCollapseAbundanceTheory
        Theory Field Population Spectrum)
      (ThresholdedCollapseAbundanceModel Field Population Spectrum)
      ThresholdedCollapseAbundanceClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.ThresholdCountingSetupAt model ∧
        interpretation.theoryUsesAbundanceModel theory.theory model
  represents model world _scope :=
    model = world.model ∧
      context.ThresholdCountingSetupAt model ∧
        interpretation.abundanceModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedThresholdedCollapseAbundanceSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesAbundanceModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.abundanceModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def abundanceTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    ThresholdedCollapseAbundanceTheory
      Theory Field Population Spectrum :=
  ⟨theory, model⟩

def abundanceWorldAt
    {World : Type uWorld}
    (world : World)
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum) :
    ThresholdedCollapseAbundanceWorld
      World Field Population Spectrum :=
  ⟨world, model⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ThresholdedCollapseAbundanceInterpretation
        Theory World Field Population Spectrum)
    (theory : Theory)
    (world : World)
    (model :
      ThresholdedCollapseAbundanceModel Field Population Spectrum) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (abundanceTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (abundanceWorldAt world model) ()

/--
Ground the exact selected threshold-counting setup through paper-local theory
use, world representation, and conditional claim transfer. No calculation,
route, raw fraction, mass accounting, or spectrum output is assumed.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ThresholdedCollapseAbundanceInterpretation
        Theory World Field Population Spectrum)
    {theory : Theory}
    {world : World}
    {model :
      ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (setup : context.ThresholdCountingSetupAt model)
    (theoryUse :
      interpretation.theoryUsesAbundanceModel theory model)
    (worldRepresentation :
      interpretation.abundanceModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (abundanceTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (abundanceWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

def TheoryModelGroundedThresholdedCollapseAbundanceAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ThresholdedCollapseAbundanceInterpretation
        Theory World Field Population Spectrum)
    (theory : Theory)
    (world : World)
    (model :
      ThresholdedCollapseAbundanceModel Field Population Spectrum) : Prop :=
  context.EstablishedThresholdedCollapseAbundanceAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem inputs_make_thresholded_abundance_route_applicable
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (setup : context.ThresholdCountingSetupAt model)
    (raw : context.RawThresholdCalculationAt model)
    (accounting : context.MassAccountingCalculationAt model)
    (spectrumCalculation :
      context.NormalizedSpectrumCalculationAt model) :
    context.ThresholdedAbundanceRouteApplicableAt model :=
  ⟨setup, raw, accounting, spectrumCalculation⟩

theorem applicable_route_establishes_thresholded_collapse_abundance
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (route : context.ThresholdedAbundanceRouteApplicableAt model) :
    context.EstablishedThresholdedCollapseAbundanceAt model := by
  have raw := route.2.1 route.1
  have accounting := route.2.2.1 route.1
  have normalized := route.2.2.2 route.1 raw accounting
  exact ⟨route.1.1, route.1.2, raw, accounting, normalized⟩

/--
The complete raw thresholded-abundance route directly exhibits the selected
setup, raw count, missing-mass accounting, and normalized spectrum.
-/
theorem
    applicable_route_exhibits_nonvacuous_thresholded_collapse_abundance
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (route : context.ThresholdedAbundanceRouteApplicableAt model) :
    model.NonvacuousThresholdedCollapseAbundanceAt := by
  have raw := route.2.1 route.1
  have accounting := route.2.2.1 route.1
  have normalized := route.2.2.2 route.1 raw accounting
  exact ⟨route.1.2, raw, accounting, normalized⟩

/--
The complete raw route structurally explains the selected normalized
abundance without consuming an established endpoint or derivational reduction.
-/
theorem
    applicable_route_realizes_structural_thresholded_collapse_abundance_explanation
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (route : context.ThresholdedAbundanceRouteApplicableAt model) :
    context.DirectStructuralThresholdedCollapseAbundanceExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedThresholdMassAccountingDescription
      model.selectedScopedNormalizedCollapseAbundance ()
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨candidateEq, _selectedConstraint, _scope, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_nonvacuous_thresholded_collapse_abundance
            candidateRoute⟩

/--
A realized paper-local source and complete raw route structurally explain the
selected normalized abundance without consuming an established endpoint,
ordinary explanation, or derivational reduction.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_thresholded_collapse_abundance_explanation
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.ThresholdedAbundanceRouteApplicableAt model) :
    context.DirectSourceStructuralThresholdedCollapseAbundanceExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedThresholdedAbundanceDerivationSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedScopedNormalizedCollapseAbundance ()
  · exact ⟨rfl, rfl, rfl, sourceRealized, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨candidateEq, _selectedConstraint, _scope, _sourceRealized,
        candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_nonvacuous_thresholded_collapse_abundance
            candidateRoute⟩

/-- A source-sensitive abundance explanation exposes its paper derivation. -/
theorem
    source_structural_thresholded_collapse_abundance_explanation_exposes_derivation
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralThresholdedCollapseAbundanceExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting source provenance retains the ordinary abundance explanation. -/
theorem
    source_structural_thresholded_collapse_abundance_explanation_entails_ordinary_explanation
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralThresholdedCollapseAbundanceExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralThresholdedCollapseAbundanceExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_thresholded_collapse_abundance_explanation
        satisfies.2.2.2.2

/-- Structural explanation entails the direct nonvacuous abundance result. -/
theorem
    structural_thresholded_collapse_abundance_explanation_entails_nonvacuous_result
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (explanation :
      context.DirectStructuralThresholdedCollapseAbundanceExplanationAt
        model) :
    model.NonvacuousThresholdedCollapseAbundanceAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedScopedNormalizedCollapseAbundance () explanation
  exact obtains.2.2.2

/--
The complete source-ordered route directly realizes the scoped reduction from
the statistical threshold count and mass accounting to the normalized
differential spectrum. No output-led established-result wrapper is consumed.
-/
theorem applicable_route_realizes_thresholded_abundance_derivational_reduction
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (route : context.ThresholdedAbundanceRouteApplicableAt model) :
    context.DirectThresholdedAbundanceDerivationalReductionAt model := by
  rcases route with
    ⟨setup, rawCalculation, accountingCalculation, spectrumCalculation⟩
  have raw := rawCalculation setup
  have accounting := accountingCalculation setup
  have normalized := spectrumCalculation setup raw accounting
  refine
    ⟨?_, ⟨rfl, rfl, setup⟩,
      ⟨rfl, rfl, raw, accounting, spectrumCalculation⟩,
      ⟨rfl, rfl, normalized⟩⟩
  intro sourceDescription targetDescription behavior realizes supports
  rcases realizes with
    ⟨rfl, rfl, candidateSetup⟩
  rcases supports with
    ⟨_selectedSource, rfl, candidateRaw, candidateAccounting,
      candidateSpectrumCalculation⟩
  exact
    ⟨rfl, rfl,
      candidateSpectrumCalculation candidateSetup candidateRaw
        candidateAccounting⟩

/--
A realized paper-local source and complete raw threshold-counting route
establish the source-sensitive reduction without consuming an ordinary
reduction, established abundance, or other output-led wrapper.
-/
theorem
    source_derivation_and_applicable_route_realize_source_thresholded_abundance_derivational_reduction
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.ThresholdedAbundanceRouteApplicableAt model) :
    context.DirectSourceThresholdedAbundanceDerivationalReductionAt
      model sourceDerivation derivationObtains := by
  rcases route with
    ⟨setup, rawCalculation, accountingCalculation, spectrumCalculation⟩
  have raw := rawCalculation setup
  have accounting := accountingCalculation setup
  have normalized := spectrumCalculation setup raw accounting
  refine
    ⟨?_, ⟨rfl, rfl, setup⟩,
      ⟨rfl, rfl, sourceRealized, raw, accounting, spectrumCalculation⟩,
      ⟨rfl, rfl, normalized⟩⟩
  intro sourceDescription targetDescription behavior realizes supports
  rcases realizes with
    ⟨rfl, rfl, candidateSetup⟩
  rcases supports with
    ⟨_selectedSource, rfl, _sourceRealized, candidateRaw,
      candidateAccounting, candidateSpectrumCalculation⟩
  exact
    ⟨rfl, rfl,
      candidateSpectrumCalculation candidateSetup candidateRaw
        candidateAccounting⟩

/-- A source-sensitive reduction exposes its paper-local derivation. -/
theorem
    source_thresholded_abundance_derivational_reduction_exposes_source_derivation
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      context.DirectSourceThresholdedAbundanceDerivationalReductionAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation :=
  reduction.2.2.1.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary thresholded-
abundance derivational reduction.
-/
theorem
    source_thresholded_abundance_derivational_reduction_entails_ordinary_reduction
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (sourceReduction :
      context.DirectSourceThresholdedAbundanceDerivationalReductionAt
        model sourceDerivation derivationObtains) :
    context.DirectThresholdedAbundanceDerivationalReductionAt model := by
  rcases sourceReduction with
    ⟨sourceBridge, sourceRealizes, sourceSupports, sourceExhibits⟩
  rcases sourceRealizes with
    ⟨_selectedSource, _selectedTarget, setup⟩
  rcases sourceSupports with
    ⟨_selectedSourceAgain, _selectedBehavior, sourceRealized,
      raw, accounting, spectrumCalculation⟩
  refine
    ⟨?_, ⟨rfl, rfl, setup⟩,
      ⟨rfl, rfl, raw, accounting, spectrumCalculation⟩,
      sourceExhibits⟩
  intro sourceDescription targetDescription behavior realizes supports
  rcases realizes with
    ⟨_ordinarySource, targetEq, candidateSetup⟩
  rcases supports with
    ⟨_ordinarySourceAgain, behaviorEq, candidateRaw,
      candidateAccounting, candidateSpectrumCalculation⟩
  exact
    sourceBridge
      (model.selectedThresholdedAbundanceDerivationSourceConstraint
        sourceDerivation derivationObtains)
      targetDescription behavior
      ⟨rfl, targetEq, candidateSetup⟩
      ⟨rfl, behaviorEq, sourceRealized, candidateRaw,
        candidateAccounting, candidateSpectrumCalculation⟩

/-- A direct scoped reduction exposes the selected normalized spectrum. -/
theorem thresholded_abundance_derivational_reduction_exposes_normalized_spectrum
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (reduction :
      context.DirectThresholdedAbundanceDerivationalReductionAt model) :
    model.normalizedDifferentialSpectrumFor
      model.field model.population model.completedFraction model.regime
        model.spectrum :=
  reduction.2.2.2.2.2

/-- A source-sensitive reduction exposes the selected normalized spectrum. -/
theorem
    source_thresholded_abundance_derivational_reduction_exposes_normalized_spectrum
    (model : ThresholdedCollapseAbundanceModel Field Population Spectrum)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      context.DirectSourceThresholdedAbundanceDerivationalReductionAt
        model sourceDerivation derivationObtains) :
    model.normalizedDifferentialSpectrumFor
      model.field model.population model.completedFraction model.regime
        model.spectrum :=
  reduction.2.2.2.2.2

/--
An established shared result exposes one actual selected field, population,
raw and completed fraction, spectrum, and regime for which setup, raw
threshold count, missing-mass accounting, and normalized spectrum all hold
directly.
-/
theorem established_abundance_exhibits_nonvacuous_thresholded_collapse_abundance
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (established :
      context.EstablishedThresholdedCollapseAbundanceAt model) :
    model.NonvacuousThresholdedCollapseAbundanceAt :=
  established.2

/--
An established abundance route realizes the raw threshold count specifically
as an ensemble probability. The completed mass fraction and differential
spectrum remain later, differently typed roles in the same route.
-/
theorem established_abundance_realizes_raw_threshold_ensemble_probability
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (established :
      context.EstablishedThresholdedCollapseAbundanceAt model) :
    context.SelectedRawThresholdEnsembleProbability := by
  rcases established with
    ⟨rfl, setup, raw, _accounting, _normalized⟩
  exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, setup⟩, raw⟩

theorem established_abundance_realizes_every_shared_claim
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (established :
      context.EstablishedThresholdedCollapseAbundanceAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedThresholdedCollapseAbundanceSemantics =>
      exact established.1
  | thresholdCountingSetup => exact ⟨established.1, established.2.1⟩
  | rawThresholdCalculation =>
      intro _setup
      exact established.2.2.1
  | rawThresholdFraction => exact established.2.2.1
  | massAccountingCalculation =>
      intro _setup
      exact established.2.2.2.1
  | missingMassAccounted => exact established.2.2.2.1
  | normalizedSpectrumCalculation =>
      intro _setup _raw _accounting
      exact established.2.2.2.2
  | routeApplicable =>
      exact
        ⟨⟨established.1, established.2.1⟩,
          (fun _setup => established.2.2.1),
          (fun _setup => established.2.2.2.1),
          (fun _setup _raw _accounting => established.2.2.2.2)⟩
  | normalizedDifferentialSpectrum => exact established.2.2.2.2
  | establishedThresholdedAbundance => exact established

theorem established_abundance_exposes_selected_semantics
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (established :
      context.EstablishedThresholdedCollapseAbundanceAt model) :
    context.SelectedThresholdedCollapseAbundanceSemanticsAt model :=
  established.1

theorem established_abundance_exposes_complete_route
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (established :
      context.EstablishedThresholdedCollapseAbundanceAt model) :
    context.ThresholdedAbundanceRouteApplicableAt model :=
  ⟨⟨established.1, established.2.1⟩,
    (fun _setup => established.2.2.1),
    (fun _setup => established.2.2.2.1),
    (fun _setup _raw _accounting => established.2.2.2.2)⟩

theorem established_abundance_exposes_threshold_counting_setup
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (established :
      context.EstablishedThresholdedCollapseAbundanceAt model) :
    context.ThresholdCountingSetupAt model :=
  ⟨established.1, established.2.1⟩

theorem established_abundance_exposes_raw_threshold_calculation
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (established :
      context.EstablishedThresholdedCollapseAbundanceAt model) :
    context.RawThresholdCalculationAt model :=
  fun _setup => established.2.2.1

theorem established_abundance_exposes_mass_accounting_calculation
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (established :
      context.EstablishedThresholdedCollapseAbundanceAt model) :
    context.MassAccountingCalculationAt model :=
  fun _setup => established.2.2.2.1

theorem established_abundance_exposes_normalized_spectrum_calculation
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (established :
      context.EstablishedThresholdedCollapseAbundanceAt model) :
    context.NormalizedSpectrumCalculationAt model :=
  fun _setup _raw _accounting => established.2.2.2.2

theorem established_abundance_exposes_completed_outputs
    {model : ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (established :
      context.EstablishedThresholdedCollapseAbundanceAt model) :
    model.rawThresholdFractionFor
        model.field model.population model.rawFraction model.regime
          model.spectrum ∧
      model.missingMassAccountedFor
          model.field model.population model.rawFraction
            model.completedFraction model.regime model.spectrum ∧
        model.normalizedDifferentialSpectrumFor
          model.field model.population model.completedFraction model.regime
            model.spectrum :=
  ⟨established.2.2.1, established.2.2.2.1,
    established.2.2.2.2⟩

theorem theory_model_grounding_exposes_threshold_counting_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ThresholdedCollapseAbundanceInterpretation
        Theory World Field Population Spectrum}
    {theory : Theory}
    {world : World}
    {model :
      ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.ThresholdCountingSetupAt model :=
  grounding.1.1.2.1

theorem established_abundance_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ThresholdedCollapseAbundanceInterpretation
        Theory World Field Population Spectrum}
    {theory : Theory}
    {world : World}
    {model :
      ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (established :
      context.EstablishedThresholdedCollapseAbundanceAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedThresholdedCollapseAbundanceAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_abundance_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ThresholdedCollapseAbundanceInterpretation
        Theory World Field Population Spectrum}
    {theory : Theory}
    {world : World}
    {model :
      ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (grounded :
      context.TheoryModelGroundedThresholdedCollapseAbundanceAt
        interpretation theory world model) :
    context.ThresholdedAbundanceRouteApplicableAt model :=
  context.established_abundance_exposes_complete_route grounded.1

theorem grounded_abundance_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ThresholdedCollapseAbundanceInterpretation
        Theory World Field Population Spectrum}
    {theory : Theory}
    {world : World}
    {model :
      ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (grounded :
      context.TheoryModelGroundedThresholdedCollapseAbundanceAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_abundance_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ThresholdedCollapseAbundanceInterpretation
        Theory World Field Population Spectrum}
    {theory : Theory}
    {world : World}
    {model :
      ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (grounded :
      context.TheoryModelGroundedThresholdedCollapseAbundanceAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (abundanceTheoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (abundanceWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_abundance_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (abundanceTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (abundanceWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

theorem grounded_result_transfers_established_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ThresholdedCollapseAbundanceInterpretation
        Theory World Field Population Spectrum}
    {theory : Theory}
    {world : World}
    {model :
      ThresholdedCollapseAbundanceModel Field Population Spectrum}
    (grounded :
      context.TheoryModelGroundedThresholdedCollapseAbundanceAt
        interpretation theory world model) :
    interpretation.theoryClaim
        theory model .establishedThresholdedAbundance ∧
      interpretation.physicalClaim
        world model .establishedThresholdedAbundance := by
  have transferred :=
    context.grounded_abundance_transfers_all_claims_to_theory_and_world
      grounded .establishedThresholdedAbundance
  exact ⟨transferred.1.2, transferred.2.2⟩

namespace Countermodels

def emptySetupContext :
    ThresholdedCollapseAbundanceContext Unit Unit Unit where
  Fraction := Unit
  Regime := Unit
  selectedField := ()
  selectedPopulation := ()
  selectedRawFraction := ()
  selectedCompletedFraction := ()
  selectedSpectrum := ()
  selectedRegime := ()
  thresholdCountingSetupFor := fun _ _ _ _ => False
  rawThresholdFractionFor := fun _ _ _ _ _ => True
  missingMassAccountedFor := fun _ _ _ _ _ _ => True
  normalizedDifferentialSpectrumFor := fun _ _ _ _ _ => True

def emptySetupModel :=
  emptySetupContext.selectedModel

theorem implication_valued_calculations_without_setup_are_not_applicable :
    emptySetupContext.RawThresholdCalculationAt emptySetupModel ∧
      emptySetupContext.MassAccountingCalculationAt emptySetupModel ∧
        emptySetupContext.NormalizedSpectrumCalculationAt emptySetupModel ∧
          ¬emptySetupContext.ThresholdedAbundanceRouteApplicableAt
            emptySetupModel := by
  constructor
  · intro impossible
    exact False.elim impossible.2
  constructor
  · intro impossible
    exact False.elim impossible.2
  constructor
  · intro impossible
    exact False.elim impossible.2
  · intro route
    exact route.1.2

/--
The implication-valued calculation bridges can all hold with a false setup,
so they do not by themselves exhibit a direct thresholded-abundance route.
-/
theorem implication_valued_calculations_without_setup_are_not_directly_nonvacuous :
    emptySetupContext.RawThresholdCalculationAt emptySetupModel ∧
      emptySetupContext.MassAccountingCalculationAt emptySetupModel ∧
        emptySetupContext.NormalizedSpectrumCalculationAt emptySetupModel ∧
          ¬emptySetupModel.NonvacuousThresholdedCollapseAbundanceAt := by
  refine
    ⟨implication_valued_calculations_without_setup_are_not_applicable.1,
      implication_valued_calculations_without_setup_are_not_applicable.2.1,
      implication_valued_calculations_without_setup_are_not_applicable.2.2.1,
      ?_⟩
  intro nonvacuous
  exact nonvacuous.1

def completeRouteContext :
    ThresholdedCollapseAbundanceContext Unit Unit Unit where
  Fraction := Unit
  Regime := Unit
  selectedField := ()
  selectedPopulation := ()
  selectedRawFraction := ()
  selectedCompletedFraction := ()
  selectedSpectrum := ()
  selectedRegime := ()
  thresholdCountingSetupFor := fun _ _ _ _ => True
  rawThresholdFractionFor := fun _ _ _ _ _ => True
  missingMassAccountedFor := fun _ _ _ _ _ _ => True
  normalizedDifferentialSpectrumFor := fun _ _ _ _ _ => True

def completeRouteModel :=
  completeRouteContext.selectedModel

theorem complete_route_context_establishes_thresholded_abundance :
    completeRouteContext.EstablishedThresholdedCollapseAbundanceAt
      completeRouteModel := by
  apply completeRouteContext
    |>.applicable_route_establishes_thresholded_collapse_abundance
  apply completeRouteContext.inputs_make_thresholded_abundance_route_applicable
  · exact ⟨rfl, trivial⟩
  · intro _setup
    trivial
  · intro _setup
    trivial
  · intro _setup _raw _accounting
    trivial

/-!
Even a completed abundance and reconstructed raw route do not determine which
paper-local derivation produced them. Setting the source relation to false
therefore blocks only the source-sensitive reduction.
-/
theorem
    completed_abundance_and_route_without_source_derivation_have_no_source_sensitive_reduction :
    completeRouteContext.EstablishedThresholdedCollapseAbundanceAt
        completeRouteModel ∧
      completeRouteContext.ThresholdedAbundanceRouteApplicableAt
          completeRouteModel ∧
        completeRouteContext.DirectThresholdedAbundanceDerivationalReductionAt
            completeRouteModel ∧
          ¬completeRouteContext.DirectSourceThresholdedAbundanceDerivationalReductionAt
              completeRouteModel () (fun _ : Unit => False) := by
  have established := complete_route_context_establishes_thresholded_abundance
  have route :=
    completeRouteContext.established_abundance_exposes_complete_route
      established
  have ordinary :=
    completeRouteContext
      |>.applicable_route_realizes_thresholded_abundance_derivational_reduction
        route
  refine ⟨established, route, ordinary, ?_⟩
  intro sourced
  exact sourced.2.2.1.2.2.1

/--
A completed abundance and ordinary structural explanation do not determine
which paper-local derivation supplied the raw thresholded-abundance route.
-/
theorem
    completed_abundance_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completeRouteContext.EstablishedThresholdedCollapseAbundanceAt
        completeRouteModel ∧
      completeRouteContext.DirectStructuralThresholdedCollapseAbundanceExplanationAt
        completeRouteModel ∧
        ¬completeRouteContext.DirectSourceStructuralThresholdedCollapseAbundanceExplanationAt
          completeRouteModel () (fun _ : Unit => False) := by
  have established := complete_route_context_establishes_thresholded_abundance
  have route :=
    completeRouteContext.established_abundance_exposes_complete_route
      established
  have ordinary :=
    completeRouteContext
      |>.applicable_route_realizes_structural_thresholded_collapse_abundance_explanation
        route
  refine ⟨established, ordinary, ?_⟩
  intro sourced
  exact
    completeRouteContext
      |>.source_structural_thresholded_collapse_abundance_explanation_exposes_derivation
        completeRouteModel sourced

def rawOnlyContext :
    ThresholdedCollapseAbundanceContext Unit Unit Unit where
  Fraction := Unit
  Regime := Unit
  selectedField := ()
  selectedPopulation := ()
  selectedRawFraction := ()
  selectedCompletedFraction := ()
  selectedSpectrum := ()
  selectedRegime := ()
  thresholdCountingSetupFor := fun _ _ _ _ => True
  rawThresholdFractionFor := fun _ _ _ _ _ => True
  missingMassAccountedFor := fun _ _ _ _ _ _ => False
  normalizedDifferentialSpectrumFor := fun _ _ _ _ _ => False

def rawOnlyModel := rawOnlyContext.selectedModel

theorem a_raw_threshold_fraction_does_not_account_for_missing_mass :
    rawOnlyContext.ThresholdCountingSetupAt rawOnlyModel ∧
      rawOnlyContext.RawThresholdCalculationAt rawOnlyModel ∧
        rawOnlyModel.rawThresholdFractionFor
            rawOnlyModel.field rawOnlyModel.population
              rawOnlyModel.rawFraction rawOnlyModel.regime
                rawOnlyModel.spectrum ∧
          ¬rawOnlyContext.MassAccountingCalculationAt rawOnlyModel ∧
            ¬rawOnlyContext.ThresholdedAbundanceRouteApplicableAt
                rawOnlyModel ∧
              ¬rawOnlyContext.EstablishedThresholdedCollapseAbundanceAt
                rawOnlyModel := by
  have setup : rawOnlyContext.ThresholdCountingSetupAt rawOnlyModel := by
    exact ⟨rfl, trivial⟩
  have rawCalculation :
      rawOnlyContext.RawThresholdCalculationAt rawOnlyModel := by
    intro _setup
    trivial
  have raw :
      rawOnlyModel.rawThresholdFractionFor
        rawOnlyModel.field rawOnlyModel.population rawOnlyModel.rawFraction
          rawOnlyModel.regime rawOnlyModel.spectrum := by
    trivial
  have noAccounting :
      ¬rawOnlyContext.MassAccountingCalculationAt rawOnlyModel := by
    intro accounting
    exact accounting setup
  have noRoute :
      ¬rawOnlyContext.ThresholdedAbundanceRouteApplicableAt rawOnlyModel := by
    intro route
    exact noAccounting route.2.2.1
  refine ⟨setup, rawCalculation, raw, noAccounting, noRoute, ?_⟩
  intro established
  exact established.2.2.2.1

/--
The raw threshold probability is already a substantive ensemble-probability
assignment, but it does not contain the missing-mass completion or the final
differential spectrum.
-/
theorem
    raw_threshold_ensemble_probability_does_not_supply_completion_or_spectrum :
    rawOnlyContext.SelectedRawThresholdEnsembleProbability ∧
      ¬rawOnlyModel.missingMassAccountedFor
          rawOnlyModel.field rawOnlyModel.population rawOnlyModel.rawFraction
            rawOnlyModel.completedFraction rawOnlyModel.regime
              rawOnlyModel.spectrum ∧
        ¬rawOnlyModel.normalizedDifferentialSpectrumFor
          rawOnlyModel.field rawOnlyModel.population
            rawOnlyModel.completedFraction rawOnlyModel.regime
              rawOnlyModel.spectrum := by
  have setup : rawOnlyContext.ThresholdCountingSetupAt rawOnlyModel :=
    ⟨rfl, trivial⟩
  have raw :
      rawOnlyModel.rawThresholdFractionFor
        rawOnlyModel.field rawOnlyModel.population rawOnlyModel.rawFraction
          rawOnlyModel.regime rawOnlyModel.spectrum :=
    trivial
  exact
    ⟨⟨rfl, rfl, rfl, rfl, setup, raw⟩,
      id, id⟩

def absentObservedThresholdFrequency :
    EnsembleFrequencyContext
      (ThresholdCountingEnsemble Unit Unit)
      (ThresholdCrossingEvent Unit Unit)
      rawOnlyContext.Fraction rawOnlyContext.Regime where
  ensembleFrequency := fun _ _ _ _ => False

/-- A calculated ensemble fraction is not an observed sample frequency. -/
theorem raw_threshold_ensemble_probability_does_not_establish_observed_frequency :
    rawOnlyContext.SelectedRawThresholdEnsembleProbability ∧
      ¬absentObservedThresholdFrequency.ensembleFrequency
        rawOnlyContext.selectedThresholdCountingEnsemble
          rawOnlyContext.selectedThresholdCrossingEvent
            rawOnlyContext.selectedRawFraction rawOnlyContext.selectedRegime :=
  ⟨raw_threshold_ensemble_probability_does_not_supply_completion_or_spectrum.1,
    id⟩

def accountingWithoutRawContext :
    ThresholdedCollapseAbundanceContext Unit Unit Unit where
  Fraction := Unit
  Regime := Unit
  selectedField := ()
  selectedPopulation := ()
  selectedRawFraction := ()
  selectedCompletedFraction := ()
  selectedSpectrum := ()
  selectedRegime := ()
  thresholdCountingSetupFor := fun _ _ _ _ => True
  rawThresholdFractionFor := fun _ _ _ _ _ => False
  missingMassAccountedFor := fun _ _ _ _ _ _ => True
  normalizedDifferentialSpectrumFor := fun _ _ _ _ _ => False

def accountingWithoutRawModel :=
  accountingWithoutRawContext.selectedModel

/--
The missing-mass calculation is a separate setup-licensed calculation. It can
be available even when the raw threshold calculation has not been supplied.
-/
theorem mass_accounting_calculation_does_not_require_raw_threshold_fraction :
    accountingWithoutRawContext.ThresholdCountingSetupAt
        accountingWithoutRawModel ∧
      accountingWithoutRawContext.MassAccountingCalculationAt
          accountingWithoutRawModel ∧
        ¬accountingWithoutRawContext.RawThresholdCalculationAt
            accountingWithoutRawModel ∧
          accountingWithoutRawModel.missingMassAccountedFor
            accountingWithoutRawModel.field
              accountingWithoutRawModel.population
              accountingWithoutRawModel.rawFraction
              accountingWithoutRawModel.completedFraction
              accountingWithoutRawModel.regime
              accountingWithoutRawModel.spectrum ∧
            ¬accountingWithoutRawContext.ThresholdedAbundanceRouteApplicableAt
              accountingWithoutRawModel := by
  have setup :
      accountingWithoutRawContext.ThresholdCountingSetupAt
        accountingWithoutRawModel := by
    exact ⟨rfl, trivial⟩
  have accounting :
      accountingWithoutRawContext.MassAccountingCalculationAt
        accountingWithoutRawModel := by
    intro _setup
    trivial
  have noRaw :
      ¬accountingWithoutRawContext.RawThresholdCalculationAt
        accountingWithoutRawModel := by
    intro raw
    exact raw setup
  have accounted :
      accountingWithoutRawModel.missingMassAccountedFor
        accountingWithoutRawModel.field
          accountingWithoutRawModel.population
          accountingWithoutRawModel.rawFraction
          accountingWithoutRawModel.completedFraction
          accountingWithoutRawModel.regime
          accountingWithoutRawModel.spectrum := by
    trivial
  have noRoute :
      ¬accountingWithoutRawContext.ThresholdedAbundanceRouteApplicableAt
        accountingWithoutRawModel := by
    intro route
    exact noRaw route.2.1
  exact ⟨setup, accounting, noRaw, accounted, noRoute⟩

def accountedButUnconvertedContext :
    ThresholdedCollapseAbundanceContext Unit Unit Unit where
  Fraction := Unit
  Regime := Unit
  selectedField := ()
  selectedPopulation := ()
  selectedRawFraction := ()
  selectedCompletedFraction := ()
  selectedSpectrum := ()
  selectedRegime := ()
  thresholdCountingSetupFor := fun _ _ _ _ => True
  rawThresholdFractionFor := fun _ _ _ _ _ => True
  missingMassAccountedFor := fun _ _ _ _ _ _ => True
  normalizedDifferentialSpectrumFor := fun _ _ _ _ _ => False

def accountedButUnconvertedModel :=
  accountedButUnconvertedContext.selectedModel

theorem completed_mass_accounting_does_not_supply_a_mass_spectrum :
    accountedButUnconvertedContext.ThresholdCountingSetupAt
        accountedButUnconvertedModel ∧
      accountedButUnconvertedContext.RawThresholdCalculationAt
          accountedButUnconvertedModel ∧
        accountedButUnconvertedContext.MassAccountingCalculationAt
            accountedButUnconvertedModel ∧
          accountedButUnconvertedModel.missingMassAccountedFor
              accountedButUnconvertedModel.field
              accountedButUnconvertedModel.population
              accountedButUnconvertedModel.rawFraction
              accountedButUnconvertedModel.completedFraction
              accountedButUnconvertedModel.regime
              accountedButUnconvertedModel.spectrum ∧
            ¬accountedButUnconvertedContext.NormalizedSpectrumCalculationAt
                accountedButUnconvertedModel ∧
              ¬(accountedButUnconvertedContext
                |>.ThresholdedAbundanceRouteApplicableAt
                  accountedButUnconvertedModel) ∧
                ¬(accountedButUnconvertedContext
                  |>.EstablishedThresholdedCollapseAbundanceAt
                    accountedButUnconvertedModel) := by
  have setup :
      accountedButUnconvertedContext.ThresholdCountingSetupAt
        accountedButUnconvertedModel := by
    exact ⟨rfl, trivial⟩
  have rawCalculation :
      accountedButUnconvertedContext.RawThresholdCalculationAt
        accountedButUnconvertedModel := by
    intro _setup
    trivial
  have accountingCalculation :
      accountedButUnconvertedContext.MassAccountingCalculationAt
        accountedButUnconvertedModel := by
    intro _setup
    trivial
  have accounted :
      accountedButUnconvertedModel.missingMassAccountedFor
        accountedButUnconvertedModel.field
        accountedButUnconvertedModel.population
        accountedButUnconvertedModel.rawFraction
        accountedButUnconvertedModel.completedFraction
        accountedButUnconvertedModel.regime
        accountedButUnconvertedModel.spectrum := by
    trivial
  have noSpectrumCalculation :
      ¬accountedButUnconvertedContext.NormalizedSpectrumCalculationAt
        accountedButUnconvertedModel := by
    intro spectrumCalculation
    exact spectrumCalculation setup (rawCalculation setup)
      (accountingCalculation setup)
  have noRoute :
      ¬accountedButUnconvertedContext.ThresholdedAbundanceRouteApplicableAt
        accountedButUnconvertedModel := by
    intro route
    exact noSpectrumCalculation route.2.2.2
  refine
    ⟨setup, rawCalculation, accountingCalculation, accounted,
      noSpectrumCalculation, noRoute, ?_⟩
  intro established
  exact established.2.2.2.2

/--
A raw count and completed missing-mass accounting do not realize the scoped
derivational reduction when the spectrum-conversion calculation is absent.
-/
theorem mass_accounting_without_spectrum_conversion_is_not_derivational_reduction :
    (accountedButUnconvertedContext.toDerivationalReductionContext
      accountedButUnconvertedModel).realizes
        accountedButUnconvertedModel.selectedThresholdMassAccountingDescription
        accountedButUnconvertedModel.selectedNormalizedCollapseAbundanceDescription ∧
      ¬(accountedButUnconvertedContext.toDerivationalReductionContext
        accountedButUnconvertedModel).microSupports
          accountedButUnconvertedModel.selectedThresholdMassAccountingDescription
          accountedButUnconvertedModel.selectedScopedNormalizedCollapseAbundance ∧
        ¬(accountedButUnconvertedContext.toDerivationalReductionContext
          accountedButUnconvertedModel).macroExhibits
            accountedButUnconvertedModel.selectedNormalizedCollapseAbundanceDescription
            accountedButUnconvertedModel.selectedScopedNormalizedCollapseAbundance ∧
          ¬(accountedButUnconvertedContext
            |>.DirectThresholdedAbundanceDerivationalReductionAt
              accountedButUnconvertedModel) := by
  have routeResult := completed_mass_accounting_does_not_supply_a_mass_spectrum
  have setup := routeResult.1
  have raw := routeResult.2.1 setup
  have accounting := routeResult.2.2.1 setup
  have noSpectrumCalculation := routeResult.2.2.2.2.1
  have noSupport :
      ¬(accountedButUnconvertedContext.toDerivationalReductionContext
        accountedButUnconvertedModel).microSupports
          accountedButUnconvertedModel.selectedThresholdMassAccountingDescription
          accountedButUnconvertedModel.selectedScopedNormalizedCollapseAbundance := by
    intro support
    exact noSpectrumCalculation support.2.2.2.2
  have noExhibition :
      ¬(accountedButUnconvertedContext.toDerivationalReductionContext
        accountedButUnconvertedModel).macroExhibits
          accountedButUnconvertedModel.selectedNormalizedCollapseAbundanceDescription
          accountedButUnconvertedModel.selectedScopedNormalizedCollapseAbundance := by
    intro exhibition
    exact exhibition.2.2
  have noReduction :
      ¬(accountedButUnconvertedContext
        |>.DirectThresholdedAbundanceDerivationalReductionAt
          accountedButUnconvertedModel) := by
    intro reduction
    exact noSupport reduction.2.2.1
  exact
    ⟨⟨rfl, rfl, setup⟩, noSupport, noExhibition, noReduction⟩

theorem completed_outputs_without_setup_do_not_reconstruct_abundance_route :
    emptySetupModel.rawThresholdFractionFor
        emptySetupModel.field emptySetupModel.population
          emptySetupModel.rawFraction emptySetupModel.regime
            emptySetupModel.spectrum ∧
      emptySetupModel.missingMassAccountedFor
          emptySetupModel.field emptySetupModel.population
            emptySetupModel.rawFraction emptySetupModel.completedFraction
              emptySetupModel.regime emptySetupModel.spectrum ∧
        emptySetupModel.normalizedDifferentialSpectrumFor
            emptySetupModel.field emptySetupModel.population
              emptySetupModel.completedFraction emptySetupModel.regime
                emptySetupModel.spectrum ∧
          ¬emptySetupContext.ThresholdedAbundanceRouteApplicableAt
              emptySetupModel ∧
            ¬emptySetupContext.EstablishedThresholdedCollapseAbundanceAt
              emptySetupModel := by
  have noRoute :
      ¬emptySetupContext.ThresholdedAbundanceRouteApplicableAt
        emptySetupModel := by
    intro route
    exact route.1.2
  refine ⟨trivial, trivial, trivial, noRoute, ?_⟩
  intro established
  exact established.2.1

/--
Matching raw, accounted, and normalized outputs without the selected
threshold-counting setup do not realize the scoped derivational reduction.
-/
theorem completed_outputs_without_threshold_setup_are_not_derivational_reduction :
    (emptySetupContext.toDerivationalReductionContext emptySetupModel).microSupports
        emptySetupModel.selectedThresholdMassAccountingDescription
          emptySetupModel.selectedScopedNormalizedCollapseAbundance ∧
      (emptySetupContext.toDerivationalReductionContext emptySetupModel).macroExhibits
        emptySetupModel.selectedNormalizedCollapseAbundanceDescription
          emptySetupModel.selectedScopedNormalizedCollapseAbundance ∧
        ¬(emptySetupContext.toDerivationalReductionContext emptySetupModel).realizes
          emptySetupModel.selectedThresholdMassAccountingDescription
            emptySetupModel.selectedNormalizedCollapseAbundanceDescription ∧
          ¬emptySetupContext.DirectThresholdedAbundanceDerivationalReductionAt
            emptySetupModel := by
  have outputs := completed_outputs_without_setup_do_not_reconstruct_abundance_route
  have spectrumCalculation :=
    implication_valued_calculations_without_setup_are_not_applicable.2.2.1
  have support :
      (emptySetupContext.toDerivationalReductionContext emptySetupModel).microSupports
        emptySetupModel.selectedThresholdMassAccountingDescription
          emptySetupModel.selectedScopedNormalizedCollapseAbundance :=
    ⟨rfl, rfl, outputs.1, outputs.2.1, spectrumCalculation⟩
  have exhibition :
      (emptySetupContext.toDerivationalReductionContext emptySetupModel).macroExhibits
        emptySetupModel.selectedNormalizedCollapseAbundanceDescription
          emptySetupModel.selectedScopedNormalizedCollapseAbundance :=
    ⟨rfl, rfl, outputs.2.2.1⟩
  have noRealization :
      ¬(emptySetupContext.toDerivationalReductionContext emptySetupModel).realizes
        emptySetupModel.selectedThresholdMassAccountingDescription
          emptySetupModel.selectedNormalizedCollapseAbundanceDescription := by
    intro realization
    exact realization.2.2.2
  have noReduction :
      ¬emptySetupContext.DirectThresholdedAbundanceDerivationalReductionAt
        emptySetupModel := by
    intro reduction
    exact noRealization reduction.2.1
  exact ⟨support, exhibition, noRealization, noReduction⟩

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def declaredAbundanceClaimsInterpretation :
    ThresholdedCollapseAbundanceInterpretation
      TestTheory TestWorld Unit Unit Unit where
  theoryUsesAbundanceModel := fun _ _ => True
  abundanceModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def rejectingAbundanceInterpretation :
    ThresholdedCollapseAbundanceInterpretation
      TestTheory TestWorld Unit Unit Unit where
  theoryUsesAbundanceModel := fun _ _ => False
  abundanceModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_technical_abundance_does_not_supply_grounding :
    completeRouteContext.EstablishedThresholdedCollapseAbundanceAt
        completeRouteModel ∧
      ¬completeRouteContext.TheoryModelGroundingAt
        rejectingAbundanceInterpretation
          TestTheory.selected TestWorld.selected completeRouteModel := by
  refine ⟨complete_route_context_establishes_thresholded_abundance, ?_⟩
  intro grounding
  exact grounding.1.1.2.2

theorem absent_threshold_counting_setup_cannot_supply_theory_model_grounding :
    ¬emptySetupContext.TheoryModelGroundingAt
      declaredAbundanceClaimsInterpretation
        TestTheory.selected TestWorld.selected emptySetupModel := by
  intro grounding
  exact
    (emptySetupContext
      |>.theory_model_grounding_exposes_threshold_counting_setup grounding).2

def selectedGroundingWithoutAbundanceRoute :
    accountingWithoutRawContext.TheoryModelGroundingAt
      declaredAbundanceClaimsInterpretation
        TestTheory.selected TestWorld.selected
          accountingWithoutRawModel := by
  apply
    accountingWithoutRawContext.theory_model_inputs_establish_grounding
      declaredAbundanceClaimsInterpretation
  · exact
      mass_accounting_calculation_does_not_require_raw_threshold_fraction.1
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_abundance_route :
    accountingWithoutRawContext.TheoryModelGroundingAt
        declaredAbundanceClaimsInterpretation
          TestTheory.selected TestWorld.selected
            accountingWithoutRawModel ∧
      ¬accountingWithoutRawContext.ThresholdedAbundanceRouteApplicableAt
        accountingWithoutRawModel := by
  refine ⟨selectedGroundingWithoutAbundanceRoute, ?_⟩
  exact
    mass_accounting_calculation_does_not_require_raw_threshold_fraction
      |>.2.2.2.2

theorem theory_and_world_abundance_claims_do_not_reconstruct_route :
    let semantics :=
      accountingWithoutRawContext.toTheoryModelContext
        declaredAbundanceClaimsInterpretation
    (∀ claim,
      semantics.theoryEntails
          (abundanceTheoryAt TestTheory.selected accountingWithoutRawModel)
            claim () ∧
        semantics.trueIn
          (abundanceWorldAt TestWorld.selected accountingWithoutRawModel)
            claim ()) ∧
      ¬accountingWithoutRawContext.ThresholdedAbundanceRouteApplicableAt
        accountingWithoutRawModel := by
  dsimp
  constructor
  · intro _claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · exact
      mass_accounting_calculation_does_not_require_raw_threshold_fraction
        |>.2.2.2.2

/-- Audit all six selected values and four retained relation families. -/
def selectedAbundanceSemanticsContext :
    ThresholdedCollapseAbundanceContext Bool Bool Bool where
  Fraction := Bool
  Regime := Bool
  selectedField := false
  selectedPopulation := false
  selectedRawFraction := false
  selectedCompletedFraction := true
  selectedSpectrum := false
  selectedRegime := false
  thresholdCountingSetupFor := fun _field _population regime _spectrum =>
    regime = false
  rawThresholdFractionFor := fun _field population raw _regime _spectrum =>
    population = true ∧ raw = false
  missingMassAccountedFor :=
    fun _field _population raw completed _regime _spectrum =>
      raw = false ∧ completed = true
  normalizedDifferentialSpectrumFor :=
    fun field population completed regime spectrum =>
      field = true ∧ population = true ∧ completed = true ∧
        regime = false ∧ spectrum = true

def selectedAbundanceSemanticsModel :=
  selectedAbundanceSemanticsContext.selectedModel

def changedAbundanceFieldModel :=
  { selectedAbundanceSemanticsModel with field := true }

def changedAbundancePopulationModel :=
  { selectedAbundanceSemanticsModel with population := true }

def changedAbundanceRawFractionModel :=
  { selectedAbundanceSemanticsModel with rawFraction := true }

def changedAbundanceCompletedFractionModel :=
  { selectedAbundanceSemanticsModel with completedFraction := false }

def changedAbundanceSpectrumModel :=
  { selectedAbundanceSemanticsModel with spectrum := true }

def changedAbundanceRegimeModel :=
  { selectedAbundanceSemanticsModel with regime := true }

def changedThresholdCountingSetupRelationModel :=
  { selectedAbundanceSemanticsModel with
      thresholdCountingSetupFor := fun _ _ _ _ => False }

def changedRawThresholdFractionRelationModel :=
  { selectedAbundanceSemanticsModel with
      rawThresholdFractionFor := fun _ _ _ _ _ => True }

def changedMissingMassAccountedRelationModel :=
  { selectedAbundanceSemanticsModel with
      missingMassAccountedFor := fun _ _ _ _ _ _ => False }

def changedNormalizedSpectrumRelationModel :=
  { selectedAbundanceSemanticsModel with
      normalizedDifferentialSpectrumFor := fun _ _ _ _ _ => True }

theorem all_three_selected_abundance_indices_are_observable :
    (selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          selectedAbundanceSemanticsModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedAbundanceFieldModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedAbundancePopulationModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedAbundanceSpectrumModel) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro retained
    have changed := congrArg (fun model => model.field) retained
    simp [changedAbundanceFieldModel, selectedAbundanceSemanticsModel,
      selectedAbundanceSemanticsContext, selectedModel,
      calculationModelAt] at changed
  · intro retained
    have changed := congrArg (fun model => model.population) retained
    simp [changedAbundancePopulationModel, selectedAbundanceSemanticsModel,
      selectedAbundanceSemanticsContext, selectedModel,
      calculationModelAt] at changed
  · intro retained
    have changed := congrArg (fun model => model.spectrum) retained
    simp [changedAbundanceSpectrumModel, selectedAbundanceSemanticsModel,
      selectedAbundanceSemanticsContext, selectedModel,
      calculationModelAt] at changed

theorem all_six_selected_abundance_values_are_observable :
    (selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          selectedAbundanceSemanticsModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedAbundanceFieldModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedAbundancePopulationModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedAbundanceRawFractionModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedAbundanceCompletedFractionModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedAbundanceSpectrumModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedAbundanceRegimeModel) := by
  refine
    ⟨all_three_selected_abundance_indices_are_observable.1,
      all_three_selected_abundance_indices_are_observable.2.1,
      all_three_selected_abundance_indices_are_observable.2.2.1,
      ?_, ?_,
      all_three_selected_abundance_indices_are_observable.2.2.2,
      ?_⟩
  · intro retained
    have changed :=
      congrArg
        (fun model =>
          model.missingMassAccountedFor model.field model.population
            model.rawFraction model.completedFraction model.regime
              model.spectrum)
        retained
    simp [changedAbundanceRawFractionModel,
      selectedAbundanceSemanticsModel, selectedAbundanceSemanticsContext,
      selectedModel, calculationModelAt] at changed
  · intro retained
    have changed :=
      congrArg
        (fun model =>
          model.missingMassAccountedFor model.field model.population
            model.rawFraction model.completedFraction model.regime
              model.spectrum)
        retained
    simp [changedAbundanceCompletedFractionModel,
      selectedAbundanceSemanticsModel, selectedAbundanceSemanticsContext,
      selectedModel, calculationModelAt] at changed
  · intro retained
    have changed :=
      congrArg
        (fun model =>
          model.thresholdCountingSetupFor model.field model.population
            model.regime model.spectrum)
        retained
    simp [changedAbundanceRegimeModel, selectedAbundanceSemanticsModel,
      selectedAbundanceSemanticsContext, selectedModel,
      calculationModelAt] at changed

theorem all_four_abundance_relation_families_are_observable :
    (¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedThresholdCountingSetupRelationModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedRawThresholdFractionRelationModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedMissingMassAccountedRelationModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedNormalizedSpectrumRelationModel)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro retained
    have changed :=
      congrArg
        (fun model =>
          model.thresholdCountingSetupFor false false model.regime false)
        retained
    simp [changedThresholdCountingSetupRelationModel,
      selectedAbundanceSemanticsModel, selectedAbundanceSemanticsContext,
      selectedModel, calculationModelAt] at changed
  · intro retained
    have changed :=
      congrArg
        (fun model =>
          model.rawThresholdFractionFor false false model.rawFraction
            model.regime false)
        retained
    simp [changedRawThresholdFractionRelationModel,
      selectedAbundanceSemanticsModel, selectedAbundanceSemanticsContext,
      selectedModel, calculationModelAt] at changed
  · intro retained
    have changed :=
      congrArg
        (fun model =>
          model.missingMassAccountedFor false false model.rawFraction
            model.completedFraction model.regime false)
        retained
    simp [changedMissingMassAccountedRelationModel,
      selectedAbundanceSemanticsModel, selectedAbundanceSemanticsContext,
      selectedModel, calculationModelAt] at changed
  · intro retained
    have changed :=
      congrArg
        (fun model =>
          model.normalizedDifferentialSpectrumFor false false
            model.completedFraction model.regime false)
        retained
    simp [changedNormalizedSpectrumRelationModel,
      selectedAbundanceSemanticsModel, selectedAbundanceSemanticsContext,
      selectedModel, calculationModelAt] at changed

theorem selected_abundance_indices_and_relations_are_not_semantically_inert :
    ((selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          selectedAbundanceSemanticsModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedAbundanceFieldModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedAbundancePopulationModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedAbundanceRawFractionModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedAbundanceCompletedFractionModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedAbundanceSpectrumModel) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedAbundanceRegimeModel)) ∧
    ((¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedThresholdCountingSetupRelationModel)) ∧
      (¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedRawThresholdFractionRelationModel)) ∧
      (¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedMissingMassAccountedRelationModel)) ∧
      ¬(selectedAbundanceSemanticsContext
        |>.SelectedThresholdedCollapseAbundanceSemanticsAt
          changedNormalizedSpectrumRelationModel)) :=
  ⟨all_six_selected_abundance_values_are_observable,
    all_four_abundance_relation_families_are_observable⟩

/--
A finite directly inhabited context used to test that all six selected
physical values and all four retained relation families affect the direct
thresholded-abundance proposition.
-/
def nonvacuousAbundanceSemanticsContext :
    ThresholdedCollapseAbundanceContext Bool Bool Bool where
  Fraction := Bool
  Regime := Bool
  selectedField := false
  selectedPopulation := false
  selectedRawFraction := false
  selectedCompletedFraction := true
  selectedSpectrum := false
  selectedRegime := false
  thresholdCountingSetupFor := fun field _population regime _spectrum =>
    field = false ∧ regime = false
  rawThresholdFractionFor := fun _field population raw _regime _spectrum =>
    population = false ∧ raw = false
  missingMassAccountedFor :=
    fun _field _population raw completed _regime spectrum =>
      raw = false ∧ completed = true ∧ spectrum = false
  normalizedDifferentialSpectrumFor :=
    fun field population completed regime spectrum =>
      field = false ∧ population = false ∧ completed = true ∧
        regime = false ∧ spectrum = false

def nonvacuousAbundanceSemanticsModel :=
  nonvacuousAbundanceSemanticsContext.selectedModel

def changedDirectAbundanceFieldModel :=
  { nonvacuousAbundanceSemanticsModel with field := true }

def changedDirectAbundancePopulationModel :=
  { nonvacuousAbundanceSemanticsModel with population := true }

def changedDirectAbundanceRawFractionModel :=
  { nonvacuousAbundanceSemanticsModel with rawFraction := true }

def changedDirectAbundanceCompletedFractionModel :=
  { nonvacuousAbundanceSemanticsModel with completedFraction := false }

def changedDirectAbundanceSpectrumModel :=
  { nonvacuousAbundanceSemanticsModel with spectrum := true }

def changedDirectAbundanceRegimeModel :=
  { nonvacuousAbundanceSemanticsModel with regime := true }

def changedDirectThresholdCountingSetupRelationModel :=
  { nonvacuousAbundanceSemanticsModel with
      thresholdCountingSetupFor := fun _ _ _ _ => False }

def changedDirectRawThresholdFractionRelationModel :=
  { nonvacuousAbundanceSemanticsModel with
      rawThresholdFractionFor := fun _ _ _ _ _ => False }

def changedDirectMissingMassAccountedRelationModel :=
  { nonvacuousAbundanceSemanticsModel with
      missingMassAccountedFor := fun _ _ _ _ _ _ => False }

def changedDirectNormalizedSpectrumRelationModel :=
  { nonvacuousAbundanceSemanticsModel with
      normalizedDifferentialSpectrumFor := fun _ _ _ _ _ => False }

theorem nonvacuous_abundance_semantics_model_realizes_direct_route :
    nonvacuousAbundanceSemanticsModel
      |>.NonvacuousThresholdedCollapseAbundanceAt := by
  simp [ThresholdedCollapseAbundanceModel.NonvacuousThresholdedCollapseAbundanceAt,
    nonvacuousAbundanceSemanticsModel,
    nonvacuousAbundanceSemanticsContext, selectedModel, calculationModelAt]

inductive SelectedThresholdedCollapseAbundanceIndex where
  | field
  | population
  | rawFraction
  | completedFraction
  | spectrum
  | regime
deriving DecidableEq, Repr

def mutateSelectedThresholdedCollapseAbundanceIndex :
    SelectedThresholdedCollapseAbundanceIndex →
      ThresholdedCollapseAbundanceModel Bool Bool Bool
  | .field => changedDirectAbundanceFieldModel
  | .population => changedDirectAbundancePopulationModel
  | .rawFraction => changedDirectAbundanceRawFractionModel
  | .completedFraction => changedDirectAbundanceCompletedFractionModel
  | .spectrum => changedDirectAbundanceSpectrumModel
  | .regime => changedDirectAbundanceRegimeModel

inductive ThresholdedCollapseAbundanceRetainedFamily where
  | thresholdCountingSetup
  | rawThresholdFraction
  | missingMassAccounted
  | normalizedDifferentialSpectrum
deriving DecidableEq, Repr

def mutateThresholdedCollapseAbundanceRetainedFamily :
    ThresholdedCollapseAbundanceRetainedFamily →
      ThresholdedCollapseAbundanceModel Bool Bool Bool
  | .thresholdCountingSetup => changedDirectThresholdCountingSetupRelationModel
  | .rawThresholdFraction => changedDirectRawThresholdFractionRelationModel
  | .missingMassAccounted => changedDirectMissingMassAccountedRelationModel
  | .normalizedDifferentialSpectrum =>
      changedDirectNormalizedSpectrumRelationModel

theorem all_six_selected_thresholded_abundance_values_change_direct_semantics
    (index : SelectedThresholdedCollapseAbundanceIndex) :
    (nonvacuousAbundanceSemanticsModel
        |>.NonvacuousThresholdedCollapseAbundanceAt) ∧
      ¬((mutateSelectedThresholdedCollapseAbundanceIndex index)
        |>.NonvacuousThresholdedCollapseAbundanceAt) := by
  refine
    ⟨nonvacuous_abundance_semantics_model_realizes_direct_route, ?_⟩
  cases index <;>
    simp [mutateSelectedThresholdedCollapseAbundanceIndex,
      changedDirectAbundanceFieldModel, changedDirectAbundancePopulationModel,
      changedDirectAbundanceRawFractionModel,
      changedDirectAbundanceCompletedFractionModel,
      changedDirectAbundanceSpectrumModel, changedDirectAbundanceRegimeModel,
      ThresholdedCollapseAbundanceModel.NonvacuousThresholdedCollapseAbundanceAt,
      nonvacuousAbundanceSemanticsModel,
      nonvacuousAbundanceSemanticsContext, selectedModel, calculationModelAt]

theorem all_four_thresholded_abundance_relation_families_change_direct_semantics
    (family : ThresholdedCollapseAbundanceRetainedFamily) :
    (nonvacuousAbundanceSemanticsModel
        |>.NonvacuousThresholdedCollapseAbundanceAt) ∧
      ¬((mutateThresholdedCollapseAbundanceRetainedFamily family)
        |>.NonvacuousThresholdedCollapseAbundanceAt) := by
  refine
    ⟨nonvacuous_abundance_semantics_model_realizes_direct_route, ?_⟩
  cases family <;>
    simp [mutateThresholdedCollapseAbundanceRetainedFamily,
      changedDirectThresholdCountingSetupRelationModel,
      changedDirectRawThresholdFractionRelationModel,
      changedDirectMissingMassAccountedRelationModel,
      changedDirectNormalizedSpectrumRelationModel,
      ThresholdedCollapseAbundanceModel.NonvacuousThresholdedCollapseAbundanceAt,
      nonvacuousAbundanceSemanticsModel,
      nonvacuousAbundanceSemanticsContext, selectedModel, calculationModelAt]

inductive PhysicalCollapseField where
  | gaussianDensityField
  | sharpKExcursionTrajectory
deriving DecidableEq

inductive PhysicalCollapsedPopulation where
  | selfSimilarCondensates
  | firstCrossingHaloPopulation
deriving DecidableEq

inductive PhysicalCollapseMassSpectrum where
  | selfSimilarCondensationSpectrum
  | excursionSetHaloMassFunction
deriving DecidableEq

inductive PhysicalCollapseFraction where
  | gaussianUpperTailFraction
  | missingMassCompletedFraction
  | firstCrossingFraction
  | excursionSetAccountedFraction
deriving DecidableEq

inductive PhysicalCollapseRegime where
  | maximumVarianceGaussianCounting
  | sharpKMarkovFirstPassage
deriving DecidableEq

def physicalPressSchechterAbundanceContext :
    ThresholdedCollapseAbundanceContext
      PhysicalCollapseField PhysicalCollapsedPopulation
      PhysicalCollapseMassSpectrum where
  Fraction := PhysicalCollapseFraction
  Regime := PhysicalCollapseRegime
  selectedField := .gaussianDensityField
  selectedPopulation := .selfSimilarCondensates
  selectedRawFraction := .gaussianUpperTailFraction
  selectedCompletedFraction := .missingMassCompletedFraction
  selectedSpectrum := .selfSimilarCondensationSpectrum
  selectedRegime := .maximumVarianceGaussianCounting
  thresholdCountingSetupFor := fun field population regime spectrum =>
    match field, population, regime, spectrum with
    | .gaussianDensityField, .selfSimilarCondensates,
        .maximumVarianceGaussianCounting,
        .selfSimilarCondensationSpectrum => True
    | .sharpKExcursionTrajectory, .firstCrossingHaloPopulation,
        .sharpKMarkovFirstPassage, .excursionSetHaloMassFunction => True
    | _, _, _, _ => False
  rawThresholdFractionFor := fun field population fraction regime spectrum =>
    match field, population, fraction, regime, spectrum with
    | .gaussianDensityField, .selfSimilarCondensates,
        .gaussianUpperTailFraction, .maximumVarianceGaussianCounting,
        .selfSimilarCondensationSpectrum => True
    | .sharpKExcursionTrajectory, .firstCrossingHaloPopulation,
        .firstCrossingFraction, .sharpKMarkovFirstPassage,
        .excursionSetHaloMassFunction => True
    | _, _, _, _, _ => False
  missingMassAccountedFor :=
    fun field population raw completed regime spectrum =>
      match field, population, raw, completed, regime, spectrum with
      | .gaussianDensityField, .selfSimilarCondensates,
          .gaussianUpperTailFraction, .missingMassCompletedFraction,
          .maximumVarianceGaussianCounting,
          .selfSimilarCondensationSpectrum => True
      | .sharpKExcursionTrajectory, .firstCrossingHaloPopulation,
          .firstCrossingFraction, .excursionSetAccountedFraction,
          .sharpKMarkovFirstPassage, .excursionSetHaloMassFunction => True
      | _, _, _, _, _, _ => False
  normalizedDifferentialSpectrumFor :=
    fun field population completed regime spectrum =>
      match field, population, completed, regime, spectrum with
      | .gaussianDensityField, .selfSimilarCondensates,
          .missingMassCompletedFraction, .maximumVarianceGaussianCounting,
          .selfSimilarCondensationSpectrum => True
      | .sharpKExcursionTrajectory, .firstCrossingHaloPopulation,
          .excursionSetAccountedFraction, .sharpKMarkovFirstPassage,
          .excursionSetHaloMassFunction => True
      | _, _, _, _, _ => False

def physicalPressSchechterAbundanceModel :=
  physicalPressSchechterAbundanceContext.selectedModel

def physicalRawCollapseWithoutMassAccountingContext :=
  { physicalPressSchechterAbundanceContext with
    missingMassAccountedFor :=
      fun field population raw completed regime spectrum =>
        match field, population, raw, completed, regime, spectrum with
        | .sharpKExcursionTrajectory, .firstCrossingHaloPopulation,
            .firstCrossingFraction, .excursionSetAccountedFraction,
            .sharpKMarkovFirstPassage, .excursionSetHaloMassFunction => True
        | _, _, _, _, _, _ => False }

def physicalRawCollapseWithoutMassAccountingModel :=
  physicalRawCollapseWithoutMassAccountingContext.selectedModel

def physicalAccountedCollapseWithoutSpectrumContext :=
  { physicalPressSchechterAbundanceContext with
    normalizedDifferentialSpectrumFor :=
      fun field population completed regime spectrum =>
        match field, population, completed, regime, spectrum with
        | .sharpKExcursionTrajectory, .firstCrossingHaloPopulation,
            .excursionSetAccountedFraction, .sharpKMarkovFirstPassage,
            .excursionSetHaloMassFunction => True
        | _, _, _, _, _ => False }

def physicalAccountedCollapseWithoutSpectrumModel :=
  physicalAccountedCollapseWithoutSpectrumContext.selectedModel

def bondSharpKFirstCrossingControlContext :
    ThresholdedCollapseAbundanceContext
      PhysicalCollapseField PhysicalCollapsedPopulation
      PhysicalCollapseMassSpectrum :=
  { physicalPressSchechterAbundanceContext with
    selectedField := .sharpKExcursionTrajectory
    selectedPopulation := .firstCrossingHaloPopulation
    selectedRawFraction := .firstCrossingFraction
    selectedCompletedFraction := .excursionSetAccountedFraction
    selectedSpectrum := .excursionSetHaloMassFunction
    selectedRegime := .sharpKMarkovFirstPassage }

def bondSharpKFirstCrossingControlModel :=
  bondSharpKFirstCrossingControlContext.selectedModel

theorem
    collapse_abundance_distinguishes_fields_fractions_accounting_spectra_and_first_crossing_controls :
    physicalPressSchechterAbundanceModel.field ≠
        bondSharpKFirstCrossingControlModel.field ∧
      physicalPressSchechterAbundanceModel.population ≠
          bondSharpKFirstCrossingControlModel.population ∧
        physicalPressSchechterAbundanceModel.rawFraction ≠
            physicalPressSchechterAbundanceModel.completedFraction ∧
          physicalPressSchechterAbundanceModel.spectrum ≠
              bondSharpKFirstCrossingControlModel.spectrum ∧
            physicalRawCollapseWithoutMassAccountingModel.rawThresholdFractionFor
                .gaussianDensityField .selfSimilarCondensates
                  .gaussianUpperTailFraction
                    .maximumVarianceGaussianCounting
                      .selfSimilarCondensationSpectrum ∧
              ¬physicalRawCollapseWithoutMassAccountingModel.missingMassAccountedFor
                  .gaussianDensityField .selfSimilarCondensates
                    .gaussianUpperTailFraction .missingMassCompletedFraction
                      .maximumVarianceGaussianCounting
                        .selfSimilarCondensationSpectrum ∧
                physicalAccountedCollapseWithoutSpectrumModel.missingMassAccountedFor
                    .gaussianDensityField .selfSimilarCondensates
                      .gaussianUpperTailFraction .missingMassCompletedFraction
                        .maximumVarianceGaussianCounting
                          .selfSimilarCondensationSpectrum ∧
                  ¬physicalAccountedCollapseWithoutSpectrumModel.normalizedDifferentialSpectrumFor
                      .gaussianDensityField .selfSimilarCondensates
                        .missingMassCompletedFraction
                          .maximumVarianceGaussianCounting
                            .selfSimilarCondensationSpectrum ∧
                    ¬physicalAccountedCollapseWithoutSpectrumModel.NonvacuousThresholdedCollapseAbundanceAt ∧
                      physicalPressSchechterAbundanceContext.EstablishedThresholdedCollapseAbundanceAt
                          physicalPressSchechterAbundanceModel ∧
                        bondSharpKFirstCrossingControlContext.EstablishedThresholdedCollapseAbundanceAt
                            bondSharpKFirstCrossingControlModel := by
  simp [physicalPressSchechterAbundanceModel,
    bondSharpKFirstCrossingControlModel,
    physicalRawCollapseWithoutMassAccountingModel,
    physicalAccountedCollapseWithoutSpectrumModel,
    physicalPressSchechterAbundanceContext,
    physicalRawCollapseWithoutMassAccountingContext,
    physicalAccountedCollapseWithoutSpectrumContext,
    bondSharpKFirstCrossingControlContext,
    EstablishedThresholdedCollapseAbundanceAt,
    SelectedThresholdedCollapseAbundanceSemanticsAt,
    ThresholdedCollapseAbundanceModel.NonvacuousThresholdedCollapseAbundanceAt,
    selectedModel, calculationModelAt]

inductive PhysicalCollapseAbundanceSource where
  | pressSchechter1974
  | bondColeEfstathiouKaiser1991
deriving DecidableEq, Repr

inductive PhysicalCollapseAbundanceDerivation where
  | maximumVarianceGaussianTailAndUnderdenseAccretion
  | sharpKAbsorbingBarrierAndPriorFirstCrossings
deriving DecidableEq, Repr

inductive PhysicalCollapseAbundanceFilter where
  | maximumVarianceVolumeCount
  | sharpKSpace
  | gaussianSmoothing
  | realSpaceTopHat
deriving DecidableEq, Repr

inductive PhysicalCollapseAbundanceScopeClaim where
  | sourceQualifiedCompletedMassSpectrum
  | rigorousPressSchechterBoundaryOverlapAccounting
  | pressSchechterFirstCrossingDerivation
  | infiniteParticleNonlinearBootstrapTheorem
  | exactGeneralFilterFirstCrossingFormula
  | gaussianAndTopHatFilterHistoriesAreMarkov
  | meanMassFunctionFitIdentifiesIndividualHaloParticles
  | simulationUniquelySelectsThePhysicalFilter
  | filterScaleDerivesItsOwnHaloMassCalibration
  | oneBarrierAbundanceAloneDeterminesTwoBarrierMergerHistory
  | thresholdCountingDerivesGalaxyFormation
  | universalHaloMassFunctionEstablished
deriving DecidableEq, Repr

/-- Source-valued counting, first-passage, filtering, and calibration data. -/
structure PhysicalSourceCollapseAbundanceReadout where
  source : PhysicalCollapseAbundanceSource
  derivation : PhysicalCollapseAbundanceDerivation
  selectedFilter : PhysicalCollapseAbundanceFilter
  model :
    ThresholdedCollapseAbundanceModel
      PhysicalCollapseField PhysicalCollapsedPopulation
        PhysicalCollapseMassSpectrum
  selectedVolumeValue : Real
  selectedMassValue : Real
  meanMatterDensityValue : Real
  selectedMassVarianceValue : Real
  variancePerVolumeValue : Real
  initialExpansionScaleValue : Real
  laterExpansionScaleValue : Real
  collapseThresholdValue : Real
  complementaryErrorFunctionValue : Real
  rawTailFractionValue : Real
  priorCrossingFractionValue : Real
  completedFractionValue : Real
  normalizationFactorValue : Real
  differentiatedTailValue : Real
  spectrumNumberDensityValue : Real
  selectedFilterScaleValue : Real
  massCalibrationFactorValue : Real
  calibratedHaloMassValue : Real
  selectedVarianceValue : Real
  logarithmicVarianceDerivativeValue : Real
  absorbingBarrierDerivativeJumpValue : Real
  normalizedMassFunctionDerivativeValue : Real
  sharpKIncrementCovarianceValue : Real
  gaussianFilterIncrementCovarianceValue : Real
  topHatFilterIncrementCovarianceValue : Real
  generalFilterLowerBoundValue : Real
  generalFilterNumericalFractionValue : Real
  generalFilterUpperBoundValue : Real
  simulationMeanMassFunctionErrorValue : Real
  allowedMeanMassFunctionErrorValue : Real
  sharpKPeakRelativeErrorValue : Real
  gaussianPeakRelativeErrorValue : Real
  topHatPeakRelativeErrorValue : Real
  firstBarrierValue : Real
  secondBarrierValue : Real
  maximumVarianceSimulationParticleCountValue : Nat
  orderedSimulationParticleCountValue : Nat
  resolutionStepCountValue : Nat
  firstCrossingCountValue : Nat
  testedFilterCountValue : Nat
  misidentifiedLowMassParticleCountValue : Nat
  allowedMisidentifiedLowMassParticleCountValue : Nat
  independentRandomPositionsAssumed : Bool
  gaussianLargeVolumeApproximationAssumed : Bool
  underdenseAccretionAssumed : Bool
  accretionShapePreservationAssumed : Bool
  boundaryOverlapControlledExactly : Bool
  continuousFilterHierarchyRetained : Bool
  cloudInCloudMiscountRetained : Bool
  sharpKIndependentGaussianIncrementsRetained : Bool
  sharpKMarkovWalkRetained : Bool
  absorbingBarrierRetained : Bool
  reflectionArgumentRetained : Bool
  firstCrossingMassAccountingRetained : Bool
  normalizationFactorAssumedFromSphericalAccretion : Bool
  factorTwoDerivedByFirstPassage : Bool
  generalFilterAnalyticExactnessEstablished : Bool
  generalFilterNumericalBoundsRetained : Bool
  massCalibrationSuppliedSeparately : Bool
  uniqueHaloMassCalibrationDerived : Bool
  meanMassFunctionFitRetained : Bool
  comparableGeneralFilterPeakUnderestimatesRetained : Bool
  simulationRangeLimited : Bool
  rareObjectStatisticsSufficient : Bool
  uniquePhysicalFilterSelected : Bool
  twoBarrierConditionalHistoryRetained : Bool
  finiteSimulationEvidenceOnly : Bool
  nonlinearBootstrapEstablished : Bool
  galaxyFormationDerived : Bool
  modernUniversalHaloMassFunctionEstablished : Bool
  modernCollapseThresholdDerived : Bool

/-- Press-Schechter's original Gaussian tail and separate spherical estimate. -/
def PhysicalPressSchechterGaussianAccretionAbundanceAt
    (readout : PhysicalSourceCollapseAbundanceReadout) : Prop :=
  readout.source = .pressSchechter1974 ∧
    readout.derivation =
        .maximumVarianceGaussianTailAndUnderdenseAccretion ∧
      readout.selectedFilter = .maximumVarianceVolumeCount ∧
        readout.model.NonvacuousThresholdedCollapseAbundanceAt ∧
          readout.model.field = .gaussianDensityField ∧
            readout.model.population = .selfSimilarCondensates ∧
              0 < readout.selectedVolumeValue ∧
                0 < readout.meanMatterDensityValue ∧
                  readout.selectedMassValue =
                      readout.meanMatterDensityValue *
                        readout.selectedVolumeValue ∧
                    readout.selectedMassVarianceValue =
                        readout.variancePerVolumeValue *
                          readout.selectedVolumeValue ∧
                      0 < readout.initialExpansionScaleValue ∧
                        readout.initialExpansionScaleValue <
                            readout.laterExpansionScaleValue ∧
                          readout.collapseThresholdValue =
                              readout.initialExpansionScaleValue /
                                readout.laterExpansionScaleValue ∧
                            readout.rawTailFractionValue =
                                (1 / 2 : Real) *
                                  readout.complementaryErrorFunctionValue ∧
                              0 < readout.rawTailFractionValue ∧
                                readout.rawTailFractionValue <
                                    readout.completedFractionValue ∧
                                  readout.normalizationFactorValue = 2 ∧
                                    readout.completedFractionValue =
                                        readout.normalizationFactorValue *
                                          readout.rawTailFractionValue ∧
                                      readout.spectrumNumberDensityValue =
                                        (2 / readout.selectedMassValue) *
                                          readout.meanMatterDensityValue *
                                            (readout.initialExpansionScaleValue /
                                              readout.laterExpansionScaleValue) ^ 3 *
                                                readout.differentiatedTailValue ∧
                                        readout.independentRandomPositionsAssumed =
                                            true ∧
                                          readout.gaussianLargeVolumeApproximationAssumed =
                                              true ∧
                                            readout.underdenseAccretionAssumed =
                                                true ∧
                                              readout.normalizationFactorAssumedFromSphericalAccretion =
                                                  true ∧
                                                readout.accretionShapePreservationAssumed =
                                                    true ∧
                                                  readout.boundaryOverlapControlledExactly =
                                                      false ∧
                                                    readout.continuousFilterHierarchyRetained =
                                                        false ∧
                                                      readout.firstCrossingMassAccountingRetained =
                                                          false ∧
                                                        readout.factorTwoDerivedByFirstPassage =
                                                          false

/-- The paper's two finite simulations do not prove nonlinear convergence. -/
def PhysicalPressSchechterFiniteBootstrapEvidenceAt
    (readout : PhysicalSourceCollapseAbundanceReadout) : Prop :=
  PhysicalPressSchechterGaussianAccretionAbundanceAt readout ∧
    readout.maximumVarianceSimulationParticleCountValue = 1000 ∧
      readout.orderedSimulationParticleCountValue = 1000 ∧
        readout.finiteSimulationEvidenceOnly = true ∧
          readout.nonlinearBootstrapEstablished = false ∧
            readout.modernUniversalHaloMassFunctionEstablished = false ∧
              readout.modernCollapseThresholdDerived = false

/-- Bond et al.'s sharp-k first-passage mechanism supplies the missing half. -/
def PhysicalBondSharpKFirstCrossingAbundanceAt
    (readout : PhysicalSourceCollapseAbundanceReadout) : Prop :=
  readout.source = .bondColeEfstathiouKaiser1991 ∧
    readout.derivation =
        .sharpKAbsorbingBarrierAndPriorFirstCrossings ∧
      readout.selectedFilter = .sharpKSpace ∧
        readout.model.NonvacuousThresholdedCollapseAbundanceAt ∧
          readout.model.field = .sharpKExcursionTrajectory ∧
            readout.model.population = .firstCrossingHaloPopulation ∧
              0 < readout.selectedMassValue ∧
                0 < readout.meanMatterDensityValue ∧
                  0 < readout.collapseThresholdValue ∧
                    0 < readout.selectedVarianceValue ∧
                      readout.logarithmicVarianceDerivativeValue < 0 ∧
                        1 < readout.resolutionStepCountValue ∧
                          0 < readout.firstCrossingCountValue ∧
                            0 < readout.rawTailFractionValue ∧
                              readout.priorCrossingFractionValue =
                                  readout.rawTailFractionValue ∧
                                readout.completedFractionValue =
                                    readout.rawTailFractionValue +
                                      readout.priorCrossingFractionValue ∧
                                  readout.completedFractionValue =
                                      2 * readout.rawTailFractionValue ∧
                                    readout.normalizationFactorValue = 2 ∧
                                      readout.sharpKIncrementCovarianceValue = 0 ∧
                                        readout.continuousFilterHierarchyRetained =
                                            true ∧
                                          readout.cloudInCloudMiscountRetained =
                                              true ∧
                                            readout.sharpKIndependentGaussianIncrementsRetained =
                                                true ∧
                                              readout.sharpKMarkovWalkRetained =
                                                  true ∧
                                                readout.absorbingBarrierRetained =
                                                    true ∧
                                                  readout.reflectionArgumentRetained =
                                                      true ∧
                                                    readout.firstCrossingMassAccountingRetained =
                                                        true ∧
                                                      readout.normalizationFactorAssumedFromSphericalAccretion =
                                                          false ∧
                                                        readout.factorTwoDerivedByFirstPassage =
                                                          true

/--
The positive differential abundance and reflection-consistent Gaussian result.
The negative left boundary derivative is multiplied by the positive variance
factor and negative log-variance slope. The original printed negative variance
factor instead gives the signed cumulative derivative. Both literal source
expressions are retained separately in the paper module.
-/
def PhysicalBondEquationThreeNineMassFunctionAt
    (readout : PhysicalSourceCollapseAbundanceReadout) : Prop :=
  PhysicalBondSharpKFirstCrossingAbundanceAt readout ∧
    readout.normalizedMassFunctionDerivativeValue /
        readout.meanMatterDensityValue =
      readout.logarithmicVarianceDerivativeValue *
        (readout.selectedVarianceValue / 2) *
          readout.absorbingBarrierDerivativeJumpValue ∧
      readout.normalizedMassFunctionDerivativeValue /
          readout.meanMatterDensityValue =
        -(1 / Real.sqrt (2 * Real.pi)) *
          (readout.collapseThresholdValue /
            Real.sqrt readout.selectedVarianceValue) *
            Real.exp
              (-(readout.collapseThresholdValue ^ 2 /
                (2 * readout.selectedVarianceValue))) *
              readout.logarithmicVarianceDerivativeValue

/-- The superscript hybrid is not the reflection-derived mass function. -/
def PhysicalBondSquaredPrefactorHybridAt
    (readout : PhysicalSourceCollapseAbundanceReadout) : Prop :=
  readout.normalizedMassFunctionDerivativeValue /
      readout.meanMatterDensityValue =
    -(1 / Real.sqrt (2 * Real.pi)) *
      (readout.collapseThresholdValue ^ 2 /
        Real.sqrt readout.selectedVarianceValue) *
        Real.exp
          (-(readout.collapseThresholdValue ^ 2 /
            (2 * readout.selectedVarianceValue))) *
          readout.logarithmicVarianceDerivativeValue

/-- Gaussian/top-hat histories require bounds and numerics, not sharp-k diffusion. -/
def PhysicalBondCorrelatedGeneralFilterAssessmentAt
    (readout : PhysicalSourceCollapseAbundanceReadout) : Prop :=
  PhysicalBondSharpKFirstCrossingAbundanceAt readout ∧
    readout.gaussianFilterIncrementCovarianceValue ≠ 0 ∧
      readout.topHatFilterIncrementCovarianceValue ≠ 0 ∧
        readout.generalFilterLowerBoundValue ≤
            readout.generalFilterNumericalFractionValue ∧
          readout.generalFilterNumericalFractionValue ≤
              readout.generalFilterUpperBoundValue ∧
            readout.generalFilterLowerBoundValue <
                readout.generalFilterUpperBoundValue ∧
              readout.generalFilterNumericalBoundsRetained = true ∧
                readout.generalFilterAnalyticExactnessEstablished = false

/-- Reasonable mean abundances leave low-mass particle assignments unresolved. -/
def PhysicalBondQualifiedSimulationAndCalibrationAt
    (readout : PhysicalSourceCollapseAbundanceReadout) : Prop :=
  PhysicalBondCorrelatedGeneralFilterAssessmentAt readout ∧
    0 < readout.selectedFilterScaleValue ∧
      0 < readout.massCalibrationFactorValue ∧
        readout.calibratedHaloMassValue =
            readout.massCalibrationFactorValue *
              readout.selectedFilterScaleValue ^ 3 ∧
          |readout.simulationMeanMassFunctionErrorValue| ≤
              readout.allowedMeanMassFunctionErrorValue ∧
            0 < readout.sharpKPeakRelativeErrorValue ∧
              readout.sharpKPeakRelativeErrorValue ≤ (1 / 5 : Real) ∧
                readout.gaussianPeakRelativeErrorValue < 0 ∧
                  readout.topHatPeakRelativeErrorValue < 0 ∧
                    readout.comparableGeneralFilterPeakUnderestimatesRetained =
                        true ∧
                      readout.testedFilterCountValue = 3 ∧
                        readout.allowedMisidentifiedLowMassParticleCountValue <
                            readout.misidentifiedLowMassParticleCountValue ∧
                          readout.massCalibrationSuppliedSeparately = true ∧
                            readout.uniqueHaloMassCalibrationDerived = false ∧
                              readout.meanMassFunctionFitRetained = true ∧
                                readout.simulationRangeLimited = true ∧
                                  readout.rareObjectStatisticsSufficient = false ∧
                                    readout.uniquePhysicalFilterSelected = false ∧
                                      readout.galaxyFormationDerived = false

/-- The paper's merger history requires an additional, distinct barrier. -/
def PhysicalBondTwoBarrierConditionalHistoryAt
    (readout : PhysicalSourceCollapseAbundanceReadout) : Prop :=
  PhysicalBondSharpKFirstCrossingAbundanceAt readout ∧
    readout.firstBarrierValue = readout.collapseThresholdValue ∧
      readout.firstBarrierValue < readout.secondBarrierValue ∧
        readout.twoBarrierConditionalHistoryRetained = true

noncomputable def physicalPressSchechter1974AbundanceReadout :
    PhysicalSourceCollapseAbundanceReadout where
  source := .pressSchechter1974
  derivation := .maximumVarianceGaussianTailAndUnderdenseAccretion
  selectedFilter := .maximumVarianceVolumeCount
  model := physicalPressSchechterAbundanceModel
  selectedVolumeValue := 4
  selectedMassValue := 4
  meanMatterDensityValue := 1
  selectedMassVarianceValue := 4
  variancePerVolumeValue := 1
  initialExpansionScaleValue := 1
  laterExpansionScaleValue := 2
  collapseThresholdValue := 1 / 2
  complementaryErrorFunctionValue := 1 / 2
  rawTailFractionValue := 1 / 4
  priorCrossingFractionValue := 0
  completedFractionValue := 1 / 2
  normalizationFactorValue := 2
  differentiatedTailValue := 1
  spectrumNumberDensityValue := 1 / 16
  selectedFilterScaleValue := 0
  massCalibrationFactorValue := 0
  calibratedHaloMassValue := 0
  selectedVarianceValue := 4
  logarithmicVarianceDerivativeValue := 0
  absorbingBarrierDerivativeJumpValue := 0
  normalizedMassFunctionDerivativeValue := 0
  sharpKIncrementCovarianceValue := 0
  gaussianFilterIncrementCovarianceValue := 0
  topHatFilterIncrementCovarianceValue := 0
  generalFilterLowerBoundValue := 0
  generalFilterNumericalFractionValue := 0
  generalFilterUpperBoundValue := 0
  simulationMeanMassFunctionErrorValue := 0
  allowedMeanMassFunctionErrorValue := 0
  sharpKPeakRelativeErrorValue := 0
  gaussianPeakRelativeErrorValue := 0
  topHatPeakRelativeErrorValue := 0
  firstBarrierValue := 0
  secondBarrierValue := 0
  maximumVarianceSimulationParticleCountValue := 1000
  orderedSimulationParticleCountValue := 1000
  resolutionStepCountValue := 0
  firstCrossingCountValue := 0
  testedFilterCountValue := 0
  misidentifiedLowMassParticleCountValue := 0
  allowedMisidentifiedLowMassParticleCountValue := 0
  independentRandomPositionsAssumed := true
  gaussianLargeVolumeApproximationAssumed := true
  underdenseAccretionAssumed := true
  accretionShapePreservationAssumed := true
  boundaryOverlapControlledExactly := false
  continuousFilterHierarchyRetained := false
  cloudInCloudMiscountRetained := false
  sharpKIndependentGaussianIncrementsRetained := false
  sharpKMarkovWalkRetained := false
  absorbingBarrierRetained := false
  reflectionArgumentRetained := false
  firstCrossingMassAccountingRetained := false
  normalizationFactorAssumedFromSphericalAccretion := true
  factorTwoDerivedByFirstPassage := false
  generalFilterAnalyticExactnessEstablished := false
  generalFilterNumericalBoundsRetained := false
  massCalibrationSuppliedSeparately := false
  uniqueHaloMassCalibrationDerived := false
  meanMassFunctionFitRetained := false
  comparableGeneralFilterPeakUnderestimatesRetained := false
  simulationRangeLimited := true
  rareObjectStatisticsSufficient := false
  uniquePhysicalFilterSelected := false
  twoBarrierConditionalHistoryRetained := false
  finiteSimulationEvidenceOnly := true
  nonlinearBootstrapEstablished := false
  galaxyFormationDerived := false
  modernUniversalHaloMassFunctionEstablished := false
  modernCollapseThresholdDerived := false

noncomputable def physicalBond1991SharpKAbundanceReadout :
    PhysicalSourceCollapseAbundanceReadout :=
  { physicalPressSchechter1974AbundanceReadout with
    source := .bondColeEfstathiouKaiser1991
    derivation := .sharpKAbsorbingBarrierAndPriorFirstCrossings
    selectedFilter := .sharpKSpace
    model := bondSharpKFirstCrossingControlModel
    selectedVolumeValue := 1
    selectedMassValue := 1
    selectedMassVarianceValue := 1
    collapseThresholdValue := 1
    priorCrossingFractionValue := 1 / 4
    selectedFilterScaleValue := 1
    massCalibrationFactorValue := 1
    calibratedHaloMassValue := 1
    selectedVarianceValue := 1
    logarithmicVarianceDerivativeValue := -1
    absorbingBarrierDerivativeJumpValue :=
      -2 * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : Real)))
    normalizedMassFunctionDerivativeValue :=
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : Real))
    sharpKIncrementCovarianceValue := 0
    gaussianFilterIncrementCovarianceValue := 1 / 4
    topHatFilterIncrementCovarianceValue := 1 / 2
    generalFilterLowerBoundValue := 1 / 4
    generalFilterNumericalFractionValue := 1 / 2
    generalFilterUpperBoundValue := 3 / 4
    allowedMeanMassFunctionErrorValue := 1 / 5
    sharpKPeakRelativeErrorValue := 3 / 20
    gaussianPeakRelativeErrorValue := -(1 / 10)
    topHatPeakRelativeErrorValue := -(3 / 20)
    firstBarrierValue := 1
    secondBarrierValue := 2
    resolutionStepCountValue := 3
    firstCrossingCountValue := 1
    testedFilterCountValue := 3
    misidentifiedLowMassParticleCountValue := 2
    allowedMisidentifiedLowMassParticleCountValue := 0
    underdenseAccretionAssumed := false
    accretionShapePreservationAssumed := false
    continuousFilterHierarchyRetained := true
    cloudInCloudMiscountRetained := true
    sharpKIndependentGaussianIncrementsRetained := true
    sharpKMarkovWalkRetained := true
    absorbingBarrierRetained := true
    reflectionArgumentRetained := true
    firstCrossingMassAccountingRetained := true
    normalizationFactorAssumedFromSphericalAccretion := false
    factorTwoDerivedByFirstPassage := true
    generalFilterNumericalBoundsRetained := true
    massCalibrationSuppliedSeparately := true
    meanMassFunctionFitRetained := true
    comparableGeneralFilterPeakUnderestimatesRetained := true
    twoBarrierConditionalHistoryRetained := true }

/-- A nonunit barrier exposes powers that the older unit-barrier witness hid. -/
noncomputable def physicalBond1991NonunitBarrierAbundanceReadout :
    PhysicalSourceCollapseAbundanceReadout :=
  { physicalBond1991SharpKAbundanceReadout with
    collapseThresholdValue := 2
    firstBarrierValue := 2
    secondBarrierValue := 3
    absorbingBarrierDerivativeJumpValue :=
      -4 * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-2)
    normalizedMassFunctionDerivativeValue :=
      2 * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-2) }

theorem physical_press_schechter_gaussian_tail_and_accretion_abundance_are_nonvacuous :
    PhysicalPressSchechterGaussianAccretionAbundanceAt
      physicalPressSchechter1974AbundanceReadout := by
  have abundance :
      physicalPressSchechterAbundanceModel.NonvacuousThresholdedCollapseAbundanceAt := by
    simp [physicalPressSchechterAbundanceModel,
      physicalPressSchechterAbundanceContext,
      ThresholdedCollapseAbundanceModel.NonvacuousThresholdedCollapseAbundanceAt,
      selectedModel, calculationModelAt]
  refine ⟨rfl, rfl, rfl, abundance, ?_⟩
  norm_num [physicalPressSchechter1974AbundanceReadout,
    physicalPressSchechterAbundanceModel, physicalPressSchechterAbundanceContext,
    selectedModel, calculationModelAt]

theorem physical_press_schechter_two_thousand_body_experiments_remain_finite :
    PhysicalPressSchechterFiniteBootstrapEvidenceAt
      physicalPressSchechter1974AbundanceReadout := by
  refine ⟨
    physical_press_schechter_gaussian_tail_and_accretion_abundance_are_nonvacuous,
    ?_⟩
  norm_num [physicalPressSchechter1974AbundanceReadout]

theorem physical_bond_sharp_k_first_crossing_abundance_is_nonvacuous :
    PhysicalBondSharpKFirstCrossingAbundanceAt
      physicalBond1991SharpKAbundanceReadout := by
  have abundance :
      bondSharpKFirstCrossingControlModel.NonvacuousThresholdedCollapseAbundanceAt := by
    simp [bondSharpKFirstCrossingControlModel,
      bondSharpKFirstCrossingControlContext,
      physicalPressSchechterAbundanceContext,
      ThresholdedCollapseAbundanceModel.NonvacuousThresholdedCollapseAbundanceAt,
      selectedModel, calculationModelAt]
  refine ⟨rfl, rfl, rfl, abundance, ?_⟩
  norm_num [physicalBond1991SharpKAbundanceReadout,
    physicalPressSchechter1974AbundanceReadout,
    bondSharpKFirstCrossingControlModel, bondSharpKFirstCrossingControlContext,
    physicalPressSchechterAbundanceContext, selectedModel, calculationModelAt]

theorem physical_bond_sharp_k_mass_function_retains_equation_three_nine :
    PhysicalBondEquationThreeNineMassFunctionAt
      physicalBond1991SharpKAbundanceReadout := by
  refine ⟨physical_bond_sharp_k_first_crossing_abundance_is_nonvacuous, ?_, ?_⟩
  all_goals
    norm_num [physicalBond1991SharpKAbundanceReadout,
      physicalPressSchechter1974AbundanceReadout]
    <;> ring

theorem physical_bond_nonunit_barrier_retains_reflection_derived_mass_function :
    PhysicalBondEquationThreeNineMassFunctionAt
      physicalBond1991NonunitBarrierAbundanceReadout := by
  refine ⟨?_, ?_, ?_⟩
  · have abundance :=
      physical_bond_sharp_k_first_crossing_abundance_is_nonvacuous.2.2.2.1
    refine ⟨rfl, rfl, rfl, abundance, ?_⟩
    norm_num [physicalBond1991NonunitBarrierAbundanceReadout,
      physicalBond1991SharpKAbundanceReadout,
      physicalPressSchechter1974AbundanceReadout,
      bondSharpKFirstCrossingControlModel,
      bondSharpKFirstCrossingControlContext,
      physicalPressSchechterAbundanceContext, selectedModel, calculationModelAt]
  · norm_num [physicalBond1991NonunitBarrierAbundanceReadout,
      physicalBond1991SharpKAbundanceReadout,
      physicalPressSchechter1974AbundanceReadout]
    ring
  · change
      (2 * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-2)) / 1 =
        -(1 / Real.sqrt (2 * Real.pi)) *
          (2 / Real.sqrt (1 : Real)) *
            Real.exp (-((2 : Real) ^ 2 / (2 * 1))) * (-1)
    have exponent : -((2 : Real) ^ 2 / (2 * 1)) = -2 := by
      norm_num
    rw [exponent, Real.sqrt_one]
    ring

theorem physical_bond_nonunit_barrier_rejects_squared_prefactor_hybrid :
    PhysicalBondEquationThreeNineMassFunctionAt
        physicalBond1991NonunitBarrierAbundanceReadout /\
      Not
        (PhysicalBondSquaredPrefactorHybridAt
          physicalBond1991NonunitBarrierAbundanceReadout) := by
  refine
    ⟨physical_bond_nonunit_barrier_retains_reflection_derived_mass_function,
      ?_⟩
  intro hybrid
  norm_num [PhysicalBondSquaredPrefactorHybridAt,
    physicalBond1991NonunitBarrierAbundanceReadout,
    physicalBond1991SharpKAbundanceReadout,
    physicalPressSchechter1974AbundanceReadout] at hybrid
  have normalizationPositive :
      0 < (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 : Real))⁻¹ := by
    positivity
  have exponentialPositive : 0 < Real.exp (-2 : Real) := Real.exp_pos _
  let gaussianWeight : Real :=
    ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 : Real))⁻¹) *
      Real.exp (-2 : Real)
  have gaussianWeightPositive : 0 < gaussianWeight :=
    mul_pos normalizationPositive exponentialPositive
  have incompatible : 2 * gaussianWeight = 4 * gaussianWeight := by
    dsimp [gaussianWeight]
    calc
      2 *
            (((Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 : Real))⁻¹) *
              Real.exp (-2 : Real)) =
          2 * ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 : Real))⁻¹) *
            Real.exp (-2 : Real) := by ring
      _ = ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 : Real))⁻¹) *
            4 * Real.exp (-2 : Real) := hybrid
      _ = 4 *
            (((Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 : Real))⁻¹) *
              Real.exp (-2 : Real)) := by ring
  nlinarith

theorem physical_bond_general_filters_retain_correlations_bounds_and_numerics :
    PhysicalBondCorrelatedGeneralFilterAssessmentAt
      physicalBond1991SharpKAbundanceReadout := by
  refine ⟨physical_bond_sharp_k_first_crossing_abundance_is_nonvacuous, ?_⟩
  norm_num [physicalBond1991SharpKAbundanceReadout,
    physicalPressSchechter1974AbundanceReadout]

theorem physical_bond_mean_mass_function_fit_does_not_identify_halo_particles :
    PhysicalBondQualifiedSimulationAndCalibrationAt
      physicalBond1991SharpKAbundanceReadout := by
  refine ⟨
    physical_bond_general_filters_retain_correlations_bounds_and_numerics,
    ?_⟩
  norm_num [physicalBond1991SharpKAbundanceReadout,
    physicalPressSchechter1974AbundanceReadout]

theorem physical_bond_conditional_merger_history_requires_a_second_barrier :
    PhysicalBondTwoBarrierConditionalHistoryAt
      physicalBond1991SharpKAbundanceReadout := by
  refine ⟨physical_bond_sharp_k_first_crossing_abundance_is_nonvacuous, ?_⟩
  norm_num [physicalBond1991SharpKAbundanceReadout,
    physicalPressSchechter1974AbundanceReadout]

noncomputable def physicalPressSchechterWrongVarianceControl :=
  { physicalPressSchechter1974AbundanceReadout with
    selectedMassVarianceValue := 5 }

noncomputable def physicalPressSchechterUncompletedTailControl :=
  { physicalPressSchechter1974AbundanceReadout with
    completedFractionValue := 1 / 4 }

noncomputable def physicalPressSchechterMissingAccretionControl :=
  { physicalPressSchechter1974AbundanceReadout with
    underdenseAccretionAssumed := false }

noncomputable def physicalPressSchechterRigorousBoundaryControl :=
  { physicalPressSchechter1974AbundanceReadout with
    boundaryOverlapControlledExactly := true }

noncomputable def physicalPressSchechterInventedFirstCrossingControl :=
  { physicalPressSchechter1974AbundanceReadout with
    firstCrossingMassAccountingRetained := true }

noncomputable def physicalPressSchechterConclusiveBootstrapControl :=
  { physicalPressSchechter1974AbundanceReadout with
    nonlinearBootstrapEstablished := true }

noncomputable def physicalPressSchechterUniversalHaloControl :=
  { physicalPressSchechter1974AbundanceReadout with
    modernUniversalHaloMassFunctionEstablished := true }

noncomputable def physicalBondMissingResolutionHistoryControl :=
  { physicalBond1991SharpKAbundanceReadout with
    resolutionStepCountValue := 1 }

noncomputable def physicalBondCorrelatedSharpKControl :=
  { physicalBond1991SharpKAbundanceReadout with
    sharpKIncrementCovarianceValue := 1 }

noncomputable def physicalBondMissingAbsorbingBarrierControl :=
  { physicalBond1991SharpKAbundanceReadout with
    absorbingBarrierRetained := false }

noncomputable def physicalBondMissingReflectionControl :=
  { physicalBond1991SharpKAbundanceReadout with
    reflectionArgumentRetained := false }

noncomputable def physicalBondMissingPriorCrossingControl :=
  { physicalBond1991SharpKAbundanceReadout with
    priorCrossingFractionValue := 0 }

noncomputable def physicalBondAssumedAccretionNormalizationControl :=
  { physicalBond1991SharpKAbundanceReadout with
    normalizationFactorAssumedFromSphericalAccretion := true }

noncomputable def physicalBondWrongBarrierDerivativeControl :=
  { physicalBond1991SharpKAbundanceReadout with
    absorbingBarrierDerivativeJumpValue := 0 }

noncomputable def physicalBondMarkovGaussianFilterControl :=
  { physicalBond1991SharpKAbundanceReadout with
    gaussianFilterIncrementCovarianceValue := 0 }

noncomputable def physicalBondMarkovTopHatFilterControl :=
  { physicalBond1991SharpKAbundanceReadout with
    topHatFilterIncrementCovarianceValue := 0 }

noncomputable def physicalBondExactGeneralFilterControl :=
  { physicalBond1991SharpKAbundanceReadout with
    generalFilterAnalyticExactnessEstablished := true }

noncomputable def physicalBondInvalidFilterBoundsControl :=
  { physicalBond1991SharpKAbundanceReadout with
    generalFilterLowerBoundValue := 3 / 4 }

noncomputable def physicalBondPerfectParticleIdentificationControl :=
  { physicalBond1991SharpKAbundanceReadout with
    misidentifiedLowMassParticleCountValue := 0 }

noncomputable def physicalBondUniqueHaloCalibrationControl :=
  { physicalBond1991SharpKAbundanceReadout with
    uniqueHaloMassCalibrationDerived := true }

noncomputable def physicalBondUniqueFilterSelectionControl :=
  { physicalBond1991SharpKAbundanceReadout with
    uniquePhysicalFilterSelected := true }

noncomputable def physicalBondGalaxyFormationControl :=
  { physicalBond1991SharpKAbundanceReadout with
    galaxyFormationDerived := true }

noncomputable def physicalBondNoSecondBarrierControl :=
  { physicalBond1991SharpKAbundanceReadout with
    secondBarrierValue := 1 }

noncomputable def physicalBondNoConditionalHistoryControl :=
  { physicalBond1991SharpKAbundanceReadout with
    twoBarrierConditionalHistoryRetained := false }

theorem press_schechter_gaussian_tail_accretion_and_unproved_scope_are_independent :
    PhysicalPressSchechterGaussianAccretionAbundanceAt
        physicalPressSchechter1974AbundanceReadout ∧
      ¬PhysicalPressSchechterGaussianAccretionAbundanceAt
          physicalPressSchechterWrongVarianceControl ∧
        ¬PhysicalPressSchechterGaussianAccretionAbundanceAt
            physicalPressSchechterUncompletedTailControl ∧
          ¬PhysicalPressSchechterGaussianAccretionAbundanceAt
              physicalPressSchechterMissingAccretionControl ∧
            ¬PhysicalPressSchechterGaussianAccretionAbundanceAt
                physicalPressSchechterRigorousBoundaryControl ∧
              ¬PhysicalPressSchechterGaussianAccretionAbundanceAt
                  physicalPressSchechterInventedFirstCrossingControl ∧
                PhysicalPressSchechterFiniteBootstrapEvidenceAt
                    physicalPressSchechter1974AbundanceReadout ∧
                  ¬PhysicalPressSchechterFiniteBootstrapEvidenceAt
                      physicalPressSchechterConclusiveBootstrapControl ∧
                    ¬PhysicalPressSchechterFiniteBootstrapEvidenceAt
                        physicalPressSchechterUniversalHaloControl := by
  refine ⟨
    physical_press_schechter_gaussian_tail_and_accretion_abundance_are_nonvacuous,
    ?_, ?_, ?_, ?_, ?_,
    physical_press_schechter_two_thousand_body_experiments_remain_finite,
    ?_, ?_⟩
  all_goals
    norm_num [PhysicalPressSchechterGaussianAccretionAbundanceAt,
      PhysicalPressSchechterFiniteBootstrapEvidenceAt,
      physicalPressSchechterWrongVarianceControl,
      physicalPressSchechterUncompletedTailControl,
      physicalPressSchechterMissingAccretionControl,
      physicalPressSchechterRigorousBoundaryControl,
      physicalPressSchechterInventedFirstCrossingControl,
      physicalPressSchechterConclusiveBootstrapControl,
      physicalPressSchechterUniversalHaloControl,
      physicalPressSchechter1974AbundanceReadout]

theorem bond_sharp_k_history_barrier_reflection_and_prior_crossings_are_independent :
    PhysicalBondSharpKFirstCrossingAbundanceAt
        physicalBond1991SharpKAbundanceReadout ∧
      ¬PhysicalBondSharpKFirstCrossingAbundanceAt
          physicalBondMissingResolutionHistoryControl ∧
        ¬PhysicalBondSharpKFirstCrossingAbundanceAt
            physicalBondCorrelatedSharpKControl ∧
          ¬PhysicalBondSharpKFirstCrossingAbundanceAt
              physicalBondMissingAbsorbingBarrierControl ∧
            ¬PhysicalBondSharpKFirstCrossingAbundanceAt
                physicalBondMissingReflectionControl ∧
              ¬PhysicalBondSharpKFirstCrossingAbundanceAt
                  physicalBondMissingPriorCrossingControl ∧
                ¬PhysicalBondSharpKFirstCrossingAbundanceAt
                    physicalBondAssumedAccretionNormalizationControl := by
  refine ⟨physical_bond_sharp_k_first_crossing_abundance_is_nonvacuous,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalBondSharpKFirstCrossingAbundanceAt,
      physicalBondMissingResolutionHistoryControl,
      physicalBondCorrelatedSharpKControl,
      physicalBondMissingAbsorbingBarrierControl,
      physicalBondMissingReflectionControl,
      physicalBondMissingPriorCrossingControl,
      physicalBondAssumedAccretionNormalizationControl,
      physicalBond1991SharpKAbundanceReadout,
      physicalPressSchechter1974AbundanceReadout]

theorem bond_equation_three_nine_requires_the_absorbing_barrier_derivative :
    PhysicalBondEquationThreeNineMassFunctionAt
        physicalBond1991SharpKAbundanceReadout ∧
      ¬PhysicalBondEquationThreeNineMassFunctionAt
          physicalBondWrongBarrierDerivativeControl := by
  refine ⟨physical_bond_sharp_k_mass_function_retains_equation_three_nine,
    ?_⟩
  intro formula
  have derivative := formula.2.1
  norm_num [physicalBondWrongBarrierDerivativeControl,
    physicalBond1991SharpKAbundanceReadout,
    physicalPressSchechter1974AbundanceReadout] at derivative
  exact (ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)) derivative

theorem bond_correlated_general_filters_do_not_inherit_sharp_k_exactness :
    PhysicalBondCorrelatedGeneralFilterAssessmentAt
        physicalBond1991SharpKAbundanceReadout ∧
      ¬PhysicalBondCorrelatedGeneralFilterAssessmentAt
          physicalBondMarkovGaussianFilterControl ∧
        ¬PhysicalBondCorrelatedGeneralFilterAssessmentAt
            physicalBondMarkovTopHatFilterControl ∧
          ¬PhysicalBondCorrelatedGeneralFilterAssessmentAt
              physicalBondExactGeneralFilterControl ∧
            ¬PhysicalBondCorrelatedGeneralFilterAssessmentAt
                physicalBondInvalidFilterBoundsControl := by
  refine ⟨
    physical_bond_general_filters_retain_correlations_bounds_and_numerics,
    ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalBondCorrelatedGeneralFilterAssessmentAt,
      physicalBondMarkovGaussianFilterControl,
      physicalBondMarkovTopHatFilterControl,
      physicalBondExactGeneralFilterControl,
      physicalBondInvalidFilterBoundsControl,
      physicalBond1991SharpKAbundanceReadout,
      physicalPressSchechter1974AbundanceReadout]

theorem bond_mean_abundance_calibration_and_low_mass_identity_are_independent :
    PhysicalBondQualifiedSimulationAndCalibrationAt
        physicalBond1991SharpKAbundanceReadout ∧
      ¬PhysicalBondQualifiedSimulationAndCalibrationAt
          physicalBondPerfectParticleIdentificationControl ∧
        ¬PhysicalBondQualifiedSimulationAndCalibrationAt
            physicalBondUniqueHaloCalibrationControl ∧
          ¬PhysicalBondQualifiedSimulationAndCalibrationAt
              physicalBondUniqueFilterSelectionControl ∧
            ¬PhysicalBondQualifiedSimulationAndCalibrationAt
                physicalBondGalaxyFormationControl := by
  refine ⟨
    physical_bond_mean_mass_function_fit_does_not_identify_halo_particles,
    ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalBondQualifiedSimulationAndCalibrationAt,
      physicalBondPerfectParticleIdentificationControl,
      physicalBondUniqueHaloCalibrationControl,
      physicalBondUniqueFilterSelectionControl,
      physicalBondGalaxyFormationControl,
      physicalBond1991SharpKAbundanceReadout,
      physicalPressSchechter1974AbundanceReadout]

theorem bond_one_barrier_abundance_does_not_supply_a_two_barrier_history :
    PhysicalBondTwoBarrierConditionalHistoryAt
        physicalBond1991SharpKAbundanceReadout ∧
      PhysicalBondSharpKFirstCrossingAbundanceAt
          physicalBondNoSecondBarrierControl ∧
        ¬PhysicalBondTwoBarrierConditionalHistoryAt
            physicalBondNoSecondBarrierControl ∧
          PhysicalBondSharpKFirstCrossingAbundanceAt
              physicalBondNoConditionalHistoryControl ∧
            ¬PhysicalBondTwoBarrierConditionalHistoryAt
                physicalBondNoConditionalHistoryControl := by
  refine ⟨physical_bond_conditional_merger_history_requires_a_second_barrier,
    ?_, ?_, ?_, ?_⟩
  · simpa [PhysicalBondSharpKFirstCrossingAbundanceAt,
      physicalBondNoSecondBarrierControl,
      physicalBond1991SharpKAbundanceReadout,
      physicalPressSchechter1974AbundanceReadout] using
      physical_bond_sharp_k_first_crossing_abundance_is_nonvacuous
  · norm_num [PhysicalBondTwoBarrierConditionalHistoryAt,
      physicalBondNoSecondBarrierControl,
      physicalBond1991SharpKAbundanceReadout,
      physicalPressSchechter1974AbundanceReadout]
  · simpa [PhysicalBondSharpKFirstCrossingAbundanceAt,
      physicalBondNoConditionalHistoryControl,
      physicalBond1991SharpKAbundanceReadout,
      physicalPressSchechter1974AbundanceReadout] using
      physical_bond_sharp_k_first_crossing_abundance_is_nonvacuous
  · norm_num [PhysicalBondTwoBarrierConditionalHistoryAt,
      physicalBondNoConditionalHistoryControl,
      physicalBond1991SharpKAbundanceReadout,
      physicalPressSchechter1974AbundanceReadout]

theorem press_schechter_and_bond_factor_two_mechanisms_are_physically_distinct :
    physicalPressSchechter1974AbundanceReadout.completedFractionValue =
        2 * physicalPressSchechter1974AbundanceReadout.rawTailFractionValue ∧
      physicalBond1991SharpKAbundanceReadout.completedFractionValue =
          2 * physicalBond1991SharpKAbundanceReadout.rawTailFractionValue ∧
        physicalPressSchechter1974AbundanceReadout.underdenseAccretionAssumed =
            true ∧
          physicalBond1991SharpKAbundanceReadout.underdenseAccretionAssumed =
              false ∧
            physicalPressSchechter1974AbundanceReadout.factorTwoDerivedByFirstPassage =
                false ∧
              physicalBond1991SharpKAbundanceReadout.factorTwoDerivedByFirstPassage =
                  true ∧
                physicalPressSchechter1974AbundanceReadout.priorCrossingFractionValue =
                    0 ∧
                  physicalBond1991SharpKAbundanceReadout.priorCrossingFractionValue =
                    physicalBond1991SharpKAbundanceReadout.rawTailFractionValue := by
  norm_num [physicalBond1991SharpKAbundanceReadout,
    physicalPressSchechter1974AbundanceReadout]

def physicalCollapseAbundanceScopePossibility :
    PossibilityStatusContext
      PhysicalCollapseAbundanceScopeClaim PhysicalCollapseAbundanceSource where
  consideredPossibleAt := fun claim source =>
    (source = .pressSchechter1974 ∧
      (claim = .rigorousPressSchechterBoundaryOverlapAccounting ∨
        claim = .pressSchechterFirstCrossingDerivation ∨
        claim = .infiniteParticleNonlinearBootstrapTheorem ∨
        claim = .universalHaloMassFunctionEstablished)) ∨
      (source = .bondColeEfstathiouKaiser1991 ∧
        (claim = .exactGeneralFilterFirstCrossingFormula ∨
          claim = .gaussianAndTopHatFilterHistoriesAreMarkov ∨
          claim = .meanMassFunctionFitIdentifiesIndividualHaloParticles ∨
          claim = .simulationUniquelySelectsThePhysicalFilter ∨
          claim = .filterScaleDerivesItsOwnHaloMassCalibration ∨
          claim = .oneBarrierAbundanceAloneDeterminesTwoBarrierMergerHistory ∨
          claim = .thresholdCountingDerivesGalaxyFormation ∨
          claim = .universalHaloMassFunctionEstablished))

def physicalCollapseAbundanceScopeEstablishment :
    EstablishmentStatusContext
      PhysicalCollapseAbundanceScopeClaim PhysicalCollapseAbundanceSource where
  establishedAt := fun claim _ =>
    claim = .sourceQualifiedCompletedMassSpectrum

theorem collapse_abundance_source_overclaims_remain_epistemically_open :
    physicalCollapseAbundanceScopePossibility.TentativeAt
        physicalCollapseAbundanceScopeEstablishment
          .rigorousPressSchechterBoundaryOverlapAccounting
            .pressSchechter1974 ∧
      physicalCollapseAbundanceScopePossibility.TentativeAt
          physicalCollapseAbundanceScopeEstablishment
            .pressSchechterFirstCrossingDerivation
              .pressSchechter1974 ∧
        physicalCollapseAbundanceScopePossibility.TentativeAt
            physicalCollapseAbundanceScopeEstablishment
              .infiniteParticleNonlinearBootstrapTheorem
                .pressSchechter1974 ∧
          physicalCollapseAbundanceScopePossibility.TentativeAt
              physicalCollapseAbundanceScopeEstablishment
                .exactGeneralFilterFirstCrossingFormula
                  .bondColeEfstathiouKaiser1991 ∧
            physicalCollapseAbundanceScopePossibility.TentativeAt
                physicalCollapseAbundanceScopeEstablishment
                  .meanMassFunctionFitIdentifiesIndividualHaloParticles
                    .bondColeEfstathiouKaiser1991 ∧
              physicalCollapseAbundanceScopePossibility.TentativeAt
                  physicalCollapseAbundanceScopeEstablishment
                    .simulationUniquelySelectsThePhysicalFilter
                      .bondColeEfstathiouKaiser1991 ∧
                physicalCollapseAbundanceScopePossibility.TentativeAt
                    physicalCollapseAbundanceScopeEstablishment
                      .filterScaleDerivesItsOwnHaloMassCalibration
                        .bondColeEfstathiouKaiser1991 ∧
                  physicalCollapseAbundanceScopePossibility.TentativeAt
                      physicalCollapseAbundanceScopeEstablishment
                        .oneBarrierAbundanceAloneDeterminesTwoBarrierMergerHistory
                          .bondColeEfstathiouKaiser1991 ∧
                    physicalCollapseAbundanceScopePossibility.TentativeAt
                        physicalCollapseAbundanceScopeEstablishment
                          .thresholdCountingDerivesGalaxyFormation
                            .bondColeEfstathiouKaiser1991 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalCollapseAbundanceScopePossibility,
    physicalCollapseAbundanceScopeEstablishment]

theorem
    collapse_abundance_sources_distinguish_gaussian_accretion_sharp_k_first_passage_filter_bounds_and_scope :
    physicalPressSchechter1974AbundanceReadout.source ≠
        physicalBond1991SharpKAbundanceReadout.source ∧
      physicalPressSchechter1974AbundanceReadout.derivation ≠
          physicalBond1991SharpKAbundanceReadout.derivation ∧
        PhysicalPressSchechterFiniteBootstrapEvidenceAt
            physicalPressSchechter1974AbundanceReadout ∧
          PhysicalBondEquationThreeNineMassFunctionAt
              physicalBond1991SharpKAbundanceReadout ∧
            PhysicalBondCorrelatedGeneralFilterAssessmentAt
                physicalBond1991SharpKAbundanceReadout ∧
              PhysicalBondQualifiedSimulationAndCalibrationAt
                  physicalBond1991SharpKAbundanceReadout ∧
                PhysicalBondTwoBarrierConditionalHistoryAt
                    physicalBond1991SharpKAbundanceReadout ∧
                  physicalPressSchechter1974AbundanceReadout.completedFractionValue =
                      2 * physicalPressSchechter1974AbundanceReadout.rawTailFractionValue ∧
                    physicalBond1991SharpKAbundanceReadout.completedFractionValue =
                        2 * physicalBond1991SharpKAbundanceReadout.rawTailFractionValue ∧
                      ¬PhysicalPressSchechterGaussianAccretionAbundanceAt
                          physicalPressSchechterRigorousBoundaryControl ∧
                        ¬PhysicalBondCorrelatedGeneralFilterAssessmentAt
                            physicalBondExactGeneralFilterControl ∧
                          ¬PhysicalBondQualifiedSimulationAndCalibrationAt
                              physicalBondPerfectParticleIdentificationControl ∧
                            ¬PhysicalBondTwoBarrierConditionalHistoryAt
                                physicalBondNoSecondBarrierControl := by
  refine ⟨by simp [physicalPressSchechter1974AbundanceReadout,
      physicalBond1991SharpKAbundanceReadout],
    by simp [physicalPressSchechter1974AbundanceReadout,
      physicalBond1991SharpKAbundanceReadout],
    physical_press_schechter_two_thousand_body_experiments_remain_finite,
    physical_bond_sharp_k_mass_function_retains_equation_three_nine,
    physical_bond_general_filters_retain_correlations_bounds_and_numerics,
    physical_bond_mean_mass_function_fit_does_not_identify_halo_particles,
    physical_bond_conditional_merger_history_requires_a_second_barrier,
    press_schechter_and_bond_factor_two_mechanisms_are_physically_distinct.1,
    press_schechter_and_bond_factor_two_mechanisms_are_physically_distinct.2.1,
    press_schechter_gaussian_tail_accretion_and_unproved_scope_are_independent.2.2.2.2.1,
    bond_correlated_general_filters_do_not_inherit_sharp_k_exactness.2.2.2.1,
    bond_mean_abundance_calibration_and_low_mass_identity_are_independent.2.1,
    bond_one_barrier_abundance_does_not_supply_a_two_barrier_history.2.2.1⟩

end Countermodels

end ThresholdedCollapseAbundanceContext

/-!
An exact individual-collapse criterion is not a population distribution, a
Gaussian tail, a missing-mass correction, or a normalized abundance. Their
optional composition preserves each of those independent physical inputs.
-/

/--
The cosmological collapse and statistical abundance calculations can use
different physical carrier types. Their joining argument explicitly retains
the distribution, threshold event, raw population fraction, and independent
mass-accounting correction.
-/
structure CollapseCriterionAbundanceHandoff
    (Background : Type uCollapseBackground)
    (Perturbation : Type uCollapsePerturbation)
    (CollapseRegime : Type uCollapseRegime)
    (Field : Type uField)
    (Population : Type uPopulation)
    (Spectrum : Type uSpectrum) where
  collapseModel :
    CosmologicalPerturbationCollapseModel
      Background Perturbation CollapseRegime
  abundanceModel : ThresholdedCollapseAbundanceModel Field Population Spectrum
  backgroundSupportsPopulationAt : Background -> Population -> Prop
  perturbationMatchesCountedFieldAt : Perturbation -> Field -> Prop
  collapseRegimeSupportsCountingAt :
    CollapseRegime -> Population -> abundanceModel.Regime -> Prop
  statisticalDistributionSupportsPopulationAt :
    Field -> Population -> abundanceModel.Regime -> Spectrum -> Prop
  thresholdEventUsesCollapseCriterionAt :
    Perturbation -> Background -> CollapseRegime ->
      Field -> Population -> abundanceModel.Regime -> Prop
  rawTailUsesStatisticalDistributionAt :
    abundanceModel.Fraction -> Field -> Population ->
      abundanceModel.Regime -> Spectrum -> Prop
  independentMissingMassCorrectionAt :
    abundanceModel.Fraction -> abundanceModel.Fraction ->
      Field -> Population -> abundanceModel.Regime -> Spectrum -> Prop

namespace CollapseCriterionAbundanceHandoff

variable
  {Background : Type uCollapseBackground}
  {Perturbation : Type uCollapsePerturbation}
  {CollapseRegime : Type uCollapseRegime}
  {Field : Type uField}
  {Population : Type uPopulation}
  {Spectrum : Type uSpectrum}

/--
Actual criterion satisfaction and recollapse precede the independent
statistical distribution, selected threshold event, raw tail, and
missing-mass correction. None of these steps is replaced by a name alone.
-/
def SelectedCollapseCriterionAbundanceCompatibilityAt
    (handoff :
      CollapseCriterionAbundanceHandoff
        Background Perturbation CollapseRegime Field Population Spectrum) :
    Prop :=
  handoff.collapseModel.collapseCriterionAt
      handoff.collapseModel.perturbation handoff.collapseModel.background
        handoff.collapseModel.regime /\
    handoff.collapseModel.gravitationallyCollapsesAt
        handoff.collapseModel.perturbation handoff.collapseModel.background
          handoff.collapseModel.regime /\
      handoff.backgroundSupportsPopulationAt
          handoff.collapseModel.background handoff.abundanceModel.population /\
        handoff.perturbationMatchesCountedFieldAt
            handoff.collapseModel.perturbation handoff.abundanceModel.field /\
          handoff.collapseRegimeSupportsCountingAt
              handoff.collapseModel.regime handoff.abundanceModel.population
                handoff.abundanceModel.regime /\
            handoff.statisticalDistributionSupportsPopulationAt
                handoff.abundanceModel.field handoff.abundanceModel.population
                  handoff.abundanceModel.regime
                    handoff.abundanceModel.spectrum /\
              handoff.thresholdEventUsesCollapseCriterionAt
                  handoff.collapseModel.perturbation
                    handoff.collapseModel.background handoff.collapseModel.regime
                      handoff.abundanceModel.field
                        handoff.abundanceModel.population
                          handoff.abundanceModel.regime /\
                handoff.rawTailUsesStatisticalDistributionAt
                    handoff.abundanceModel.rawFraction
                      handoff.abundanceModel.field
                        handoff.abundanceModel.population
                          handoff.abundanceModel.regime
                            handoff.abundanceModel.spectrum /\
                  handoff.independentMissingMassCorrectionAt
                    handoff.abundanceModel.rawFraction
                      handoff.abundanceModel.completedFraction
                        handoff.abundanceModel.field
                          handoff.abundanceModel.population
                            handoff.abundanceModel.regime
                              handoff.abundanceModel.spectrum

/-- Both genuine physical endpoints coexist with the distribution handoff. -/
def NonvacuousCollapseGroundedThresholdAbundanceAt
    (handoff :
      CollapseCriterionAbundanceHandoff
        Background Perturbation CollapseRegime Field Population Spectrum) :
    Prop :=
  handoff.collapseModel.NonvacuousExactCollapseCriterionAt /\
    handoff.abundanceModel.NonvacuousThresholdedCollapseAbundanceAt /\
      handoff.SelectedCollapseCriterionAbundanceCompatibilityAt

/--
The collapse argument, abundance calculation, and argument connecting a
satisfied perturbation threshold to the selected distribution remain three
separately realized source derivations.
-/
def SourceSensitiveCollapseCriterionAbundanceHandoffAt
    (handoff :
      CollapseCriterionAbundanceHandoff
        Background Perturbation CollapseRegime Field Population Spectrum)
    (collapseContext :
      CosmologicalPerturbationCollapseContext
        Background Perturbation CollapseRegime)
    (abundanceContext :
      ThresholdedCollapseAbundanceContext Field Population Spectrum)
    {CollapseDerivation AbundanceDerivation HandoffDerivation : Type uDerivation}
    (collapseSourceDerivation : CollapseDerivation)
    (collapseDerivationObtains : CollapseDerivation -> Prop)
    (abundanceSourceDerivation : AbundanceDerivation)
    (abundanceDerivationObtains : AbundanceDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  collapseContext.SelectedCosmologicalPerturbationCollapseSemanticsAt
      handoff.collapseModel /\
    abundanceContext.SelectedThresholdedCollapseAbundanceSemanticsAt
        handoff.abundanceModel /\
      handoff.SelectedCollapseCriterionAbundanceCompatibilityAt /\
        collapseContext.SourceStructuralCollapseExplanationAt
            handoff.collapseModel collapseSourceDerivation
              collapseDerivationObtains /\
          (abundanceContext
              |>.DirectSourceStructuralThresholdedCollapseAbundanceExplanationAt
                handoff.abundanceModel abundanceSourceDerivation
                  abundanceDerivationObtains) /\
            handoffDerivationObtains handoffSourceDerivation

/-- The exact criterion, normalized spectrum, and all sources coexist. -/
def SourceSensitiveCollapseGroundedThresholdAbundanceAt
    (handoff :
      CollapseCriterionAbundanceHandoff
        Background Perturbation CollapseRegime Field Population Spectrum)
    (collapseContext :
      CosmologicalPerturbationCollapseContext
        Background Perturbation CollapseRegime)
    (abundanceContext :
      ThresholdedCollapseAbundanceContext Field Population Spectrum)
    {CollapseDerivation AbundanceDerivation HandoffDerivation : Type uDerivation}
    (collapseSourceDerivation : CollapseDerivation)
    (collapseDerivationObtains : CollapseDerivation -> Prop)
    (abundanceSourceDerivation : AbundanceDerivation)
    (abundanceDerivationObtains : AbundanceDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  handoff.NonvacuousCollapseGroundedThresholdAbundanceAt /\
    handoff.SourceSensitiveCollapseCriterionAbundanceHandoffAt
      collapseContext abundanceContext
        collapseSourceDerivation collapseDerivationObtains
          abundanceSourceDerivation abundanceDerivationObtains
            handoffSourceDerivation handoffDerivationObtains

/-- The exact collapse criterion does not itself supply statistical mass. -/
theorem collapse_abundance_handoff_and_calculations_realize_nonvacuous_composition
    (handoff :
      CollapseCriterionAbundanceHandoff
        Background Perturbation CollapseRegime Field Population Spectrum)
    (collapse : handoff.collapseModel.NonvacuousExactCollapseCriterionAt)
    (abundance : handoff.abundanceModel.NonvacuousThresholdedCollapseAbundanceAt)
    (compatibility : handoff.SelectedCollapseCriterionAbundanceCompatibilityAt) :
    handoff.NonvacuousCollapseGroundedThresholdAbundanceAt :=
  ⟨collapse, abundance, compatibility⟩

/-- The population route retains actual collapse and separate mass accounting. -/
theorem composed_abundance_retains_collapse_distribution_and_missing_mass
    (handoff :
      CollapseCriterionAbundanceHandoff
        Background Perturbation CollapseRegime Field Population Spectrum)
    (composed : handoff.NonvacuousCollapseGroundedThresholdAbundanceAt) :
    handoff.collapseModel.gravitationallyCollapsesAt
        handoff.collapseModel.perturbation handoff.collapseModel.background
          handoff.collapseModel.regime /\
      handoff.statisticalDistributionSupportsPopulationAt
          handoff.abundanceModel.field handoff.abundanceModel.population
            handoff.abundanceModel.regime handoff.abundanceModel.spectrum /\
        handoff.abundanceModel.missingMassAccountedFor
            handoff.abundanceModel.field handoff.abundanceModel.population
              handoff.abundanceModel.rawFraction
                handoff.abundanceModel.completedFraction
                  handoff.abundanceModel.regime
                    handoff.abundanceModel.spectrum /\
          handoff.independentMissingMassCorrectionAt
            handoff.abundanceModel.rawFraction
              handoff.abundanceModel.completedFraction
                handoff.abundanceModel.field
                  handoff.abundanceModel.population
                    handoff.abundanceModel.regime
                      handoff.abundanceModel.spectrum :=
  ⟨composed.2.2.2.1,
    composed.2.2.2.2.2.2.2.1,
    composed.2.1.2.2.1,
    composed.2.2.2.2.2.2.2.2.2.2⟩

/-- Child explanations still require the independent distribution argument. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_collapse_abundance_handoff
    (handoff :
      CollapseCriterionAbundanceHandoff
        Background Perturbation CollapseRegime Field Population Spectrum)
    (collapseContext :
      CosmologicalPerturbationCollapseContext
        Background Perturbation CollapseRegime)
    (abundanceContext :
      ThresholdedCollapseAbundanceContext Field Population Spectrum)
    {CollapseDerivation AbundanceDerivation HandoffDerivation : Type uDerivation}
    (collapseSourceDerivation : CollapseDerivation)
    (collapseDerivationObtains : CollapseDerivation -> Prop)
    (abundanceSourceDerivation : AbundanceDerivation)
    (abundanceDerivationObtains : AbundanceDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (collapseSelected :
      collapseContext.SelectedCosmologicalPerturbationCollapseSemanticsAt
        handoff.collapseModel)
    (abundanceSelected :
      abundanceContext.SelectedThresholdedCollapseAbundanceSemanticsAt
        handoff.abundanceModel)
    (compatibility : handoff.SelectedCollapseCriterionAbundanceCompatibilityAt)
    (collapseExplanation :
      collapseContext.SourceStructuralCollapseExplanationAt
        handoff.collapseModel collapseSourceDerivation
          collapseDerivationObtains)
    (abundanceExplanation :
      abundanceContext
        |>.DirectSourceStructuralThresholdedCollapseAbundanceExplanationAt
          handoff.abundanceModel abundanceSourceDerivation
            abundanceDerivationObtains)
    (handoffSourceRealized : handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveCollapseCriterionAbundanceHandoffAt
      collapseContext abundanceContext
        collapseSourceDerivation collapseDerivationObtains
          abundanceSourceDerivation abundanceDerivationObtains
            handoffSourceDerivation handoffDerivationObtains :=
  ⟨collapseSelected, abundanceSelected, compatibility, collapseExplanation,
    abundanceExplanation, handoffSourceRealized⟩

/-- The joined explanations preserve the exact spherical-collapse source. -/
theorem source_sensitive_collapse_abundance_handoff_exposes_collapse_derivation
    (handoff :
      CollapseCriterionAbundanceHandoff
        Background Perturbation CollapseRegime Field Population Spectrum)
    (collapseContext :
      CosmologicalPerturbationCollapseContext
        Background Perturbation CollapseRegime)
    (abundanceContext :
      ThresholdedCollapseAbundanceContext Field Population Spectrum)
    {CollapseDerivation AbundanceDerivation HandoffDerivation : Type uDerivation}
    {collapseSourceDerivation : CollapseDerivation}
    {collapseDerivationObtains : CollapseDerivation -> Prop}
    {abundanceSourceDerivation : AbundanceDerivation}
    {abundanceDerivationObtains : AbundanceDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveCollapseCriterionAbundanceHandoffAt
        collapseContext abundanceContext
          collapseSourceDerivation collapseDerivationObtains
            abundanceSourceDerivation abundanceDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    collapseDerivationObtains collapseSourceDerivation :=
  collapseContext
    |>.source_structural_collapse_explanation_exposes_derivation
      sourceSensitive.2.2.2.1

/-- The joined explanations preserve the separate population-counting source. -/
theorem source_sensitive_collapse_abundance_handoff_exposes_abundance_derivation
    (handoff :
      CollapseCriterionAbundanceHandoff
        Background Perturbation CollapseRegime Field Population Spectrum)
    (collapseContext :
      CosmologicalPerturbationCollapseContext
        Background Perturbation CollapseRegime)
    (abundanceContext :
      ThresholdedCollapseAbundanceContext Field Population Spectrum)
    {CollapseDerivation AbundanceDerivation HandoffDerivation : Type uDerivation}
    {collapseSourceDerivation : CollapseDerivation}
    {collapseDerivationObtains : CollapseDerivation -> Prop}
    {abundanceSourceDerivation : AbundanceDerivation}
    {abundanceDerivationObtains : AbundanceDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveCollapseCriterionAbundanceHandoffAt
        collapseContext abundanceContext
          collapseSourceDerivation collapseDerivationObtains
            abundanceSourceDerivation abundanceDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    abundanceDerivationObtains abundanceSourceDerivation :=
  abundanceContext
    |>.source_structural_thresholded_collapse_abundance_explanation_exposes_derivation
      handoff.abundanceModel sourceSensitive.2.2.2.2.1

/-- Neither child derivation manufactures its statistical joining argument. -/
theorem source_sensitive_collapse_abundance_handoff_exposes_handoff_derivation
    (handoff :
      CollapseCriterionAbundanceHandoff
        Background Perturbation CollapseRegime Field Population Spectrum)
    (collapseContext :
      CosmologicalPerturbationCollapseContext
        Background Perturbation CollapseRegime)
    (abundanceContext :
      ThresholdedCollapseAbundanceContext Field Population Spectrum)
    {CollapseDerivation AbundanceDerivation HandoffDerivation : Type uDerivation}
    {collapseSourceDerivation : CollapseDerivation}
    {collapseDerivationObtains : CollapseDerivation -> Prop}
    {abundanceSourceDerivation : AbundanceDerivation}
    {abundanceDerivationObtains : AbundanceDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveCollapseCriterionAbundanceHandoffAt
        collapseContext abundanceContext
          collapseSourceDerivation collapseDerivationObtains
            abundanceSourceDerivation abundanceDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoffDerivationObtains handoffSourceDerivation :=
  sourceSensitive.2.2.2.2.2

namespace Countermodels

open CosmologicalPerturbationCollapseContext.Countermodels
open ThresholdedCollapseAbundanceContext.Countermodels

/-- Press-Schechter's spherical aggregate and Gaussian population are distinct. -/
def physicalPressSchechterCollapseAbundanceHandoff :
    CollapseCriterionAbundanceHandoff
      PhysicalCosmicCollapseBackground PhysicalCosmicPerturbation
        PhysicalCosmicCollapseRegime PhysicalCollapseField
          PhysicalCollapsedPopulation PhysicalCollapseMassSpectrum where
  collapseModel := pressSchechterSphericalCollapseControlModel
  abundanceModel := physicalPressSchechterAbundanceModel
  backgroundSupportsPopulationAt
    | .pressSchechterFriedmannGas, .selfSimilarCondensates => True
    | _, _ => False
  perturbationMatchesCountedFieldAt
    | .sphericalCondensingAggregate, .gaussianDensityField => True
    | _, _ => False
  collapseRegimeSupportsCountingAt
    | .selfSimilarSphericalRecollapse, .selfSimilarCondensates,
        .maximumVarianceGaussianCounting => True
    | _, _, _ => False
  statisticalDistributionSupportsPopulationAt
    | .gaussianDensityField, .selfSimilarCondensates,
        .maximumVarianceGaussianCounting,
          .selfSimilarCondensationSpectrum => True
    | _, _, _, _ => False
  thresholdEventUsesCollapseCriterionAt
    | .sphericalCondensingAggregate, .pressSchechterFriedmannGas,
        .selfSimilarSphericalRecollapse, .gaussianDensityField,
          .selfSimilarCondensates, .maximumVarianceGaussianCounting => True
    | _, _, _, _, _, _ => False
  rawTailUsesStatisticalDistributionAt
    | .gaussianUpperTailFraction, .gaussianDensityField,
        .selfSimilarCondensates, .maximumVarianceGaussianCounting,
          .selfSimilarCondensationSpectrum => True
    | _, _, _, _, _ => False
  independentMissingMassCorrectionAt
    | .gaussianUpperTailFraction, .missingMassCompletedFraction,
        .gaussianDensityField, .selfSimilarCondensates,
          .maximumVarianceGaussianCounting,
            .selfSimilarCondensationSpectrum => True
    | _, _, _, _, _, _ => False

/-- A satisfied spherical threshold joins an independently corrected tail. -/
theorem physical_press_schechter_collapse_grounded_abundance_is_nonvacuous :
    physicalPressSchechterCollapseAbundanceHandoff
      |>.NonvacuousCollapseGroundedThresholdAbundanceAt := by
  obtain ⟨_background, _perturbation, _regime, _subcritical,
      _noSubcriticalCollapse, _criterion, _noDynamicalCollapse,
      _noExactCriterion, _weinberg, pressCollapse⟩ :=
    cosmological_collapse_distinguishes_backgrounds_perturbations_thresholds_and_spherical_controls
  obtain ⟨_field, _population, _fractions, _spectrum, _raw,
      _noMassAccounting, _accounted, _noSpectrum, _noCompleteSpectrum,
      pressAbundance, _bond⟩ :=
    collapse_abundance_distinguishes_fields_fractions_accounting_spectra_and_first_crossing_controls
  refine
    ⟨pressSchechterSphericalCollapseControlContext
        |>.established_criterion_exhibits_nonvacuous_exact_collapse_criterion
          pressCollapse,
      pressAbundance.2, ?_⟩
  simp [SelectedCollapseCriterionAbundanceCompatibilityAt,
    physicalPressSchechterCollapseAbundanceHandoff,
    pressSchechterSphericalCollapseControlModel,
    pressSchechterSphericalCollapseControlContext,
    physicalWeinbergCollapseContext, physicalPressSchechterAbundanceModel,
    physicalPressSchechterAbundanceContext,
    CosmologicalPerturbationCollapseContext.calculationModel,
    ThresholdedCollapseAbundanceContext.selectedModel,
    ThresholdedCollapseAbundanceContext.calculationModelAt]

def pressSchechterSubcriticalCollapseHandoff :=
  { physicalPressSchechterCollapseAbundanceHandoff with
      collapseModel := physicalSubcriticalExactCriterionModel }

def pressSchechterWrongCountedFieldHandoff :=
  { physicalPressSchechterCollapseAbundanceHandoff with
      perturbationMatchesCountedFieldAt := fun _ field =>
        field = PhysicalCollapseField.sharpKExcursionTrajectory }

def pressSchechterMissingDistributionHandoff :=
  { physicalPressSchechterCollapseAbundanceHandoff with
      statisticalDistributionSupportsPopulationAt := fun _ _ _ _ => False }

def pressSchechterErasedMassCorrectionHandoff :=
  { physicalPressSchechterCollapseAbundanceHandoff with
      independentMissingMassCorrectionAt := fun raw completed _ _ _ _ =>
        raw = completed }

/-- An exact but unsatisfied criterion does not trigger population collapse. -/
theorem exact_subcritical_criterion_and_abundance_do_not_supply_satisfied_collapse :
    (pressSchechterSubcriticalCollapseHandoff.collapseModel
        |>.NonvacuousExactCollapseCriterionAt) /\
      (pressSchechterSubcriticalCollapseHandoff.abundanceModel
          |>.NonvacuousThresholdedCollapseAbundanceAt) /\
        ¬(pressSchechterSubcriticalCollapseHandoff
            |>.SelectedCollapseCriterionAbundanceCompatibilityAt) := by
  obtain ⟨_background, _perturbation, _regime, subcritical,
      _noSubcriticalCollapse, _criterion, _noDynamicalCollapse,
      _noExactCriterion, _weinberg, _press⟩ :=
    cosmological_collapse_distinguishes_backgrounds_perturbations_thresholds_and_spherical_controls
  have completed :=
    physical_press_schechter_collapse_grounded_abundance_is_nonvacuous
  refine
    ⟨physicalSubcriticalExactCriterionContext
        |>.established_criterion_exhibits_nonvacuous_exact_collapse_criterion
          subcritical,
      completed.2.1, ?_⟩
  intro compatibility
  have criterion := compatibility.1
  simp [pressSchechterSubcriticalCollapseHandoff,
    physicalSubcriticalExactCriterionModel,
    physicalSubcriticalExactCriterionContext,
    physicalWeinbergCollapseContext,
    CosmologicalPerturbationCollapseContext.calculationModel] at criterion

/-- A spherical overdensity does not become a sharp-k excursion trajectory. -/
theorem collapse_and_abundance_do_not_supply_wrong_population_field :
    (pressSchechterWrongCountedFieldHandoff.collapseModel
        |>.NonvacuousExactCollapseCriterionAt) /\
      (pressSchechterWrongCountedFieldHandoff.abundanceModel
          |>.NonvacuousThresholdedCollapseAbundanceAt) /\
        ¬(pressSchechterWrongCountedFieldHandoff
            |>.SelectedCollapseCriterionAbundanceCompatibilityAt) := by
  have completed :=
    physical_press_schechter_collapse_grounded_abundance_is_nonvacuous
  refine ⟨completed.1, completed.2.1, ?_⟩
  intro compatibility
  have field := compatibility.2.2.2.1
  simp [pressSchechterWrongCountedFieldHandoff,
    physicalPressSchechterCollapseAbundanceHandoff,
    physicalPressSchechterAbundanceModel,
    physicalPressSchechterAbundanceContext,
    ThresholdedCollapseAbundanceContext.selectedModel,
    ThresholdedCollapseAbundanceContext.calculationModelAt] at field

/-- Criterion satisfaction and normalized abundance do not create a measure. -/
theorem collapse_and_abundance_do_not_supply_missing_population_distribution :
    (pressSchechterMissingDistributionHandoff.collapseModel
        |>.NonvacuousExactCollapseCriterionAt) /\
      (pressSchechterMissingDistributionHandoff.abundanceModel
          |>.NonvacuousThresholdedCollapseAbundanceAt) /\
        ¬(pressSchechterMissingDistributionHandoff
            |>.SelectedCollapseCriterionAbundanceCompatibilityAt) := by
  have completed :=
    physical_press_schechter_collapse_grounded_abundance_is_nonvacuous
  refine ⟨completed.1, completed.2.1, ?_⟩
  intro compatibility
  exact compatibility.2.2.2.2.2.1

/-- The Gaussian upper tail is not the independently completed mass fraction. -/
theorem gaussian_tail_does_not_supply_erased_missing_mass_correction :
    (pressSchechterErasedMassCorrectionHandoff.collapseModel
        |>.NonvacuousExactCollapseCriterionAt) /\
      (pressSchechterErasedMassCorrectionHandoff.abundanceModel
          |>.NonvacuousThresholdedCollapseAbundanceAt) /\
        ¬(pressSchechterErasedMassCorrectionHandoff
            |>.SelectedCollapseCriterionAbundanceCompatibilityAt) := by
  have completed :=
    physical_press_schechter_collapse_grounded_abundance_is_nonvacuous
  refine ⟨completed.1, completed.2.1, ?_⟩
  intro compatibility
  have correction := compatibility.2.2.2.2.2.2.2.2
  simp [pressSchechterErasedMassCorrectionHandoff,
    physicalPressSchechterCollapseAbundanceHandoff,
    physicalPressSchechterAbundanceModel,
    physicalPressSchechterAbundanceContext,
    ThresholdedCollapseAbundanceContext.selectedModel,
    ThresholdedCollapseAbundanceContext.calculationModelAt] at correction

def availableCollapseAbundanceChildDerivationObtains : Unit -> Prop :=
  fun _ => True

inductive MissingCollapseAbundanceHandoffDerivation where
  | absent

def missingCollapseAbundanceHandoffDerivationObtains :
    MissingCollapseAbundanceHandoffDerivation -> Prop :=
  fun _ => False

/--
Actual spherical collapse, a completed Gaussian abundance, their compatible
distribution, and both source explanations do not establish a separate
paper-local threshold-to-population derivation.
-/
theorem
    completed_collapse_abundance_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    (physicalPressSchechterCollapseAbundanceHandoff
        |>.NonvacuousCollapseGroundedThresholdAbundanceAt) /\
      (pressSchechterSphericalCollapseControlContext
        |>.SourceStructuralCollapseExplanationAt
          pressSchechterSphericalCollapseControlModel ()
            availableCollapseAbundanceChildDerivationObtains) /\
        (physicalPressSchechterAbundanceContext
          |>.DirectSourceStructuralThresholdedCollapseAbundanceExplanationAt
            physicalPressSchechterAbundanceModel ()
              availableCollapseAbundanceChildDerivationObtains) /\
          ¬(physicalPressSchechterCollapseAbundanceHandoff
            |>.SourceSensitiveCollapseGroundedThresholdAbundanceAt
              pressSchechterSphericalCollapseControlContext
                physicalPressSchechterAbundanceContext
                  () availableCollapseAbundanceChildDerivationObtains
                    () availableCollapseAbundanceChildDerivationObtains
                      .absent missingCollapseAbundanceHandoffDerivationObtains) := by
  obtain ⟨_background, _perturbation, _regime, _subcritical,
      _noSubcriticalCollapse, _criterion, _noDynamicalCollapse,
      _noExactCriterion, _weinberg, collapseEstablished⟩ :=
    cosmological_collapse_distinguishes_backgrounds_perturbations_thresholds_and_spherical_controls
  have completed :=
    physical_press_schechter_collapse_grounded_abundance_is_nonvacuous
  have abundanceEstablished :
      physicalPressSchechterAbundanceContext
        |>.EstablishedThresholdedCollapseAbundanceAt
          physicalPressSchechterAbundanceModel :=
    ⟨rfl, completed.2.1⟩
  have collapseExplanation :=
    pressSchechterSphericalCollapseControlContext
      |>.source_derivation_applicable_route_and_satisfaction_realize_source_structural_collapse_explanation
        () availableCollapseAbundanceChildDerivationObtains trivial
          (pressSchechterSphericalCollapseControlContext
            |>.established_criterion_exposes_complete_route collapseEstablished)
          completed.2.2.1
  have abundanceExplanation :=
    physicalPressSchechterAbundanceContext
      |>.source_derivation_and_applicable_route_realize_source_structural_thresholded_collapse_abundance_explanation
        physicalPressSchechterAbundanceModel ()
          availableCollapseAbundanceChildDerivationObtains trivial
            (physicalPressSchechterAbundanceContext
              |>.established_abundance_exposes_complete_route
                abundanceEstablished)
  refine ⟨completed, collapseExplanation, abundanceExplanation, ?_⟩
  intro sourceSensitive
  exact sourceSensitive.2.2.2.2.2.2

/--
The original Gaussian, independent underdense-accretion, and finite counting
routes remain distinct from unsatisfied criteria, absent distributions,
sharp-k substitutions, erased factor-two corrections, and missing sources.
-/
theorem
    collapse_abundance_handoffs_distinguish_spherical_thresholds_gaussian_populations_and_independent_accretion :
    (physicalPressSchechterCollapseAbundanceHandoff
        |>.NonvacuousCollapseGroundedThresholdAbundanceAt) /\
      PhysicalPressSchechterMaximumVarianceCountingAt
          physicalPressSchechter1974CondensationReadout /\
        PhysicalPressSchechterGaussianAccretionAbundanceAt
            physicalPressSchechter1974AbundanceReadout /\
          ¬(pressSchechterSubcriticalCollapseHandoff
              |>.SelectedCollapseCriterionAbundanceCompatibilityAt) /\
            ¬(pressSchechterWrongCountedFieldHandoff
                |>.SelectedCollapseCriterionAbundanceCompatibilityAt) /\
              ¬(pressSchechterMissingDistributionHandoff
                  |>.SelectedCollapseCriterionAbundanceCompatibilityAt) /\
                ¬(pressSchechterErasedMassCorrectionHandoff
                    |>.SelectedCollapseCriterionAbundanceCompatibilityAt) /\
                  ¬(physicalPressSchechterCollapseAbundanceHandoff
                      |>.SourceSensitiveCollapseGroundedThresholdAbundanceAt
                        pressSchechterSphericalCollapseControlContext
                          physicalPressSchechterAbundanceContext
                            () availableCollapseAbundanceChildDerivationObtains
                              () availableCollapseAbundanceChildDerivationObtains
                                .absent
                                  missingCollapseAbundanceHandoffDerivationObtains) :=
  ⟨physical_press_schechter_collapse_grounded_abundance_is_nonvacuous,
    physical_press_schechter_maximum_variance_gaussian_counting_is_nonvacuous.1,
    physical_press_schechter_gaussian_tail_and_accretion_abundance_are_nonvacuous,
    exact_subcritical_criterion_and_abundance_do_not_supply_satisfied_collapse.2.2,
    collapse_and_abundance_do_not_supply_wrong_population_field.2.2,
    collapse_and_abundance_do_not_supply_missing_population_distribution.2.2,
    gaussian_tail_does_not_supply_erased_missing_mass_correction.2.2,
    completed_collapse_abundance_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition.2.2.2⟩

end Countermodels

end CollapseCriterionAbundanceHandoff

end PhysicsLogic.Framework
