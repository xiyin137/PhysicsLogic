import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly
import Mathlib.Tactic

/-!
# Broken-Symmetry Spectrum

This component adds an explicit spectrum scope to the foundation's
spontaneous-breaking and Goldstone-mode vocabulary. Its established result is
output-led: an exactly selected model must directly exhibit both the broken
phase and a gapless mode in the particular spectrum under discussion. A paper
may use a Goldstone bridge to derive that output, but the bridge is not the
shared result itself.

What happens after coupling to another sector is represented separately by
`BrokenSymmetryModeConversion`; it is not folded into this spectral result.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly

universe
  uSymmetry uState uPhase uMode uSpectrum uTheory uWorld uDerivation

/--
The selected spectral calculation is proof-free data. It retains both its
physical indices and the exact proposition-valued relations used to state
spontaneous breaking, gaplessness, and spectral membership.
-/
structure BrokenSymmetrySpectrumCalculationModel
    (Symmetry : Type uSymmetry)
    (State : Type uState)
    (Phase : Type uPhase)
    (Mode : Type uMode)
    (Spectrum : Type uSpectrum) where
  symmetry : Symmetry
  phase : Phase
  spectrum : Spectrum
  continuousSymmetry : Symmetry → Prop
  exactLawSymmetry : Symmetry → Prop
  stateInPhase : State → Phase → Prop
  symmetryActs : Symmetry → State → State → Prop
  gaplessMode : Symmetry → Phase → Mode → Prop
  modeInSpectrum : Mode → Spectrum → Prop

/--
Proof-free ordinary broken-phase structure used in the shared Goldstone
explanation. The gapless-mode and spectral-membership relations are excluded
because they belong to the explained phenomenon rather than the constraining
structure. Paper-local provenance is also excluded from this ordinary
physical constraint.
-/
structure BrokenPhaseSpectrumConstraint
    (Symmetry : Type uSymmetry)
    (State : Type uState)
    (Phase : Type uPhase)
    (Spectrum : Type uSpectrum) where
  symmetry : Symmetry
  phase : Phase
  spectrum : Spectrum
  continuousSymmetry : Symmetry → Prop
  exactLawSymmetry : Symmetry → Prop
  stateInPhase : State → Phase → Prop
  symmetryActs : Symmetry → State → State → Prop

/--
Source-sensitive refinement of the ordinary broken-phase constraint. It adds
one typed paper-local derivation and a proposition-valued realization relation
without making provenance part of ordinary physical explanation.
-/
structure BrokenPhaseSpectrumSourceConstraint
    (Symmetry : Type uSymmetry)
    (State : Type uState)
    (Phase : Type uPhase)
    (Spectrum : Type uSpectrum)
    (Derivation : Type uDerivation) where
  brokenPhaseConstraint :
    BrokenPhaseSpectrumConstraint Symmetry State Phase Spectrum
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The spectrum-scoped gapless-mode phenomenon explained by the selected broken
phase. This record retains the relations needed to distinguish gaplessness
from mere membership in a named spectrum.
-/
structure ScopedGaplessModePhenomenon
    (Symmetry : Type uSymmetry)
    (Phase : Type uPhase)
    (Mode : Type uMode)
    (Spectrum : Type uSpectrum) where
  symmetry : Symmetry
  phase : Phase
  spectrum : Spectrum
  gaplessMode : Symmetry → Phase → Mode → Prop
  modeInSpectrum : Mode → Spectrum → Prop

/-- The theory using the spectral calculation is distinct from it. -/
structure BrokenSymmetrySpectrumTheory
    (Theory : Type uTheory)
    (Symmetry : Type uSymmetry)
    (State : Type uState)
    (Phase : Type uPhase)
    (Mode : Type uMode)
    (Spectrum : Type uSpectrum) where
  theory : Theory
  calculation :
    BrokenSymmetrySpectrumCalculationModel
      Symmetry State Phase Mode Spectrum

/-- The represented physical system is distinct from model and theory. -/
structure BrokenSymmetrySpectrumWorld
    (World : Type uWorld)
    (Symmetry : Type uSymmetry)
    (State : Type uState)
    (Phase : Type uPhase)
    (Mode : Type uMode)
    (Spectrum : Type uSpectrum) where
  world : World
  calculation :
    BrokenSymmetrySpectrumCalculationModel
      Symmetry State Phase Mode Spectrum

/--
Only the shared broken-phase spectral claims transfer. Mode conversion,
finite-frequency generation, gauge-field dynamics, and gap calculations are
not constructors.
-/
inductive BrokenSymmetrySpectrumClaim where
  | selectedSpectrumData
  | spontaneousBreaking
  | spectralBridge
  | routeApplicable
  | scopedGaplessMode
  | establishedGoldstoneSpectrum

/--
Paper-local meanings for the selected spectral calculation, its containing
theory, and the physical system or spectrum it represents.
-/
structure BrokenSymmetrySpectrumInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Symmetry : Type uSymmetry)
    (State : Type uState)
    (Phase : Type uPhase)
    (Mode : Type uMode)
    (Spectrum : Type uSpectrum) where
  theoryUsesBrokenSymmetrySpectrumModel :
    Theory →
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum →
      Prop
  brokenSymmetrySpectrumModelRepresentsWorld :
    BrokenSymmetrySpectrumCalculationModel
      Symmetry State Phase Mode Spectrum →
      World → Prop
  theoryClaim :
    Theory →
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum →
      BrokenSymmetrySpectrumClaim → Prop
  physicalClaim :
    World →
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum →
      BrokenSymmetrySpectrumClaim → Prop

def brokenSymmetrySpectrumTheoryAt
    {Theory : Type uTheory}
    {Symmetry : Type uSymmetry}
    {State : Type uState}
    {Phase : Type uPhase}
    {Mode : Type uMode}
    {Spectrum : Type uSpectrum}
    (theory : Theory)
    (calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) :
    BrokenSymmetrySpectrumTheory
      Theory Symmetry State Phase Mode Spectrum :=
  ⟨theory, calculation⟩

def brokenSymmetrySpectrumWorldAt
    {World : Type uWorld}
    {Symmetry : Type uSymmetry}
    {State : Type uState}
    {Phase : Type uPhase}
    {Mode : Type uMode}
    {Spectrum : Type uSpectrum}
    (world : World)
    (calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) :
    BrokenSymmetrySpectrumWorld
      World Symmetry State Phase Mode Spectrum :=
  ⟨world, calculation⟩

structure BrokenSymmetrySpectrumContext
    (Symmetry : Type uSymmetry)
    (State : Type uState)
    (Phase : Type uPhase)
    (Mode : Type uMode)
    (Spectrum : Type uSpectrum) where
  selectedSymmetry : Symmetry
  selectedPhase : Phase
  selectedSpectrum : Spectrum
  breakingContext : BreakingContext Symmetry State Phase Mode
  modeInSpectrum : Mode → Spectrum → Prop

namespace BrokenSymmetrySpectrumCalculationModel

variable
  {Symmetry : Type uSymmetry}
  {State : Type uState}
  {Phase : Type uPhase}
  {Mode : Type uMode}
  {Spectrum : Type uSpectrum}

/-- The retained breaking relations, reconstructed without adding proofs. -/
def toBreakingContext
    (model :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) :
    BreakingContext Symmetry State Phase Mode where
  continuousSymmetry := model.continuousSymmetry
  exactLawSymmetry := model.exactLawSymmetry
  stateInPhase := model.stateInPhase
  symmetryActs := model.symmetryActs
  gaplessMode := model.gaplessMode

def SpontaneouslyBrokenInAt
    (model :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) : Prop :=
  model.toBreakingContext.SpontaneouslyBrokenIn
    model.symmetry model.phase

def HasGaplessModeInSpectrumAt
    (model :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) : Prop :=
  ∃ mode,
    model.gaplessMode model.symmetry model.phase mode ∧
      model.modeInSpectrum mode model.spectrum

def GoldstoneSpectrumBridgeAt
    (model :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) : Prop :=
  model.SpontaneouslyBrokenInAt →
    model.HasGaplessModeInSpectrumAt

/--
The selected broken phase is nonvacuous when it exhibits two distinct states
related by the selected continuous exact symmetry and a concrete gapless mode
belonging to the selected spectrum.
-/
def NonvacuousBrokenSymmetrySpectrumAt
    (model :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) : Prop :=
  model.continuousSymmetry model.symmetry ∧
    model.exactLawSymmetry model.symmetry ∧
      ∃ state transformed mode,
        model.stateInPhase state model.phase ∧
          model.stateInPhase transformed model.phase ∧
            model.symmetryActs model.symmetry state transformed ∧
              transformed ≠ state ∧
                model.gaplessMode model.symmetry model.phase mode ∧
                  model.modeInSpectrum mode model.spectrum

/-- The ordinary proof-free broken-phase constraint selected by this model. -/
def selectedBrokenPhaseSpectrumConstraint
    (model :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) :
    BrokenPhaseSpectrumConstraint
      Symmetry State Phase Spectrum where
  symmetry := model.symmetry
  phase := model.phase
  spectrum := model.spectrum
  continuousSymmetry := model.continuousSymmetry
  exactLawSymmetry := model.exactLawSymmetry
  stateInPhase := model.stateInPhase
  symmetryActs := model.symmetryActs

/-- The source-sensitive broken-phase constraint selected by this model. -/
def selectedBrokenPhaseSpectrumSourceConstraint
    (model :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    BrokenPhaseSpectrumSourceConstraint
      Symmetry State Phase Spectrum Derivation where
  brokenPhaseConstraint := model.selectedBrokenPhaseSpectrumConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact spectrum-scoped gapless phenomenon selected by this model. -/
def selectedScopedGaplessModePhenomenon
    (model :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) :
    ScopedGaplessModePhenomenon Symmetry Phase Mode Spectrum where
  symmetry := model.symmetry
  phase := model.phase
  spectrum := model.spectrum
  gaplessMode := model.gaplessMode
  modeInSpectrum := model.modeInSpectrum

end BrokenSymmetrySpectrumCalculationModel

namespace BrokenSymmetrySpectrumContext

variable
  {Symmetry : Type uSymmetry}
  {State : Type uState}
  {Phase : Type uPhase}
  {Mode : Type uMode}
  {Spectrum : Type uSpectrum}

def calculationModelAt
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    (symmetry : Symmetry)
    (phase : Phase)
    (spectrum : Spectrum) :
    BrokenSymmetrySpectrumCalculationModel
      Symmetry State Phase Mode Spectrum where
  symmetry := symmetry
  phase := phase
  spectrum := spectrum
  continuousSymmetry := context.breakingContext.continuousSymmetry
  exactLawSymmetry := context.breakingContext.exactLawSymmetry
  stateInPhase := context.breakingContext.stateInPhase
  symmetryActs := context.breakingContext.symmetryActs
  gaplessMode := context.breakingContext.gaplessMode
  modeInSpectrum := context.modeInSpectrum

/-- The unique symmetry, phase, and spectrum model selected by the context. -/
def selectedModel
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum) :
    BrokenSymmetrySpectrumCalculationModel
      Symmetry State Phase Mode Spectrum :=
  context.calculationModelAt context.selectedSymmetry context.selectedPhase
    context.selectedSpectrum

/--
The proof-free model is exactly the context-induced model at its own selected
symmetry, phase, and spectrum. Whole-model equality keeps every retained
relation family in the certificate when the structure evolves.
-/
def SelectedBrokenSymmetrySpectrumDataAt
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    (model :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) : Prop :=
  model = context.selectedModel

def GoldstoneSpectrumSetupAt
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    (model :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) : Prop :=
  context.SelectedBrokenSymmetrySpectrumDataAt model ∧
    model.SpontaneouslyBrokenInAt

def GoldstoneSpectrumRouteApplicableAt
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    (model :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) : Prop :=
  context.GoldstoneSpectrumSetupAt model ∧
    model.GoldstoneSpectrumBridgeAt

def EstablishedGoldstoneSpectrumAt
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    (model :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) : Prop :=
  context.SelectedBrokenSymmetrySpectrumDataAt model ∧
    model.NonvacuousBrokenSymmetrySpectrumAt

/-!
This ordinary structural explanation captures only the repeated physical
dependency: the exact selected model has a nonvacuously broken continuous
exact symmetry, and the complete shared bridge takes that broken phase to a
mode in the declared spectrum. Gauge-field coupling, Coulomb conversion,
current algebra, Ward identities, composite mode dynamics, and paper-local
derivational provenance remain outside this ordinary explanation.
-/
def toStructuralExplanationContext
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    (model :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) :
    StructuralExplanationContext
      (BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum)
      (BrokenPhaseSpectrumConstraint
        Symmetry State Phase Spectrum)
      (ScopedGaplessModePhenomenon Symmetry Phase Mode Spectrum)
      Phase where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedBrokenPhaseSpectrumConstraint ∧
        regime = model.phase ∧
          context.GoldstoneSpectrumRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedScopedGaplessModePhenomenon ∧
        regime = model.phase ∧
          candidate.HasGaplessModeInSpectrumAt

/-- Ordinary structural explanation of the selected scoped gapless mode. -/
def DirectStructuralGoldstoneSpectrumExplanationAt
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    (model :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedScopedGaplessModePhenomenon model.phase

/--
Source-sensitive structural semantics for one typed paper-local derivation.
The source constraint wraps the ordinary constraint and requires its route
plus a realized derivation token.
-/
def toSourceSensitiveStructuralExplanationContext
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    (model :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum)
      (BrokenPhaseSpectrumSourceConstraint
        Symmetry State Phase Spectrum Derivation)
      (ScopedGaplessModePhenomenon Symmetry Phase Mode Spectrum)
      Phase where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedBrokenPhaseSpectrumSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.phase ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedBrokenPhaseSpectrumConstraint regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive explanation by one typed paper-local derivation. -/
def DirectSourceStructuralGoldstoneSpectrumExplanationAt
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    (model :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedScopedGaplessModePhenomenon model.phase

def BrokenSymmetrySpectrumClaimHoldsAt
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    (calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum)
    (claim : BrokenSymmetrySpectrumClaim) : Prop :=
  match claim with
  | .selectedSpectrumData =>
      context.SelectedBrokenSymmetrySpectrumDataAt calculation
  | .spontaneousBreaking =>
      calculation.SpontaneouslyBrokenInAt
  | .spectralBridge =>
      calculation.GoldstoneSpectrumBridgeAt
  | .routeApplicable =>
      context.GoldstoneSpectrumRouteApplicableAt calculation
  | .scopedGaplessMode =>
      calculation.HasGaplessModeInSpectrumAt
  | .establishedGoldstoneSpectrum =>
      context.EstablishedGoldstoneSpectrumAt calculation

def toTheoryModelContext
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BrokenSymmetrySpectrumInterpretation
        Theory World Symmetry State Phase Mode Spectrum) :
    TheoryModelContext
      (BrokenSymmetrySpectrumWorld
        World Symmetry State Phase Mode Spectrum)
      (BrokenSymmetrySpectrumTheory
        Theory Symmetry State Phase Mode Spectrum)
      (BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum)
      BrokenSymmetrySpectrumClaim
      Unit where
  modelOf calculation theory :=
    calculation = theory.calculation ∧
      context.GoldstoneSpectrumSetupAt calculation ∧
        interpretation.theoryUsesBrokenSymmetrySpectrumModel
          theory.theory calculation
  represents calculation world _scope :=
    calculation = world.calculation ∧
      context.GoldstoneSpectrumSetupAt calculation ∧
        interpretation.brokenSymmetrySpectrumModelRepresentsWorld
          calculation world.world
  modelEntails calculation claim _scope :=
    context.SelectedBrokenSymmetrySpectrumDataAt calculation ∧
      context.BrokenSymmetrySpectrumClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesBrokenSymmetrySpectrumModel
        theory.theory theory.calculation ∧
      interpretation.theoryClaim
        theory.theory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.brokenSymmetrySpectrumModelRepresentsWorld
        world.calculation world.world ∧
      interpretation.physicalClaim
        world.world world.calculation claim

def TheoryModelGroundingAt
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BrokenSymmetrySpectrumInterpretation
        Theory World Symmetry State Phase Mode Spectrum)
    (theory : Theory)
    (world : World)
    (calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      calculation
      (brokenSymmetrySpectrumTheoryAt theory calculation)
      ()) ∧
    (context.toTheoryModelContext interpretation
    |>.ModelConclusionsAreWorldSound
      calculation
      (brokenSymmetrySpectrumWorldAt world calculation)
      ())

def TheoryModelGroundedGoldstoneSpectrumAt
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BrokenSymmetrySpectrumInterpretation
        Theory World Symmetry State Phase Mode Spectrum)
    (theory : Theory)
    (world : World)
    (calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum) : Prop :=
  context.EstablishedGoldstoneSpectrumAt calculation ∧
    context.TheoryModelGroundingAt
      interpretation theory world calculation

theorem broken_phase_and_spectral_bridge_make_route_applicable
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (selected :
      context.SelectedBrokenSymmetrySpectrumDataAt calculation)
    (broken :
      calculation.SpontaneouslyBrokenInAt)
    (bridge : calculation.GoldstoneSpectrumBridgeAt) :
    context.GoldstoneSpectrumRouteApplicableAt calculation :=
  ⟨⟨selected, broken⟩, bridge⟩

theorem applicable_goldstone_route_establishes_scoped_gapless_mode
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (applicable :
      context.GoldstoneSpectrumRouteApplicableAt calculation) :
    calculation.HasGaplessModeInSpectrumAt :=
  applicable.2 applicable.1.2

/--
The complete broken-phase and spectral-bridge route is a satisfied ordinary
structural constraint that necessitates the selected gapless mode in the
declared spectrum.
-/
theorem
    applicable_goldstone_route_realizes_structural_goldstone_spectrum_explanation
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (applicable :
      context.GoldstoneSpectrumRouteApplicableAt calculation) :
    context.DirectStructuralGoldstoneSpectrumExplanationAt calculation := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext calculation)
    calculation calculation.selectedBrokenPhaseSpectrumConstraint
      calculation.selectedScopedGaplessModePhenomenon calculation.phase
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context.applicable_goldstone_route_establishes_scoped_gapless_mode
          candidateRoute⟩

/--
An independently realized paper-local derivation plus the applicable shared
route yields source-sensitive explanation without consuming either endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_goldstone_spectrum_explanation
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.GoldstoneSpectrumRouteApplicableAt calculation) :
    context.DirectSourceStructuralGoldstoneSpectrumExplanationAt
      calculation sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      calculation sourceDerivation derivationObtains)
    calculation
    (calculation.selectedBrokenPhaseSpectrumSourceConstraint
      sourceDerivation derivationObtains)
        calculation.selectedScopedGaplessModePhenomenon calculation.phase
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        _sourceRealized, _sameCandidate, _ordinaryConstraint,
          _ordinaryRegime, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context.applicable_goldstone_route_establishes_scoped_gapless_mode
          candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_goldstone_spectrum_explanation_exposes_derivation
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralGoldstoneSpectrumExplanationAt
        calculation sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem
    source_structural_goldstone_spectrum_explanation_entails_ordinary_explanation
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralGoldstoneSpectrumExplanationAt
        calculation sourceDerivation derivationObtains) :
    context.DirectStructuralGoldstoneSpectrumExplanationAt calculation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies :
      (context.toStructuralExplanationContext calculation).satisfies
        calculation calculation.selectedBrokenPhaseSpectrumConstraint
          calculation.phase :=
    satisfies.2.2.2.2
  exact
    context
      |>.applicable_goldstone_route_realizes_structural_goldstone_spectrum_explanation
        ordinarySatisfies.2.2.2

/-- Ordinary structural explanation exposes the selected in-spectrum mode. -/
theorem structural_goldstone_spectrum_explanation_exposes_scoped_gapless_mode
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (explanation :
      context.DirectStructuralGoldstoneSpectrumExplanationAt
        calculation) :
    calculation.HasGaplessModeInSpectrumAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext calculation)
        calculation
        calculation.selectedScopedGaplessModePhenomenon calculation.phase
          explanation
  exact obtains.2.2.2

theorem nonvacuous_broken_symmetry_spectrum_exposes_spontaneous_breaking
    (_context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (nonvacuous :
      calculation.NonvacuousBrokenSymmetrySpectrumAt) :
    calculation.SpontaneouslyBrokenInAt := by
  rcases nonvacuous with
    ⟨continuous, exact, state, transformed, _mode, stateInPhase,
      transformedInPhase, acts, distinct, _gapless, _inSpectrum⟩
  exact
    ⟨continuous, exact, state, transformed, stateInPhase,
      transformedInPhase, acts, distinct⟩

theorem nonvacuous_broken_symmetry_spectrum_exposes_scoped_gapless_mode
    (_context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (nonvacuous :
      calculation.NonvacuousBrokenSymmetrySpectrumAt) :
    calculation.HasGaplessModeInSpectrumAt := by
  rcases nonvacuous with
    ⟨_continuous, _exact, _state, _transformed, mode, _stateInPhase,
      _transformedInPhase, _acts, _distinct, gapless, inSpectrum⟩
  exact ⟨mode, gapless, inSpectrum⟩

theorem established_goldstone_spectrum_iff_selected_nonvacuous
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum} :
    context.EstablishedGoldstoneSpectrumAt calculation ↔
      context.SelectedBrokenSymmetrySpectrumDataAt calculation ∧
        calculation.NonvacuousBrokenSymmetrySpectrumAt :=
  Iff.rfl

theorem applicable_goldstone_route_establishes_full_spectral_result
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (applicable :
      context.GoldstoneSpectrumRouteApplicableAt calculation) :
    context.EstablishedGoldstoneSpectrumAt calculation := by
  rcases applicable.1.2 with
    ⟨continuous, exact, state, transformed, stateInPhase,
      transformedInPhase, acts, distinct⟩
  rcases applicable.2 applicable.1.2 with
    ⟨mode, gapless, inSpectrum⟩
  exact
    ⟨applicable.1.1,
      ⟨continuous, exact, state, transformed, mode, stateInPhase,
        transformedInPhase, acts, distinct, gapless, inSpectrum⟩⟩

theorem established_goldstone_spectrum_exhibits_nonvacuous_broken_phase_and_mode
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (established :
      context.EstablishedGoldstoneSpectrumAt calculation) :
    calculation.NonvacuousBrokenSymmetrySpectrumAt :=
  established.2

theorem established_goldstone_spectrum_realizes_every_shared_claim
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (established :
      context.EstablishedGoldstoneSpectrumAt calculation) :
    ∀ claim,
      context.BrokenSymmetrySpectrumClaimHoldsAt calculation claim := by
  have broken :=
    context.nonvacuous_broken_symmetry_spectrum_exposes_spontaneous_breaking
      established.2
  have scopedMode :=
    context.nonvacuous_broken_symmetry_spectrum_exposes_scoped_gapless_mode
      established.2
  have bridge : calculation.GoldstoneSpectrumBridgeAt :=
    fun _broken => scopedMode
  have route : context.GoldstoneSpectrumRouteApplicableAt calculation :=
    ⟨⟨established.1, broken⟩, bridge⟩
  intro claim
  cases claim with
  | selectedSpectrumData => exact established.1
  | spontaneousBreaking => exact broken
  | spectralBridge => exact bridge
  | routeApplicable => exact route
  | scopedGaplessMode => exact scopedMode
  | establishedGoldstoneSpectrum => exact established

/--
Ground an exactly selected broken-phase spectrum model through explicit
paper-local theory and world bridges. The broken-phase setup is required, but
no spectral bridge, route applicability, or scoped gapless-mode conclusion is
used.
-/
theorem theory_model_inputs_establish_grounding
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BrokenSymmetrySpectrumInterpretation
        Theory World Symmetry State Phase Mode Spectrum)
    {theory : Theory}
    {world : World}
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (setup : context.GoldstoneSpectrumSetupAt calculation)
    (theoryUse :
      interpretation.theoryUsesBrokenSymmetrySpectrumModel
        theory calculation)
    (worldRepresentation :
      interpretation.brokenSymmetrySpectrumModelRepresentsWorld
        calculation world)
    (theoryTransfer :
      ∀ claim,
        context.BrokenSymmetrySpectrumClaimHoldsAt calculation claim →
          interpretation.theoryClaim theory calculation claim)
    (worldTransfer :
      ∀ claim,
        context.BrokenSymmetrySpectrumClaimHoldsAt calculation claim →
          interpretation.physicalClaim world calculation claim) :
    context.TheoryModelGroundingAt
      interpretation theory world calculation := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        calculation
          (brokenSymmetrySpectrumTheoryAt theory calculation) () ∧
      semantics.ModelConclusionsAreWorldSound
        calculation
          (brokenSymmetrySpectrumWorldAt world calculation) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUse⟩
    · intro claim conclusion
      exact ⟨theoryUse, theoryTransfer claim conclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, worldRepresentation⟩
    · intro claim conclusion
      exact ⟨worldRepresentation, worldTransfer claim conclusion.2⟩

theorem established_spectrum_and_grounding_establish_grounded_spectrum
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BrokenSymmetrySpectrumInterpretation
        Theory World Symmetry State Phase Mode Spectrum)
    {theory : Theory}
    {world : World}
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (established :
      context.EstablishedGoldstoneSpectrumAt calculation)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world calculation) :
    context.TheoryModelGroundedGoldstoneSpectrumAt
      interpretation theory world calculation :=
  ⟨established, grounding⟩

theorem grounded_goldstone_spectrum_exposes_complete_technical_route
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BrokenSymmetrySpectrumInterpretation
        Theory World Symmetry State Phase Mode Spectrum}
    {theory : Theory}
    {world : World}
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (grounded :
      context.TheoryModelGroundedGoldstoneSpectrumAt
        interpretation theory world calculation) :
    context.GoldstoneSpectrumRouteApplicableAt calculation := by
  have broken :=
    context.nonvacuous_broken_symmetry_spectrum_exposes_spontaneous_breaking
      grounded.1.2
  have scopedMode :=
    context.nonvacuous_broken_symmetry_spectrum_exposes_scoped_gapless_mode
      grounded.1.2
  exact ⟨⟨grounded.1.1, broken⟩, fun _broken => scopedMode⟩

theorem grounded_goldstone_spectrum_exposes_scoped_gapless_mode
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BrokenSymmetrySpectrumInterpretation
        Theory World Symmetry State Phase Mode Spectrum}
    {theory : Theory}
    {world : World}
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (grounded :
      context.TheoryModelGroundedGoldstoneSpectrumAt
        interpretation theory world calculation) :
    calculation.HasGaplessModeInSpectrumAt :=
  context.nonvacuous_broken_symmetry_spectrum_exposes_scoped_gapless_mode
    grounded.1.2

theorem grounded_goldstone_spectrum_exposes_theory_and_world_bridges
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BrokenSymmetrySpectrumInterpretation
        Theory World Symmetry State Phase Mode Spectrum}
    {theory : Theory}
    {world : World}
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (grounded :
      context.TheoryModelGroundedGoldstoneSpectrumAt
        interpretation theory world calculation) :
    context.TheoryModelGroundingAt
      interpretation theory world calculation :=
  grounded.2

theorem grounded_goldstone_spectrum_transfers_all_claims
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BrokenSymmetrySpectrumInterpretation
        Theory World Symmetry State Phase Mode Spectrum}
    {theory : Theory}
    {world : World}
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (grounded :
      context.TheoryModelGroundedGoldstoneSpectrumAt
        interpretation theory world calculation) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (brokenSymmetrySpectrumTheoryAt theory calculation)
          claim ()) ∧
        (context.toTheoryModelContext interpretation
        |>.trueIn
          (brokenSymmetrySpectrumWorldAt world calculation)
          claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails calculation claim () := by
    exact
      ⟨grounded.1.1,
        context.established_goldstone_spectrum_realizes_every_shared_claim
          grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        calculation
        (brokenSymmetrySpectrumTheoryAt theory calculation)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        calculation
        (brokenSymmetrySpectrumWorldAt world calculation)
        claim () modelConclusion grounded.2.2⟩

theorem established_goldstone_spectrum_exposes_complete_route
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (established :
      context.EstablishedGoldstoneSpectrumAt calculation) :
    context.GoldstoneSpectrumRouteApplicableAt calculation := by
  have broken :=
    context.nonvacuous_broken_symmetry_spectrum_exposes_spontaneous_breaking
      established.2
  have scopedMode :=
    context.nonvacuous_broken_symmetry_spectrum_exposes_scoped_gapless_mode
      established.2
  exact ⟨⟨established.1, broken⟩, fun _broken => scopedMode⟩

theorem established_goldstone_spectrum_exposes_selected_spectrum_data
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (established :
      context.EstablishedGoldstoneSpectrumAt calculation) :
    context.SelectedBrokenSymmetrySpectrumDataAt calculation :=
  established.1

theorem established_goldstone_spectrum_exposes_spontaneous_breaking
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (established :
      context.EstablishedGoldstoneSpectrumAt calculation) :
    calculation.SpontaneouslyBrokenInAt :=
  context.nonvacuous_broken_symmetry_spectrum_exposes_spontaneous_breaking
    established.2

theorem established_goldstone_spectrum_exposes_spectral_bridge
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (established :
      context.EstablishedGoldstoneSpectrumAt calculation) :
    calculation.GoldstoneSpectrumBridgeAt :=
  fun _broken =>
    context.nonvacuous_broken_symmetry_spectrum_exposes_scoped_gapless_mode
      established.2

theorem established_goldstone_spectrum_exposes_scoped_gapless_mode
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (established :
      context.EstablishedGoldstoneSpectrumAt calculation) :
    calculation.HasGaplessModeInSpectrumAt :=
  context.nonvacuous_broken_symmetry_spectrum_exposes_scoped_gapless_mode
    established.2

theorem established_goldstone_spectrum_exposes_declared_scope
    (context :
      BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum)
    {calculation :
      BrokenSymmetrySpectrumCalculationModel
        Symmetry State Phase Mode Spectrum}
    (established :
      context.EstablishedGoldstoneSpectrumAt calculation) :
    calculation.SpontaneouslyBrokenInAt ∧
      ∃ mode,
        calculation.gaplessMode
            calculation.symmetry calculation.phase mode ∧
          calculation.modeInSpectrum mode calculation.spectrum :=
  ⟨context.established_goldstone_spectrum_exposes_spontaneous_breaking
      established,
    context.established_goldstone_spectrum_exposes_scoped_gapless_mode
      established⟩

namespace Countermodels

inductive TestState where
  | selected
  | transformed
deriving DecidableEq

inductive TestSpectrum where
  | matter
  | physical
deriving DecidableEq

def unscopedGoldstoneModel :
    BrokenSymmetrySpectrumContext
      Unit TestState Unit Unit TestSpectrum where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedSpectrum := .physical
  breakingContext :=
    { continuousSymmetry := fun _ => True
      exactLawSymmetry := fun _ => True
      stateInPhase := fun state _ =>
        state = .selected ∨ state = .transformed
      symmetryActs := fun _ initial final =>
        initial = .selected ∧ final = .transformed
      gaplessMode := fun _ _ _ => True }
  modeInSpectrum := fun _ _ => False

def unscopedGoldstoneCalculation :=
  unscopedGoldstoneModel.selectedModel

theorem foundation_goldstone_mode_does_not_select_a_spectrum :
    unscopedGoldstoneModel.breakingContext.HasGoldstoneMode () () ∧
      ¬unscopedGoldstoneCalculation.HasGaplessModeInSpectrumAt := by
  constructor
  · exact ⟨(), trivial⟩
  · intro spectralWitness
    rcases spectralWitness with ⟨_, _, inSpectrum⟩
    exact inSpectrum

def brokenWithoutBridgeModel :
    BrokenSymmetrySpectrumContext
      Unit TestState Unit Unit TestSpectrum where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedSpectrum := .matter
  breakingContext :=
    { continuousSymmetry := fun _ => True
      exactLawSymmetry := fun _ => True
      stateInPhase := fun state _ =>
        state = .selected ∨ state = .transformed
      symmetryActs := fun _ initial final =>
        initial = .selected ∧ final = .transformed
      gaplessMode := fun _ _ _ => False }
  modeInSpectrum := fun _ _ => True

def brokenWithoutBridgeCalculation :=
  brokenWithoutBridgeModel.selectedModel

theorem spontaneous_breaking_does_not_supply_spectral_bridge :
    brokenWithoutBridgeCalculation.SpontaneouslyBrokenInAt ∧
      ¬brokenWithoutBridgeCalculation.GoldstoneSpectrumBridgeAt := by
  have broken :
      brokenWithoutBridgeCalculation.SpontaneouslyBrokenInAt := by
    refine ⟨trivial, trivial, .selected, .transformed,
      Or.inl rfl, Or.inr rfl, ⟨rfl, rfl⟩, ?_⟩
    intro equality
    cases equality
  refine ⟨broken, ?_⟩
  intro bridge
  rcases bridge broken with ⟨_, gapless, _⟩
  exact gapless

def membershipWithoutGaplessnessModel :
    BrokenSymmetrySpectrumContext
      Unit Unit Unit Unit TestSpectrum where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedSpectrum := .physical
  breakingContext :=
    { continuousSymmetry := fun _ => False
      exactLawSymmetry := fun _ => False
      stateInPhase := fun _ _ => False
      symmetryActs := fun _ _ _ => False
      gaplessMode := fun _ _ _ => False }
  modeInSpectrum := fun _ spectrum => spectrum = .physical

def membershipWithoutGaplessnessCalculation :=
  membershipWithoutGaplessnessModel.selectedModel

theorem spectrum_membership_does_not_establish_goldstone_mode :
    membershipWithoutGaplessnessModel.modeInSpectrum () .physical ∧
      ¬(membershipWithoutGaplessnessCalculation
        |>.HasGaplessModeInSpectrumAt) := by
  constructor
  · rfl
  · intro spectralWitness
    rcases spectralWitness with ⟨_, gapless, _⟩
    exact gapless

def brokenAndGaplessSpectrumWithoutSourceDerivationModel :
    BrokenSymmetrySpectrumContext
      Unit TestState Unit Unit TestSpectrum where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedSpectrum := .physical
  breakingContext :=
    { continuousSymmetry := fun _ => True
      exactLawSymmetry := fun _ => True
      stateInPhase := fun state _ =>
        state = .selected ∨ state = .transformed
      symmetryActs := fun _ initial final =>
        initial = .selected ∧ final = .transformed
      gaplessMode := fun _ _ _ => True }
  modeInSpectrum := fun _ spectrum => spectrum = .physical

def brokenAndGaplessSpectrumWithoutSourceDerivationCalculation :=
  brokenAndGaplessSpectrumWithoutSourceDerivationModel.selectedModel

/--
The complete selected broken-spectrum result and ordinary explanation do not
reconstruct a missing paper-local source derivation. Thus reusable Goldstone
logic does not manufacture conserved-current, ladder-pair, uncoupled-matter,
or higher-form-current provenance.
-/
theorem
    complete_broken_spectrum_route_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    (brokenAndGaplessSpectrumWithoutSourceDerivationModel
        |>.EstablishedGoldstoneSpectrumAt
          brokenAndGaplessSpectrumWithoutSourceDerivationCalculation) ∧
      (brokenAndGaplessSpectrumWithoutSourceDerivationModel
        |>.DirectStructuralGoldstoneSpectrumExplanationAt
          brokenAndGaplessSpectrumWithoutSourceDerivationCalculation) ∧
        ¬(brokenAndGaplessSpectrumWithoutSourceDerivationModel
          |>.DirectSourceStructuralGoldstoneSpectrumExplanationAt
            brokenAndGaplessSpectrumWithoutSourceDerivationCalculation
            () (fun _ : Unit => False)) := by
  have broken :
      brokenAndGaplessSpectrumWithoutSourceDerivationCalculation
        |>.SpontaneouslyBrokenInAt := by
    refine ⟨trivial, trivial, .selected, .transformed, ?_, ?_, ?_, ?_⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ⟨rfl, rfl⟩
    · intro equality
      cases equality
  have route :
      brokenAndGaplessSpectrumWithoutSourceDerivationModel
        |>.GoldstoneSpectrumRouteApplicableAt
          brokenAndGaplessSpectrumWithoutSourceDerivationCalculation :=
    ⟨⟨rfl, broken⟩, fun _broken => ⟨(), trivial, rfl⟩⟩
  have established :
      brokenAndGaplessSpectrumWithoutSourceDerivationModel
        |>.EstablishedGoldstoneSpectrumAt
          brokenAndGaplessSpectrumWithoutSourceDerivationCalculation :=
    brokenAndGaplessSpectrumWithoutSourceDerivationModel
      |>.applicable_goldstone_route_establishes_full_spectral_result route
  have ordinary :
      brokenAndGaplessSpectrumWithoutSourceDerivationModel
        |>.DirectStructuralGoldstoneSpectrumExplanationAt
          brokenAndGaplessSpectrumWithoutSourceDerivationCalculation :=
    brokenAndGaplessSpectrumWithoutSourceDerivationModel
      |>.applicable_goldstone_route_realizes_structural_goldstone_spectrum_explanation
        route
  have noSourceExplanation :
      ¬(brokenAndGaplessSpectrumWithoutSourceDerivationModel
        |>.DirectSourceStructuralGoldstoneSpectrumExplanationAt
          brokenAndGaplessSpectrumWithoutSourceDerivationCalculation
          () (fun _ : Unit => False)) := by
    intro explanation
    exact
      brokenAndGaplessSpectrumWithoutSourceDerivationModel
        |>.source_structural_goldstone_spectrum_explanation_exposes_derivation
          explanation
  exact ⟨established, ordinary, noSourceExplanation⟩

theorem vacuous_spectral_bridge_without_broken_phase_is_not_applicable :
    membershipWithoutGaplessnessCalculation.GoldstoneSpectrumBridgeAt ∧
      ¬membershipWithoutGaplessnessModel.GoldstoneSpectrumRouteApplicableAt
          membershipWithoutGaplessnessCalculation ∧
        ¬membershipWithoutGaplessnessModel.EstablishedGoldstoneSpectrumAt
          membershipWithoutGaplessnessCalculation := by
  constructor
  · intro broken
    exact False.elim broken.1
  constructor
  · intro applicable
    exact applicable.1.2.1
  · intro established
    exact established.2.1

/--
A vacuous implication-valued spectral bridge cannot exhibit the direct
broken-phase and in-spectrum gapless-mode endpoint.
-/
theorem
    vacuous_spectral_bridge_without_broken_phase_is_not_directly_nonvacuous :
    membershipWithoutGaplessnessCalculation.GoldstoneSpectrumBridgeAt ∧
      ¬(membershipWithoutGaplessnessCalculation
        |>.NonvacuousBrokenSymmetrySpectrumAt) := by
  refine
    ⟨vacuous_spectral_bridge_without_broken_phase_is_not_applicable.1, ?_⟩
  intro nonvacuous
  simpa [
    BrokenSymmetrySpectrumCalculationModel.NonvacuousBrokenSymmetrySpectrumAt,
    membershipWithoutGaplessnessCalculation, membershipWithoutGaplessnessModel,
    selectedModel, calculationModelAt] using nonvacuous.1

def completedSpectrumModel :
    BrokenSymmetrySpectrumContext
      Unit TestState Unit Unit TestSpectrum where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedSpectrum := .physical
  breakingContext :=
    { continuousSymmetry := fun _ => True
      exactLawSymmetry := fun _ => True
      stateInPhase := fun state _ =>
        state = .selected ∨ state = .transformed
      symmetryActs := fun _ initial final =>
        initial = .selected ∧ final = .transformed
      gaplessMode := fun _ _ _ => True }
  modeInSpectrum := fun _ spectrum => spectrum = .physical

def completedSpectrumCalculation :=
  completedSpectrumModel.selectedModel

theorem completedSpectrumResult :
    completedSpectrumModel.EstablishedGoldstoneSpectrumAt
      completedSpectrumCalculation := by
  have broken :
      completedSpectrumCalculation.SpontaneouslyBrokenInAt := by
    refine
      ⟨trivial, trivial, .selected, .transformed,
        Or.inl rfl, Or.inr rfl, ⟨rfl, rfl⟩, ?_⟩
    intro equality
    cases equality
  have bridge :
      completedSpectrumCalculation.GoldstoneSpectrumBridgeAt := by
    intro _broken
    exact ⟨(), trivial, rfl⟩
  exact
    completedSpectrumModel
      |>.applicable_goldstone_route_establishes_full_spectral_result
        ⟨⟨rfl, broken⟩, bridge⟩

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def theoryRejectsEstablishedSpectrum :
    BrokenSymmetrySpectrumInterpretation
      TestTheory TestWorld Unit TestState Unit Unit TestSpectrum where
  theoryUsesBrokenSymmetrySpectrumModel := fun _ _ => True
  brokenSymmetrySpectrumModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedGoldstoneSpectrum
  physicalClaim := fun _ _ _ => True

theorem completed_spectrum_does_not_supply_theory_model_grounding :
    completedSpectrumModel.EstablishedGoldstoneSpectrumAt
        completedSpectrumCalculation ∧
      ¬completedSpectrumModel.TheoryModelGroundingAt
        theoryRejectsEstablishedSpectrum
        .selected .selected completedSpectrumCalculation := by
  refine ⟨completedSpectrumResult, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      BrokenSymmetrySpectrumClaim.establishedGoldstoneSpectrum
      ⟨completedSpectrumResult.1, completedSpectrumResult⟩
  exact transferred.2 rfl

def allSpectrumClaimsDeclaredTrue :
    BrokenSymmetrySpectrumInterpretation
      TestTheory TestWorld Unit TestState Unit Unit TestSpectrum where
  theoryUsesBrokenSymmetrySpectrumModel := fun _ _ => True
  brokenSymmetrySpectrumModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedSpectrumGroundingWithoutGoldstoneRoute :
    brokenWithoutBridgeModel.TheoryModelGroundingAt
      allSpectrumClaimsDeclaredTrue
        .selected .selected brokenWithoutBridgeCalculation := by
  apply
    brokenWithoutBridgeModel.theory_model_inputs_establish_grounding
      allSpectrumClaimsDeclaredTrue
  · exact
      ⟨rfl,
        spontaneous_breaking_does_not_supply_spectral_bridge.1⟩
  · trivial
  · trivial
  · intro _claim _conclusion
    trivial
  · intro _claim _conclusion
    trivial

theorem theory_model_grounding_does_not_supply_goldstone_route :
    brokenWithoutBridgeModel.TheoryModelGroundingAt
        allSpectrumClaimsDeclaredTrue
          .selected .selected brokenWithoutBridgeCalculation ∧
      ¬brokenWithoutBridgeModel.GoldstoneSpectrumRouteApplicableAt
        brokenWithoutBridgeCalculation := by
  refine ⟨selectedSpectrumGroundingWithoutGoldstoneRoute, ?_⟩
  intro applicable
  exact spontaneous_breaking_does_not_supply_spectral_bridge.2 applicable.2

theorem theory_model_grounding_does_not_supply_direct_goldstone_spectrum :
    brokenWithoutBridgeModel.TheoryModelGroundingAt
        allSpectrumClaimsDeclaredTrue
          .selected .selected brokenWithoutBridgeCalculation ∧
      ¬brokenWithoutBridgeModel.EstablishedGoldstoneSpectrumAt
        brokenWithoutBridgeCalculation := by
  refine ⟨selectedSpectrumGroundingWithoutGoldstoneRoute, ?_⟩
  intro established
  rcases
      brokenWithoutBridgeModel
        |>.established_goldstone_spectrum_exposes_scoped_gapless_mode
          established with
    ⟨_mode, gapless, _inSpectrum⟩
  exact gapless

theorem theory_and_world_spectrum_claims_do_not_reconstruct_route :
    let calculation :=
      brokenWithoutBridgeCalculation
    let semantic :=
      brokenWithoutBridgeModel.toTheoryModelContext
        allSpectrumClaimsDeclaredTrue
    semantic.theoryEntails
        (brokenSymmetrySpectrumTheoryAt
          TestTheory.selected calculation)
        .establishedGoldstoneSpectrum () ∧
      semantic.trueIn
          (brokenSymmetrySpectrumWorldAt
            TestWorld.selected calculation)
          .establishedGoldstoneSpectrum () ∧
        ¬(brokenWithoutBridgeModel
          |>.EstablishedGoldstoneSpectrumAt calculation) := by
  dsimp
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
  intro established
  rcases
      brokenWithoutBridgeModel
        |>.established_goldstone_spectrum_exposes_scoped_gapless_mode
          established with
    ⟨_mode, gapless, _inSpectrum⟩
  exact gapless

def selectedDataContext :
    BrokenSymmetrySpectrumContext Bool Bool Bool Bool Bool where
  selectedSymmetry := true
  selectedPhase := false
  selectedSpectrum := false
  breakingContext :=
    { continuousSymmetry := fun symmetry => symmetry = true
      exactLawSymmetry := fun symmetry => symmetry = true
      stateInPhase := fun _ phase => phase = false
      symmetryActs := fun symmetry initial transformed =>
        symmetry = true ∧ initial = false ∧ transformed = true
      gaplessMode := fun symmetry phase mode =>
        symmetry = true ∧ phase = false ∧ mode = true }
  modeInSpectrum := fun mode spectrum => mode = true ∧ spectrum = false

def selectedDataCalculation :=
  selectedDataContext.selectedModel

def changedSelectedSymmetryCalculation :=
  { selectedDataCalculation with symmetry := false }

def changedSelectedPhaseCalculation :=
  { selectedDataCalculation with phase := true }

def changedSelectedSpectrumCalculation :=
  { selectedDataCalculation with spectrum := true }

def changedContinuousSymmetryCalculation :
    BrokenSymmetrySpectrumCalculationModel Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with continuousSymmetry := fun _ => False }

def changedExactLawSymmetryCalculation :
    BrokenSymmetrySpectrumCalculationModel Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with exactLawSymmetry := fun _ => False }

def changedStateInPhaseCalculation :
    BrokenSymmetrySpectrumCalculationModel Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with stateInPhase := fun _ _ => False }

def changedSymmetryActionCalculation :
    BrokenSymmetrySpectrumCalculationModel Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with symmetryActs := fun _ _ _ => False }

def changedGaplessModeCalculation :
    BrokenSymmetrySpectrumCalculationModel Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with gaplessMode := fun _ _ _ => False }

def changedSpectrumMembershipCalculation :
    BrokenSymmetrySpectrumCalculationModel Bool Bool Bool Bool Bool :=
  { selectedDataCalculation with modeInSpectrum := fun _ _ => False }

inductive SelectedBrokenSymmetrySpectrumIndex where
  | symmetry
  | phase
  | spectrum
deriving DecidableEq, Repr

def mutateSelectedBrokenSymmetrySpectrumIndex :
    SelectedBrokenSymmetrySpectrumIndex →
      BrokenSymmetrySpectrumCalculationModel Bool Bool Bool Bool Bool
  | .symmetry => changedSelectedSymmetryCalculation
  | .phase => changedSelectedPhaseCalculation
  | .spectrum => changedSelectedSpectrumCalculation

inductive BrokenSymmetrySpectrumRelationFamily where
  | continuousSymmetry
  | exactLawSymmetry
  | stateInPhase
  | symmetryAction
  | gaplessMode
  | spectrumMembership
deriving DecidableEq, Repr

def mutateBrokenSymmetrySpectrumRelationFamily :
    BrokenSymmetrySpectrumRelationFamily →
      BrokenSymmetrySpectrumCalculationModel Bool Bool Bool Bool Bool
  | .continuousSymmetry => changedContinuousSymmetryCalculation
  | .exactLawSymmetry => changedExactLawSymmetryCalculation
  | .stateInPhase => changedStateInPhaseCalculation
  | .symmetryAction => changedSymmetryActionCalculation
  | .gaplessMode => changedGaplessModeCalculation
  | .spectrumMembership => changedSpectrumMembershipCalculation

theorem selected_data_model_has_nonvacuous_broken_symmetry_spectrum :
    selectedDataContext.EstablishedGoldstoneSpectrumAt
        selectedDataCalculation ∧
      selectedDataCalculation.NonvacuousBrokenSymmetrySpectrumAt := by
  have broken : selectedDataCalculation.SpontaneouslyBrokenInAt := by
    refine ⟨rfl, rfl, false, true, ?_, ?_, ?_, by decide⟩ <;>
      simp [BrokenSymmetrySpectrumCalculationModel.toBreakingContext,
        selectedDataCalculation, selectedModel, calculationModelAt,
        selectedDataContext]
  have bridge : selectedDataCalculation.GoldstoneSpectrumBridgeAt := by
    intro _broken
    exact
      ⟨true,
        by
          simp [selectedDataCalculation, selectedModel, calculationModelAt,
            selectedDataContext],
        by
          simp [selectedDataCalculation, selectedModel, calculationModelAt,
            selectedDataContext]⟩
  have applicable :
      selectedDataContext.GoldstoneSpectrumRouteApplicableAt
        selectedDataCalculation :=
    selectedDataContext.broken_phase_and_spectral_bridge_make_route_applicable
      rfl broken bridge
  have established :=
    selectedDataContext
      |>.applicable_goldstone_route_establishes_full_spectral_result applicable
  exact
    ⟨established,
      selectedDataContext
        |>.established_goldstone_spectrum_exhibits_nonvacuous_broken_phase_and_mode
          established⟩

theorem selected_broken_symmetry_spectrum_indices_are_not_semantically_inert :
    selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
        selectedDataCalculation ∧
      ¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
        changedSelectedSymmetryCalculation ∧
      ¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
        changedSelectedPhaseCalculation ∧
      ¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
        changedSelectedSpectrumCalculation := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.symmetry) selected
    simp [changedSelectedSymmetryCalculation, selectedDataCalculation,
      selectedModel, calculationModelAt, selectedDataContext] at changed
  · intro selected
    have changed := congrArg (fun model => model.phase) selected
    simp [changedSelectedPhaseCalculation, selectedDataCalculation,
      selectedModel, calculationModelAt, selectedDataContext] at changed
  · intro selected
    have changed := congrArg (fun model => model.spectrum) selected
    simp [changedSelectedSpectrumCalculation, selectedDataCalculation,
      selectedModel, calculationModelAt, selectedDataContext] at changed

theorem selected_breaking_and_spectrum_relations_are_not_semantically_inert :
    selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
        selectedDataCalculation ∧
      ¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
        changedContinuousSymmetryCalculation ∧
      ¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
        changedExactLawSymmetryCalculation ∧
      ¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
        changedStateInPhaseCalculation ∧
      ¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
        changedSymmetryActionCalculation ∧
      ¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
        changedGaplessModeCalculation ∧
      ¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
        changedSpectrumMembershipCalculation := by
  refine
    ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have relationEquality :=
      congrArg (fun model => model.continuousSymmetry) selected
    have atTrue := congrFun relationEquality true
    simp [changedContinuousSymmetryCalculation, selectedDataCalculation,
      selectedModel, calculationModelAt, selectedDataContext] at atTrue
  · intro selected
    have relationEquality :=
      congrArg (fun model => model.exactLawSymmetry) selected
    have atTrue := congrFun relationEquality true
    simp [changedExactLawSymmetryCalculation, selectedDataCalculation,
      selectedModel, calculationModelAt, selectedDataContext] at atTrue
  · intro selected
    have relationEquality := congrArg (fun model => model.stateInPhase) selected
    have atFalse :=
      congrFun (congrFun relationEquality false) false
    simp [changedStateInPhaseCalculation, selectedDataCalculation,
      selectedModel, calculationModelAt, selectedDataContext] at atFalse
  · intro selected
    have relationEquality := congrArg (fun model => model.symmetryActs) selected
    have atSelected :=
      congrFun
        (congrFun
          (congrFun relationEquality true)
          false)
        true
    simp [changedSymmetryActionCalculation, selectedDataCalculation,
      selectedModel, calculationModelAt, selectedDataContext] at atSelected
  · intro selected
    have relationEquality := congrArg (fun model => model.gaplessMode) selected
    have atSelected :=
      congrFun
        (congrFun
          (congrFun relationEquality true)
          false)
        true
    simp [changedGaplessModeCalculation, selectedDataCalculation,
      selectedModel, calculationModelAt, selectedDataContext] at atSelected
  · intro selected
    have relationEquality := congrArg (fun model => model.modeInSpectrum) selected
    have atSelected :=
      congrFun (congrFun relationEquality true) false
    simp [changedSpectrumMembershipCalculation, selectedDataCalculation,
      selectedModel, calculationModelAt, selectedDataContext] at atSelected

theorem selected_broken_symmetry_spectrum_components_are_not_semantically_inert :
    (selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
        selectedDataCalculation ∧
      ¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
        changedSelectedSymmetryCalculation ∧
      ¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
        changedSelectedPhaseCalculation ∧
      ¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
        changedSelectedSpectrumCalculation) ∧
      ((¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
          changedContinuousSymmetryCalculation) ∧
        (¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
          changedExactLawSymmetryCalculation) ∧
        (¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
          changedStateInPhaseCalculation) ∧
        (¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
          changedSymmetryActionCalculation) ∧
        (¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
          changedGaplessModeCalculation) ∧
        ¬selectedDataContext.SelectedBrokenSymmetrySpectrumDataAt
          changedSpectrumMembershipCalculation) :=
  ⟨selected_broken_symmetry_spectrum_indices_are_not_semantically_inert,
    selected_breaking_and_spectrum_relations_are_not_semantically_inert.2⟩

theorem all_three_selected_spectrum_indices_change_route_used_semantics :
    selectedDataContext.GoldstoneSpectrumRouteApplicableAt
        selectedDataCalculation ∧
      (¬changedSelectedSymmetryCalculation.SpontaneouslyBrokenInAt) ∧
      (¬changedSelectedPhaseCalculation.SpontaneouslyBrokenInAt) ∧
      ¬changedSelectedSpectrumCalculation.HasGaplessModeInSpectrumAt := by
  refine
    ⟨selectedDataContext.established_goldstone_spectrum_exposes_complete_route
        selected_data_model_has_nonvacuous_broken_symmetry_spectrum.1,
      ?_, ?_, ?_⟩ <;>
    simp [BrokenSymmetrySpectrumCalculationModel.SpontaneouslyBrokenInAt,
      BrokenSymmetrySpectrumCalculationModel.HasGaplessModeInSpectrumAt,
      BrokenSymmetrySpectrumCalculationModel.toBreakingContext,
      BreakingContext.SpontaneouslyBrokenIn,
      changedSelectedSymmetryCalculation, changedSelectedPhaseCalculation,
      changedSelectedSpectrumCalculation, selectedDataCalculation,
      selectedModel, calculationModelAt, selectedDataContext]

theorem all_six_breaking_and_spectrum_relations_change_route_used_semantics :
    selectedDataContext.GoldstoneSpectrumRouteApplicableAt
        selectedDataCalculation ∧
      (¬changedContinuousSymmetryCalculation.SpontaneouslyBrokenInAt) ∧
      (¬changedExactLawSymmetryCalculation.SpontaneouslyBrokenInAt) ∧
      (¬changedStateInPhaseCalculation.SpontaneouslyBrokenInAt) ∧
      (¬changedSymmetryActionCalculation.SpontaneouslyBrokenInAt) ∧
      (¬changedGaplessModeCalculation.HasGaplessModeInSpectrumAt) ∧
      ¬changedSpectrumMembershipCalculation.HasGaplessModeInSpectrumAt := by
  refine
    ⟨selectedDataContext.established_goldstone_spectrum_exposes_complete_route
        selected_data_model_has_nonvacuous_broken_symmetry_spectrum.1,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [BrokenSymmetrySpectrumCalculationModel.SpontaneouslyBrokenInAt,
      BrokenSymmetrySpectrumCalculationModel.HasGaplessModeInSpectrumAt,
      BrokenSymmetrySpectrumCalculationModel.toBreakingContext,
      BreakingContext.SpontaneouslyBrokenIn,
      changedContinuousSymmetryCalculation,
      changedExactLawSymmetryCalculation, changedStateInPhaseCalculation,
      changedSymmetryActionCalculation, changedGaplessModeCalculation,
      changedSpectrumMembershipCalculation, selectedDataCalculation,
      selectedModel, calculationModelAt, selectedDataContext]

theorem
    every_selected_broken_symmetry_spectrum_index_directly_changes_nonvacuous_spectrum :
    ∀ index : SelectedBrokenSymmetrySpectrumIndex,
      selectedDataCalculation.NonvacuousBrokenSymmetrySpectrumAt ∧
        ¬((mutateSelectedBrokenSymmetrySpectrumIndex index)
          |>.NonvacuousBrokenSymmetrySpectrumAt) := by
  intro index
  constructor
  · exact selected_data_model_has_nonvacuous_broken_symmetry_spectrum.2
  · cases index <;>
      simp [
        BrokenSymmetrySpectrumCalculationModel.NonvacuousBrokenSymmetrySpectrumAt,
        mutateSelectedBrokenSymmetrySpectrumIndex,
        changedSelectedSymmetryCalculation, changedSelectedPhaseCalculation,
        changedSelectedSpectrumCalculation, selectedDataCalculation,
        selectedModel, calculationModelAt, selectedDataContext]

theorem
    every_broken_symmetry_spectrum_relation_family_directly_changes_nonvacuous_spectrum :
    ∀ relation : BrokenSymmetrySpectrumRelationFamily,
      selectedDataCalculation.NonvacuousBrokenSymmetrySpectrumAt ∧
        ¬((mutateBrokenSymmetrySpectrumRelationFamily relation)
          |>.NonvacuousBrokenSymmetrySpectrumAt) := by
  intro relation
  constructor
  · exact selected_data_model_has_nonvacuous_broken_symmetry_spectrum.2
  · cases relation <;>
      simp [
        BrokenSymmetrySpectrumCalculationModel.NonvacuousBrokenSymmetrySpectrumAt,
        mutateBrokenSymmetrySpectrumRelationFamily,
        changedContinuousSymmetryCalculation,
        changedExactLawSymmetryCalculation, changedStateInPhaseCalculation,
        changedSymmetryActionCalculation, changedGaplessModeCalculation,
        changedSpectrumMembershipCalculation, selectedDataCalculation,
        selectedModel, calculationModelAt, selectedDataContext]

theorem
    all_nine_broken_symmetry_spectrum_components_directly_change_nonvacuous_spectrum :
    (∀ index : SelectedBrokenSymmetrySpectrumIndex,
      selectedDataCalculation.NonvacuousBrokenSymmetrySpectrumAt ∧
        ¬((mutateSelectedBrokenSymmetrySpectrumIndex index)
          |>.NonvacuousBrokenSymmetrySpectrumAt)) ∧
      (∀ relation : BrokenSymmetrySpectrumRelationFamily,
        selectedDataCalculation.NonvacuousBrokenSymmetrySpectrumAt ∧
          ¬((mutateBrokenSymmetrySpectrumRelationFamily relation)
            |>.NonvacuousBrokenSymmetrySpectrumAt)) :=
  ⟨every_selected_broken_symmetry_spectrum_index_directly_changes_nonvacuous_spectrum,
    every_broken_symmetry_spectrum_relation_family_directly_changes_nonvacuous_spectrum⟩

inductive PhysicalBrokenSymmetry where
  | relativisticInternalSymmetry
  | superconductingGlobalPhase
  | electricOneFormGlobalSymmetry
deriving DecidableEq

inductive PhysicalBrokenPhaseState where
  | relativisticVacuum
  | rotatedRelativisticVacuum
  | superconductingGroundState
  | rotatedSuperconductingGroundState
  | electricFluxVacuum
  | shiftedElectricFluxVacuum
deriving DecidableEq

inductive PhysicalBrokenPhase where
  | relativisticBrokenVacuum
  | uncoupledSuperconductingPhase
  | maxwellCoulombPhase
deriving DecidableEq

inductive PhysicalBrokenPhaseMode where
  | masslessGoldstoneParticle
  | neutralSuperconductingPhaseMode
  | electromagneticPlasmaMode
  | masslessMaxwellPhoton
deriving DecidableEq

inductive PhysicalBrokenPhaseSpectrum where
  | relativisticParticleSpectrum
  | uncoupledMatterSpectrum
  | coupledElectromagneticSpectrum
  | gaugeInvariantCoulombSpectrum
deriving DecidableEq

def physicalRelativisticGoldstoneContext :
    BrokenSymmetrySpectrumContext
      PhysicalBrokenSymmetry PhysicalBrokenPhaseState
      PhysicalBrokenPhase PhysicalBrokenPhaseMode
      PhysicalBrokenPhaseSpectrum where
  selectedSymmetry := .relativisticInternalSymmetry
  selectedPhase := .relativisticBrokenVacuum
  selectedSpectrum := .relativisticParticleSpectrum
  breakingContext := {
    continuousSymmetry := fun _ => True
    exactLawSymmetry := fun _ => True
    stateInPhase := fun state phase =>
      match state, phase with
      | .relativisticVacuum, .relativisticBrokenVacuum => True
      | .rotatedRelativisticVacuum, .relativisticBrokenVacuum => True
      | .superconductingGroundState, .uncoupledSuperconductingPhase => True
      | .rotatedSuperconductingGroundState,
          .uncoupledSuperconductingPhase => True
      | .electricFluxVacuum, .maxwellCoulombPhase => True
      | .shiftedElectricFluxVacuum, .maxwellCoulombPhase => True
      | _, _ => False
    symmetryActs := fun symmetry initial transformed =>
      match symmetry, initial, transformed with
      | .relativisticInternalSymmetry, .relativisticVacuum,
          .rotatedRelativisticVacuum => True
      | .superconductingGlobalPhase, .superconductingGroundState,
          .rotatedSuperconductingGroundState => True
      | .electricOneFormGlobalSymmetry, .electricFluxVacuum,
          .shiftedElectricFluxVacuum => True
      | _, _, _ => False
    gaplessMode := fun symmetry phase mode =>
      match symmetry, phase, mode with
      | .relativisticInternalSymmetry, .relativisticBrokenVacuum,
          .masslessGoldstoneParticle => True
      | .superconductingGlobalPhase, .uncoupledSuperconductingPhase,
          .neutralSuperconductingPhaseMode => True
      | .electricOneFormGlobalSymmetry, .maxwellCoulombPhase,
          .masslessMaxwellPhoton => True
      | _, _, _ => False
  }
  modeInSpectrum := fun mode spectrum =>
    match mode, spectrum with
    | .masslessGoldstoneParticle, .relativisticParticleSpectrum => True
    | .neutralSuperconductingPhaseMode, .uncoupledMatterSpectrum => True
    | .electromagneticPlasmaMode, .coupledElectromagneticSpectrum => True
    | .masslessMaxwellPhoton, .gaugeInvariantCoulombSpectrum => True
    | _, _ => False

def physicalRelativisticGoldstoneModel :=
  physicalRelativisticGoldstoneContext.selectedModel

def physicalBrokenPhaseWithoutGaplessModeContext :
    BrokenSymmetrySpectrumContext
      PhysicalBrokenSymmetry PhysicalBrokenPhaseState
      PhysicalBrokenPhase PhysicalBrokenPhaseMode
      PhysicalBrokenPhaseSpectrum :=
  { physicalRelativisticGoldstoneContext with
    breakingContext :=
      { physicalRelativisticGoldstoneContext.breakingContext with
        gaplessMode := fun symmetry phase mode =>
          match symmetry, phase, mode with
          | .superconductingGlobalPhase, .uncoupledSuperconductingPhase,
              .neutralSuperconductingPhaseMode => True
          | _, _, _ => False } }

def physicalBrokenPhaseWithoutGaplessModeModel :=
  physicalBrokenPhaseWithoutGaplessModeContext.selectedModel

def physicalGoldstoneWithoutSpectralMembershipContext :=
  { physicalRelativisticGoldstoneContext with
    modeInSpectrum := fun mode spectrum =>
      match mode, spectrum with
      | .neutralSuperconductingPhaseMode, .uncoupledMatterSpectrum => True
      | .electromagneticPlasmaMode, .coupledElectromagneticSpectrum => True
      | _, _ => False }

def physicalGoldstoneWithoutSpectralMembershipModel :=
  physicalGoldstoneWithoutSpectralMembershipContext.selectedModel

def physicalElectromagneticallyScreenedSpectrumContext :
    BrokenSymmetrySpectrumContext
      PhysicalBrokenSymmetry PhysicalBrokenPhaseState
      PhysicalBrokenPhase PhysicalBrokenPhaseMode
      PhysicalBrokenPhaseSpectrum :=
  { physicalRelativisticGoldstoneContext with
    selectedSymmetry := .superconductingGlobalPhase
    selectedPhase := .uncoupledSuperconductingPhase
    selectedSpectrum := .coupledElectromagneticSpectrum }

def physicalElectromagneticallyScreenedSpectrumModel :=
  physicalElectromagneticallyScreenedSpectrumContext.selectedModel

def andersonUncoupledMatterSpectrumControlContext :
    BrokenSymmetrySpectrumContext
      PhysicalBrokenSymmetry PhysicalBrokenPhaseState
      PhysicalBrokenPhase PhysicalBrokenPhaseMode
      PhysicalBrokenPhaseSpectrum :=
  { physicalRelativisticGoldstoneContext with
    selectedSymmetry := .superconductingGlobalPhase
    selectedPhase := .uncoupledSuperconductingPhase
    selectedSpectrum := .uncoupledMatterSpectrum }

def andersonUncoupledMatterSpectrumControlModel :=
  andersonUncoupledMatterSpectrumControlContext.selectedModel

def physicalHigherFormMaxwellPhotonContext :
    BrokenSymmetrySpectrumContext
      PhysicalBrokenSymmetry PhysicalBrokenPhaseState
      PhysicalBrokenPhase PhysicalBrokenPhaseMode
      PhysicalBrokenPhaseSpectrum :=
  { physicalRelativisticGoldstoneContext with
    selectedSymmetry := .electricOneFormGlobalSymmetry
    selectedPhase := .maxwellCoulombPhase
    selectedSpectrum := .gaugeInvariantCoulombSpectrum }

def physicalHigherFormMaxwellPhotonModel :=
  physicalHigherFormMaxwellPhotonContext.selectedModel

theorem
    goldstone_spectra_distinguish_symmetries_phases_modes_screening_and_matter_controls :
    physicalRelativisticGoldstoneModel.symmetry ≠
        andersonUncoupledMatterSpectrumControlModel.symmetry ∧
      physicalRelativisticGoldstoneModel.phase ≠
          andersonUncoupledMatterSpectrumControlModel.phase ∧
        physicalRelativisticGoldstoneModel.spectrum ≠
            andersonUncoupledMatterSpectrumControlModel.spectrum ∧
          ¬physicalBrokenPhaseWithoutGaplessModeModel.gaplessMode
              .relativisticInternalSymmetry .relativisticBrokenVacuum
                .masslessGoldstoneParticle ∧
            physicalGoldstoneWithoutSpectralMembershipModel.gaplessMode
                .relativisticInternalSymmetry .relativisticBrokenVacuum
                  .masslessGoldstoneParticle ∧
              ¬physicalGoldstoneWithoutSpectralMembershipModel.modeInSpectrum
                  .masslessGoldstoneParticle .relativisticParticleSpectrum ∧
                physicalElectromagneticallyScreenedSpectrumModel.modeInSpectrum
                    .electromagneticPlasmaMode
                      .coupledElectromagneticSpectrum ∧
                  ¬physicalElectromagneticallyScreenedSpectrumModel.NonvacuousBrokenSymmetrySpectrumAt ∧
                    physicalRelativisticGoldstoneContext.EstablishedGoldstoneSpectrumAt
                        physicalRelativisticGoldstoneModel ∧
                      andersonUncoupledMatterSpectrumControlContext.EstablishedGoldstoneSpectrumAt
                          andersonUncoupledMatterSpectrumControlModel := by
  have relativisticEstablished :
      physicalRelativisticGoldstoneContext.EstablishedGoldstoneSpectrumAt
        physicalRelativisticGoldstoneModel := by
    refine ⟨rfl, trivial, trivial, .relativisticVacuum,
      .rotatedRelativisticVacuum, .masslessGoldstoneParticle,
      trivial, trivial, trivial, ?_, trivial, trivial⟩
    decide
  have matterEstablished :
      andersonUncoupledMatterSpectrumControlContext.EstablishedGoldstoneSpectrumAt
        andersonUncoupledMatterSpectrumControlModel := by
    refine ⟨rfl, trivial, trivial, .superconductingGroundState,
      .rotatedSuperconductingGroundState,
      .neutralSuperconductingPhaseMode,
      trivial, trivial, trivial, ?_, trivial, trivial⟩
    decide
  refine ⟨by decide, by decide, by decide, id,
    trivial, id, trivial, ?_, relativisticEstablished, matterEstablished⟩
  intro nonvacuous
  rcases nonvacuous.2.2 with ⟨_state, _transformed, mode,
    _stateInPhase, _transformedInPhase, _action, _distinct,
    gapless, membership⟩
  cases mode <;> contradiction

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalBrokenSpectrumSource where
  | nambu1960
  | goldstoneSalamWeinberg1962
  | anderson1963
  | generalizedGlobalSymmetries2014
deriving DecidableEq, Repr

inductive PhysicalBrokenSpectrumDerivation where
  | neutralSuperconductingWardIdentity
  | stationaryVacuumHessianIdentity
  | conservedCurrentSpectralRepresentation
  | selfConsistentCoulombPlasma
  | fourDimensionalHigherFormMaxwellTheory
deriving DecidableEq, Repr

inductive PhysicalBrokenSpectrumBranch where
  | gappedQuasiparticlesAndNeutralPair
  | longitudinalCancellationAndTransverseResponse
  | brokenDirectionAndInversePropagator
  | currentPoleWithExplicitParticleBridge
  | coulombConvertedPlasma
  | extendedChargedOperatorAndPhoton
  | electricMagneticMixedAnomaly
deriving DecidableEq, Repr

inductive PhysicalBrokenSpectrumScopeClaim where
  | stationaryBrokenDirectionIsAnInversePropagatorNullVector
  | currentPoleRequiresASeparateOneParticleInterpretation
  | neutralPairModeDiffersFromGappedQuasiparticles
  | coulombCouplingConvertsTheNeutralMatterMode
  | maxwellPhotonIsAHigherFormGlobalGoldstone
  | electricAndMagneticOneFormSymmetriesHaveAMixedAnomaly
  | everySingularInversePropagatorProvesAPhysicalParticle
  | coulombCoupledSpectrumStillContainsTheNeutralMatterMode
  | localGaugeRedundancyIsSpontaneouslyBroken
  | everyOneFormGlobalSymmetryHasAMixedAnomaly
  | allFormalChargeIntegralsAreRigorouslyControlled
deriving DecidableEq, Repr

structure PhysicalBrokenSpectrumSourceReadout where
  source : PhysicalBrokenSpectrumSource
  derivation : PhysicalBrokenSpectrumDerivation
  branch : PhysicalBrokenSpectrumBranch
  model :
    BrokenSymmetrySpectrumCalculationModel
      PhysicalBrokenSymmetry PhysicalBrokenPhaseState
      PhysicalBrokenPhase PhysicalBrokenPhaseMode
      PhysicalBrokenPhaseSpectrum
  vacuumFirstComponentValue : Real
  vacuumSecondComponentValue : Real
  brokenFirstComponentValue : Real
  brokenSecondComponentValue : Real
  hessianFirstFirstValue : Real
  hessianFirstSecondValue : Real
  hessianSecondFirstValue : Real
  hessianSecondSecondValue : Real
  inversePropagatorFirstFirstValue : Real
  inversePropagatorFirstSecondValue : Real
  inversePropagatorSecondFirstValue : Real
  inversePropagatorSecondSecondValue : Real
  currentCommutatorValue : Real
  spectralPoleResidueValue : Real
  invariantMomentumSquaredValue : Real
  quasiparticleGapValue : Real
  twoQuasiparticleThresholdValue : Real
  neutralCollectivePairEnergyValue : Real
  bareLongitudinalKernelValue : Real
  collectiveLongitudinalKernelValue : Real
  transverseMeissnerKernelValue : Real
  carrierDensityValue : Real
  carrierChargeValue : Real
  carrierMassValue : Real
  responseKernelValue : Real
  plasmaFrequencySquaredValue : Real
  finiteMomentumSquaredValue : Real
  coupledModeFrequencySquaredValue : Real
  spacetimeDimensionValue : Nat
  globalSymmetryFormDegreeValue : Nat
  chargedOperatorDimensionValue : Nat
  generatorSupportDimensionValue : Nat
  conservedCurrentDegreeValue : Nat
  electricWilsonChargeValue : Int
  magneticWilsonChargeValue : Int
  electricTHooftChargeValue : Int
  magneticTHooftChargeValue : Int
  photonMassValue : Real
  wilsonAreaCoefficientValue : Real
  wilsonPerimeterCoefficientValue : Real
  exactGlobalSymmetryRetained : Bool
  localGaugeRedundancyBroken : Bool
  physicalParticleBridgeProvided : Bool
  formalChargeIntegralUniversallyControlled : Bool
  coulombInteractionIncluded : Bool
  neutralMatterModeInCoupledSpectrum : Bool
  electricMagneticMixedAnomalyPresent : Bool
  simultaneousElectricMagneticGaugingAllowed : Bool

def PhysicalGoldstoneStationaryBrokenDirectionAt
    (readout : PhysicalBrokenSpectrumSourceReadout) : Prop :=
  readout.source = .goldstoneSalamWeinberg1962 ∧
    readout.derivation = .stationaryVacuumHessianIdentity ∧
      readout.branch = .brokenDirectionAndInversePropagator ∧
        readout.model = physicalRelativisticGoldstoneModel ∧
          readout.brokenFirstComponentValue =
              -readout.vacuumSecondComponentValue ∧
            readout.brokenSecondComponentValue =
                readout.vacuumFirstComponentValue ∧
              readout.brokenFirstComponentValue ≠ 0 ∧
                readout.hessianFirstFirstValue *
                    readout.brokenFirstComponentValue +
                  readout.hessianFirstSecondValue *
                    readout.brokenSecondComponentValue = 0 ∧
                  readout.hessianSecondFirstValue *
                      readout.brokenFirstComponentValue +
                    readout.hessianSecondSecondValue *
                      readout.brokenSecondComponentValue = 0 ∧
                    readout.inversePropagatorFirstFirstValue =
                        -readout.hessianFirstFirstValue ∧
                      readout.inversePropagatorFirstSecondValue =
                          -readout.hessianFirstSecondValue ∧
                        readout.inversePropagatorSecondFirstValue =
                            -readout.hessianSecondFirstValue ∧
                          readout.inversePropagatorSecondSecondValue =
                              -readout.hessianSecondSecondValue ∧
                            readout.exactGlobalSymmetryRetained = true

def PhysicalGoldstoneCurrentSpectralPoleAt
    (readout : PhysicalBrokenSpectrumSourceReadout) : Prop :=
  readout.source = .goldstoneSalamWeinberg1962 ∧
    readout.derivation = .conservedCurrentSpectralRepresentation ∧
      readout.branch = .currentPoleWithExplicitParticleBridge ∧
        readout.model = physicalRelativisticGoldstoneModel ∧
          0 < readout.currentCommutatorValue ∧
            readout.spectralPoleResidueValue =
                readout.currentCommutatorValue ∧
              readout.invariantMomentumSquaredValue = 0 ∧
                readout.physicalParticleBridgeProvided = true ∧
                  readout.formalChargeIntegralUniversallyControlled = false

def PhysicalNambuGappedQuasiparticleAndNeutralPairAt
    (readout : PhysicalBrokenSpectrumSourceReadout) : Prop :=
  readout.source = .nambu1960 ∧
    readout.derivation = .neutralSuperconductingWardIdentity ∧
      readout.branch = .gappedQuasiparticlesAndNeutralPair ∧
        readout.model = andersonUncoupledMatterSpectrumControlModel ∧
          0 < readout.quasiparticleGapValue ∧
            readout.twoQuasiparticleThresholdValue =
                2 * readout.quasiparticleGapValue ∧
              readout.neutralCollectivePairEnergyValue = 0 ∧
                readout.coulombInteractionIncluded = false

def PhysicalNambuWardLongitudinalCancellationAt
    (readout : PhysicalBrokenSpectrumSourceReadout) : Prop :=
  readout.source = .nambu1960 ∧
    readout.derivation = .neutralSuperconductingWardIdentity ∧
      readout.branch = .longitudinalCancellationAndTransverseResponse ∧
        readout.model = andersonUncoupledMatterSpectrumControlModel ∧
          readout.bareLongitudinalKernelValue +
              readout.collectiveLongitudinalKernelValue = 0 ∧
            0 < readout.transverseMeissnerKernelValue ∧
              readout.localGaugeRedundancyBroken = false

def PhysicalAndersonCoulombPlasmaPoleAt
    (readout : PhysicalBrokenSpectrumSourceReadout) : Prop :=
  readout.source = .anderson1963 ∧
    readout.derivation = .selfConsistentCoulombPlasma ∧
      readout.branch = .coulombConvertedPlasma ∧
        readout.model = physicalElectromagneticallyScreenedSpectrumModel ∧
          0 < readout.carrierDensityValue ∧
            0 < readout.carrierMassValue ∧
              readout.responseKernelValue =
                  readout.carrierDensityValue *
                    readout.carrierChargeValue ^ 2 /
                      readout.carrierMassValue ∧
                readout.plasmaFrequencySquaredValue =
                    4 * Real.pi * readout.responseKernelValue ∧
                  readout.coupledModeFrequencySquaredValue =
                      readout.plasmaFrequencySquaredValue +
                        readout.finiteMomentumSquaredValue ∧
                    0 < readout.plasmaFrequencySquaredValue ∧
                      readout.coulombInteractionIncluded = true ∧
                        readout.neutralMatterModeInCoupledSpectrum = false ∧
                          readout.localGaugeRedundancyBroken = false

def PhysicalHigherFormMaxwellPhotonAt
    (readout : PhysicalBrokenSpectrumSourceReadout) : Prop :=
  readout.source = .generalizedGlobalSymmetries2014 ∧
    readout.derivation = .fourDimensionalHigherFormMaxwellTheory ∧
      readout.branch = .extendedChargedOperatorAndPhoton ∧
        readout.model = physicalHigherFormMaxwellPhotonModel ∧
          readout.spacetimeDimensionValue = 4 ∧
            readout.globalSymmetryFormDegreeValue = 1 ∧
              readout.chargedOperatorDimensionValue =
                  readout.globalSymmetryFormDegreeValue ∧
                readout.generatorSupportDimensionValue =
                    readout.spacetimeDimensionValue -
                      readout.globalSymmetryFormDegreeValue - 1 ∧
                  readout.conservedCurrentDegreeValue =
                      readout.globalSymmetryFormDegreeValue + 1 ∧
                    readout.electricWilsonChargeValue = 1 ∧
                      readout.magneticWilsonChargeValue = 0 ∧
                        readout.photonMassValue = 0 ∧
                          readout.wilsonAreaCoefficientValue = 0 ∧
                            0 < readout.wilsonPerimeterCoefficientValue ∧
                              readout.exactGlobalSymmetryRetained = true ∧
                                readout.localGaugeRedundancyBroken = false

def PhysicalHigherFormElectricMagneticMixedAnomalyAt
    (readout : PhysicalBrokenSpectrumSourceReadout) : Prop :=
  readout.source = .generalizedGlobalSymmetries2014 ∧
    readout.derivation = .fourDimensionalHigherFormMaxwellTheory ∧
      readout.branch = .electricMagneticMixedAnomaly ∧
        readout.model = physicalHigherFormMaxwellPhotonModel ∧
          readout.electricWilsonChargeValue = 1 ∧
            readout.magneticWilsonChargeValue = 0 ∧
              readout.electricTHooftChargeValue = 0 ∧
                readout.magneticTHooftChargeValue = 1 ∧
                  readout.electricMagneticMixedAnomalyPresent = true ∧
                    readout.simultaneousElectricMagneticGaugingAllowed = false

def physicalGoldstoneStationaryVacuumReadout :
    PhysicalBrokenSpectrumSourceReadout where
  source := .goldstoneSalamWeinberg1962
  derivation := .stationaryVacuumHessianIdentity
  branch := .brokenDirectionAndInversePropagator
  model := physicalRelativisticGoldstoneModel
  vacuumFirstComponentValue := 3
  vacuumSecondComponentValue := 4
  brokenFirstComponentValue := -4
  brokenSecondComponentValue := 3
  hessianFirstFirstValue := 9
  hessianFirstSecondValue := 12
  hessianSecondFirstValue := 12
  hessianSecondSecondValue := 16
  inversePropagatorFirstFirstValue := -9
  inversePropagatorFirstSecondValue := -12
  inversePropagatorSecondFirstValue := -12
  inversePropagatorSecondSecondValue := -16
  currentCommutatorValue := 5
  spectralPoleResidueValue := 5
  invariantMomentumSquaredValue := 0
  quasiparticleGapValue := 2
  twoQuasiparticleThresholdValue := 4
  neutralCollectivePairEnergyValue := 0
  bareLongitudinalKernelValue := 3
  collectiveLongitudinalKernelValue := -3
  transverseMeissnerKernelValue := 2
  carrierDensityValue := 1
  carrierChargeValue := 1
  carrierMassValue := 1
  responseKernelValue := 1
  plasmaFrequencySquaredValue := 4 * Real.pi
  finiteMomentumSquaredValue := 1
  coupledModeFrequencySquaredValue := 4 * Real.pi + 1
  spacetimeDimensionValue := 4
  globalSymmetryFormDegreeValue := 1
  chargedOperatorDimensionValue := 1
  generatorSupportDimensionValue := 2
  conservedCurrentDegreeValue := 2
  electricWilsonChargeValue := 1
  magneticWilsonChargeValue := 0
  electricTHooftChargeValue := 0
  magneticTHooftChargeValue := 1
  photonMassValue := 0
  wilsonAreaCoefficientValue := 0
  wilsonPerimeterCoefficientValue := 2
  exactGlobalSymmetryRetained := true
  localGaugeRedundancyBroken := false
  physicalParticleBridgeProvided := true
  formalChargeIntegralUniversallyControlled := false
  coulombInteractionIncluded := false
  neutralMatterModeInCoupledSpectrum := false
  electricMagneticMixedAnomalyPresent := true
  simultaneousElectricMagneticGaugingAllowed := false

def physicalGoldstoneCurrentPoleReadout :=
  { physicalGoldstoneStationaryVacuumReadout with
    derivation := .conservedCurrentSpectralRepresentation
    branch := .currentPoleWithExplicitParticleBridge }

def physicalNambuNeutralPairReadout :=
  { physicalGoldstoneStationaryVacuumReadout with
    source := .nambu1960
    derivation := .neutralSuperconductingWardIdentity
    branch := .gappedQuasiparticlesAndNeutralPair
    model := andersonUncoupledMatterSpectrumControlModel }

def physicalNambuWardCancellationReadout :=
  { physicalNambuNeutralPairReadout with
    branch := .longitudinalCancellationAndTransverseResponse }

def physicalAndersonCoulombPlasmaReadout :=
  { physicalGoldstoneStationaryVacuumReadout with
    source := .anderson1963
    derivation := .selfConsistentCoulombPlasma
    branch := .coulombConvertedPlasma
    model := physicalElectromagneticallyScreenedSpectrumModel
    coulombInteractionIncluded := true }

def physicalHigherFormMaxwellPhotonReadout :=
  { physicalGoldstoneStationaryVacuumReadout with
    source := .generalizedGlobalSymmetries2014
    derivation := .fourDimensionalHigherFormMaxwellTheory
    branch := .extendedChargedOperatorAndPhoton
    model := physicalHigherFormMaxwellPhotonModel }

def physicalHigherFormMixedAnomalyReadout :=
  { physicalHigherFormMaxwellPhotonReadout with
    branch := .electricMagneticMixedAnomaly }

def physicalGoldstoneWrongBrokenDirectionControl :=
  { physicalGoldstoneStationaryVacuumReadout with
    brokenSecondComponentValue := 4 }

def physicalGoldstoneMissingParticleBridgeControl :=
  { physicalGoldstoneCurrentPoleReadout with
    physicalParticleBridgeProvided := false }

def physicalGoldstoneUniversalChargeControl :=
  { physicalGoldstoneCurrentPoleReadout with
    formalChargeIntegralUniversallyControlled := true }

def physicalNambuConfusedPairThresholdControl :=
  { physicalNambuNeutralPairReadout with
    neutralCollectivePairEnergyValue := 4 }

def physicalNambuErasedTransverseResponseControl :=
  { physicalNambuWardCancellationReadout with
    transverseMeissnerKernelValue := 0 }

def physicalAndersonMissingFourPiPlasmaControl :=
  { physicalAndersonCoulombPlasmaReadout with
    plasmaFrequencySquaredValue := 0 }

def physicalAndersonNeutralModeSurvivesCouplingControl :=
  { physicalAndersonCoulombPlasmaReadout with
    neutralMatterModeInCoupledSpectrum := true }

def physicalHigherFormLocalOrderParameterControl :=
  { physicalHigherFormMaxwellPhotonReadout with
    chargedOperatorDimensionValue := 0 }

def physicalHigherFormBrokenGaugeRedundancyControl :=
  { physicalHigherFormMaxwellPhotonReadout with
    localGaugeRedundancyBroken := true }

def physicalHigherFormSimultaneousGaugingControl :=
  { physicalHigherFormMixedAnomalyReadout with
    simultaneousElectricMagneticGaugingAllowed := true }

def physicalBrokenSpectrumPossibility :
    PossibilityStatusContext
      PhysicalBrokenSpectrumScopeClaim PhysicalBrokenSpectrumSource where
  consideredPossibleAt
    | .everySingularInversePropagatorProvesAPhysicalParticle,
        .goldstoneSalamWeinberg1962 => True
    | _, _ => False

def physicalBrokenSpectrumEstablishment :
    EstablishmentStatusContext
      PhysicalBrokenSpectrumScopeClaim PhysicalBrokenSpectrumSource where
  establishedAt
    | .stationaryBrokenDirectionIsAnInversePropagatorNullVector,
        .goldstoneSalamWeinberg1962 => True
    | .currentPoleRequiresASeparateOneParticleInterpretation,
        .goldstoneSalamWeinberg1962 => True
    | .neutralPairModeDiffersFromGappedQuasiparticles, .nambu1960 => True
    | .coulombCouplingConvertsTheNeutralMatterMode, .anderson1963 => True
    | .maxwellPhotonIsAHigherFormGlobalGoldstone,
        .generalizedGlobalSymmetries2014 => True
    | .electricAndMagneticOneFormSymmetriesHaveAMixedAnomaly,
        .generalizedGlobalSymmetries2014 => True
    | _, _ => False

theorem physical_goldstone_stationary_vacuum_retains_a_nonzero_hessian_null_direction :
    PhysicalGoldstoneStationaryBrokenDirectionAt
        physicalGoldstoneStationaryVacuumReadout ∧
      physicalGoldstoneStationaryVacuumReadout.brokenFirstComponentValue ^ 2 +
          physicalGoldstoneStationaryVacuumReadout.brokenSecondComponentValue ^ 2 = 25 := by
  norm_num [PhysicalGoldstoneStationaryBrokenDirectionAt,
    physicalGoldstoneStationaryVacuumReadout]

theorem physical_goldstone_current_pole_requires_a_separate_particle_bridge :
    PhysicalGoldstoneCurrentSpectralPoleAt physicalGoldstoneCurrentPoleReadout ∧
      ¬PhysicalGoldstoneCurrentSpectralPoleAt
        physicalGoldstoneMissingParticleBridgeControl ∧
        ¬PhysicalGoldstoneCurrentSpectralPoleAt
          physicalGoldstoneUniversalChargeControl := by
  norm_num [PhysicalGoldstoneCurrentSpectralPoleAt,
    physicalGoldstoneCurrentPoleReadout,
    physicalGoldstoneMissingParticleBridgeControl,
    physicalGoldstoneUniversalChargeControl,
    physicalGoldstoneStationaryVacuumReadout]

theorem physical_nambu_neutral_pair_differs_from_the_gapped_quasiparticle_threshold :
    PhysicalNambuGappedQuasiparticleAndNeutralPairAt
        physicalNambuNeutralPairReadout ∧
      physicalNambuNeutralPairReadout.neutralCollectivePairEnergyValue ≠
        physicalNambuNeutralPairReadout.twoQuasiparticleThresholdValue := by
  norm_num [PhysicalNambuGappedQuasiparticleAndNeutralPairAt,
    physicalNambuNeutralPairReadout, physicalGoldstoneStationaryVacuumReadout]

theorem physical_nambu_longitudinal_cancellation_retains_transverse_screening :
    PhysicalNambuWardLongitudinalCancellationAt
        physicalNambuWardCancellationReadout ∧
      ¬PhysicalNambuWardLongitudinalCancellationAt
        physicalNambuErasedTransverseResponseControl := by
  norm_num [PhysicalNambuWardLongitudinalCancellationAt,
    physicalNambuWardCancellationReadout,
    physicalNambuErasedTransverseResponseControl,
    physicalNambuNeutralPairReadout, physicalGoldstoneStationaryVacuumReadout]

theorem physical_anderson_coulomb_plasma_has_a_positive_four_pi_pole :
    PhysicalAndersonCoulombPlasmaPoleAt
        physicalAndersonCoulombPlasmaReadout ∧
      0 < physicalAndersonCoulombPlasmaReadout.plasmaFrequencySquaredValue := by
  have piPositive : 0 < Real.pi := Real.pi_pos
  norm_num [PhysicalAndersonCoulombPlasmaPoleAt,
    physicalAndersonCoulombPlasmaReadout,
    physicalGoldstoneStationaryVacuumReadout, piPositive]

theorem physical_higher_form_maxwell_photon_is_an_extended_global_goldstone :
    PhysicalHigherFormMaxwellPhotonAt physicalHigherFormMaxwellPhotonReadout ∧
      physicalHigherFormMaxwellPhotonContext.EstablishedGoldstoneSpectrumAt
        physicalHigherFormMaxwellPhotonModel := by
  constructor
  · norm_num [PhysicalHigherFormMaxwellPhotonAt,
      physicalHigherFormMaxwellPhotonReadout,
      physicalGoldstoneStationaryVacuumReadout]
  · refine ⟨rfl, trivial, trivial, .electricFluxVacuum,
      .shiftedElectricFluxVacuum, .masslessMaxwellPhoton,
      trivial, trivial, trivial, ?_, trivial, trivial⟩
    decide

theorem physical_higher_form_electric_and_magnetic_charges_obstruct_joint_gauging :
    PhysicalHigherFormElectricMagneticMixedAnomalyAt
        physicalHigherFormMixedAnomalyReadout ∧
      ¬PhysicalHigherFormElectricMagneticMixedAnomalyAt
        physicalHigherFormSimultaneousGaugingControl := by
  norm_num [PhysicalHigherFormElectricMagneticMixedAnomalyAt,
    physicalHigherFormMixedAnomalyReadout,
    physicalHigherFormSimultaneousGaugingControl,
    physicalHigherFormMaxwellPhotonReadout,
    physicalGoldstoneStationaryVacuumReadout]

theorem broken_symmetry_source_formula_mutations_are_independently_falsifiable :
    PhysicalGoldstoneStationaryBrokenDirectionAt
        physicalGoldstoneStationaryVacuumReadout ∧
      ¬PhysicalGoldstoneStationaryBrokenDirectionAt
          physicalGoldstoneWrongBrokenDirectionControl ∧
        PhysicalNambuGappedQuasiparticleAndNeutralPairAt
            physicalNambuNeutralPairReadout ∧
          ¬PhysicalNambuGappedQuasiparticleAndNeutralPairAt
              physicalNambuConfusedPairThresholdControl ∧
            PhysicalAndersonCoulombPlasmaPoleAt
                physicalAndersonCoulombPlasmaReadout ∧
              ¬PhysicalAndersonCoulombPlasmaPoleAt
                  physicalAndersonMissingFourPiPlasmaControl ∧
                ¬PhysicalAndersonCoulombPlasmaPoleAt
                    physicalAndersonNeutralModeSurvivesCouplingControl ∧
                  PhysicalHigherFormMaxwellPhotonAt
                      physicalHigherFormMaxwellPhotonReadout ∧
                    ¬PhysicalHigherFormMaxwellPhotonAt
                        physicalHigherFormLocalOrderParameterControl ∧
                      ¬PhysicalHigherFormMaxwellPhotonAt
                        physicalHigherFormBrokenGaugeRedundancyControl := by
  have stationary :=
    physical_goldstone_stationary_vacuum_retains_a_nonzero_hessian_null_direction.1
  have neutral :=
    physical_nambu_neutral_pair_differs_from_the_gapped_quasiparticle_threshold.1
  have plasma := physical_anderson_coulomb_plasma_has_a_positive_four_pi_pole.1
  have photon := physical_higher_form_maxwell_photon_is_an_extended_global_goldstone.1
  refine ⟨stationary, ?_, neutral, ?_, plasma, ?_, ?_, photon, ?_, ?_⟩
  · norm_num [PhysicalGoldstoneStationaryBrokenDirectionAt,
      physicalGoldstoneWrongBrokenDirectionControl,
      physicalGoldstoneStationaryVacuumReadout]
  · norm_num [PhysicalNambuGappedQuasiparticleAndNeutralPairAt,
      physicalNambuConfusedPairThresholdControl,
      physicalNambuNeutralPairReadout, physicalGoldstoneStationaryVacuumReadout]
  · norm_num [PhysicalAndersonCoulombPlasmaPoleAt,
      physicalAndersonMissingFourPiPlasmaControl,
      physicalAndersonCoulombPlasmaReadout,
      physicalGoldstoneStationaryVacuumReadout]
  · simp [PhysicalAndersonCoulombPlasmaPoleAt,
      physicalAndersonNeutralModeSurvivesCouplingControl,
      physicalAndersonCoulombPlasmaReadout,
      physicalGoldstoneStationaryVacuumReadout]
  · norm_num [PhysicalHigherFormMaxwellPhotonAt,
      physicalHigherFormLocalOrderParameterControl,
      physicalHigherFormMaxwellPhotonReadout,
      physicalGoldstoneStationaryVacuumReadout]
  · simp [PhysicalHigherFormMaxwellPhotonAt,
      physicalHigherFormBrokenGaugeRedundancyControl,
      physicalHigherFormMaxwellPhotonReadout,
      physicalGoldstoneStationaryVacuumReadout]

theorem broken_symmetry_source_overclaims_remain_epistemically_unestablished :
    physicalBrokenSpectrumPossibility.consideredPossibleAt
        .everySingularInversePropagatorProvesAPhysicalParticle
          .goldstoneSalamWeinberg1962 ∧
      ¬physicalBrokenSpectrumEstablishment.establishedAt
          .everySingularInversePropagatorProvesAPhysicalParticle
            .goldstoneSalamWeinberg1962 ∧
        ¬physicalBrokenSpectrumEstablishment.establishedAt
            .allFormalChargeIntegralsAreRigorouslyControlled
              .goldstoneSalamWeinberg1962 ∧
          ¬physicalBrokenSpectrumEstablishment.establishedAt
              .coulombCoupledSpectrumStillContainsTheNeutralMatterMode
                .anderson1963 ∧
            ¬physicalBrokenSpectrumEstablishment.establishedAt
                .localGaugeRedundancyIsSpontaneouslyBroken
                  .generalizedGlobalSymmetries2014 ∧
              ¬physicalBrokenSpectrumEstablishment.establishedAt
                .everyOneFormGlobalSymmetryHasAMixedAnomaly
                  .generalizedGlobalSymmetries2014 := by
  simp [physicalBrokenSpectrumPossibility, physicalBrokenSpectrumEstablishment]

theorem
    broken_spectrum_sources_distinguish_hessian_ward_plasma_and_higher_form_photon :
    PhysicalGoldstoneStationaryBrokenDirectionAt
        physicalGoldstoneStationaryVacuumReadout ∧
      PhysicalGoldstoneCurrentSpectralPoleAt
          physicalGoldstoneCurrentPoleReadout ∧
        PhysicalNambuGappedQuasiparticleAndNeutralPairAt
            physicalNambuNeutralPairReadout ∧
          PhysicalNambuWardLongitudinalCancellationAt
              physicalNambuWardCancellationReadout ∧
            PhysicalAndersonCoulombPlasmaPoleAt
                physicalAndersonCoulombPlasmaReadout ∧
              PhysicalHigherFormMaxwellPhotonAt
                  physicalHigherFormMaxwellPhotonReadout ∧
                PhysicalHigherFormElectricMagneticMixedAnomalyAt
                  physicalHigherFormMixedAnomalyReadout :=
  ⟨physical_goldstone_stationary_vacuum_retains_a_nonzero_hessian_null_direction.1,
    physical_goldstone_current_pole_requires_a_separate_particle_bridge.1,
    physical_nambu_neutral_pair_differs_from_the_gapped_quasiparticle_threshold.1,
    physical_nambu_longitudinal_cancellation_retains_transverse_screening.1,
    physical_anderson_coulomb_plasma_has_a_positive_four_pi_pole.1,
    physical_higher_form_maxwell_photon_is_an_extended_global_goldstone.1,
    physical_higher_form_electric_and_magnetic_charges_obstruct_joint_gauging.1⟩

end

end Countermodels

end BrokenSymmetrySpectrumContext

end PhysicsLogic.Framework
