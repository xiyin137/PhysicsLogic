import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Subthreshold Excitation Stability

Landau 1941 and Bogoliubov 1947 independently use the same narrow inference.
A physical system has a paper-local elementary-excitation spectrum and
paper-local selected excitation content carried as proof-free data. A
paper-local calculation gives a positive lower bound on that content's
excitation energy per nonzero momentum. Relative motion below that bound
leaves the selected moving-frame excitation energies positive, so the
selected excitation cannot be created as an energy-lowering channel. A
separate paper-local calculation removes the associated momentum-transfer
and dissipation channel, and a physical interpretation identifies stationary
frictionless relative motion within the declared regime.

This component does not define helium, a Bose condensate, a phonon, a roton,
a wall, a quasiparticle gas, a vortex, a multiparticle process, or
superfluidity in general. It does not claim that every possible source of
dissipation is absent. Those meanings and scope restrictions remain
paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uDescription uSystem uExcitationContent uSpectrum uVelocity uThreshold
  uRegime uTheory uWorld uDerivation

/--
The physical roles jointly fixed by one selected subthreshold-excitation
constraint. The proposition that this constraint is satisfied is supplied
separately, so this record carries no proof of the excitation calculation.
-/
structure SubthresholdExcitationConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (ExcitationContent : Type uExcitationContent)
    (Spectrum : Type uSpectrum)
    (Velocity : Type uVelocity)
    (Threshold : Type uThreshold) where
  description : Description
  system : System
  excitationContent : ExcitationContent
  spectrum : Spectrum
  relativeVelocity : Velocity
  threshold : Threshold

/-!
The source-sensitive constraint retains the ordinary selected excitation
constraint together with one typed paper-local derivation and an independent
proposition saying whether that derivation obtains. It stores no proof of the
spectrum, threshold, moving-frame, dissipation, or interpretation steps.
-/
structure SubthresholdExcitationDerivationConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (ExcitationContent : Type uExcitationContent)
    (Spectrum : Type uSpectrum)
    (Velocity : Type uVelocity)
    (Threshold : Type uThreshold)
    (Derivation : Type uDerivation) where
  excitationConstraint :
    SubthresholdExcitationConstraint
      Description System ExcitationContent Spectrum Velocity Threshold
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The scoped frictionless-relative-motion phenomenon selected by one model.
It names the physical roles but carries no proof that the phenomenon occurs.
-/
structure StationaryFrictionlessMotionPhenomenon
    (System : Type uSystem)
    (ExcitationContent : Type uExcitationContent)
    (Velocity : Type uVelocity) where
  system : System
  excitationContent : ExcitationContent
  relativeVelocity : Velocity

/--
Proof-free physical data selected from one excitation-threshold argument.
Besides the seven selected indices, the model retains all fifteen
proposition-valued relation families used by the shared route. It does not
store proofs of the threshold, moving-frame, dissipation, or interpretation
calculations.
-/
structure SubthresholdExcitationModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (ExcitationContent : Type uExcitationContent)
    (Spectrum : Type uSpectrum)
    (Velocity : Type uVelocity)
    (Threshold : Type uThreshold)
    (Regime : Type uRegime) where
  description : Description
  system : System
  excitationContent : ExcitationContent
  spectrum : Spectrum
  relativeVelocity : Velocity
  threshold : Threshold
  regime : Regime
  descriptionValidAt : Description → Regime → Prop
  descriptionModelsSystemAt :
    Description → System → Regime → Prop
  elementaryExcitationSpectrumAt :
    Spectrum → System → Regime → Prop
  selectedExcitationContentAt :
    ExcitationContent → Spectrum → System → Regime → Prop
  nonzeroMomentumExcitationsCoveredAt :
    Spectrum → System → Regime → Prop
  excitationEnergiesPositiveAt :
    Spectrum → System → Regime → Prop
  energyPerMomentumBoundedBelowByAt :
    ExcitationContent → Spectrum → Threshold → System → Regime → Prop
  thresholdPositiveAt :
    Threshold → Regime → Prop
  relativeMotionSelectedAt :
    ExcitationContent → Velocity → System → Regime → Prop
  relativeSpeedBelowThresholdAt :
    Velocity → Threshold → Regime → Prop
  movingFrameExcitationEnergiesPositiveAt :
    ExcitationContent → Spectrum → Velocity → Threshold →
      System → Regime → Prop
  selectedExcitationCreationForbiddenAt :
    ExcitationContent → Spectrum → Velocity → System → Regime → Prop
  selectedExcitationMomentumTransferAbsentAt :
    ExcitationContent → Spectrum → Velocity → System → Regime → Prop
  selectedExcitationDissipationAbsentAt :
    ExcitationContent → Spectrum → Velocity → System → Regime → Prop
  stationaryFrictionlessRelativeMotionAt :
    ExcitationContent → Velocity → System → Regime → Prop

namespace SubthresholdExcitationModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {ExcitationContent : Type uExcitationContent}
  {Spectrum : Type uSpectrum}
  {Velocity : Type uVelocity}
  {Threshold : Type uThreshold}
  {Regime : Type uRegime}
  (model :
    SubthresholdExcitationModel
      Description System ExcitationContent Spectrum Velocity Threshold Regime)

/--
The realized paper-local spectral setup at one proof-free model.
-/
def ExcitationSpectrumSetup : Prop :=
  model.descriptionValidAt model.description model.regime ∧
    model.descriptionModelsSystemAt
        model.description model.system model.regime ∧
      model.elementaryExcitationSpectrumAt
          model.spectrum model.system model.regime ∧
        model.selectedExcitationContentAt
            model.excitationContent model.spectrum model.system model.regime ∧
          model.nonzeroMomentumExcitationsCoveredAt
              model.spectrum model.system model.regime ∧
            model.excitationEnergiesPositiveAt
              model.spectrum model.system model.regime

/--
The realized selected relative motion and its strict subthreshold condition.
-/
def SubthresholdMotionSetup : Prop :=
  model.relativeMotionSelectedAt
      model.excitationContent model.relativeVelocity model.system
        model.regime ∧
    model.relativeSpeedBelowThresholdAt
      model.relativeVelocity model.threshold model.regime

/-- The typed constraint selected by this proof-free physical model. -/
def selectedSubthresholdConstraint :
    SubthresholdExcitationConstraint
      Description System ExcitationContent Spectrum Velocity Threshold where
  description := model.description
  system := model.system
  excitationContent := model.excitationContent
  spectrum := model.spectrum
  relativeVelocity := model.relativeVelocity
  threshold := model.threshold

/-- The selected excitation constraint with one paper-local derivation. -/
def selectedSubthresholdExcitationDerivationConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    SubthresholdExcitationDerivationConstraint
      Description System ExcitationContent Spectrum Velocity Threshold
        Derivation where
  excitationConstraint := model.selectedSubthresholdConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The scoped frictionless-motion phenomenon selected by this model. -/
def selectedFrictionlessMotionPhenomenon :
    StationaryFrictionlessMotionPhenomenon
      System ExcitationContent Velocity where
  system := model.system
  excitationContent := model.excitationContent
  relativeVelocity := model.relativeVelocity

/--
The complete realized selected-excitation stability result at one proof-free
model.

This direct proposition removes only the exact context-equality certificate.
It keeps the actual spectrum setup, threshold bound and positivity, selected
subthreshold motion, moving-frame positivity and creation obstruction,
selected momentum-transfer and dissipation obstruction, and scoped
frictionless interpretation. It deliberately does not claim that every
dissipation mechanism is absent.
-/
def NonvacuousSubthresholdExcitationStabilityAt : Prop :=
  model.ExcitationSpectrumSetup ∧
    model.energyPerMomentumBoundedBelowByAt
        model.excitationContent model.spectrum model.threshold model.system
          model.regime ∧
      model.thresholdPositiveAt model.threshold model.regime ∧
        model.SubthresholdMotionSetup ∧
          model.movingFrameExcitationEnergiesPositiveAt
              model.excitationContent model.spectrum model.relativeVelocity
                model.threshold model.system model.regime ∧
            model.selectedExcitationCreationForbiddenAt
              model.excitationContent model.spectrum model.relativeVelocity
                model.system model.regime ∧
              model.selectedExcitationMomentumTransferAbsentAt
                model.excitationContent model.spectrum model.relativeVelocity
                  model.system model.regime ∧
                model.selectedExcitationDissipationAbsentAt
                  model.excitationContent model.spectrum model.relativeVelocity
                    model.system model.regime ∧
                  model.stationaryFrictionlessRelativeMotionAt
                    model.excitationContent model.relativeVelocity
                      model.system model.regime

end SubthresholdExcitationModel

/-- A theory using the selected excitation-threshold model. -/
structure SubthresholdExcitationTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (ExcitationContent : Type uExcitationContent)
    (Spectrum : Type uSpectrum)
    (Velocity : Type uVelocity)
    (Threshold : Type uThreshold)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    SubthresholdExcitationModel
      Description System ExcitationContent Spectrum Velocity Threshold Regime

/-- A represented physical system kept distinct from model and theory. -/
structure SubthresholdExcitationWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (ExcitationContent : Type uExcitationContent)
    (Spectrum : Type uSpectrum)
    (Velocity : Type uVelocity)
    (Threshold : Type uThreshold)
    (Regime : Type uRegime) where
  world : World
  model :
    SubthresholdExcitationModel
      Description System ExcitationContent Spectrum Velocity Threshold Regime

/-- Exact claims retained by the repeated cross-paper inference. -/
inductive SubthresholdExcitationClaim where
  | selectedSubthresholdExcitationSemantics
  | selectedSpectrumSetup
  | thresholdCalculation
  | positiveEnergyMomentumThreshold
  | subthresholdMotionSetup
  | movingExcitationCalculation
  | positiveMovingFrameExcitationEnergy
  | selectedExcitationCreationForbidden
  | selectedDissipationCalculation
  | selectedMomentumTransferAbsent
  | selectedDissipationAbsent
  | frictionlessMotionInterpretation
  | stationaryFrictionlessRelativeMotion
  | routeApplicable
  | establishedSubthresholdStability
deriving DecidableEq, Repr

/--
Paper-local meanings of the neutral model and retained claims. Theory use and
world representation remain explicit proposition-valued bridges.
-/
structure SubthresholdExcitationInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (ExcitationContent : Type uExcitationContent)
    (Spectrum : Type uSpectrum)
    (Velocity : Type uVelocity)
    (Threshold : Type uThreshold)
    (Regime : Type uRegime) where
  theoryUsesSubthresholdExcitationModel :
    Theory →
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime →
      Prop
  subthresholdExcitationModelRepresentsWorld :
    SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime →
      World → Prop
  theoryClaim :
    Theory →
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime →
      SubthresholdExcitationClaim → Prop
  physicalClaim :
    World →
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime →
      SubthresholdExcitationClaim → Prop

/--
Neutral semantics for the repeated excitation-energy threshold argument.
The adapter must identify the paper-local excitation content represented by
the selected spectrum. Every threshold, moving-frame, momentum-transfer, and
physical-interpretation claim is supplied by a paper-local adapter.
-/
structure SubthresholdExcitationStabilityContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (ExcitationContent : Type uExcitationContent)
    (Spectrum : Type uSpectrum)
    (Velocity : Type uVelocity)
    (Threshold : Type uThreshold)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedExcitationContent : ExcitationContent
  selectedSpectrum : Spectrum
  selectedRelativeVelocity : Velocity
  selectedThreshold : Threshold
  selectedRegime : Regime
  descriptionValidAt : Description → Regime → Prop
  descriptionModelsSystemAt :
    Description → System → Regime → Prop
  elementaryExcitationSpectrumAt :
    Spectrum → System → Regime → Prop
  selectedExcitationContentAt :
    ExcitationContent → Spectrum → System → Regime → Prop
  nonzeroMomentumExcitationsCoveredAt :
    Spectrum → System → Regime → Prop
  excitationEnergiesPositiveAt :
    Spectrum → System → Regime → Prop
  energyPerMomentumBoundedBelowByAt :
    ExcitationContent → Spectrum → Threshold → System → Regime → Prop
  thresholdPositiveAt : Threshold → Regime → Prop
  relativeMotionSelectedAt :
    ExcitationContent → Velocity → System → Regime → Prop
  relativeSpeedBelowThresholdAt :
    Velocity → Threshold → Regime → Prop
  movingFrameExcitationEnergiesPositiveAt :
    ExcitationContent → Spectrum → Velocity → Threshold →
      System → Regime → Prop
  selectedExcitationCreationForbiddenAt :
    ExcitationContent → Spectrum → Velocity → System → Regime → Prop
  selectedExcitationMomentumTransferAbsentAt :
    ExcitationContent → Spectrum → Velocity → System → Regime → Prop
  selectedExcitationDissipationAbsentAt :
    ExcitationContent → Spectrum → Velocity → System → Regime → Prop
  stationaryFrictionlessRelativeMotionAt :
    ExcitationContent → Velocity → System → Regime → Prop
  allDissipationMechanismsAbsentAt :
    Velocity → System → Regime → Prop

namespace SubthresholdExcitationStabilityContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {ExcitationContent : Type uExcitationContent}
  {Spectrum : Type uSpectrum}
  {Velocity : Type uVelocity}
  {Threshold : Type uThreshold}
  {Regime : Type uRegime}
  (context :
    SubthresholdExcitationStabilityContext
      Description System ExcitationContent Spectrum Velocity Threshold Regime)

def modelAt
    (description : Description)
    (system : System)
    (excitationContent : ExcitationContent)
    (spectrum : Spectrum)
    (relativeVelocity : Velocity)
    (threshold : Threshold)
    (regime : Regime) :
    SubthresholdExcitationModel
      Description System ExcitationContent Spectrum Velocity Threshold
        Regime :=
  {
    description := description
    system := system
    excitationContent := excitationContent
    spectrum := spectrum
    relativeVelocity := relativeVelocity
    threshold := threshold
    regime := regime
    descriptionValidAt := context.descriptionValidAt
    descriptionModelsSystemAt := context.descriptionModelsSystemAt
    elementaryExcitationSpectrumAt :=
      context.elementaryExcitationSpectrumAt
    selectedExcitationContentAt := context.selectedExcitationContentAt
    nonzeroMomentumExcitationsCoveredAt :=
      context.nonzeroMomentumExcitationsCoveredAt
    excitationEnergiesPositiveAt := context.excitationEnergiesPositiveAt
    energyPerMomentumBoundedBelowByAt :=
      context.energyPerMomentumBoundedBelowByAt
    thresholdPositiveAt := context.thresholdPositiveAt
    relativeMotionSelectedAt := context.relativeMotionSelectedAt
    relativeSpeedBelowThresholdAt := context.relativeSpeedBelowThresholdAt
    movingFrameExcitationEnergiesPositiveAt :=
      context.movingFrameExcitationEnergiesPositiveAt
    selectedExcitationCreationForbiddenAt :=
      context.selectedExcitationCreationForbiddenAt
    selectedExcitationMomentumTransferAbsentAt :=
      context.selectedExcitationMomentumTransferAbsentAt
    selectedExcitationDissipationAbsentAt :=
      context.selectedExcitationDissipationAbsentAt
    stationaryFrictionlessRelativeMotionAt :=
      context.stationaryFrictionlessRelativeMotionAt
  }

/--
The unique subthreshold model fixed by the context's seven selected physical
values and fifteen route-defining relation families.
-/
def selectedModel :
    SubthresholdExcitationModel
      Description System ExcitationContent Spectrum Velocity Threshold
        Regime :=
  context.modelAt
    context.selectedDescription context.selectedSystem
      context.selectedExcitationContent context.selectedSpectrum
        context.selectedRelativeVelocity context.selectedThreshold
          context.selectedRegime

def SelectedSubthresholdExcitationSemanticsAt
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) : Prop :=
  model = context.selectedModel

def ExcitationSpectrumSetupAt
    (_context :
      SubthresholdExcitationStabilityContext
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime)
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) : Prop :=
  model.ExcitationSpectrumSetup

/--
The positive energy-per-momentum threshold is a paper-local calculation, not
a consequence of merely naming an excitation spectrum.
-/
def EnergyMomentumThresholdCalculationAt
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) : Prop :=
  context.ExcitationSpectrumSetupAt model →
    model.energyPerMomentumBoundedBelowByAt
        model.excitationContent model.spectrum model.threshold model.system
          model.regime ∧
      model.thresholdPositiveAt model.threshold model.regime

def SubthresholdMotionSetupAt
    (_context :
      SubthresholdExcitationStabilityContext
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime)
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) : Prop :=
  model.SubthresholdMotionSetup

/--
The inhabited physical setup needed to ground the selected model. It fixes
the context-owned model and requires both its elementary-excitation spectrum
and the actual selected relative motion below the selected threshold. The
threshold calculation and every stability output remain outside this setup.
-/
def SelectedSubthresholdSetupAt
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) : Prop :=
  context.SelectedSubthresholdExcitationSemanticsAt model ∧
    context.ExcitationSpectrumSetupAt model ∧
      context.SubthresholdMotionSetupAt model

/--
The moving-frame calculation must consume the spectral lower bound and the
actual subthreshold speed. Its exact output is positive moving-frame
excitation energy and exclusion of the selected energy-lowering creation
channel.
-/
def MovingExcitationCalculationAt
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) : Prop :=
  context.ExcitationSpectrumSetupAt model →
    model.energyPerMomentumBoundedBelowByAt
        model.excitationContent model.spectrum model.threshold model.system
          model.regime →
      model.thresholdPositiveAt model.threshold model.regime →
        context.SubthresholdMotionSetupAt model →
          model.movingFrameExcitationEnergiesPositiveAt
              model.excitationContent model.spectrum model.relativeVelocity
                model.threshold model.system model.regime ∧
            model.selectedExcitationCreationForbiddenAt
              model.excitationContent model.spectrum model.relativeVelocity
                model.system model.regime

/--
Removing the selected excitation-mediated momentum-transfer and dissipation
channel is a distinct paper-local physical calculation.
-/
def SelectedDissipationCalculationAt
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) : Prop :=
  context.ExcitationSpectrumSetupAt model →
    model.selectedExcitationCreationForbiddenAt
        model.excitationContent model.spectrum model.relativeVelocity
          model.system model.regime →
      model.selectedExcitationMomentumTransferAbsentAt
          model.excitationContent model.spectrum model.relativeVelocity
            model.system model.regime ∧
        model.selectedExcitationDissipationAbsentAt
          model.excitationContent model.spectrum model.relativeVelocity
            model.system model.regime

/--
The physical identification of the selected channel result with stationary
frictionless relative motion remains explicit.
-/
def FrictionlessMotionInterpretationAt
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) : Prop :=
  context.ExcitationSpectrumSetupAt model →
    context.SubthresholdMotionSetupAt model →
      model.selectedExcitationDissipationAbsentAt
          model.excitationContent model.spectrum model.relativeVelocity
            model.system model.regime →
        model.stationaryFrictionlessRelativeMotionAt
          model.excitationContent model.relativeVelocity model.system
            model.regime

def TechnicalRouteApplicableAt
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) : Prop :=
  context.ExcitationSpectrumSetupAt model ∧
    context.EnergyMomentumThresholdCalculationAt model ∧
      context.SubthresholdMotionSetupAt model ∧
        context.MovingExcitationCalculationAt model ∧
          context.SelectedDissipationCalculationAt model ∧
            context.FrictionlessMotionInterpretationAt model

def SubthresholdExcitationRouteApplicableAt
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) : Prop :=
  context.SelectedSubthresholdExcitationSemanticsAt model ∧
    context.TechnicalRouteApplicableAt model

/--
The output-led shared conclusion retains exact selected semantics and every
direct physical output of the inhabited selected-excitation route.
Implication-valued calculation contracts can be reconstructed from these
outputs, but are not stored in the established result. It says nothing about
channels not represented by the selected elementary-excitation spectrum.
-/
def EstablishedSubthresholdExcitationStabilityAt
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) : Prop :=
  context.SelectedSubthresholdExcitationSemanticsAt model ∧
    model.NonvacuousSubthresholdExcitationStabilityAt

/--
Structural-explanation semantics for the complete selected excitation route.
A candidate satisfies the typed constraint only when it is the selected
model and its spectrum, threshold, moving-frame, dissipation, and physical
interpretation steps are all applicable. The explained phenomenon is the
corresponding scoped stationary frictionless relative motion.
-/
def toStructuralExplanationContext
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) :
    StructuralExplanationContext
      (SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime)
      (SubthresholdExcitationConstraint
        Description System ExcitationContent Spectrum Velocity Threshold)
      (StationaryFrictionlessMotionPhenomenon
        System ExcitationContent Velocity)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedSubthresholdConstraint ∧
        regime = model.regime ∧
          context.SubthresholdExcitationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedFrictionlessMotionPhenomenon ∧
        regime = model.regime ∧
          candidate.stationaryFrictionlessRelativeMotionAt
            phenomenon.excitationContent phenomenon.relativeVelocity
              phenomenon.system regime

/--
The complete selected excitation constraint structurally explains the
selected stationary frictionless relative motion.
-/
def DirectStructuralFrictionlessMotionExplanationAt
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedFrictionlessMotionPhenomenon model.regime

/-!
Source-sensitive structural semantics. The selected model, ordinary
excitation constraint, complete technical route, and explained phenomenon
agree with the neutral projection. Constraint satisfaction additionally
requires one independently realized paper-local derivation, so the shared
subthreshold endpoint does not identify Landau's phenomenological
phonon-roton wall route with Bogoliubov's microscopic weak-gas route.
-/
def toSourceSensitiveStructuralExplanationContext
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime)
      (SubthresholdExcitationDerivationConstraint
        Description System ExcitationContent Spectrum Velocity Threshold
          Derivation)
      (StationaryFrictionlessMotionPhenomenon
        System ExcitationContent Velocity)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedSubthresholdExcitationDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.SubthresholdExcitationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedFrictionlessMotionPhenomenon ∧
        regime = model.regime ∧
          candidate.stationaryFrictionlessRelativeMotionAt
            phenomenon.excitationContent phenomenon.relativeVelocity
              phenomenon.system regime

/-- A source-sensitive explanation of the selected frictionless motion. -/
def DirectSourceStructuralFrictionlessMotionExplanationAt
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedFrictionlessMotionPhenomenon model.regime

theorem
    established_subthreshold_excitation_stability_iff_selected_and_nonvacuous
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime} :
    context.EstablishedSubthresholdExcitationStabilityAt model ↔
      context.SelectedSubthresholdExcitationSemanticsAt model ∧
        model.NonvacuousSubthresholdExcitationStabilityAt := by
  rfl

def claimHoldsAt
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) :
    SubthresholdExcitationClaim → Prop
  | .selectedSubthresholdExcitationSemantics =>
      context.SelectedSubthresholdExcitationSemanticsAt model
  | .selectedSpectrumSetup =>
      context.ExcitationSpectrumSetupAt model
  | .thresholdCalculation =>
      context.EnergyMomentumThresholdCalculationAt model
  | .positiveEnergyMomentumThreshold =>
      model.energyPerMomentumBoundedBelowByAt
          model.excitationContent model.spectrum model.threshold model.system
            model.regime ∧
        model.thresholdPositiveAt model.threshold model.regime
  | .subthresholdMotionSetup =>
      context.SubthresholdMotionSetupAt model
  | .movingExcitationCalculation =>
      context.MovingExcitationCalculationAt model
  | .positiveMovingFrameExcitationEnergy =>
      model.movingFrameExcitationEnergiesPositiveAt
        model.excitationContent model.spectrum model.relativeVelocity
          model.threshold model.system model.regime
  | .selectedExcitationCreationForbidden =>
      model.selectedExcitationCreationForbiddenAt
        model.excitationContent model.spectrum model.relativeVelocity
          model.system model.regime
  | .selectedDissipationCalculation =>
      context.SelectedDissipationCalculationAt model
  | .selectedMomentumTransferAbsent =>
      model.selectedExcitationMomentumTransferAbsentAt
        model.excitationContent model.spectrum model.relativeVelocity
          model.system model.regime
  | .selectedDissipationAbsent =>
      model.selectedExcitationDissipationAbsentAt
        model.excitationContent model.spectrum model.relativeVelocity
          model.system model.regime
  | .frictionlessMotionInterpretation =>
      context.FrictionlessMotionInterpretationAt model
  | .stationaryFrictionlessRelativeMotion =>
      model.stationaryFrictionlessRelativeMotionAt
        model.excitationContent model.relativeVelocity model.system
          model.regime
  | .routeApplicable =>
      context.SubthresholdExcitationRouteApplicableAt model
  | .establishedSubthresholdStability =>
      context.EstablishedSubthresholdExcitationStabilityAt model

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) :
    SubthresholdExcitationTheory
      Theory Description System ExcitationContent Spectrum Velocity Threshold
        Regime :=
  ⟨theory, model⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) :
    SubthresholdExcitationWorld
      World Description System ExcitationContent Spectrum Velocity Threshold
        Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SubthresholdExcitationInterpretation
        Theory World Description System ExcitationContent Spectrum Velocity
          Threshold Regime) :
    TheoryModelContext
      (SubthresholdExcitationWorld
        World Description System ExcitationContent Spectrum Velocity Threshold
          Regime)
      (SubthresholdExcitationTheory
        Theory Description System ExcitationContent Spectrum Velocity Threshold
          Regime)
      (SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime)
      SubthresholdExcitationClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedSubthresholdExcitationSemanticsAt model ∧
        context.SelectedSubthresholdSetupAt model ∧
          interpretation.theoryUsesSubthresholdExcitationModel
            theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedSubthresholdExcitationSemanticsAt model ∧
        context.SelectedSubthresholdSetupAt model ∧
          interpretation.subthresholdExcitationModelRepresentsWorld
            model representedWorld.world
  modelEntails model claim _ :=
    context.SelectedSubthresholdExcitationSemanticsAt model ∧
      context.claimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesSubthresholdExcitationModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim
        theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.subthresholdExcitationModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SubthresholdExcitationInterpretation
        Theory World Description System ExcitationContent Spectrum Velocity
          Threshold Regime)
    (theory : Theory)
    (world : World)
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (theoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (worldAt world model) ())

def TheoryModelGroundedSubthresholdExcitationStabilityAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SubthresholdExcitationInterpretation
        Theory World Description System ExcitationContent Spectrum Velocity
          Threshold Regime)
    (theory : Theory)
    (world : World)
    (model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime) : Prop :=
  context.EstablishedSubthresholdExcitationStabilityAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculations_and_interpretation_make_route_applicable
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    (selected :
      context.SelectedSubthresholdExcitationSemanticsAt model)
    (setup : context.ExcitationSpectrumSetupAt model)
    (threshold : context.EnergyMomentumThresholdCalculationAt model)
    (motion : context.SubthresholdMotionSetupAt model)
    (moving : context.MovingExcitationCalculationAt model)
    (dissipation : context.SelectedDissipationCalculationAt model)
    (interpretation : context.FrictionlessMotionInterpretationAt model) :
    context.SubthresholdExcitationRouteApplicableAt model :=
  ⟨selected, setup, threshold, motion, moving, dissipation, interpretation⟩

theorem applicable_route_establishes_subthreshold_excitation_stability
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    (applicable :
      context.SubthresholdExcitationRouteApplicableAt model) :
    context.EstablishedSubthresholdExcitationStabilityAt model := by
  rcases applicable with
    ⟨selected, setup, thresholdCalculation, motion, movingCalculation,
      dissipationCalculation, interpretation⟩
  rcases thresholdCalculation setup with ⟨thresholdBound, positiveThreshold⟩
  rcases movingCalculation setup thresholdBound positiveThreshold motion with
    ⟨positiveMovingEnergy, creationForbidden⟩
  rcases dissipationCalculation setup creationForbidden with
    ⟨momentumTransferAbsent, dissipationAbsent⟩
  have frictionless := interpretation setup motion dissipationAbsent
  exact
    ⟨selected, setup, thresholdBound, positiveThreshold, motion,
      positiveMovingEnergy,
      creationForbidden, momentumTransferAbsent, dissipationAbsent,
      frictionless⟩

/-- The applicable route directly exposes the inhabited model-native result. -/
theorem applicable_route_exhibits_nonvacuous_subthreshold_excitation_stability
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    (applicable :
      context.SubthresholdExcitationRouteApplicableAt model) :
    model.NonvacuousSubthresholdExcitationStabilityAt :=
  (context.applicable_route_establishes_subthreshold_excitation_stability
    applicable).2

/--
The complete selected technical route is a satisfied structural constraint
that necessitates the selected frictionless-motion phenomenon. Each link of
the energy, moving-frame, dissipation, and interpretation chain remains
logically active through `SubthresholdExcitationRouteApplicableAt`.
-/
theorem applicable_route_realizes_structural_frictionless_motion_explanation
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    (applicable :
      context.SubthresholdExcitationRouteApplicableAt model) :
    context.DirectStructuralFrictionlessMotionExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedSubthresholdConstraint
        model.selectedFrictionlessMotionPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        (context
          |>.applicable_route_exhibits_nonvacuous_subthreshold_excitation_stability
            candidateRoute).2.2.2.2.2.2.2.2⟩

/-!
A realized paper-local derivation and the complete applicable route yield the
source-sensitive structural explanation directly, without consuming an
established shared stability result or the ordinary structural explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_frictionless_motion_explanation
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.SubthresholdExcitationRouteApplicableAt model) :
    context.DirectSourceStructuralFrictionlessMotionExplanationAt
      model sourceDerivation derivationObtains := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toSourceSensitiveStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model
      (model.selectedSubthresholdExcitationDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedFrictionlessMotionPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, _source, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        (context
          |>.applicable_route_exhibits_nonvacuous_subthreshold_excitation_stability
            candidateRoute).2.2.2.2.2.2.2.2⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_frictionless_motion_explanation_exposes_derivation
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralFrictionlessMotionExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary selected-
channel frictionless-motion explanation. The complete subthreshold route and
scoped phenomenon remain fixed; only the independently realized source
derivation is discarded.
-/
theorem
    source_structural_frictionless_motion_explanation_entails_ordinary_explanation
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralFrictionlessMotionExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralFrictionlessMotionExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context.applicable_route_realizes_structural_frictionless_motion_explanation
      satisfies.2.2.2.2

/--
An established selected-channel route projects to its direct model-native
result without importing the context's equality certificate or strengthening
the conclusion to universal absence of dissipation.
-/
theorem
    established_stability_exhibits_nonvacuous_subthreshold_excitation_stability
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    (established :
      context.EstablishedSubthresholdExcitationStabilityAt model) :
    model.NonvacuousSubthresholdExcitationStabilityAt :=
  established.2

theorem established_stability_exposes_selected_semantics
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    (established :
      context.EstablishedSubthresholdExcitationStabilityAt model) :
    context.SelectedSubthresholdExcitationSemanticsAt model :=
  established.1

theorem established_stability_exposes_complete_route
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    (established :
      context.EstablishedSubthresholdExcitationStabilityAt model) :
    context.SubthresholdExcitationRouteApplicableAt model := by
  rcases established with
    ⟨selected, setup, thresholdBound, positiveThreshold, motion,
      positiveMovingEnergy, creationForbidden, momentumTransferAbsent,
      dissipationAbsent, frictionless⟩
  have thresholdCalculation :
      context.EnergyMomentumThresholdCalculationAt model :=
    fun _setup => ⟨thresholdBound, positiveThreshold⟩
  have movingCalculation : context.MovingExcitationCalculationAt model :=
    fun _setup _thresholdBound _positiveThreshold _motion =>
      ⟨positiveMovingEnergy, creationForbidden⟩
  have dissipationCalculation :
      context.SelectedDissipationCalculationAt model :=
    fun _setup _creationForbidden =>
      ⟨momentumTransferAbsent, dissipationAbsent⟩
  have interpretation : context.FrictionlessMotionInterpretationAt model :=
    fun _setup _motion _dissipationAbsent => frictionless
  exact
    ⟨selected, setup, thresholdCalculation, motion, movingCalculation,
      dissipationCalculation, interpretation⟩

/--
An established selected-channel result reconstructs its complete technical
route and therefore realizes the corresponding structural explanation.
-/
theorem established_stability_realizes_structural_frictionless_motion_explanation
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    (established :
      context.EstablishedSubthresholdExcitationStabilityAt model) :
    context.DirectStructuralFrictionlessMotionExplanationAt model :=
  context.applicable_route_realizes_structural_frictionless_motion_explanation
    (context.established_stability_exposes_complete_route established)

theorem established_stability_exposes_threshold_and_motion
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    (established :
      context.EstablishedSubthresholdExcitationStabilityAt model) :
    model.energyPerMomentumBoundedBelowByAt
        model.excitationContent model.spectrum model.threshold model.system
          model.regime ∧
      model.thresholdPositiveAt model.threshold model.regime ∧
        context.SubthresholdMotionSetupAt model :=
  ⟨established.2.2.1, established.2.2.2.1, established.2.2.2.2.1⟩

theorem established_stability_exposes_selected_channel_outputs
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    (established :
      context.EstablishedSubthresholdExcitationStabilityAt model) :
    model.movingFrameExcitationEnergiesPositiveAt
        model.excitationContent model.spectrum model.relativeVelocity
          model.threshold model.system model.regime ∧
      model.selectedExcitationCreationForbiddenAt
          model.excitationContent model.spectrum model.relativeVelocity
            model.system model.regime ∧
        model.selectedExcitationMomentumTransferAbsentAt
            model.excitationContent model.spectrum model.relativeVelocity
              model.system model.regime ∧
          model.selectedExcitationDissipationAbsentAt
              model.excitationContent model.spectrum model.relativeVelocity
                model.system model.regime ∧
            model.stationaryFrictionlessRelativeMotionAt
              model.excitationContent model.relativeVelocity model.system
                model.regime :=
  ⟨established.2.2.2.2.2.1, established.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2.2.2⟩

theorem established_stability_realizes_every_shared_claim
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    (established :
      context.EstablishedSubthresholdExcitationStabilityAt model) :
    ∀ claim, context.claimHoldsAt model claim := by
  rcases established with
    ⟨selected, setup, thresholdBound, positiveThreshold, motion,
      positiveMovingEnergy, creationForbidden, momentumTransferAbsent,
      dissipationAbsent, frictionless⟩
  have thresholdCalculation :
      context.EnergyMomentumThresholdCalculationAt model :=
    fun _setup => ⟨thresholdBound, positiveThreshold⟩
  have movingCalculation : context.MovingExcitationCalculationAt model :=
    fun _setup _thresholdBound _positiveThreshold _motion =>
      ⟨positiveMovingEnergy, creationForbidden⟩
  have dissipationCalculation :
      context.SelectedDissipationCalculationAt model :=
    fun _setup _creationForbidden =>
      ⟨momentumTransferAbsent, dissipationAbsent⟩
  have interpretation : context.FrictionlessMotionInterpretationAt model :=
    fun _setup _motion _dissipationAbsent => frictionless
  have route : context.SubthresholdExcitationRouteApplicableAt model :=
    ⟨selected, setup, thresholdCalculation, motion, movingCalculation,
      dissipationCalculation, interpretation⟩
  have establishedResult :
      context.EstablishedSubthresholdExcitationStabilityAt model :=
    ⟨selected, setup, thresholdBound, positiveThreshold, motion,
      positiveMovingEnergy, creationForbidden, momentumTransferAbsent,
      dissipationAbsent, frictionless⟩
  intro claim
  cases claim with
  | selectedSubthresholdExcitationSemantics => exact selected
  | selectedSpectrumSetup => exact setup
  | thresholdCalculation => exact thresholdCalculation
  | positiveEnergyMomentumThreshold =>
      exact ⟨thresholdBound, positiveThreshold⟩
  | subthresholdMotionSetup => exact motion
  | movingExcitationCalculation => exact movingCalculation
  | positiveMovingFrameExcitationEnergy => exact positiveMovingEnergy
  | selectedExcitationCreationForbidden => exact creationForbidden
  | selectedDissipationCalculation => exact dissipationCalculation
  | selectedMomentumTransferAbsent => exact momentumTransferAbsent
  | selectedDissipationAbsent => exact dissipationAbsent
  | frictionlessMotionInterpretation => exact interpretation
  | stationaryFrictionlessRelativeMotion => exact frictionless
  | routeApplicable => exact route
  | establishedSubthresholdStability => exact establishedResult

/--
Ground an exactly selected model through an inhabited spectrum-and-motion
setup and explicit paper-local theory and world bridges. The positive
threshold, moving-frame calculation, selected dissipation calculation, and
frictionless interpretation remain independent of grounding.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SubthresholdExcitationInterpretation
        Theory World Description System ExcitationContent Spectrum Velocity
          Threshold Regime)
    {theory : Theory}
    {world : World}
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    (selected :
      context.SelectedSubthresholdExcitationSemanticsAt model)
    (setup : context.SelectedSubthresholdSetupAt model)
    (theoryUse :
      interpretation.theoryUsesSubthresholdExcitationModel theory model)
    (worldRepresentation :
      interpretation.subthresholdExcitationModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (theoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (worldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUse⟩
    · intro claim conclusion
      exact ⟨theoryUse, theoryTransfer claim conclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, worldRepresentation⟩
    · intro claim conclusion
      exact ⟨worldRepresentation, worldTransfer claim conclusion.2⟩

theorem established_stability_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SubthresholdExcitationInterpretation
        Theory World Description System ExcitationContent Spectrum Velocity
          Threshold Regime)
    {theory : Theory}
    {world : World}
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    (established :
      context.EstablishedSubthresholdExcitationStabilityAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedSubthresholdExcitationStabilityAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_stability_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SubthresholdExcitationInterpretation
        Theory World Description System ExcitationContent Spectrum Velocity
          Threshold Regime}
    {theory : Theory}
    {world : World}
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    (grounded :
      context.TheoryModelGroundedSubthresholdExcitationStabilityAt
        interpretation theory world model) :
    context.SubthresholdExcitationRouteApplicableAt model :=
  context.established_stability_exposes_complete_route grounded.1

theorem grounded_stability_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SubthresholdExcitationInterpretation
        Theory World Description System ExcitationContent Spectrum Velocity
          Threshold Regime}
    {theory : Theory}
    {world : World}
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    (grounded :
      context.TheoryModelGroundedSubthresholdExcitationStabilityAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_stability_transfers_every_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SubthresholdExcitationInterpretation
        Theory World Description System ExcitationContent Spectrum Velocity
          Threshold Regime}
    {theory : Theory}
    {world : World}
    {model :
      SubthresholdExcitationModel
        Description System ExcitationContent Spectrum Velocity Threshold
          Regime}
    (grounded :
      context.TheoryModelGroundedSubthresholdExcitationStabilityAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (theoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (worldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_stability_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (theoryAt theory model) claim () modelConclusion
          grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (worldAt world model) claim () modelConclusion
          grounded.2.2⟩

namespace Countermodels

def setupWithoutThreshold :
    SubthresholdExcitationStabilityContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedExcitationContent := ()
  selectedSpectrum := ()
  selectedRelativeVelocity := ()
  selectedThreshold := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  descriptionModelsSystemAt := fun _ _ _ => True
  elementaryExcitationSpectrumAt := fun _ _ _ => True
  selectedExcitationContentAt := fun _ _ _ _ => True
  nonzeroMomentumExcitationsCoveredAt := fun _ _ _ => True
  excitationEnergiesPositiveAt := fun _ _ _ => True
  energyPerMomentumBoundedBelowByAt := fun _ _ _ _ _ => False
  thresholdPositiveAt := fun _ _ => False
  relativeMotionSelectedAt := fun _ _ _ _ => True
  relativeSpeedBelowThresholdAt := fun _ _ _ => True
  movingFrameExcitationEnergiesPositiveAt := fun _ _ _ _ _ _ => False
  selectedExcitationCreationForbiddenAt := fun _ _ _ _ _ => False
  selectedExcitationMomentumTransferAbsentAt := fun _ _ _ _ _ => False
  selectedExcitationDissipationAbsentAt := fun _ _ _ _ _ => False
  stationaryFrictionlessRelativeMotionAt := fun _ _ _ _ => False
  allDissipationMechanismsAbsentAt := fun _ _ _ => False

def unitModel
    (context :
      SubthresholdExcitationStabilityContext
        Unit Unit Unit Unit Unit Unit Unit) :
    SubthresholdExcitationModel Unit Unit Unit Unit Unit Unit Unit :=
  context.selectedModel

theorem a_selected_excitation_spectrum_does_not_supply_a_positive_threshold :
    setupWithoutThreshold.ExcitationSpectrumSetupAt
        (unitModel setupWithoutThreshold) ∧
      ¬setupWithoutThreshold.EnergyMomentumThresholdCalculationAt
        (unitModel setupWithoutThreshold) := by
  constructor
  · exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  · intro calculation
    exact
      (calculation
        ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩).1

def thresholdWithoutSlowMotion :
    SubthresholdExcitationStabilityContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedExcitationContent := ()
  selectedSpectrum := ()
  selectedRelativeVelocity := ()
  selectedThreshold := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  descriptionModelsSystemAt := fun _ _ _ => True
  elementaryExcitationSpectrumAt := fun _ _ _ => True
  selectedExcitationContentAt := fun _ _ _ _ => True
  nonzeroMomentumExcitationsCoveredAt := fun _ _ _ => True
  excitationEnergiesPositiveAt := fun _ _ _ => True
  energyPerMomentumBoundedBelowByAt := fun _ _ _ _ _ => True
  thresholdPositiveAt := fun _ _ => True
  relativeMotionSelectedAt := fun _ _ _ _ => True
  relativeSpeedBelowThresholdAt := fun _ _ _ => False
  movingFrameExcitationEnergiesPositiveAt := fun _ _ _ _ _ _ => False
  selectedExcitationCreationForbiddenAt := fun _ _ _ _ _ => False
  selectedExcitationMomentumTransferAbsentAt := fun _ _ _ _ _ => False
  selectedExcitationDissipationAbsentAt := fun _ _ _ _ _ => False
  stationaryFrictionlessRelativeMotionAt := fun _ _ _ _ => False
  allDissipationMechanismsAbsentAt := fun _ _ _ => False

theorem a_positive_threshold_does_not_supply_subthreshold_motion :
    thresholdWithoutSlowMotion.EnergyMomentumThresholdCalculationAt
        (unitModel thresholdWithoutSlowMotion) ∧
      ¬thresholdWithoutSlowMotion.SubthresholdMotionSetupAt
        (unitModel thresholdWithoutSlowMotion) := by
  constructor
  · intro _
    exact ⟨trivial, trivial⟩
  · intro motion
    exact motion.2

def selectedChannelOnly :
    SubthresholdExcitationStabilityContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedExcitationContent := ()
  selectedSpectrum := ()
  selectedRelativeVelocity := ()
  selectedThreshold := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  descriptionModelsSystemAt := fun _ _ _ => True
  elementaryExcitationSpectrumAt := fun _ _ _ => True
  selectedExcitationContentAt := fun _ _ _ _ => True
  nonzeroMomentumExcitationsCoveredAt := fun _ _ _ => True
  excitationEnergiesPositiveAt := fun _ _ _ => True
  energyPerMomentumBoundedBelowByAt := fun _ _ _ _ _ => True
  thresholdPositiveAt := fun _ _ => True
  relativeMotionSelectedAt := fun _ _ _ _ => True
  relativeSpeedBelowThresholdAt := fun _ _ _ => True
  movingFrameExcitationEnergiesPositiveAt := fun _ _ _ _ _ _ => True
  selectedExcitationCreationForbiddenAt := fun _ _ _ _ _ => True
  selectedExcitationMomentumTransferAbsentAt := fun _ _ _ _ _ => True
  selectedExcitationDissipationAbsentAt := fun _ _ _ _ _ => True
  stationaryFrictionlessRelativeMotionAt := fun _ _ _ _ => True
  allDissipationMechanismsAbsentAt := fun _ _ _ => False

theorem selected_excitation_stability_does_not_exclude_every_dissipation_mechanism :
    selectedChannelOnly.EstablishedSubthresholdExcitationStabilityAt
        (unitModel selectedChannelOnly) ∧
      ¬selectedChannelOnly.allDissipationMechanismsAbsentAt () () () := by
  have setup :
      selectedChannelOnly.ExcitationSpectrumSetupAt
        (unitModel selectedChannelOnly) :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  have applicable :
      selectedChannelOnly.SubthresholdExcitationRouteApplicableAt
        (unitModel selectedChannelOnly) :=
    ⟨rfl, setup,
      (fun _ => ⟨trivial, trivial⟩),
      ⟨trivial, trivial⟩,
      (fun _ _ _ _ => ⟨trivial, trivial⟩),
      (fun _ _ => ⟨trivial, trivial⟩),
      (fun _ _ _ => trivial)⟩
  exact
    ⟨selectedChannelOnly
        |>.applicable_route_establishes_subthreshold_excitation_stability
          applicable,
      id⟩

theorem selected_channel_only_exhibits_nonvacuous_subthreshold_stability :
    (unitModel selectedChannelOnly)
      |>.NonvacuousSubthresholdExcitationStabilityAt :=
  selectedChannelOnly
    |>.established_stability_exhibits_nonvacuous_subthreshold_excitation_stability
      selected_excitation_stability_does_not_exclude_every_dissipation_mechanism.1

theorem selected_channel_stability_structurally_explains_motion_without_universal_dissipation_claim :
    selectedChannelOnly.DirectStructuralFrictionlessMotionExplanationAt
        (unitModel selectedChannelOnly) ∧
      ¬selectedChannelOnly.allDissipationMechanismsAbsentAt () () () :=
  ⟨selectedChannelOnly
      |>.established_stability_realizes_structural_frictionless_motion_explanation
        selected_excitation_stability_does_not_exclude_every_dissipation_mechanism.1,
    selected_excitation_stability_does_not_exclude_every_dissipation_mechanism.2⟩

/-!
The common selected route, established endpoint, and ordinary structural
explanation do not determine whether Landau's or Bogoliubov's paper-local
derivation obtained.
-/
theorem
    completed_subthreshold_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    selectedChannelOnly.EstablishedSubthresholdExcitationStabilityAt
        (unitModel selectedChannelOnly) ∧
      selectedChannelOnly.SubthresholdExcitationRouteApplicableAt
          (unitModel selectedChannelOnly) ∧
        selectedChannelOnly.DirectStructuralFrictionlessMotionExplanationAt
            (unitModel selectedChannelOnly) ∧
          ¬selectedChannelOnly.DirectSourceStructuralFrictionlessMotionExplanationAt
            (unitModel selectedChannelOnly) () (fun _ : Unit => False) := by
  have established :=
    selected_excitation_stability_does_not_exclude_every_dissipation_mechanism.1
  have route :=
    selectedChannelOnly.established_stability_exposes_complete_route established
  refine
    ⟨established, route,
      selected_channel_stability_structurally_explains_motion_without_universal_dissipation_claim.1,
      ?_⟩
  intro sourced
  exact
    selectedChannelOnly
      |>.source_structural_frictionless_motion_explanation_exposes_derivation
        sourced

/--
All spectral, threshold, moving-frame, and selected-dissipation calculations
hold, but the final physical interpretation is false. This separates a
completed energy-channel calculation from a structural explanation of
frictionless motion.
-/
def energeticChainWithoutFrictionlessInterpretation :
    SubthresholdExcitationStabilityContext
      Unit Unit Unit Unit Unit Unit Unit :=
  { selectedChannelOnly with
    stationaryFrictionlessRelativeMotionAt := fun _ _ _ _ => False }

theorem selected_channel_calculations_without_physical_interpretation_do_not_structurally_explain_motion :
    energeticChainWithoutFrictionlessInterpretation.ExcitationSpectrumSetupAt
        (unitModel energeticChainWithoutFrictionlessInterpretation) ∧
      energeticChainWithoutFrictionlessInterpretation.EnergyMomentumThresholdCalculationAt
          (unitModel energeticChainWithoutFrictionlessInterpretation) ∧
        energeticChainWithoutFrictionlessInterpretation.SubthresholdMotionSetupAt
            (unitModel energeticChainWithoutFrictionlessInterpretation) ∧
          energeticChainWithoutFrictionlessInterpretation.MovingExcitationCalculationAt
              (unitModel energeticChainWithoutFrictionlessInterpretation) ∧
            energeticChainWithoutFrictionlessInterpretation.SelectedDissipationCalculationAt
                (unitModel energeticChainWithoutFrictionlessInterpretation) ∧
              ¬energeticChainWithoutFrictionlessInterpretation.FrictionlessMotionInterpretationAt
                  (unitModel energeticChainWithoutFrictionlessInterpretation) ∧
                ¬energeticChainWithoutFrictionlessInterpretation.DirectStructuralFrictionlessMotionExplanationAt
                  (unitModel energeticChainWithoutFrictionlessInterpretation) := by
  let context := energeticChainWithoutFrictionlessInterpretation
  let model := unitModel context
  have setup : context.ExcitationSpectrumSetupAt model :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  have motion : context.SubthresholdMotionSetupAt model :=
    ⟨trivial, trivial⟩
  have noInterpretation :
      ¬context.FrictionlessMotionInterpretationAt model := by
    intro interpretation
    exact interpretation setup motion trivial
  refine
    ⟨setup, (fun _ => ⟨trivial, trivial⟩), motion,
      (fun _ _ _ _ => ⟨trivial, trivial⟩),
      (fun _ _ => ⟨trivial, trivial⟩), noInterpretation, ?_⟩
  intro explanation
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedFrictionlessMotionPhenomenon model.regime explanation
  exact obtains.2.2.2

def contentSensitive :
    SubthresholdExcitationStabilityContext
      Unit Unit Bool Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedExcitationContent := true
  selectedSpectrum := ()
  selectedRelativeVelocity := ()
  selectedThreshold := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  descriptionModelsSystemAt := fun _ _ _ => True
  elementaryExcitationSpectrumAt := fun _ _ _ => True
  selectedExcitationContentAt := fun content _ _ _ => content = true
  nonzeroMomentumExcitationsCoveredAt := fun _ _ _ => True
  excitationEnergiesPositiveAt := fun _ _ _ => True
  energyPerMomentumBoundedBelowByAt := fun _ _ _ _ _ => True
  thresholdPositiveAt := fun _ _ => True
  relativeMotionSelectedAt := fun _ _ _ _ => True
  relativeSpeedBelowThresholdAt := fun _ _ _ => True
  movingFrameExcitationEnergiesPositiveAt := fun _ _ _ _ _ _ => True
  selectedExcitationCreationForbiddenAt := fun _ _ _ _ _ => True
  selectedExcitationMomentumTransferAbsentAt := fun _ _ _ _ _ => True
  selectedExcitationDissipationAbsentAt := fun _ _ _ _ _ => True
  stationaryFrictionlessRelativeMotionAt := fun _ _ _ _ => True
  allDissipationMechanismsAbsentAt := fun _ _ _ => False

def selectedContentModel :
    SubthresholdExcitationModel Unit Unit Bool Unit Unit Unit Unit :=
  contentSensitive.selectedModel

def unselectedContentModel :
    SubthresholdExcitationModel Unit Unit Bool Unit Unit Unit Unit :=
  contentSensitive.modelAt () () false () () () ()

theorem the_selected_excitation_content_is_not_semantically_inert :
    contentSensitive.EstablishedSubthresholdExcitationStabilityAt
        selectedContentModel ∧
      ¬contentSensitive.EstablishedSubthresholdExcitationStabilityAt
        unselectedContentModel := by
  have setup :
      contentSensitive.ExcitationSpectrumSetupAt selectedContentModel :=
    ⟨trivial, trivial, trivial, rfl, trivial, trivial⟩
  have applicable :
      contentSensitive.SubthresholdExcitationRouteApplicableAt
        selectedContentModel :=
    ⟨rfl, setup,
      (fun _ => ⟨trivial, trivial⟩),
      ⟨trivial, trivial⟩,
      (fun _ _ _ _ => ⟨trivial, trivial⟩),
      (fun _ _ => ⟨trivial, trivial⟩),
      (fun _ _ _ => trivial)⟩
  constructor
  · exact
      contentSensitive
        |>.applicable_route_establishes_subthreshold_excitation_stability
          applicable
  · intro established
    have falseSelection :=
      established.2.1.2.2.2.1
    exact (by decide : false ≠ true) falseSelection

def falseInterpretation :
    SubthresholdExcitationInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesSubthresholdExcitationModel := fun _ _ => False
  subthresholdExcitationModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_technical_route_does_not_supply_theory_model_grounding
    (_established :
      selectedChannelOnly.EstablishedSubthresholdExcitationStabilityAt
        (unitModel selectedChannelOnly)) :
    ¬selectedChannelOnly.TheoryModelGroundingAt
      falseInterpretation () () (unitModel selectedChannelOnly) := by
  intro grounding
  exact grounding.1.1.2.2.2

def noTechnicalRoute :
    SubthresholdExcitationStabilityContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedExcitationContent := ()
  selectedSpectrum := ()
  selectedRelativeVelocity := ()
  selectedThreshold := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => False
  descriptionModelsSystemAt := fun _ _ _ => False
  elementaryExcitationSpectrumAt := fun _ _ _ => False
  selectedExcitationContentAt := fun _ _ _ _ => False
  nonzeroMomentumExcitationsCoveredAt := fun _ _ _ => False
  excitationEnergiesPositiveAt := fun _ _ _ => False
  energyPerMomentumBoundedBelowByAt := fun _ _ _ _ _ => False
  thresholdPositiveAt := fun _ _ => False
  relativeMotionSelectedAt := fun _ _ _ _ => False
  relativeSpeedBelowThresholdAt := fun _ _ _ => False
  movingFrameExcitationEnergiesPositiveAt := fun _ _ _ _ _ _ => False
  selectedExcitationCreationForbiddenAt := fun _ _ _ _ _ => False
  selectedExcitationMomentumTransferAbsentAt := fun _ _ _ _ _ => False
  selectedExcitationDissipationAbsentAt := fun _ _ _ _ _ => False
  stationaryFrictionlessRelativeMotionAt := fun _ _ _ _ => False
  allDissipationMechanismsAbsentAt := fun _ _ _ => False

theorem vacuous_calculation_contracts_without_setup_do_not_establish_stability :
    (¬noTechnicalRoute.ExcitationSpectrumSetupAt
        (unitModel noTechnicalRoute)) ∧
      noTechnicalRoute.EnergyMomentumThresholdCalculationAt
          (unitModel noTechnicalRoute) ∧
        noTechnicalRoute.MovingExcitationCalculationAt
            (unitModel noTechnicalRoute) ∧
          noTechnicalRoute.SelectedDissipationCalculationAt
              (unitModel noTechnicalRoute) ∧
            noTechnicalRoute.FrictionlessMotionInterpretationAt
                (unitModel noTechnicalRoute) ∧
              ¬((unitModel noTechnicalRoute)
                  |>.NonvacuousSubthresholdExcitationStabilityAt) ∧
                ¬noTechnicalRoute.EstablishedSubthresholdExcitationStabilityAt
                  (unitModel noTechnicalRoute) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro setup
    exact setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro direct
    exact direct.1.1
  · intro established
    exact established.2.1.1

def allClaimsDeclaredTrue :
    SubthresholdExcitationInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesSubthresholdExcitationModel := fun _ _ => True
  subthresholdExcitationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedModelGroundingWithoutTechnicalRoute :
    setupWithoutThreshold.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () (unitModel setupWithoutThreshold) := by
  apply
    setupWithoutThreshold.theory_model_inputs_establish_grounding
      allClaimsDeclaredTrue
  · rfl
  · exact
      ⟨rfl, ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩,
        ⟨trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _conclusion
    trivial
  · intro _claim _conclusion
    trivial

theorem theory_model_grounding_does_not_supply_technical_route :
    setupWithoutThreshold.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () (unitModel setupWithoutThreshold) ∧
      ¬setupWithoutThreshold.SubthresholdExcitationRouteApplicableAt
        (unitModel setupWithoutThreshold) := by
  refine ⟨selectedModelGroundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact (route.2.2.1 route.2.1).1

theorem
    setup_bounded_grounding_does_not_exhibit_nonvacuous_subthreshold_stability :
    setupWithoutThreshold.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () (unitModel setupWithoutThreshold) ∧
      ¬((unitModel setupWithoutThreshold)
          |>.NonvacuousSubthresholdExcitationStabilityAt) ∧
        ¬setupWithoutThreshold.EstablishedSubthresholdExcitationStabilityAt
          (unitModel setupWithoutThreshold) := by
  refine ⟨selectedModelGroundingWithoutTechnicalRoute, ?_, ?_⟩
  · intro direct
    exact direct.2.1
  · intro established
    exact established.2.2.1

theorem theory_and_world_claims_do_not_reconstruct_the_technical_route :
    (∀ claim,
      (setupWithoutThreshold.toTheoryModelContext allClaimsDeclaredTrue)
          |>.theoryEntails
            (SubthresholdExcitationStabilityContext.theoryAt
              () (unitModel setupWithoutThreshold))
            claim ()) ∧
      (∀ claim,
        (setupWithoutThreshold.toTheoryModelContext allClaimsDeclaredTrue)
          |>.trueIn
            (SubthresholdExcitationStabilityContext.worldAt
              () (unitModel setupWithoutThreshold))
            claim ()) ∧
        ¬setupWithoutThreshold.SubthresholdExcitationRouteApplicableAt
          (unitModel setupWithoutThreshold) := by
  constructor
  · intro _
    exact ⟨trivial, trivial⟩
  constructor
  · intro _
    exact ⟨trivial, trivial⟩
  · intro route
    exact (route.2.2.1 route.2.1).1

def selectedSubthresholdContext :
    SubthresholdExcitationStabilityContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedExcitationContent := false
  selectedSpectrum := false
  selectedRelativeVelocity := false
  selectedThreshold := false
  selectedRegime := false
  descriptionValidAt :=
    fun description regime => description = false ∧ regime = false
  descriptionModelsSystemAt :=
    fun description system regime =>
      description = false ∧ system = false ∧ regime = false
  elementaryExcitationSpectrumAt :=
    fun spectrum system regime =>
      spectrum = false ∧ system = false ∧ regime = false
  selectedExcitationContentAt :=
    fun content spectrum system regime =>
      content = false ∧ spectrum = false ∧ system = false ∧ regime = false
  nonzeroMomentumExcitationsCoveredAt :=
    fun spectrum system regime =>
      spectrum = false ∧ system = false ∧ regime = false
  excitationEnergiesPositiveAt :=
    fun spectrum system regime =>
      spectrum = false ∧ system = false ∧ regime = false
  energyPerMomentumBoundedBelowByAt :=
    fun content spectrum threshold system regime =>
      content = false ∧ spectrum = false ∧ threshold = false ∧
        system = false ∧ regime = false
  thresholdPositiveAt :=
    fun threshold regime => threshold = false ∧ regime = false
  relativeMotionSelectedAt :=
    fun content velocity system regime =>
      content = false ∧ velocity = false ∧ system = false ∧ regime = false
  relativeSpeedBelowThresholdAt :=
    fun velocity threshold regime =>
      velocity = false ∧ threshold = false ∧ regime = false
  movingFrameExcitationEnergiesPositiveAt :=
    fun content spectrum velocity threshold system regime =>
      content = false ∧ spectrum = false ∧ velocity = false ∧
        threshold = false ∧ system = false ∧ regime = false
  selectedExcitationCreationForbiddenAt :=
    fun content spectrum velocity system regime =>
      content = false ∧ spectrum = false ∧ velocity = false ∧
        system = false ∧ regime = false
  selectedExcitationMomentumTransferAbsentAt :=
    fun content spectrum velocity system regime =>
      content = false ∧ spectrum = false ∧ velocity = false ∧
        system = false ∧ regime = false
  selectedExcitationDissipationAbsentAt :=
    fun content spectrum velocity system regime =>
      content = false ∧ spectrum = false ∧ velocity = false ∧
        system = false ∧ regime = false
  stationaryFrictionlessRelativeMotionAt :=
    fun content velocity system regime =>
      content = false ∧ velocity = false ∧ system = false ∧ regime = false
  allDissipationMechanismsAbsentAt := fun _ _ _ => False

def selectedSubthresholdModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  selectedSubthresholdContext.selectedModel

def changedDescriptionModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSubthresholdModel with description := true }

def changedSystemModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSubthresholdModel with system := true }

def changedExcitationContentModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSubthresholdModel with excitationContent := true }

def changedSpectrumModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSubthresholdModel with spectrum := true }

def changedRelativeVelocityModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSubthresholdModel with relativeVelocity := true }

def changedThresholdModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSubthresholdModel with threshold := true }

def changedRegimeModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSubthresholdModel with regime := true }

def changedDescriptionValidityModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSubthresholdModel with
    descriptionValidAt := fun _ _ => False
  }

def changedSystemDescriptionModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSubthresholdModel with
    descriptionModelsSystemAt := fun _ _ _ => False
  }

def changedElementarySpectrumModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSubthresholdModel with
    elementaryExcitationSpectrumAt := fun _ _ _ => False
  }

def changedExcitationContentSelectionModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSubthresholdModel with
    selectedExcitationContentAt := fun _ _ _ _ => False
  }

def changedMomentumCoverageModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSubthresholdModel with
    nonzeroMomentumExcitationsCoveredAt := fun _ _ _ => False
  }

def changedPositiveEnergyModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSubthresholdModel with
    excitationEnergiesPositiveAt := fun _ _ _ => False
  }

def changedEnergyMomentumBoundModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSubthresholdModel with
    energyPerMomentumBoundedBelowByAt := fun _ _ _ _ _ => False
  }

def changedThresholdPositivityModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSubthresholdModel with
    thresholdPositiveAt := fun _ _ => False
  }

def changedRelativeMotionSelectionModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSubthresholdModel with
    relativeMotionSelectedAt := fun _ _ _ _ => False
  }

def changedSubthresholdSpeedModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSubthresholdModel with
    relativeSpeedBelowThresholdAt := fun _ _ _ => False
  }

def changedMovingEnergyModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSubthresholdModel with
    movingFrameExcitationEnergiesPositiveAt := fun _ _ _ _ _ _ => False
  }

def changedCreationForbiddenModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSubthresholdModel with
    selectedExcitationCreationForbiddenAt := fun _ _ _ _ _ => False
  }

def changedMomentumTransferModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSubthresholdModel with
    selectedExcitationMomentumTransferAbsentAt := fun _ _ _ _ _ => False
  }

def changedDissipationModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSubthresholdModel with
    selectedExcitationDissipationAbsentAt := fun _ _ _ _ _ => False
  }

def changedFrictionlessInterpretationModel :
    SubthresholdExcitationModel Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSubthresholdModel with
    stationaryFrictionlessRelativeMotionAt := fun _ _ _ _ => False
  }

theorem all_seven_selected_indices_are_observable :
    selectedSubthresholdContext.SelectedSubthresholdExcitationSemanticsAt
        selectedSubthresholdModel ∧
      (¬selectedSubthresholdContext.SelectedSubthresholdExcitationSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSubthresholdContext.SelectedSubthresholdExcitationSemanticsAt
        changedSystemModel) ∧
      (¬selectedSubthresholdContext.SelectedSubthresholdExcitationSemanticsAt
        changedExcitationContentModel) ∧
      (¬selectedSubthresholdContext.SelectedSubthresholdExcitationSemanticsAt
        changedSpectrumModel) ∧
      (¬selectedSubthresholdContext.SelectedSubthresholdExcitationSemanticsAt
        changedRelativeVelocityModel) ∧
      (¬selectedSubthresholdContext.SelectedSubthresholdExcitationSemanticsAt
        changedThresholdModel) ∧
      ¬selectedSubthresholdContext.SelectedSubthresholdExcitationSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.description) selected
    simp [changedDescriptionModel, selectedSubthresholdModel, selectedModel,
      selectedSubthresholdContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.system) selected
    simp [changedSystemModel, selectedSubthresholdModel, selectedModel,
      selectedSubthresholdContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.excitationContent) selected
    simp [changedExcitationContentModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.spectrum) selected
    simp [changedSpectrumModel, selectedSubthresholdModel, selectedModel,
      selectedSubthresholdContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.relativeVelocity) selected
    simp [changedRelativeVelocityModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.threshold) selected
    simp [changedThresholdModel, selectedSubthresholdModel, selectedModel,
      selectedSubthresholdContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, selectedSubthresholdModel, selectedModel,
      selectedSubthresholdContext, modelAt] at changed

theorem selected_subthreshold_relations_are_not_semantically_inert :
    (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedDescriptionValidityModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedSystemDescriptionModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedElementarySpectrumModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedExcitationContentSelectionModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedMomentumCoverageModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedPositiveEnergyModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedEnergyMomentumBoundModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedThresholdPositivityModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedRelativeMotionSelectionModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedSubthresholdSpeedModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedMovingEnergyModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedCreationForbiddenModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedMomentumTransferModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedDissipationModel)) ∧
      ¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedFrictionlessInterpretationModel) := by
  refine
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg (fun model => model.descriptionValidAt false false) selected
    simp [changedDescriptionValidityModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.descriptionModelsSystemAt false false false)
        selected
    simp [changedSystemDescriptionModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.elementaryExcitationSpectrumAt false false false)
        selected
    simp [changedElementarySpectrumModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.selectedExcitationContentAt false false false false)
        selected
    simp [changedExcitationContentSelectionModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.nonzeroMomentumExcitationsCoveredAt false false false)
        selected
    simp [changedMomentumCoverageModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.excitationEnergiesPositiveAt false false false)
        selected
    simp [changedPositiveEnergyModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.energyPerMomentumBoundedBelowByAt
            false false false false false)
        selected
    simp [changedEnergyMomentumBoundModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg (fun model => model.thresholdPositiveAt false false) selected
    simp [changedThresholdPositivityModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.relativeMotionSelectedAt false false false false)
        selected
    simp [changedRelativeMotionSelectionModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.relativeSpeedBelowThresholdAt false false false)
        selected
    simp [changedSubthresholdSpeedModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.movingFrameExcitationEnergiesPositiveAt
            false false false false false false)
        selected
    simp [changedMovingEnergyModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.selectedExcitationCreationForbiddenAt
            false false false false false)
        selected
    simp [changedCreationForbiddenModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.selectedExcitationMomentumTransferAbsentAt
            false false false false false)
        selected
    simp [changedMomentumTransferModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.selectedExcitationDissipationAbsentAt
            false false false false false)
        selected
    simp [changedDissipationModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.stationaryFrictionlessRelativeMotionAt
            false false false false)
        selected
    simp [changedFrictionlessInterpretationModel, selectedSubthresholdModel,
      selectedModel, selectedSubthresholdContext, modelAt] at atFalse

theorem selected_subthreshold_indices_and_relations_are_not_semantically_inert :
    ((selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          selectedSubthresholdModel) ∧
      (¬selectedSubthresholdContext.SelectedSubthresholdExcitationSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSubthresholdContext.SelectedSubthresholdExcitationSemanticsAt
        changedSystemModel) ∧
      (¬selectedSubthresholdContext.SelectedSubthresholdExcitationSemanticsAt
        changedExcitationContentModel) ∧
      (¬selectedSubthresholdContext.SelectedSubthresholdExcitationSemanticsAt
        changedSpectrumModel) ∧
      (¬selectedSubthresholdContext.SelectedSubthresholdExcitationSemanticsAt
        changedRelativeVelocityModel) ∧
      (¬selectedSubthresholdContext.SelectedSubthresholdExcitationSemanticsAt
        changedThresholdModel) ∧
      ¬selectedSubthresholdContext.SelectedSubthresholdExcitationSemanticsAt
        changedRegimeModel) ∧
    ((¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedDescriptionValidityModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedSystemDescriptionModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedElementarySpectrumModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedExcitationContentSelectionModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedMomentumCoverageModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedPositiveEnergyModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedEnergyMomentumBoundModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedThresholdPositivityModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedRelativeMotionSelectionModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedSubthresholdSpeedModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedMovingEnergyModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedCreationForbiddenModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedMomentumTransferModel)) ∧
      (¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedDissipationModel)) ∧
      ¬(selectedSubthresholdContext
        |>.SelectedSubthresholdExcitationSemanticsAt
          changedFrictionlessInterpretationModel)) :=
  ⟨all_seven_selected_indices_are_observable,
    selected_subthreshold_relations_are_not_semantically_inert⟩

/--
The finite audit model realizes the selected spectrum, positive threshold,
subthreshold motion, selected-channel obstruction, and frictionless
interpretation directly.
-/
theorem
    selected_subthreshold_model_exhibits_nonvacuous_selected_channel_stability :
    selectedSubthresholdModel
      |>.NonvacuousSubthresholdExcitationStabilityAt := by
  simp [
    SubthresholdExcitationModel.NonvacuousSubthresholdExcitationStabilityAt,
    SubthresholdExcitationModel.ExcitationSpectrumSetup,
    SubthresholdExcitationModel.SubthresholdMotionSetup,
    selectedSubthresholdModel, selectedSubthresholdContext, selectedModel,
    modelAt]

theorem
    all_seven_selected_subthreshold_indices_directly_change_nonvacuous_result :
    (selectedSubthresholdModel
      |>.NonvacuousSubthresholdExcitationStabilityAt) ∧
      (¬(changedDescriptionModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedSystemModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedExcitationContentModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedSpectrumModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedRelativeVelocityModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedThresholdModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
        ¬(changedRegimeModel
          |>.NonvacuousSubthresholdExcitationStabilityAt) := by
  refine
    ⟨selected_subthreshold_model_exhibits_nonvacuous_selected_channel_stability,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [
      SubthresholdExcitationModel.NonvacuousSubthresholdExcitationStabilityAt,
      SubthresholdExcitationModel.ExcitationSpectrumSetup,
      SubthresholdExcitationModel.SubthresholdMotionSetup,
      changedDescriptionModel, changedSystemModel,
      changedExcitationContentModel, changedSpectrumModel,
      changedRelativeVelocityModel, changedThresholdModel, changedRegimeModel,
      selectedSubthresholdModel, selectedSubthresholdContext, selectedModel,
      modelAt]

theorem
    all_fifteen_subthreshold_relations_directly_change_nonvacuous_result :
    (selectedSubthresholdModel
      |>.NonvacuousSubthresholdExcitationStabilityAt) ∧
      (¬(changedDescriptionValidityModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedSystemDescriptionModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedElementarySpectrumModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedExcitationContentSelectionModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedMomentumCoverageModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedPositiveEnergyModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedEnergyMomentumBoundModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedThresholdPositivityModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedRelativeMotionSelectionModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedSubthresholdSpeedModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedMovingEnergyModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedCreationForbiddenModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedMomentumTransferModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
      (¬(changedDissipationModel
        |>.NonvacuousSubthresholdExcitationStabilityAt)) ∧
        ¬(changedFrictionlessInterpretationModel
          |>.NonvacuousSubthresholdExcitationStabilityAt) := by
  refine
    ⟨selected_subthreshold_model_exhibits_nonvacuous_selected_channel_stability,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [
      SubthresholdExcitationModel.NonvacuousSubthresholdExcitationStabilityAt,
      SubthresholdExcitationModel.ExcitationSpectrumSetup,
      SubthresholdExcitationModel.SubthresholdMotionSetup,
      changedDescriptionValidityModel, changedSystemDescriptionModel,
      changedElementarySpectrumModel, changedExcitationContentSelectionModel,
      changedMomentumCoverageModel, changedPositiveEnergyModel,
      changedEnergyMomentumBoundModel, changedThresholdPositivityModel,
      changedRelativeMotionSelectionModel, changedSubthresholdSpeedModel,
      changedMovingEnergyModel, changedCreationForbiddenModel,
      changedMomentumTransferModel, changedDissipationModel,
      changedFrictionlessInterpretationModel, selectedSubthresholdModel,
      selectedSubthresholdContext, selectedModel, modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalSuperfluidSource where
  | landau1941PhenomenologicalPhononRotonLiquid
  | bogoliubov1947WeaklyInteractingBoseGas
deriving DecidableEq, Repr

inductive PhysicalSuperfluidSystem where
  | stronglyInteractingHeliumTwoMotionLiquid
  | weaklyInteractingDiluteCondensate
deriving DecidableEq, Repr

inductive PhysicalSuperfluidExcitationContent where
  | distinctPhenomenologicalPhononAndRotonBranches
  | singleContinuousCollectiveQuasiparticleBranch
deriving DecidableEq, Repr

inductive PhysicalSuperfluidThresholdMechanism where
  | minimumOfPhononAndGappedRotonThresholds
  | positiveMinimumOfContinuousCollectiveEnergyMomentumRatio
deriving DecidableEq, Repr

inductive PhysicalSuperfluidSourceBridge where
  | landauPotentialVortexOrderingIsAssumedNotDerived
  | landauPhononDispersionIsLinearInMomentum
  | landau1941RotonMinimumIsAtZeroMomentum
  | landauRotonWallThresholdIsSquareRootTwoGapOverMass
  | landauTwoFluidsAreTwoMotionsNotParticleSpecies
  | landauSecondSoundRequiresSeparateHydrodynamicCalculation
  | bogoliubovThermodynamicLimitRetainsFixedNumberDensity
  | bogoliubovPositiveZeroModeInteractionStabilizesSpectrum
  | bogoliubovLinearizationAndCanonicalTransformationAreSeparate
  | bogoliubovCollectiveSpectrumInterpolatesWithoutRotonDivision
  | bogoliubovResidualInteractionsEnableEquilibration
  | bogoliubovZeroTemperatureCondensateIsDepleted
  | bogoliubovLowDensityScatteringReplacementIsAProposal
  | selectedExcitationStabilityDoesNotEliminateAllDissipation
deriving DecidableEq, Repr

inductive PhysicalSuperfluidInterpretiveClaim where
  | selectedSourceSubthresholdFlowIsEstablished
  | landauPotentialVortexOrderingWasMicroscopicallyProved
  | landauTwoFluidComponentsAreLiteralParticleSpecies
  | landau1941RotonHasModernFiniteMomentumMinimum
  | selectedChannelSuppressesEveryBoundaryVortexAndMultiparticleProcess
  | bogoliubovCondensateContainsEveryMoleculeAtZeroTemperature
  | bogoliubovSingleBranchSplitsIntoIndependentPhononAndRotonSpecies
  | bogoliubovTruncationProvesExactStronglyInteractingHeliumSpectrum
  | scatteringReplacementProvesExactRealLiquidDynamics
deriving DecidableEq, Repr

structure PhysicalSuperfluidReadout where
  source : PhysicalSuperfluidSource
  system : PhysicalSuperfluidSystem
  excitationContent : PhysicalSuperfluidExcitationContent
  thresholdMechanism : PhysicalSuperfluidThresholdMechanism
  selectedMomentum : ℚ
  particleMass : ℚ
  massDensity : ℚ
  numberDensity : ℚ
  soundVelocity : ℚ
  selectedFlowVelocity : ℚ
  criticalVelocity : ℚ
  phononEnergy : ℚ
  phononEnergyMomentumRatio : ℚ
  rotonGap : ℚ
  rotonEffectiveMass : ℚ
  rotonMinimumMomentum : ℚ
  rotonEnergy : ℚ
  rotonEnergyMomentumRatio : ℚ
  rotonThreshold : ℚ
  molecularKineticEnergy : ℚ
  interactionZeroMomentumTransform : ℚ
  interactionSelectedMomentumTransform : ℚ
  collectiveSpectrumRadicand : ℚ
  collectiveExcitationEnergy : ℚ
  collectiveEnergyMomentumRatio : ℚ
  movingFrameExcitationEnergy : ℚ
  condensateFraction : ℚ
  depletionFraction : ℚ
  zeroTemperatureSuperfluidFraction : ℚ
  zeroTemperatureNormalFraction : ℚ
  finiteTemperatureSuperfluidFraction : ℚ
  finiteTemperatureNormalFraction : ℚ
  firstSoundVelocity : ℚ
  secondSoundVelocitySquared : ℚ
  selectedExcitationSpectrumEstablished : Bool
  positiveEnergyMomentumThresholdEstablished : Bool
  selectedFlowBelowCriticalVelocity : Bool
  selectedMovingFrameEnergyPositive : Bool
  selectedExcitationCreationForbidden : Bool
  selectedMomentumTransferAbsent : Bool
  selectedDissipationAbsent : Bool
  stationaryFrictionlessInterpretationEstablished : Bool
  allBoundaryVortexAndMultiparticleDissipationAbsent : Bool
  potentialVortexOrderingAssumed : Bool
  potentialVortexOrderingDerived : Bool
  distinctPhononAndRotonBranches : Bool
  rotonGapAssumed : Bool
  lowTemperatureExcitationGasApproximation : Bool
  twoFluidDescriptionIsLiteralSpeciesDivision : Bool
  normalAndSuperfluidMotionsDistinguished : Bool
  separateHydrodynamicCalculationEstablished : Bool
  secondSoundPredicted : Bool
  viscosityOfNormalComponentIncluded : Bool
  thermodynamicLimitAtFixedDensityTaken : Bool
  zeroMomentumCondensateMacroscopicallyOccupied : Bool
  weakInteractionAssumed : Bool
  condensateOperatorsReplacedByNumbers : Bool
  higherFluctuationTermsNeglected : Bool
  positiveInteractionTransformSelected : Bool
  linearizedSpectrumCalculated : Bool
  canonicalTransformationPreservesBosonCommutation : Bool
  diagonalQuasiparticleHamiltonianObtained : Bool
  collectiveQuasiparticlesAreIndividualMolecules : Bool
  collectiveSpectrumContinuousFromPhononToParticle : Bool
  separatePhononAndRotonSpeciesClaimed : Bool
  retainedQuasiparticlesNoninteracting : Bool
  omittedResidualInteractionsPermitEquilibration : Bool
  quasiparticleNumberConserved : Bool
  condensateDepletionCalculated : Bool
  lowDensityExactScatteringReplacementProposed : Bool
  exactMicroscopicRealLiquidDerivationEstablished : Bool

def physicalLandau1941PhononRotonReadout : PhysicalSuperfluidReadout where
  source := .landau1941PhenomenologicalPhononRotonLiquid
  system := .stronglyInteractingHeliumTwoMotionLiquid
  excitationContent := .distinctPhenomenologicalPhononAndRotonBranches
  thresholdMechanism := .minimumOfPhononAndGappedRotonThresholds
  selectedMomentum := 4
  particleMass := 1
  massDensity := 1
  numberDensity := 1
  soundVelocity := 3 / 2
  selectedFlowVelocity := 1 / 2
  criticalVelocity := 1
  phononEnergy := 6
  phononEnergyMomentumRatio := 3 / 2
  rotonGap := 2
  rotonEffectiveMass := 4
  rotonMinimumMomentum := 0
  rotonEnergy := 4
  rotonEnergyMomentumRatio := 1
  rotonThreshold := 1
  molecularKineticEnergy := 8
  interactionZeroMomentumTransform := 0
  interactionSelectedMomentumTransform := 0
  collectiveSpectrumRadicand := 0
  collectiveExcitationEnergy := 0
  collectiveEnergyMomentumRatio := 0
  movingFrameExcitationEnergy := 2
  condensateFraction := 0
  depletionFraction := 0
  zeroTemperatureSuperfluidFraction := 1
  zeroTemperatureNormalFraction := 0
  finiteTemperatureSuperfluidFraction := 3 / 4
  finiteTemperatureNormalFraction := 1 / 4
  firstSoundVelocity := 3 / 2
  secondSoundVelocitySquared := 3 / 4
  selectedExcitationSpectrumEstablished := true
  positiveEnergyMomentumThresholdEstablished := true
  selectedFlowBelowCriticalVelocity := true
  selectedMovingFrameEnergyPositive := true
  selectedExcitationCreationForbidden := true
  selectedMomentumTransferAbsent := true
  selectedDissipationAbsent := true
  stationaryFrictionlessInterpretationEstablished := true
  allBoundaryVortexAndMultiparticleDissipationAbsent := false
  potentialVortexOrderingAssumed := true
  potentialVortexOrderingDerived := false
  distinctPhononAndRotonBranches := true
  rotonGapAssumed := true
  lowTemperatureExcitationGasApproximation := true
  twoFluidDescriptionIsLiteralSpeciesDivision := false
  normalAndSuperfluidMotionsDistinguished := true
  separateHydrodynamicCalculationEstablished := true
  secondSoundPredicted := true
  viscosityOfNormalComponentIncluded := false
  thermodynamicLimitAtFixedDensityTaken := false
  zeroMomentumCondensateMacroscopicallyOccupied := false
  weakInteractionAssumed := false
  condensateOperatorsReplacedByNumbers := false
  higherFluctuationTermsNeglected := false
  positiveInteractionTransformSelected := false
  linearizedSpectrumCalculated := false
  canonicalTransformationPreservesBosonCommutation := false
  diagonalQuasiparticleHamiltonianObtained := false
  collectiveQuasiparticlesAreIndividualMolecules := false
  collectiveSpectrumContinuousFromPhononToParticle := false
  separatePhononAndRotonSpeciesClaimed := false
  retainedQuasiparticlesNoninteracting := false
  omittedResidualInteractionsPermitEquilibration := false
  quasiparticleNumberConserved := false
  condensateDepletionCalculated := false
  lowDensityExactScatteringReplacementProposed := false
  exactMicroscopicRealLiquidDerivationEstablished := false

def physicalBogoliubov1947CollectiveQuasiparticleReadout :
    PhysicalSuperfluidReadout where
  source := .bogoliubov1947WeaklyInteractingBoseGas
  system := .weaklyInteractingDiluteCondensate
  excitationContent := .singleContinuousCollectiveQuasiparticleBranch
  thresholdMechanism :=
    .positiveMinimumOfContinuousCollectiveEnergyMomentumRatio
  selectedMomentum := 3 / 2
  particleMass := 1
  massDensity := 1
  numberDensity := 1
  soundVelocity := 1
  selectedFlowVelocity := 1 / 2
  criticalVelocity := 1
  phononEnergy := 0
  phononEnergyMomentumRatio := 0
  rotonGap := 0
  rotonEffectiveMass := 0
  rotonMinimumMomentum := 0
  rotonEnergy := 0
  rotonEnergyMomentumRatio := 0
  rotonThreshold := 0
  molecularKineticEnergy := 9 / 8
  interactionZeroMomentumTransform := 1
  interactionSelectedMomentumTransform := 1
  collectiveSpectrumRadicand := 225 / 64
  collectiveExcitationEnergy := 15 / 8
  collectiveEnergyMomentumRatio := 5 / 4
  movingFrameExcitationEnergy := 9 / 8
  condensateFraction := 9 / 10
  depletionFraction := 1 / 10
  zeroTemperatureSuperfluidFraction := 1
  zeroTemperatureNormalFraction := 0
  finiteTemperatureSuperfluidFraction := 4 / 5
  finiteTemperatureNormalFraction := 1 / 5
  firstSoundVelocity := 1
  secondSoundVelocitySquared := 0
  selectedExcitationSpectrumEstablished := true
  positiveEnergyMomentumThresholdEstablished := true
  selectedFlowBelowCriticalVelocity := true
  selectedMovingFrameEnergyPositive := true
  selectedExcitationCreationForbidden := true
  selectedMomentumTransferAbsent := true
  selectedDissipationAbsent := true
  stationaryFrictionlessInterpretationEstablished := true
  allBoundaryVortexAndMultiparticleDissipationAbsent := false
  potentialVortexOrderingAssumed := false
  potentialVortexOrderingDerived := false
  distinctPhononAndRotonBranches := false
  rotonGapAssumed := false
  lowTemperatureExcitationGasApproximation := true
  twoFluidDescriptionIsLiteralSpeciesDivision := false
  normalAndSuperfluidMotionsDistinguished := false
  separateHydrodynamicCalculationEstablished := false
  secondSoundPredicted := false
  viscosityOfNormalComponentIncluded := false
  thermodynamicLimitAtFixedDensityTaken := true
  zeroMomentumCondensateMacroscopicallyOccupied := true
  weakInteractionAssumed := true
  condensateOperatorsReplacedByNumbers := true
  higherFluctuationTermsNeglected := true
  positiveInteractionTransformSelected := true
  linearizedSpectrumCalculated := true
  canonicalTransformationPreservesBosonCommutation := true
  diagonalQuasiparticleHamiltonianObtained := true
  collectiveQuasiparticlesAreIndividualMolecules := false
  collectiveSpectrumContinuousFromPhononToParticle := true
  separatePhononAndRotonSpeciesClaimed := false
  retainedQuasiparticlesNoninteracting := true
  omittedResidualInteractionsPermitEquilibration := true
  quasiparticleNumberConserved := false
  condensateDepletionCalculated := true
  lowDensityExactScatteringReplacementProposed := true
  exactMicroscopicRealLiquidDerivationEstablished := false

def PhysicalCommonSubthresholdFlowAt
    (readout : PhysicalSuperfluidReadout) : Prop :=
  selectedSubthresholdModel.NonvacuousSubthresholdExcitationStabilityAt ∧
    0 < readout.selectedMomentum ∧
      0 < readout.criticalVelocity ∧
        0 ≤ readout.selectedFlowVelocity ∧
          readout.selectedFlowVelocity < readout.criticalVelocity ∧
            0 < readout.movingFrameExcitationEnergy ∧
              readout.selectedExcitationSpectrumEstablished = true ∧
                readout.positiveEnergyMomentumThresholdEstablished = true ∧
                  readout.selectedFlowBelowCriticalVelocity = true ∧
                    readout.selectedMovingFrameEnergyPositive = true ∧
                      readout.selectedExcitationCreationForbidden = true ∧
                        readout.selectedMomentumTransferAbsent = true ∧
                          readout.selectedDissipationAbsent = true ∧
                            readout.stationaryFrictionlessInterpretationEstablished =
                                true ∧
                              readout.allBoundaryVortexAndMultiparticleDissipationAbsent =
                                false

def PhysicalLandauPhononRotonAt
    (readout : PhysicalSuperfluidReadout) : Prop :=
  readout.source = .landau1941PhenomenologicalPhononRotonLiquid ∧
    readout.system = .stronglyInteractingHeliumTwoMotionLiquid ∧
      readout.excitationContent =
          .distinctPhenomenologicalPhononAndRotonBranches ∧
        readout.thresholdMechanism =
            .minimumOfPhononAndGappedRotonThresholds ∧
          PhysicalCommonSubthresholdFlowAt readout ∧
            readout.potentialVortexOrderingAssumed = true ∧
              readout.potentialVortexOrderingDerived = false ∧
                readout.distinctPhononAndRotonBranches = true ∧
                  readout.rotonGapAssumed = true ∧
                    0 < readout.rotonGap ∧
                      0 < readout.rotonEffectiveMass ∧
                        readout.rotonMinimumMomentum = 0 ∧
                          readout.phononEnergy =
                              readout.soundVelocity * readout.selectedMomentum ∧
                            readout.phononEnergyMomentumRatio =
                                readout.soundVelocity ∧
                              readout.rotonEnergy =
                                  readout.rotonGap +
                                    readout.selectedMomentum ^ 2 /
                                      (2 * readout.rotonEffectiveMass) ∧
                                readout.rotonEnergyMomentumRatio =
                                    readout.rotonEnergy /
                                      readout.selectedMomentum ∧
                                  readout.rotonThreshold ^ 2 =
                                      2 * readout.rotonGap /
                                        readout.rotonEffectiveMass ∧
                                    readout.criticalVelocity =
                                        min readout.soundVelocity
                                          readout.rotonThreshold ∧
                                      readout.movingFrameExcitationEnergy =
                                          readout.rotonEnergy -
                                            readout.selectedFlowVelocity *
                                              readout.selectedMomentum ∧
                                        readout.lowTemperatureExcitationGasApproximation =
                                            true ∧
                                          readout.twoFluidDescriptionIsLiteralSpeciesDivision =
                                              false ∧
                                            readout.normalAndSuperfluidMotionsDistinguished =
                                                true ∧
                                              readout.finiteTemperatureNormalFraction +
                                                  readout.finiteTemperatureSuperfluidFraction =
                                                    1 ∧
                                                readout.zeroTemperatureNormalFraction =
                                                    0 ∧
                                                  readout.separateHydrodynamicCalculationEstablished =
                                                      true ∧
                                                    readout.secondSoundPredicted =
                                                        true ∧
                                                      3 *
                                                          readout.secondSoundVelocitySquared =
                                                            readout.soundVelocity ^ 2 ∧
                                                        readout.viscosityOfNormalComponentIncluded =
                                                          false

def PhysicalBogoliubovCollectiveGasAt
    (readout : PhysicalSuperfluidReadout) : Prop :=
  readout.source = .bogoliubov1947WeaklyInteractingBoseGas ∧
    readout.system = .weaklyInteractingDiluteCondensate ∧
      readout.excitationContent =
          .singleContinuousCollectiveQuasiparticleBranch ∧
        readout.thresholdMechanism =
            .positiveMinimumOfContinuousCollectiveEnergyMomentumRatio ∧
          PhysicalCommonSubthresholdFlowAt readout ∧
            0 < readout.particleMass ∧
              0 < readout.numberDensity ∧
                0 < readout.interactionZeroMomentumTransform ∧
                  readout.thermodynamicLimitAtFixedDensityTaken = true ∧
                    readout.zeroMomentumCondensateMacroscopicallyOccupied =
                        true ∧
                      readout.weakInteractionAssumed = true ∧
                        readout.condensateOperatorsReplacedByNumbers = true ∧
                          readout.higherFluctuationTermsNeglected = true ∧
                            readout.positiveInteractionTransformSelected =
                                true ∧
                              readout.linearizedSpectrumCalculated = true ∧
                                readout.canonicalTransformationPreservesBosonCommutation =
                                    true ∧
                                  readout.diagonalQuasiparticleHamiltonianObtained =
                                      true ∧
                                    readout.molecularKineticEnergy =
                                        readout.selectedMomentum ^ 2 /
                                          (2 * readout.particleMass) ∧
                                      readout.collectiveSpectrumRadicand =
                                          2 * readout.molecularKineticEnergy *
                                            readout.numberDensity *
                                              readout.interactionSelectedMomentumTransform +
                                                readout.molecularKineticEnergy ^ 2 ∧
                                        readout.collectiveExcitationEnergy ^ 2 =
                                            readout.collectiveSpectrumRadicand ∧
                                          0 < readout.collectiveExcitationEnergy ∧
                                            readout.collectiveEnergyMomentumRatio =
                                                readout.collectiveExcitationEnergy /
                                                  readout.selectedMomentum ∧
                                              readout.soundVelocity ^ 2 =
                                                  readout.numberDensity *
                                                    readout.interactionZeroMomentumTransform /
                                                      readout.particleMass ∧
                                                readout.criticalVelocity =
                                                    readout.soundVelocity ∧
                                                  readout.movingFrameExcitationEnergy =
                                                      readout.collectiveExcitationEnergy -
                                                        readout.selectedFlowVelocity *
                                                          readout.selectedMomentum ∧
                                                    readout.collectiveQuasiparticlesAreIndividualMolecules =
                                                        false ∧
                                                      readout.collectiveSpectrumContinuousFromPhononToParticle =
                                                          true ∧
                                                        readout.distinctPhononAndRotonBranches =
                                                            false ∧
                                                          readout.separatePhononAndRotonSpeciesClaimed =
                                                              false ∧
                                                            readout.retainedQuasiparticlesNoninteracting =
                                                                true ∧
                                                              readout.omittedResidualInteractionsPermitEquilibration =
                                                                  true ∧
                                                                readout.quasiparticleNumberConserved =
                                                                    false ∧
                                                                  readout.condensateDepletionCalculated =
                                                                      true ∧
                                                                    0 < readout.depletionFraction ∧
                                                                      readout.condensateFraction +
                                                                          readout.depletionFraction =
                                                                            1 ∧
                                                                        readout.condensateFraction <
                                                                            readout.zeroTemperatureSuperfluidFraction ∧
                                                                          readout.lowDensityExactScatteringReplacementProposed =
                                                                              true ∧
                                                                            readout.exactMicroscopicRealLiquidDerivationEstablished =
                                                                              false

def PhysicalSourceSuperfluidFlowAt
    (source : PhysicalSuperfluidSource)
    (readout : PhysicalSuperfluidReadout) : Prop :=
  readout.source = source ∧
    ((source = .landau1941PhenomenologicalPhononRotonLiquid ∧
        PhysicalLandauPhononRotonAt readout) ∨
      (source = .bogoliubov1947WeaklyInteractingBoseGas ∧
        PhysicalBogoliubovCollectiveGasAt readout))

def physicalSuperfluidInterpretationPossibility :
    PossibilityStatusContext
      PhysicalSuperfluidInterpretiveClaim PhysicalSuperfluidSource where
  consideredPossibleAt
    | .landauPotentialVortexOrderingWasMicroscopicallyProved,
        .landau1941PhenomenologicalPhononRotonLiquid => True
    | .landauTwoFluidComponentsAreLiteralParticleSpecies,
        .landau1941PhenomenologicalPhononRotonLiquid => True
    | .landau1941RotonHasModernFiniteMomentumMinimum,
        .landau1941PhenomenologicalPhononRotonLiquid => True
    | .selectedChannelSuppressesEveryBoundaryVortexAndMultiparticleProcess,
        .landau1941PhenomenologicalPhononRotonLiquid => True
    | .selectedChannelSuppressesEveryBoundaryVortexAndMultiparticleProcess,
        .bogoliubov1947WeaklyInteractingBoseGas => True
    | .bogoliubovCondensateContainsEveryMoleculeAtZeroTemperature,
        .bogoliubov1947WeaklyInteractingBoseGas => True
    | .bogoliubovSingleBranchSplitsIntoIndependentPhononAndRotonSpecies,
        .bogoliubov1947WeaklyInteractingBoseGas => True
    | .bogoliubovTruncationProvesExactStronglyInteractingHeliumSpectrum,
        .bogoliubov1947WeaklyInteractingBoseGas => True
    | .scatteringReplacementProvesExactRealLiquidDynamics,
        .bogoliubov1947WeaklyInteractingBoseGas => True
    | _, _ => False

def physicalSuperfluidInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalSuperfluidInterpretiveClaim PhysicalSuperfluidSource where
  establishedAt claim _ := claim = .selectedSourceSubthresholdFlowIsEstablished

def physicalLandauMissingPotentialVortexOrderingControl :=
  { physicalLandau1941PhononRotonReadout with
      potentialVortexOrderingAssumed := false }

def physicalLandauClaimedDerivedOrderingControl :=
  { physicalLandau1941PhononRotonReadout with
      potentialVortexOrderingDerived := true }

def physicalLandauMissingRotonGapControl :=
  { physicalLandau1941PhononRotonReadout with rotonGap := 0 }

def physicalLandauModernFiniteMomentumRotonControl :=
  { physicalLandau1941PhononRotonReadout with rotonMinimumMomentum := 4 }

def physicalLandauWrongPhononDispersionControl :=
  { physicalLandau1941PhononRotonReadout with phononEnergy := 5 }

def physicalLandauWrongRotonDispersionControl :=
  { physicalLandau1941PhononRotonReadout with rotonEnergy := 5 }

def physicalLandauWrongRotonThresholdControl :=
  { physicalLandau1941PhononRotonReadout with rotonThreshold := 3 / 2 }

def physicalLandauPhononThresholdSubstitutionControl :=
  { physicalLandau1941PhononRotonReadout with criticalVelocity := 3 / 2 }

def physicalLandauSupercriticalFlowControl :=
  { physicalLandau1941PhononRotonReadout with selectedFlowVelocity := 1 }

def physicalLandauWrongMovingFrameEnergyControl :=
  { physicalLandau1941PhononRotonReadout with
      movingFrameExcitationEnergy := 4 }

def physicalLandauLiteralParticleSpeciesControl :=
  { physicalLandau1941PhononRotonReadout with
      twoFluidDescriptionIsLiteralSpeciesDivision := true }

def physicalLandauWrongNormalSuperfluidDensityControl :=
  { physicalLandau1941PhononRotonReadout with
      finiteTemperatureNormalFraction := 1 / 2 }

def physicalLandauMissingHydrodynamicCalculationControl :=
  { physicalLandau1941PhononRotonReadout with
      separateHydrodynamicCalculationEstablished := false }

def physicalLandauWrongSecondSoundLimitControl :=
  { physicalLandau1941PhononRotonReadout with
      secondSoundVelocitySquared := 1 }

def physicalLandauClaimedUniversalDissipationControl :=
  { physicalLandau1941PhononRotonReadout with
      allBoundaryVortexAndMultiparticleDissipationAbsent := true }

def physicalBogoliubovMissingThermodynamicLimitControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      thermodynamicLimitAtFixedDensityTaken := false }

def physicalBogoliubovMissingMacroscopicCondensateControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      zeroMomentumCondensateMacroscopicallyOccupied := false }

def physicalBogoliubovNegativeInteractionControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      interactionZeroMomentumTransform := -1 }

def physicalBogoliubovMissingWeakInteractionControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      weakInteractionAssumed := false }

def physicalBogoliubovMissingFluctuationTruncationControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      higherFluctuationTermsNeglected := false }

def physicalBogoliubovMissingCanonicalTransformationControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      canonicalTransformationPreservesBosonCommutation := false }

def physicalBogoliubovWrongKineticEnergyControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      molecularKineticEnergy := 3 / 2 }

def physicalBogoliubovWrongCollectiveRadicandControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      collectiveSpectrumRadicand := 9 / 8 }

def physicalBogoliubovNegativeEnergyBranchControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      collectiveExcitationEnergy := -15 / 8 }

def physicalBogoliubovWrongSoundVelocityControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      soundVelocity := 2 }

def physicalBogoliubovIndividualMoleculeSubstitutionControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      collectiveQuasiparticlesAreIndividualMolecules := true }

def physicalBogoliubovArtificialPhononRotonDivisionControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      distinctPhononAndRotonBranches := true }

def physicalBogoliubovMissingResidualEquilibrationControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      omittedResidualInteractionsPermitEquilibration := false }

def physicalBogoliubovClaimedConservedQuasiparticleNumberControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      quasiparticleNumberConserved := true }

def physicalBogoliubovZeroCondensateDepletionControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      condensateFraction := 1
      depletionFraction := 0 }

def physicalBogoliubovCondensateEqualsSuperfluidDensityControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      zeroTemperatureSuperfluidFraction := 9 / 10 }

def physicalBogoliubovMissingScatteringReplacementControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      lowDensityExactScatteringReplacementProposed := false }

def physicalBogoliubovClaimedExactRealLiquidDerivationControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      exactMicroscopicRealLiquidDerivationEstablished := true }

def physicalBogoliubovClaimedUniversalDissipationControl :=
  { physicalBogoliubov1947CollectiveQuasiparticleReadout with
      allBoundaryVortexAndMultiparticleDissipationAbsent := true }

theorem physical_landau_phenomenological_phonon_roton_flow_is_nonvacuous :
    PhysicalSourceSuperfluidFlowAt
        .landau1941PhenomenologicalPhononRotonLiquid
          physicalLandau1941PhononRotonReadout ∧
      PhysicalLandauPhononRotonAt physicalLandau1941PhononRotonReadout := by
  have common : PhysicalCommonSubthresholdFlowAt
      physicalLandau1941PhononRotonReadout := by
    norm_num [PhysicalCommonSubthresholdFlowAt,
      physicalLandau1941PhononRotonReadout,
      selected_subthreshold_model_exhibits_nonvacuous_selected_channel_stability]
  have source : PhysicalLandauPhononRotonAt
      physicalLandau1941PhononRotonReadout := by
    refine ⟨rfl, rfl, rfl, rfl, common, ?_⟩
    norm_num [physicalLandau1941PhononRotonReadout]
  exact ⟨⟨rfl, Or.inl ⟨rfl, source⟩⟩, source⟩

theorem physical_bogoliubov_collective_quasiparticle_flow_is_nonvacuous :
    PhysicalSourceSuperfluidFlowAt
        .bogoliubov1947WeaklyInteractingBoseGas
          physicalBogoliubov1947CollectiveQuasiparticleReadout ∧
      PhysicalBogoliubovCollectiveGasAt
        physicalBogoliubov1947CollectiveQuasiparticleReadout := by
  have common : PhysicalCommonSubthresholdFlowAt
      physicalBogoliubov1947CollectiveQuasiparticleReadout := by
    norm_num [PhysicalCommonSubthresholdFlowAt,
      physicalBogoliubov1947CollectiveQuasiparticleReadout,
      selected_subthreshold_model_exhibits_nonvacuous_selected_channel_stability]
  have source : PhysicalBogoliubovCollectiveGasAt
      physicalBogoliubov1947CollectiveQuasiparticleReadout := by
    refine ⟨rfl, rfl, rfl, rfl, common, ?_⟩
    norm_num [physicalBogoliubov1947CollectiveQuasiparticleReadout]
  exact ⟨⟨rfl, Or.inr ⟨rfl, source⟩⟩, source⟩

theorem
    landau_original_roton_threshold_requires_assumed_ordering_zero_momentum_gap_and_both_branches :
    PhysicalLandauPhononRotonAt physicalLandau1941PhononRotonReadout ∧
      physicalLandau1941PhononRotonReadout.soundVelocity = 3 / 2 ∧
        physicalLandau1941PhononRotonReadout.rotonGap = 2 ∧
          physicalLandau1941PhononRotonReadout.rotonEffectiveMass = 4 ∧
            physicalLandau1941PhononRotonReadout.rotonMinimumMomentum = 0 ∧
              physicalLandau1941PhononRotonReadout.rotonThreshold = 1 ∧
                physicalLandau1941PhononRotonReadout.criticalVelocity = 1 ∧
                  physicalLandau1941PhononRotonReadout.rotonEnergy = 4 ∧
                    physicalLandau1941PhononRotonReadout.movingFrameExcitationEnergy =
                        2 ∧
                      ¬PhysicalLandauPhononRotonAt
                          physicalLandauMissingPotentialVortexOrderingControl ∧
                        ¬PhysicalLandauPhononRotonAt
                            physicalLandauClaimedDerivedOrderingControl ∧
                          ¬PhysicalLandauPhononRotonAt
                              physicalLandauMissingRotonGapControl ∧
                            ¬PhysicalLandauPhononRotonAt
                                physicalLandauModernFiniteMomentumRotonControl ∧
                              ¬PhysicalLandauPhononRotonAt
                                  physicalLandauWrongPhononDispersionControl ∧
                                ¬PhysicalLandauPhononRotonAt
                                    physicalLandauWrongRotonDispersionControl ∧
                                  ¬PhysicalLandauPhononRotonAt
                                      physicalLandauWrongRotonThresholdControl ∧
                                    ¬PhysicalLandauPhononRotonAt
                                        physicalLandauPhononThresholdSubstitutionControl ∧
                                      ¬PhysicalLandauPhononRotonAt
                                          physicalLandauSupercriticalFlowControl ∧
                                        ¬PhysicalLandauPhononRotonAt
                                          physicalLandauWrongMovingFrameEnergyControl := by
  obtain ⟨_, source⟩ :=
    physical_landau_phenomenological_phonon_roton_flow_is_nonvacuous
  refine ⟨source, by
    norm_num [physicalLandau1941PhononRotonReadout], rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalLandauPhononRotonAt, PhysicalCommonSubthresholdFlowAt,
      physicalLandauMissingPotentialVortexOrderingControl,
      physicalLandauClaimedDerivedOrderingControl,
      physicalLandauMissingRotonGapControl,
      physicalLandauModernFiniteMomentumRotonControl,
      physicalLandauWrongPhononDispersionControl,
      physicalLandauWrongRotonDispersionControl,
      physicalLandauWrongRotonThresholdControl,
      physicalLandauPhononThresholdSubstitutionControl,
      physicalLandauSupercriticalFlowControl,
      physicalLandauWrongMovingFrameEnergyControl,
      physicalLandau1941PhononRotonReadout]

theorem
    landau_two_motion_statistics_and_second_sound_do_not_divide_atoms_into_species :
    PhysicalLandauPhononRotonAt physicalLandau1941PhononRotonReadout ∧
      physicalLandau1941PhononRotonReadout.finiteTemperatureNormalFraction =
          1 / 4 ∧
        physicalLandau1941PhononRotonReadout.finiteTemperatureSuperfluidFraction =
            3 / 4 ∧
          physicalLandau1941PhononRotonReadout.zeroTemperatureNormalFraction =
              0 ∧
            physicalLandau1941PhononRotonReadout.secondSoundVelocitySquared =
                3 / 4 ∧
              physicalLandau1941PhononRotonReadout.twoFluidDescriptionIsLiteralSpeciesDivision =
                  false ∧
                ¬PhysicalLandauPhononRotonAt
                    physicalLandauLiteralParticleSpeciesControl ∧
                  ¬PhysicalLandauPhononRotonAt
                      physicalLandauWrongNormalSuperfluidDensityControl ∧
                    ¬PhysicalLandauPhononRotonAt
                        physicalLandauMissingHydrodynamicCalculationControl ∧
                      ¬PhysicalLandauPhononRotonAt
                        physicalLandauWrongSecondSoundLimitControl := by
  obtain ⟨_, source⟩ :=
    physical_landau_phenomenological_phonon_roton_flow_is_nonvacuous
  refine ⟨source, by
    norm_num [physicalLandau1941PhononRotonReadout], by
    norm_num [physicalLandau1941PhononRotonReadout], rfl, by
    norm_num [physicalLandau1941PhononRotonReadout], rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalLandauPhononRotonAt, PhysicalCommonSubthresholdFlowAt,
      physicalLandauLiteralParticleSpeciesControl,
      physicalLandauWrongNormalSuperfluidDensityControl,
      physicalLandauMissingHydrodynamicCalculationControl,
      physicalLandauWrongSecondSoundLimitControl,
      physicalLandau1941PhononRotonReadout]

theorem
    bogoliubov_positive_interaction_and_canonical_truncation_produce_single_collective_branch :
    PhysicalBogoliubovCollectiveGasAt
        physicalBogoliubov1947CollectiveQuasiparticleReadout ∧
      physicalBogoliubov1947CollectiveQuasiparticleReadout.selectedMomentum =
          3 / 2 ∧
        physicalBogoliubov1947CollectiveQuasiparticleReadout.molecularKineticEnergy =
            9 / 8 ∧
          physicalBogoliubov1947CollectiveQuasiparticleReadout.collectiveSpectrumRadicand =
              225 / 64 ∧
            physicalBogoliubov1947CollectiveQuasiparticleReadout.collectiveExcitationEnergy =
                15 / 8 ∧
              physicalBogoliubov1947CollectiveQuasiparticleReadout.collectiveEnergyMomentumRatio =
                  5 / 4 ∧
                physicalBogoliubov1947CollectiveQuasiparticleReadout.movingFrameExcitationEnergy =
                    9 / 8 ∧
                  ¬PhysicalBogoliubovCollectiveGasAt
                      physicalBogoliubovMissingThermodynamicLimitControl ∧
                    ¬PhysicalBogoliubovCollectiveGasAt
                        physicalBogoliubovMissingMacroscopicCondensateControl ∧
                      ¬PhysicalBogoliubovCollectiveGasAt
                          physicalBogoliubovNegativeInteractionControl ∧
                        ¬PhysicalBogoliubovCollectiveGasAt
                            physicalBogoliubovMissingWeakInteractionControl ∧
                          ¬PhysicalBogoliubovCollectiveGasAt
                              physicalBogoliubovMissingFluctuationTruncationControl ∧
                            ¬PhysicalBogoliubovCollectiveGasAt
                                physicalBogoliubovMissingCanonicalTransformationControl ∧
                              ¬PhysicalBogoliubovCollectiveGasAt
                                  physicalBogoliubovWrongKineticEnergyControl ∧
                                ¬PhysicalBogoliubovCollectiveGasAt
                                    physicalBogoliubovWrongCollectiveRadicandControl ∧
                                  ¬PhysicalBogoliubovCollectiveGasAt
                                      physicalBogoliubovNegativeEnergyBranchControl ∧
                                    ¬PhysicalBogoliubovCollectiveGasAt
                                      physicalBogoliubovWrongSoundVelocityControl := by
  obtain ⟨_, source⟩ :=
    physical_bogoliubov_collective_quasiparticle_flow_is_nonvacuous
  refine ⟨source, by
    norm_num [physicalBogoliubov1947CollectiveQuasiparticleReadout], by
    norm_num [physicalBogoliubov1947CollectiveQuasiparticleReadout], by
    norm_num [physicalBogoliubov1947CollectiveQuasiparticleReadout], by
    norm_num [physicalBogoliubov1947CollectiveQuasiparticleReadout], by
    norm_num [physicalBogoliubov1947CollectiveQuasiparticleReadout], by
    norm_num [physicalBogoliubov1947CollectiveQuasiparticleReadout], ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalBogoliubovCollectiveGasAt,
      PhysicalCommonSubthresholdFlowAt,
      physicalBogoliubovMissingThermodynamicLimitControl,
      physicalBogoliubovMissingMacroscopicCondensateControl,
      physicalBogoliubovNegativeInteractionControl,
      physicalBogoliubovMissingWeakInteractionControl,
      physicalBogoliubovMissingFluctuationTruncationControl,
      physicalBogoliubovMissingCanonicalTransformationControl,
      physicalBogoliubovWrongKineticEnergyControl,
      physicalBogoliubovWrongCollectiveRadicandControl,
      physicalBogoliubovNegativeEnergyBranchControl,
      physicalBogoliubovWrongSoundVelocityControl,
      physicalBogoliubov1947CollectiveQuasiparticleReadout]

theorem
    bogoliubov_collective_quasiparticles_are_not_atoms_phonon_roton_species_or_number_conserving :
    PhysicalBogoliubovCollectiveGasAt
        physicalBogoliubov1947CollectiveQuasiparticleReadout ∧
      physicalBogoliubov1947CollectiveQuasiparticleReadout.collectiveQuasiparticlesAreIndividualMolecules =
          false ∧
        physicalBogoliubov1947CollectiveQuasiparticleReadout.distinctPhononAndRotonBranches =
            false ∧
          physicalBogoliubov1947CollectiveQuasiparticleReadout.retainedQuasiparticlesNoninteracting =
              true ∧
            physicalBogoliubov1947CollectiveQuasiparticleReadout.omittedResidualInteractionsPermitEquilibration =
                true ∧
              physicalBogoliubov1947CollectiveQuasiparticleReadout.quasiparticleNumberConserved =
                  false ∧
                ¬PhysicalBogoliubovCollectiveGasAt
                    physicalBogoliubovIndividualMoleculeSubstitutionControl ∧
                  ¬PhysicalBogoliubovCollectiveGasAt
                      physicalBogoliubovArtificialPhononRotonDivisionControl ∧
                    ¬PhysicalBogoliubovCollectiveGasAt
                        physicalBogoliubovMissingResidualEquilibrationControl ∧
                      ¬PhysicalBogoliubovCollectiveGasAt
                        physicalBogoliubovClaimedConservedQuasiparticleNumberControl := by
  obtain ⟨_, source⟩ :=
    physical_bogoliubov_collective_quasiparticle_flow_is_nonvacuous
  refine ⟨source, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalBogoliubovCollectiveGasAt,
      physicalBogoliubovIndividualMoleculeSubstitutionControl,
      physicalBogoliubovArtificialPhononRotonDivisionControl,
      physicalBogoliubovMissingResidualEquilibrationControl,
      physicalBogoliubovClaimedConservedQuasiparticleNumberControl,
      physicalBogoliubov1947CollectiveQuasiparticleReadout]

theorem
    bogoliubov_zero_temperature_depletion_distinguishes_condensate_and_superfluid_fractions :
    PhysicalBogoliubovCollectiveGasAt
        physicalBogoliubov1947CollectiveQuasiparticleReadout ∧
      physicalBogoliubov1947CollectiveQuasiparticleReadout.condensateFraction =
          9 / 10 ∧
        physicalBogoliubov1947CollectiveQuasiparticleReadout.depletionFraction =
            1 / 10 ∧
          physicalBogoliubov1947CollectiveQuasiparticleReadout.zeroTemperatureSuperfluidFraction =
              1 ∧
            physicalBogoliubov1947CollectiveQuasiparticleReadout.lowDensityExactScatteringReplacementProposed =
                true ∧
              physicalBogoliubov1947CollectiveQuasiparticleReadout.exactMicroscopicRealLiquidDerivationEstablished =
                  false ∧
                ¬PhysicalBogoliubovCollectiveGasAt
                    physicalBogoliubovZeroCondensateDepletionControl ∧
                  ¬PhysicalBogoliubovCollectiveGasAt
                      physicalBogoliubovCondensateEqualsSuperfluidDensityControl ∧
                    ¬PhysicalBogoliubovCollectiveGasAt
                        physicalBogoliubovMissingScatteringReplacementControl ∧
                      ¬PhysicalBogoliubovCollectiveGasAt
                        physicalBogoliubovClaimedExactRealLiquidDerivationControl := by
  obtain ⟨_, source⟩ :=
    physical_bogoliubov_collective_quasiparticle_flow_is_nonvacuous
  refine ⟨source, by
    norm_num [physicalBogoliubov1947CollectiveQuasiparticleReadout], by
    norm_num [physicalBogoliubov1947CollectiveQuasiparticleReadout], rfl, rfl,
    rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalBogoliubovCollectiveGasAt,
      physicalBogoliubovZeroCondensateDepletionControl,
      physicalBogoliubovCondensateEqualsSuperfluidDensityControl,
      physicalBogoliubovMissingScatteringReplacementControl,
      physicalBogoliubovClaimedExactRealLiquidDerivationControl,
      physicalBogoliubov1947CollectiveQuasiparticleReadout]

theorem selected_superfluid_channels_do_not_eliminate_all_dissipation_mechanisms :
    PhysicalLandauPhononRotonAt physicalLandau1941PhononRotonReadout ∧
      PhysicalBogoliubovCollectiveGasAt
          physicalBogoliubov1947CollectiveQuasiparticleReadout ∧
        physicalLandau1941PhononRotonReadout.allBoundaryVortexAndMultiparticleDissipationAbsent =
            false ∧
          physicalBogoliubov1947CollectiveQuasiparticleReadout.allBoundaryVortexAndMultiparticleDissipationAbsent =
              false ∧
            ¬PhysicalLandauPhononRotonAt
                physicalLandauClaimedUniversalDissipationControl ∧
              ¬PhysicalBogoliubovCollectiveGasAt
                physicalBogoliubovClaimedUniversalDissipationControl := by
  obtain ⟨_, landau⟩ :=
    physical_landau_phenomenological_phonon_roton_flow_is_nonvacuous
  obtain ⟨_, bogoliubov⟩ :=
    physical_bogoliubov_collective_quasiparticle_flow_is_nonvacuous
  refine ⟨landau, bogoliubov, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalLandauPhononRotonAt,
      PhysicalBogoliubovCollectiveGasAt, PhysicalCommonSubthresholdFlowAt,
      physicalLandauClaimedUniversalDissipationControl,
      physicalBogoliubovClaimedUniversalDissipationControl,
      physicalLandau1941PhononRotonReadout,
      physicalBogoliubov1947CollectiveQuasiparticleReadout]

theorem superfluid_source_overclaims_remain_epistemically_open :
    physicalSuperfluidInterpretationPossibility.TentativeAt
        physicalSuperfluidInterpretationEstablishment
          .landauPotentialVortexOrderingWasMicroscopicallyProved
            .landau1941PhenomenologicalPhononRotonLiquid ∧
      physicalSuperfluidInterpretationPossibility.TentativeAt
          physicalSuperfluidInterpretationEstablishment
            .landauTwoFluidComponentsAreLiteralParticleSpecies
              .landau1941PhenomenologicalPhononRotonLiquid ∧
        physicalSuperfluidInterpretationPossibility.TentativeAt
            physicalSuperfluidInterpretationEstablishment
              .landau1941RotonHasModernFiniteMomentumMinimum
                .landau1941PhenomenologicalPhononRotonLiquid ∧
          physicalSuperfluidInterpretationPossibility.TentativeAt
              physicalSuperfluidInterpretationEstablishment
                .selectedChannelSuppressesEveryBoundaryVortexAndMultiparticleProcess
                  .landau1941PhenomenologicalPhononRotonLiquid ∧
            physicalSuperfluidInterpretationPossibility.TentativeAt
                physicalSuperfluidInterpretationEstablishment
                  .bogoliubovCondensateContainsEveryMoleculeAtZeroTemperature
                    .bogoliubov1947WeaklyInteractingBoseGas ∧
              physicalSuperfluidInterpretationPossibility.TentativeAt
                  physicalSuperfluidInterpretationEstablishment
                    .bogoliubovSingleBranchSplitsIntoIndependentPhononAndRotonSpecies
                      .bogoliubov1947WeaklyInteractingBoseGas ∧
                physicalSuperfluidInterpretationPossibility.TentativeAt
                    physicalSuperfluidInterpretationEstablishment
                      .bogoliubovTruncationProvesExactStronglyInteractingHeliumSpectrum
                        .bogoliubov1947WeaklyInteractingBoseGas ∧
                  physicalSuperfluidInterpretationPossibility.TentativeAt
                      physicalSuperfluidInterpretationEstablishment
                        .scatteringReplacementProvesExactRealLiquidDynamics
                          .bogoliubov1947WeaklyInteractingBoseGas := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalSuperfluidInterpretationPossibility,
    physicalSuperfluidInterpretationEstablishment]

theorem
    superfluid_thresholds_distinguish_assumed_rotons_collective_bosons_depletion_and_scoped_dissipation :
    PhysicalSourceSuperfluidFlowAt
        .landau1941PhenomenologicalPhononRotonLiquid
          physicalLandau1941PhononRotonReadout ∧
      PhysicalSourceSuperfluidFlowAt
          .bogoliubov1947WeaklyInteractingBoseGas
            physicalBogoliubov1947CollectiveQuasiparticleReadout ∧
        physicalLandau1941PhononRotonReadout.rotonMinimumMomentum = 0 ∧
          physicalLandau1941PhononRotonReadout.criticalVelocity = 1 ∧
            physicalBogoliubov1947CollectiveQuasiparticleReadout.collectiveExcitationEnergy =
                15 / 8 ∧
              physicalBogoliubov1947CollectiveQuasiparticleReadout.condensateFraction =
                  9 / 10 ∧
                physicalBogoliubov1947CollectiveQuasiparticleReadout.zeroTemperatureSuperfluidFraction =
                    1 ∧
                  physicalLandau1941PhononRotonReadout.allBoundaryVortexAndMultiparticleDissipationAbsent =
                      false ∧
                    physicalBogoliubov1947CollectiveQuasiparticleReadout.exactMicroscopicRealLiquidDerivationEstablished =
                      false := by
  obtain ⟨landau, _⟩ :=
    physical_landau_phenomenological_phonon_roton_flow_is_nonvacuous
  obtain ⟨bogoliubov, _⟩ :=
    physical_bogoliubov_collective_quasiparticle_flow_is_nonvacuous
  exact ⟨landau, bogoliubov, rfl, rfl, by
    norm_num [physicalBogoliubov1947CollectiveQuasiparticleReadout], by
    norm_num [physicalBogoliubov1947CollectiveQuasiparticleReadout], rfl, rfl,
    rfl⟩

end Countermodels

end SubthresholdExcitationStabilityContext

end PhysicsLogic.Framework
