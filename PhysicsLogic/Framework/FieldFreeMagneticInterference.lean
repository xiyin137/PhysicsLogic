import PhysicsLogic.Philosophy.Covariance
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.SymmetryAndGauge
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic

/-!
# Field-Free Magnetic Interference

Aharonov and Bohm 1959 and Berry 1984 independently use the same narrow
magnetic inference. A charged quantum state has two coherent alternatives in
an accessible region from which the magnetic-field support is excluded. The
alternatives form a closed circuit around that support. A paper-local
calculation identifies the closed circulation with the enclosed flux and with
a gauge-invariant relative phase. A separate interference calculation and
interpretation bridge then make the observed fringe pattern depend on the
enclosed flux even though the magnetic field vanishes throughout the
accessible region.

The proof-free shared model retains all twelve selected physical objects and
all seventeen relation families used by this inference. Exact retention of
those semantics is required before route applicability or theory/world
grounding. This module does not identify Aharonov and Bohm's split electron
beams with Berry's transported and reference boxes. It also does not import
their scalar-potential, scattering, adiabatic-holonomy, degeneracy, or spin
arguments.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.Covariance
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.SymmetryAndGauge
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uSystem uState uRegion uSupport uPath uCircuit uPotential uField
  uFlux uPhase uExperiment uTheory uWorld uDerivation

/--
The selected field-free flux configuration represented by gauge-related
vector potentials. Keeping the region, excluded support, field, and flux
together prevents the representation projection from treating a bare flux
label as the complete physical situation.
-/
structure FieldFreeFluxConfiguration
    (Region : Type uRegion)
    (FieldSupport : Type uSupport)
    (Field : Type uField)
    (Flux : Type uFlux) where
  accessibleRegion : Region
  fieldSupport : FieldSupport
  magneticField : Field
  enclosedFlux : Flux

structure FieldFreeMagneticInterferenceModel
    (System : Type uSystem)
    (State : Type uState)
    (Region : Type uRegion)
    (FieldSupport : Type uSupport)
    (Path : Type uPath)
    (Circuit : Type uCircuit)
    (Potential : Type uPotential)
    (Field : Type uField)
    (Flux : Type uFlux)
    (Phase : Type uPhase)
    (Experiment : Type uExperiment) where
  system : System
  state : State
  accessibleRegion : Region
  fieldSupport : FieldSupport
  firstPath : Path
  secondPath : Path
  closedCircuit : Circuit
  vectorPotential : Potential
  magneticField : Field
  enclosedFlux : Flux
  relativePhase : Phase
  interferenceExperiment : Experiment
  chargedQuantumSystem : System -> Prop
  stateBelongsToSystem : State -> System -> Prop
  coherentAlternativePaths : State -> Path -> Path -> Prop
  pathLiesInAccessibleRegion : Path -> Region -> Prop
  fieldSupportExcludedFromRegion : FieldSupport -> Region -> Prop
  magneticFieldSupportedWithin : Field -> FieldSupport -> Prop
  magneticFieldVanishesThroughout : Field -> Region -> Prop
  alternativesComposeClosedCircuit : Path -> Path -> Circuit -> Prop
  circuitEnclosesFieldSupport : Circuit -> FieldSupport -> Prop
  vectorPotentialDefinedOnRegion : Potential -> Region -> Prop
  gaugeRelated : Potential -> Potential -> Prop
  closedLoopPhaseValue : Potential -> Circuit -> Phase
  circulationEqualsEnclosedFlux : Potential -> Circuit -> Flux -> Prop
  phaseRepresentsFluxCoupling : Phase -> Flux -> Prop
  experimentRecombinesAlternatives :
    Experiment -> State -> Path -> Path -> Prop
  interferencePatternDependsOnPhase : Experiment -> Phase -> Prop
  interferencePatternDependsOnEnclosedFlux : Experiment -> Flux -> Prop

/--
Proof-free data selecting one complete field-free magnetic-interference
problem. It retains the exact shared model but no proof that its setup,
calculation, or interference output obtains.
-/
structure FieldFreeMagneticInterferenceConstraint
    (System : Type uSystem)
    (State : Type uState)
    (Region : Type uRegion)
    (FieldSupport : Type uSupport)
    (Path : Type uPath)
    (Circuit : Type uCircuit)
    (Potential : Type uPotential)
    (Field : Type uField)
    (Flux : Type uFlux)
    (Phase : Type uPhase)
    (Experiment : Type uExperiment) where
  model :
    FieldFreeMagneticInterferenceModel
      System State Region FieldSupport Path Circuit Potential Field Flux Phase
        Experiment

/--
The source-sensitive constraint pairs the selected interference problem with
one typed paper-local derivation and its proposition-valued realization
relation. It stores no proof that either the derivation or technical route
obtains.
-/
structure FieldFreeMagneticInterferenceDerivationConstraint
    (System : Type uSystem)
    (State : Type uState)
    (Region : Type uRegion)
    (FieldSupport : Type uSupport)
    (Path : Type uPath)
    (Circuit : Type uCircuit)
    (Potential : Type uPotential)
    (Field : Type uField)
    (Flux : Type uFlux)
    (Phase : Type uPhase)
    (Experiment : Type uExperiment)
    (Derivation : Type uDerivation) where
  interferenceConstraint :
    FieldFreeMagneticInterferenceConstraint
      System State Region FieldSupport Path Circuit Potential Field Flux Phase
        Experiment
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The situated phenomenon explained by the shared route. It retains the
charged system, coherent alternatives, field-free region, enclosed flux,
representative-independent relative phase, and recombined interference
experiment, but not the vector-potential calculation or paper derivation that
produces them.
-/
structure FieldFreeFluxSensitiveInterferencePhenomenon
    (System : Type uSystem)
    (State : Type uState)
    (Region : Type uRegion)
    (FieldSupport : Type uSupport)
    (Path : Type uPath)
    (Circuit : Type uCircuit)
    (Field : Type uField)
    (Flux : Type uFlux)
    (Phase : Type uPhase)
    (Experiment : Type uExperiment) where
  system : System
  state : State
  accessibleRegion : Region
  fieldSupport : FieldSupport
  firstPath : Path
  secondPath : Path
  closedCircuit : Circuit
  magneticField : Field
  enclosedFlux : Flux
  relativePhase : Phase
  interferenceExperiment : Experiment

namespace FieldFreeMagneticInterferenceModel

variable
  {System : Type uSystem}
  {State : Type uState}
  {Region : Type uRegion}
  {FieldSupport : Type uSupport}
  {Path : Type uPath}
  {Circuit : Type uCircuit}
  {Potential : Type uPotential}
  {Field : Type uField}
  {Flux : Type uFlux}
  {Phase : Type uPhase}
  {Experiment : Type uExperiment}

/-- The exact proof-free interference constraint selected by this model. -/
def selectedFieldFreeMagneticInterferenceConstraint
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) :
    FieldFreeMagneticInterferenceConstraint
      System State Region FieldSupport Path Circuit Potential Field Flux Phase
        Experiment where
  model := model

/-- The selected source-sensitive version of the interference constraint. -/
def selectedFieldFreeMagneticInterferenceDerivationConstraint
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    FieldFreeMagneticInterferenceDerivationConstraint
      System State Region FieldSupport Path Circuit Potential Field Flux Phase
        Experiment Derivation where
  interferenceConstraint :=
    model.selectedFieldFreeMagneticInterferenceConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact situated interference phenomenon selected by this model. -/
def selectedFieldFreeFluxSensitiveInterferencePhenomenon
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) :
    FieldFreeFluxSensitiveInterferencePhenomenon
      System State Region FieldSupport Path Circuit Field Flux Phase Experiment
      where
  system := model.system
  state := model.state
  accessibleRegion := model.accessibleRegion
  fieldSupport := model.fieldSupport
  firstPath := model.firstPath
  secondPath := model.secondPath
  closedCircuit := model.closedCircuit
  magneticField := model.magneticField
  enclosedFlux := model.enclosedFlux
  relativePhase := model.relativePhase
  interferenceExperiment := model.interferenceExperiment

/-- The complete field-free flux configuration selected by the model. -/
def selectedFluxConfiguration
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) :
    FieldFreeFluxConfiguration Region FieldSupport Field Flux where
  accessibleRegion := model.accessibleRegion
  fieldSupport := model.fieldSupport
  magneticField := model.magneticField
  enclosedFlux := model.enclosedFlux

/--
The scoped gauge representation used by the field-free interference route.
A potential represents the selected physical configuration only when it lies
in the selected gauge orbit, is defined in the accessible region, retains the
field-free support data, and has the selected flux circulation. The value of
the selected circuit is its closed-loop phase.
-/
def toFluxPhaseRepresentationContext
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) :
    RepresentationContext
      Potential (FieldFreeFluxConfiguration Region FieldSupport Field Flux)
        Circuit Phase where
  represents := fun potential configuration =>
    configuration = model.selectedFluxConfiguration ∧
      model.vectorPotentialDefinedOnRegion
          potential configuration.accessibleRegion ∧
        model.fieldSupportExcludedFromRegion
            configuration.fieldSupport configuration.accessibleRegion ∧
          model.magneticFieldSupportedWithin
              configuration.magneticField configuration.fieldSupport ∧
            model.magneticFieldVanishesThroughout
                configuration.magneticField configuration.accessibleRegion ∧
              model.circuitEnclosesFieldSupport
                  model.closedCircuit configuration.fieldSupport ∧
                model.gaugeRelated model.vectorPotential potential ∧
                  model.circulationEqualsEnclosedFlux
                    potential model.closedCircuit configuration.enclosedFlux
  relatedByRedundancy := model.gaugeRelated
  valueAt := fun circuit potential =>
    model.closedLoopPhaseValue potential circuit

/--
The selected closed-loop phase is representative-independent for the
actually represented field-free flux configuration.
-/
def RepresentativeIndependentSelectedFluxPhaseAt
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) : Prop :=
  model.toFluxPhaseRepresentationContext.ValueIsPhysicalAt
    model.closedCircuit model.selectedFluxConfiguration

/--
Gauge-related vector potentials redescribe the same selected closed-loop
phase law. The transformation is restricted to the actual selected gauge
orbit and does not assert covariance for arbitrary potentials or spacetime
coordinate changes.
-/
def toSelectedGaugePhaseCovarianceContext
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) :
    LawCovarianceContext Potential Potential Phase where
  admissibleReexpression := fun potential =>
    model.gaugeRelated model.vectorPotential potential
  reexpresses := fun transformation initial final =>
    initial = model.vectorPotential ∧ final = transformation
  lawSatisfied := fun phase potential =>
    model.closedLoopPhaseValue potential model.closedCircuit = phase

end FieldFreeMagneticInterferenceModel

structure FieldFreeMagneticInterferenceTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (State : Type uState)
    (Region : Type uRegion)
    (FieldSupport : Type uSupport)
    (Path : Type uPath)
    (Circuit : Type uCircuit)
    (Potential : Type uPotential)
    (Field : Type uField)
    (Flux : Type uFlux)
    (Phase : Type uPhase)
    (Experiment : Type uExperiment) where
  theory : Theory
  model :
    FieldFreeMagneticInterferenceModel
      System State Region FieldSupport Path Circuit Potential Field Flux Phase
        Experiment

structure FieldFreeMagneticInterferenceWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (State : Type uState)
    (Region : Type uRegion)
    (FieldSupport : Type uSupport)
    (Path : Type uPath)
    (Circuit : Type uCircuit)
    (Potential : Type uPotential)
    (Field : Type uField)
    (Flux : Type uFlux)
    (Phase : Type uPhase)
    (Experiment : Type uExperiment) where
  world : World
  model :
    FieldFreeMagneticInterferenceModel
      System State Region FieldSupport Path Circuit Potential Field Flux Phase
        Experiment

inductive FieldFreeMagneticInterferenceClaim where
  | selectedFieldFreeSemantics
  | selectedFieldFreeSetup
  | closedCirculationCalculation
  | interferenceCalculation
  | fluxInterpretationBridge
  | routeApplicable
  | gaugeInvariantClosedLoopPhase
  | phaseDependentInterference
  | fluxDependentInterference
  | establishedFieldFreeMagneticInterference
deriving DecidableEq, Repr

structure FieldFreeMagneticInterferenceInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (State : Type uState)
    (Region : Type uRegion)
    (FieldSupport : Type uSupport)
    (Path : Type uPath)
    (Circuit : Type uCircuit)
    (Potential : Type uPotential)
    (Field : Type uField)
    (Flux : Type uFlux)
    (Phase : Type uPhase)
    (Experiment : Type uExperiment) where
  theoryUsesInterferenceModel :
    Theory ->
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment ->
      Prop
  interferenceModelRepresentsWorld :
    FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment ->
      World -> Prop
  theoryClaim :
    Theory ->
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment ->
      FieldFreeMagneticInterferenceClaim -> Prop
  physicalClaim :
    World ->
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment ->
      FieldFreeMagneticInterferenceClaim -> Prop

structure FieldFreeMagneticInterferenceContext
    (System : Type uSystem)
    (State : Type uState)
    (Region : Type uRegion)
    (FieldSupport : Type uSupport)
    (Path : Type uPath)
    (Circuit : Type uCircuit)
    (Potential : Type uPotential)
    (Field : Type uField)
    (Flux : Type uFlux)
    (Phase : Type uPhase)
    (Experiment : Type uExperiment) where
  selectedSystem : System
  selectedState : State
  selectedAccessibleRegion : Region
  selectedFieldSupport : FieldSupport
  selectedFirstPath : Path
  selectedSecondPath : Path
  selectedClosedCircuit : Circuit
  selectedVectorPotential : Potential
  selectedMagneticField : Field
  selectedEnclosedFlux : Flux
  selectedRelativePhase : Phase
  selectedInterferenceExperiment : Experiment
  chargedQuantumSystem : System -> Prop
  stateBelongsToSystem : State -> System -> Prop
  coherentAlternativePaths : State -> Path -> Path -> Prop
  pathLiesInAccessibleRegion : Path -> Region -> Prop
  fieldSupportExcludedFromRegion : FieldSupport -> Region -> Prop
  magneticFieldSupportedWithin : Field -> FieldSupport -> Prop
  magneticFieldVanishesThroughout : Field -> Region -> Prop
  alternativesComposeClosedCircuit : Path -> Path -> Circuit -> Prop
  circuitEnclosesFieldSupport : Circuit -> FieldSupport -> Prop
  vectorPotentialDefinedOnRegion : Potential -> Region -> Prop
  gaugeRelated : Potential -> Potential -> Prop
  closedLoopPhaseValue : Potential -> Circuit -> Phase
  circulationEqualsEnclosedFlux : Potential -> Circuit -> Flux -> Prop
  phaseRepresentsFluxCoupling : Phase -> Flux -> Prop
  experimentRecombinesAlternatives :
    Experiment -> State -> Path -> Path -> Prop
  interferencePatternDependsOnPhase : Experiment -> Phase -> Prop
  interferencePatternDependsOnEnclosedFlux : Experiment -> Flux -> Prop

def fieldFreeMagneticInterferenceTheoryAt
    {Theory : Type uTheory}
    {System : Type uSystem}
    {State : Type uState}
    {Region : Type uRegion}
    {FieldSupport : Type uSupport}
    {Path : Type uPath}
    {Circuit : Type uCircuit}
    {Potential : Type uPotential}
    {Field : Type uField}
    {Flux : Type uFlux}
    {Phase : Type uPhase}
    {Experiment : Type uExperiment}
    (theory : Theory)
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) :
    FieldFreeMagneticInterferenceTheory
      Theory System State Region FieldSupport Path Circuit Potential Field Flux
        Phase Experiment :=
  ⟨theory, model⟩

def fieldFreeMagneticInterferenceWorldAt
    {World : Type uWorld}
    {System : Type uSystem}
    {State : Type uState}
    {Region : Type uRegion}
    {FieldSupport : Type uSupport}
    {Path : Type uPath}
    {Circuit : Type uCircuit}
    {Potential : Type uPotential}
    {Field : Type uField}
    {Flux : Type uFlux}
    {Phase : Type uPhase}
    {Experiment : Type uExperiment}
    (world : World)
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) :
    FieldFreeMagneticInterferenceWorld
      World System State Region FieldSupport Path Circuit Potential Field Flux
        Phase Experiment :=
  ⟨world, model⟩

namespace FieldFreeMagneticInterferenceContext

variable
  {System : Type uSystem}
  {State : Type uState}
  {Region : Type uRegion}
  {FieldSupport : Type uSupport}
  {Path : Type uPath}
  {Circuit : Type uCircuit}
  {Potential : Type uPotential}
  {Field : Type uField}
  {Flux : Type uFlux}
  {Phase : Type uPhase}
  {Experiment : Type uExperiment}
  (context :
    FieldFreeMagneticInterferenceContext
      System State Region FieldSupport Path Circuit Potential Field Flux Phase
        Experiment)

def calculationModelAt
    (system : System)
    (state : State)
    (accessibleRegion : Region)
    (fieldSupport : FieldSupport)
    (firstPath secondPath : Path)
    (closedCircuit : Circuit)
    (vectorPotential : Potential)
    (magneticField : Field)
    (enclosedFlux : Flux)
    (relativePhase : Phase)
    (interferenceExperiment : Experiment) :
    FieldFreeMagneticInterferenceModel
      System State Region FieldSupport Path Circuit Potential Field Flux Phase
        Experiment where
  system := system
  state := state
  accessibleRegion := accessibleRegion
  fieldSupport := fieldSupport
  firstPath := firstPath
  secondPath := secondPath
  closedCircuit := closedCircuit
  vectorPotential := vectorPotential
  magneticField := magneticField
  enclosedFlux := enclosedFlux
  relativePhase := relativePhase
  interferenceExperiment := interferenceExperiment
  chargedQuantumSystem := context.chargedQuantumSystem
  stateBelongsToSystem := context.stateBelongsToSystem
  coherentAlternativePaths := context.coherentAlternativePaths
  pathLiesInAccessibleRegion := context.pathLiesInAccessibleRegion
  fieldSupportExcludedFromRegion := context.fieldSupportExcludedFromRegion
  magneticFieldSupportedWithin := context.magneticFieldSupportedWithin
  magneticFieldVanishesThroughout := context.magneticFieldVanishesThroughout
  alternativesComposeClosedCircuit := context.alternativesComposeClosedCircuit
  circuitEnclosesFieldSupport := context.circuitEnclosesFieldSupport
  vectorPotentialDefinedOnRegion := context.vectorPotentialDefinedOnRegion
  gaugeRelated := context.gaugeRelated
  closedLoopPhaseValue := context.closedLoopPhaseValue
  circulationEqualsEnclosedFlux := context.circulationEqualsEnclosedFlux
  phaseRepresentsFluxCoupling := context.phaseRepresentsFluxCoupling
  experimentRecombinesAlternatives := context.experimentRecombinesAlternatives
  interferencePatternDependsOnPhase :=
    context.interferencePatternDependsOnPhase
  interferencePatternDependsOnEnclosedFlux :=
    context.interferencePatternDependsOnEnclosedFlux

def modelAt
    (system : System)
    (state : State)
    (accessibleRegion : Region)
    (fieldSupport : FieldSupport)
    (firstPath secondPath : Path)
    (closedCircuit : Circuit)
    (vectorPotential : Potential)
    (magneticField : Field)
    (enclosedFlux : Flux)
    (relativePhase : Phase)
    (interferenceExperiment : Experiment) :
    FieldFreeMagneticInterferenceModel
      System State Region FieldSupport Path Circuit Potential Field Flux Phase
        Experiment :=
  context.calculationModelAt system state accessibleRegion fieldSupport
    firstPath secondPath closedCircuit vectorPotential magneticField
      enclosedFlux relativePhase interferenceExperiment

def SelectedFieldFreeMagneticInterferenceSemanticsAt
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) : Prop :=
  model =
    context.calculationModelAt
      context.selectedSystem context.selectedState context.selectedAccessibleRegion
        context.selectedFieldSupport context.selectedFirstPath
          context.selectedSecondPath context.selectedClosedCircuit
            context.selectedVectorPotential context.selectedMagneticField
              context.selectedEnclosedFlux context.selectedRelativePhase
                context.selectedInterferenceExperiment

def SelectedFieldFreeSetup : Prop :=
  context.chargedQuantumSystem context.selectedSystem ∧
    context.stateBelongsToSystem
      context.selectedState context.selectedSystem ∧
    context.coherentAlternativePaths
      context.selectedState context.selectedFirstPath context.selectedSecondPath ∧
    context.pathLiesInAccessibleRegion
      context.selectedFirstPath context.selectedAccessibleRegion ∧
    context.pathLiesInAccessibleRegion
      context.selectedSecondPath context.selectedAccessibleRegion ∧
    context.fieldSupportExcludedFromRegion
      context.selectedFieldSupport context.selectedAccessibleRegion ∧
    context.magneticFieldSupportedWithin
      context.selectedMagneticField context.selectedFieldSupport ∧
    context.magneticFieldVanishesThroughout
      context.selectedMagneticField context.selectedAccessibleRegion ∧
    context.alternativesComposeClosedCircuit
      context.selectedFirstPath context.selectedSecondPath
        context.selectedClosedCircuit ∧
    context.circuitEnclosesFieldSupport
      context.selectedClosedCircuit context.selectedFieldSupport ∧
    context.vectorPotentialDefinedOnRegion
      context.selectedVectorPotential context.selectedAccessibleRegion

def FieldFreeSetupDataAt
    (_context :
      FieldFreeMagneticInterferenceContext
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) : Prop :=
  model.chargedQuantumSystem model.system ∧
    model.stateBelongsToSystem model.state model.system ∧
    model.coherentAlternativePaths model.state model.firstPath model.secondPath ∧
    model.pathLiesInAccessibleRegion model.firstPath model.accessibleRegion ∧
    model.pathLiesInAccessibleRegion model.secondPath model.accessibleRegion ∧
    model.fieldSupportExcludedFromRegion
      model.fieldSupport model.accessibleRegion ∧
    model.magneticFieldSupportedWithin model.magneticField model.fieldSupport ∧
    model.magneticFieldVanishesThroughout
      model.magneticField model.accessibleRegion ∧
    model.alternativesComposeClosedCircuit
      model.firstPath model.secondPath model.closedCircuit ∧
    model.circuitEnclosesFieldSupport model.closedCircuit model.fieldSupport ∧
    model.vectorPotentialDefinedOnRegion
      model.vectorPotential model.accessibleRegion

def SelectedFieldFreeSetupAt
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) : Prop :=
  context.SelectedFieldFreeMagneticInterferenceSemanticsAt model ∧
    context.FieldFreeSetupDataAt model

theorem selected_semantics_and_context_setup_establish_model_setup
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (selected :
      context.SelectedFieldFreeMagneticInterferenceSemanticsAt model)
    (setup : context.SelectedFieldFreeSetup) :
    context.SelectedFieldFreeSetupAt model := by
  refine ⟨selected, ?_⟩
  rw [selected]
  simpa [FieldFreeSetupDataAt, SelectedFieldFreeSetup, calculationModelAt]
    using setup

theorem selected_model_setup_exposes_context_setup
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (setup : context.SelectedFieldFreeSetupAt model) :
    context.SelectedFieldFreeSetup := by
  rcases setup with ⟨selected, data⟩
  rw [selected] at data
  simpa [FieldFreeSetupDataAt, SelectedFieldFreeSetup, calculationModelAt]
    using data

def GaugeInvariantClosedLoopPhaseAt
    (_context :
      FieldFreeMagneticInterferenceContext
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) : Prop :=
  ∀ potential,
    model.gaugeRelated model.vectorPotential potential ->
      model.closedLoopPhaseValue potential model.closedCircuit =
        model.relativePhase

/--
The complete inhabited field-free magnetic interference route at one selected
model. In addition to the actual setup and calculated outputs, it requires a
selected gauge-related representative so the universal gauge-invariance
clause cannot be satisfied by an empty gauge orbit.
-/
def NonvacuousFieldFreeMagneticInterferenceAt
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) : Prop :=
  context.FieldFreeSetupDataAt model ∧
    model.firstPath ≠ model.secondPath ∧
      model.gaugeRelated model.vectorPotential model.vectorPotential ∧
        model.circulationEqualsEnclosedFlux
            model.vectorPotential model.closedCircuit model.enclosedFlux ∧
          model.closedLoopPhaseValue model.vectorPotential model.closedCircuit =
              model.relativePhase ∧
            model.phaseRepresentsFluxCoupling
                model.relativePhase model.enclosedFlux ∧
              context.GaugeInvariantClosedLoopPhaseAt model ∧
                model.experimentRecombinesAlternatives
                    model.interferenceExperiment model.state
                      model.firstPath model.secondPath ∧
                  model.interferencePatternDependsOnPhase
                      model.interferenceExperiment model.relativePhase ∧
                    model.interferencePatternDependsOnEnclosedFlux
                      model.interferenceExperiment model.enclosedFlux

/-- A completed magnetic route covariantly preserves its inhabited flux-phase law. -/
theorem nonvacuous_interference_realizes_selected_gauge_phase_covariance
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
    (result : context.NonvacuousFieldFreeMagneticInterferenceAt model) :
    model.toSelectedGaugePhaseCovarianceContext.NonvacuousLawCovariant
      model.relativePhase := by
  rcases result with
    ⟨_setup, _differentPaths, gaugeWitness, _circulation, _selectedPhase,
      _coupling, invariant, _remaining⟩
  constructor
  · intro transformation initial final admissible reexpression
    rcases reexpression with ⟨initialIsSelected, finalIsTransformation⟩
    constructor
    · intro _selected
      rw [finalIsTransformation]
      exact invariant transformation admissible
    · intro _transformed
      rw [initialIsSelected]
      exact invariant model.vectorPotential gaugeWitness
  · exact
      ⟨model.vectorPotential, model.vectorPotential, model.vectorPotential,
        gaugeWitness, rfl, rfl⟩

/--
The gauge-representation consequence of the field-free route together with
its separate interferometric readout. Representative independence alone is
not identified with experimental observation.
-/
def RepresentativeIndependentInterferometricFluxPhaseAt
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) : Prop :=
  context.FieldFreeSetupDataAt model ∧
    model.RepresentativeIndependentSelectedFluxPhaseAt ∧
      model.closedLoopPhaseValue
          model.vectorPotential model.closedCircuit = model.relativePhase ∧
        model.phaseRepresentsFluxCoupling
            model.relativePhase model.enclosedFlux ∧
          model.experimentRecombinesAlternatives
              model.interferenceExperiment model.state
                model.firstPath model.secondPath ∧
            model.interferencePatternDependsOnPhase
                model.interferenceExperiment model.relativePhase ∧
              model.interferencePatternDependsOnEnclosedFlux
                model.interferenceExperiment model.enclosedFlux

theorem gauge_invariant_selected_flux_phase_is_representative_independent
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
    (setup : context.FieldFreeSetupDataAt model)
    (selectedGaugeRepresentative :
      model.gaugeRelated model.vectorPotential model.vectorPotential)
    (circulation :
      model.circulationEqualsEnclosedFlux
        model.vectorPotential model.closedCircuit model.enclosedFlux)
    (gaugeInvariant : context.GaugeInvariantClosedLoopPhaseAt model) :
    model.RepresentativeIndependentSelectedFluxPhaseAt := by
  rcases setup with
    ⟨_charged, _state, _coherent, _firstPath, _secondPath,
      supportExcluded, fieldSupported, fieldVanishes, _circuit,
      circuitEncloses, potentialDefined⟩
  constructor
  · refine ⟨model.vectorPotential, ?_⟩
    exact
      ⟨rfl, potentialDefined, supportExcluded, fieldSupported, fieldVanishes,
        circuitEncloses, selectedGaugeRepresentative, circulation⟩
  · intro first second firstRepresents secondRepresents
    rcases firstRepresents with
      ⟨_firstConfiguration, _firstDefined, _firstExcluded, _firstSupported,
        _firstVanishes, _firstEncloses, firstGauge, _firstCirculation⟩
    rcases secondRepresents with
      ⟨_secondConfiguration, _secondDefined, _secondExcluded,
        _secondSupported, _secondVanishes, _secondEncloses, secondGauge,
          _secondCirculation⟩
    exact
      (gaugeInvariant first firstGauge).trans
        (gaugeInvariant second secondGauge).symm

theorem nonvacuous_interference_realizes_representative_independent_interferometric_flux_phase
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
    (result : context.NonvacuousFieldFreeMagneticInterferenceAt model) :
    context.RepresentativeIndependentInterferometricFluxPhaseAt model := by
  rcases result with
    ⟨setup, _distinctPaths, selectedGaugeRepresentative, circulation,
      phaseValue, fluxCoupling, gaugeInvariant, recombination, phaseReadout,
        fluxReadout⟩
  exact
    ⟨setup,
      context.gauge_invariant_selected_flux_phase_is_representative_independent
        model setup selectedGaugeRepresentative circulation gaugeInvariant,
      phaseValue, fluxCoupling, recombination, phaseReadout, fluxReadout⟩

def ClosedCirculationCalculationAt
    (_context :
      FieldFreeMagneticInterferenceContext
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) : Prop :=
  _context.FieldFreeSetupDataAt model ->
    model.circulationEqualsEnclosedFlux
        model.vectorPotential model.closedCircuit model.enclosedFlux ∧
    model.closedLoopPhaseValue model.vectorPotential model.closedCircuit =
        model.relativePhase ∧
    model.phaseRepresentsFluxCoupling model.relativePhase model.enclosedFlux ∧
    _context.GaugeInvariantClosedLoopPhaseAt model

def InterferenceCalculationAt
    (_context :
      FieldFreeMagneticInterferenceContext
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) : Prop :=
  _context.FieldFreeSetupDataAt model ->
    model.experimentRecombinesAlternatives
        model.interferenceExperiment model.state model.firstPath model.secondPath ∧
    model.interferencePatternDependsOnPhase
      model.interferenceExperiment model.relativePhase

def FluxInterpretationBridgeAt
    (_context :
      FieldFreeMagneticInterferenceContext
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) : Prop :=
  model.phaseRepresentsFluxCoupling model.relativePhase model.enclosedFlux ->
    model.interferencePatternDependsOnPhase
        model.interferenceExperiment model.relativePhase ->
      model.interferencePatternDependsOnEnclosedFlux
        model.interferenceExperiment model.enclosedFlux

def FieldFreeMagneticInterferenceRouteApplicableAt
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) : Prop :=
  context.SelectedFieldFreeSetupAt model ∧
    context.ClosedCirculationCalculationAt model ∧
    context.InterferenceCalculationAt model ∧
    context.FluxInterpretationBridgeAt model

def EstablishedFieldFreeMagneticInterferenceAt
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) : Prop :=
  context.SelectedFieldFreeMagneticInterferenceSemanticsAt model ∧
    context.FieldFreeSetupDataAt model ∧
      model.circulationEqualsEnclosedFlux
        model.vectorPotential model.closedCircuit model.enclosedFlux ∧
        model.closedLoopPhaseValue model.vectorPotential model.closedCircuit =
            model.relativePhase ∧
          model.phaseRepresentsFluxCoupling
              model.relativePhase model.enclosedFlux ∧
            context.GaugeInvariantClosedLoopPhaseAt model ∧
              model.experimentRecombinesAlternatives
                  model.interferenceExperiment model.state
                    model.firstPath model.secondPath ∧
                model.interferencePatternDependsOnPhase
                    model.interferenceExperiment model.relativePhase ∧
                  model.interferencePatternDependsOnEnclosedFlux
                    model.interferenceExperiment model.enclosedFlux

/-!
The ordinary structural projection records the complete nonvacuous technical
route while forgetting which paper supplied it. The source-sensitive
projection adds a typed derivation token. Both stop at the situated
representative-independent, flux-sensitive interference phenomenon rather
than importing either paper's wider interpretation of electromagnetic
potentials or geometrical phase.
-/
def toStructuralExplanationContext
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) :
    StructuralExplanationContext
      (FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
      (FieldFreeMagneticInterferenceConstraint
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
      (FieldFreeFluxSensitiveInterferencePhenomenon
        System State Region FieldSupport Path Circuit Field Flux Phase
          Experiment)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedFieldFreeMagneticInterferenceConstraint ∧
        regime = () ∧
          context.FieldFreeMagneticInterferenceRouteApplicableAt candidate ∧
            candidate.firstPath ≠ candidate.secondPath ∧
              candidate.gaugeRelated
                candidate.vectorPotential candidate.vectorPotential
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          model.selectedFieldFreeFluxSensitiveInterferencePhenomenon ∧
        regime = () ∧
          context.FieldFreeSetupDataAt candidate ∧
            candidate.firstPath ≠ candidate.secondPath ∧
              candidate.RepresentativeIndependentSelectedFluxPhaseAt ∧
                candidate.closedLoopPhaseValue
                    candidate.vectorPotential candidate.closedCircuit =
                  candidate.relativePhase ∧
                  candidate.phaseRepresentsFluxCoupling
                      candidate.relativePhase candidate.enclosedFlux ∧
                    candidate.experimentRecombinesAlternatives
                        candidate.interferenceExperiment candidate.state
                          candidate.firstPath candidate.secondPath ∧
                      candidate.interferencePatternDependsOnPhase
                          candidate.interferenceExperiment
                            candidate.relativePhase ∧
                        candidate.interferencePatternDependsOnEnclosedFlux
                          candidate.interferenceExperiment candidate.enclosedFlux

def DirectStructuralFieldFreeMagneticInterferenceExplanationAt
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedFieldFreeFluxSensitiveInterferencePhenomenon ()

def toSourceSensitiveStructuralExplanationContext
    (context :
      FieldFreeMagneticInterferenceContext
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
      (FieldFreeMagneticInterferenceDerivationConstraint
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment Derivation)
      (FieldFreeFluxSensitiveInterferencePhenomenon
        System State Region FieldSupport Path Circuit Field Flux Phase
          Experiment)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedFieldFreeMagneticInterferenceDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = () ∧
          derivationObtains sourceDerivation ∧
            context.FieldFreeMagneticInterferenceRouteApplicableAt candidate ∧
              candidate.firstPath ≠ candidate.secondPath ∧
                candidate.gaugeRelated
                  candidate.vectorPotential candidate.vectorPotential
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

def DirectSourceStructuralFieldFreeMagneticInterferenceExplanationAt
    (context :
      FieldFreeMagneticInterferenceContext
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedFieldFreeFluxSensitiveInterferencePhenomenon ()

theorem established_interference_iff_selected_semantics_and_realized_outputs
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) :
    context.EstablishedFieldFreeMagneticInterferenceAt model ↔
      context.SelectedFieldFreeMagneticInterferenceSemanticsAt model ∧
        context.FieldFreeSetupDataAt model ∧
          model.circulationEqualsEnclosedFlux
              model.vectorPotential model.closedCircuit model.enclosedFlux ∧
            model.closedLoopPhaseValue
                model.vectorPotential model.closedCircuit = model.relativePhase ∧
              model.phaseRepresentsFluxCoupling
                  model.relativePhase model.enclosedFlux ∧
                context.GaugeInvariantClosedLoopPhaseAt model ∧
                  model.experimentRecombinesAlternatives
                      model.interferenceExperiment model.state
                        model.firstPath model.secondPath ∧
                    model.interferencePatternDependsOnPhase
                        model.interferenceExperiment model.relativePhase ∧
                      model.interferencePatternDependsOnEnclosedFlux
                        model.interferenceExperiment model.enclosedFlux :=
  Iff.rfl

def ClaimHoldsAt
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) :
    FieldFreeMagneticInterferenceClaim -> Prop
  | .selectedFieldFreeSemantics =>
      context.SelectedFieldFreeMagneticInterferenceSemanticsAt model
  | .selectedFieldFreeSetup => context.SelectedFieldFreeSetupAt model
  | .closedCirculationCalculation =>
      context.ClosedCirculationCalculationAt model
  | .interferenceCalculation => context.InterferenceCalculationAt model
  | .fluxInterpretationBridge => context.FluxInterpretationBridgeAt model
  | .routeApplicable =>
      context.FieldFreeMagneticInterferenceRouteApplicableAt model
  | .gaugeInvariantClosedLoopPhase =>
      context.GaugeInvariantClosedLoopPhaseAt model
  | .phaseDependentInterference =>
      model.interferencePatternDependsOnPhase
        model.interferenceExperiment model.relativePhase
  | .fluxDependentInterference =>
      model.interferencePatternDependsOnEnclosedFlux
        model.interferenceExperiment model.enclosedFlux
  | .establishedFieldFreeMagneticInterference =>
      context.EstablishedFieldFreeMagneticInterferenceAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FieldFreeMagneticInterferenceInterpretation
        Theory World System State Region FieldSupport Path Circuit Potential
          Field Flux Phase Experiment) :
    TheoryModelContext
      (FieldFreeMagneticInterferenceWorld
        World System State Region FieldSupport Path Circuit Potential Field
          Flux Phase Experiment)
      (FieldFreeMagneticInterferenceTheory
        Theory System State Region FieldSupport Path Circuit Potential Field
          Flux Phase Experiment)
      (FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment)
      FieldFreeMagneticInterferenceClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedFieldFreeSetupAt model ∧
        interpretation.theoryUsesInterferenceModel theory.theory model
  represents model world _scope :=
    model = world.model ∧
      context.SelectedFieldFreeSetupAt model ∧
        interpretation.interferenceModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.ClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesInterferenceModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.interferenceModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FieldFreeMagneticInterferenceInterpretation
        Theory World System State Region FieldSupport Path Circuit Potential
          Field Flux Phase Experiment)
    (theory : Theory)
    (world : World)
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (fieldFreeMagneticInterferenceTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (fieldFreeMagneticInterferenceWorldAt world model) ()

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FieldFreeMagneticInterferenceInterpretation
        Theory World System State Region FieldSupport Path Circuit Potential
          Field Flux Phase Experiment)
    {theory : Theory}
    {world : World}
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (selectedSetup : context.SelectedFieldFreeSetupAt model)
    (theoryUse : interpretation.theoryUsesInterferenceModel theory model)
    (worldRepresentation :
      interpretation.interferenceModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (fieldFreeMagneticInterferenceTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (fieldFreeMagneticInterferenceWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion⟩

theorem theory_model_grounding_exposes_selected_field_free_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FieldFreeMagneticInterferenceInterpretation
        Theory World System State Region FieldSupport Path Circuit Potential
          Field Flux Phase Experiment}
    {theory : Theory}
    {world : World}
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedFieldFreeSetupAt model :=
  grounding.1.1.2.1

def TheoryModelGroundedFieldFreeMagneticInterferenceAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FieldFreeMagneticInterferenceInterpretation
        Theory World System State Region FieldSupport Path Circuit Potential
          Field Flux Phase Experiment)
    (theory : Theory)
    (world : World)
    (model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment) : Prop :=
  context.EstablishedFieldFreeMagneticInterferenceAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculations_and_bridge_make_route_applicable
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (setup : context.SelectedFieldFreeSetupAt model)
    (circulation : context.ClosedCirculationCalculationAt model)
    (interference : context.InterferenceCalculationAt model)
    (bridge : context.FluxInterpretationBridgeAt model) :
    context.FieldFreeMagneticInterferenceRouteApplicableAt model :=
  ⟨setup, circulation, interference, bridge⟩

theorem applicable_route_establishes_field_free_magnetic_interference
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (route : context.FieldFreeMagneticInterferenceRouteApplicableAt model) :
    context.EstablishedFieldFreeMagneticInterferenceAt model := by
  rcases route with ⟨setup, circulation, interference, bridge⟩
  rcases circulation setup.2 with
    ⟨fluxCirculation, phaseValue, fluxCoupling, gaugeInvariant⟩
  rcases interference setup.2 with ⟨recombination, phaseReadout⟩
  have fluxReadout := bridge fluxCoupling phaseReadout
  exact
    ⟨setup.1, setup.2, fluxCirculation, phaseValue, fluxCoupling,
      gaugeInvariant, recombination, phaseReadout, fluxReadout⟩

/--
The complete raw route plus explicit nonvacuity witnesses structurally
explains the selected field-free flux-sensitive interference phenomenon.
-/
theorem
    applicable_route_and_witnesses_realize_structural_field_free_magnetic_interference_explanation
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (route : context.FieldFreeMagneticInterferenceRouteApplicableAt model)
    (distinctPathWitness : model.firstPath ≠ model.secondPath)
    (selectedGaugeWitness :
      model.gaugeRelated model.vectorPotential model.vectorPotential) :
    context.DirectStructuralFieldFreeMagneticInterferenceExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedFieldFreeMagneticInterferenceConstraint
      model.selectedFieldFreeFluxSensitiveInterferencePhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, route, distinctPathWitness, selectedGaugeWitness⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, candidateRoute, distinctPaths,
        gaugeWitness⟩
    rcases candidateRoute with
      ⟨setup, circulation, interference, bridge⟩
    rcases circulation setup.2 with
      ⟨fluxCirculation, phaseValue, fluxCoupling, gaugeInvariant⟩
    rcases interference setup.2 with ⟨recombination, phaseReadout⟩
    have fluxReadout := bridge fluxCoupling phaseReadout
    have representativeIndependent :=
      context
        |>.gauge_invariant_selected_flux_phase_is_representative_independent
          candidate setup.2 gaugeWitness fluxCirculation gaugeInvariant
    exact
      ⟨rfl, rfl, rfl, setup.2, distinctPaths, representativeIndependent,
        phaseValue, fluxCoupling, recombination, phaseReadout, fluxReadout⟩

/--
A realized paper derivation and the raw route explain the selected phenomenon
without consuming an established or nonvacuous shared endpoint.
-/
theorem
    source_derivation_route_and_witnesses_realize_source_structural_field_free_magnetic_interference_explanation
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.FieldFreeMagneticInterferenceRouteApplicableAt model)
    (distinctPathWitness : model.firstPath ≠ model.secondPath)
    (selectedGaugeWitness :
      model.gaugeRelated model.vectorPotential model.vectorPotential) :
    context.DirectSourceStructuralFieldFreeMagneticInterferenceExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedFieldFreeMagneticInterferenceDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedFieldFreeFluxSensitiveInterferencePhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized, route, distinctPathWitness,
        selectedGaugeWitness⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _source, candidateRoute, distinctPaths,
        gaugeWitness⟩
    rcases candidateRoute with
      ⟨setup, circulation, interference, bridge⟩
    rcases circulation setup.2 with
      ⟨fluxCirculation, phaseValue, fluxCoupling, gaugeInvariant⟩
    rcases interference setup.2 with ⟨recombination, phaseReadout⟩
    have fluxReadout := bridge fluxCoupling phaseReadout
    have representativeIndependent :=
      context
        |>.gauge_invariant_selected_flux_phase_is_representative_independent
          candidate setup.2 gaugeWitness fluxCirculation gaugeInvariant
    exact
      ⟨rfl, rfl, rfl, setup.2, distinctPaths, representativeIndependent,
        phaseValue, fluxCoupling, recombination, phaseReadout, fluxReadout⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_field_free_magnetic_interference_explanation_exposes_derivation
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralFieldFreeMagneticInterferenceExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting the source retains the ordinary structural explanation. -/
theorem
    source_structural_field_free_magnetic_interference_explanation_entails_ordinary_explanation
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralFieldFreeMagneticInterferenceExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralFieldFreeMagneticInterferenceExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_and_witnesses_realize_structural_field_free_magnetic_interference_explanation
        satisfies.2.2.2.2.1 satisfies.2.2.2.2.2.1
          satisfies.2.2.2.2.2.2

/-- Structural explanation entails the complete situated phenomenon. -/
theorem structural_field_free_magnetic_interference_explanation_entails_phenomenon
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (explanation :
      context.DirectStructuralFieldFreeMagneticInterferenceExplanationAt
        model) :
    context.FieldFreeSetupDataAt model ∧
      model.firstPath ≠ model.secondPath ∧
        model.RepresentativeIndependentSelectedFluxPhaseAt ∧
          model.closedLoopPhaseValue
              model.vectorPotential model.closedCircuit = model.relativePhase ∧
            model.phaseRepresentsFluxCoupling
                model.relativePhase model.enclosedFlux ∧
              model.experimentRecombinesAlternatives
                  model.interferenceExperiment model.state
                    model.firstPath model.secondPath ∧
                model.interferencePatternDependsOnPhase
                    model.interferenceExperiment model.relativePhase ∧
                  model.interferencePatternDependsOnEnclosedFlux
                    model.interferenceExperiment model.enclosedFlux := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedFieldFreeFluxSensitiveInterferencePhenomenon ()
        explanation
  exact obtains.2.2.2

/--
An established interference route plus one explicit selected gauge-orbit
witness exhibits a direct, inhabited field-free magnetic interference model.
-/
theorem established_interference_and_selected_gauge_witness_exhibit_nonvacuous_field_free_magnetic_interference
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (established : context.EstablishedFieldFreeMagneticInterferenceAt model)
    (distinctPathWitness : model.firstPath ≠ model.secondPath)
    (selectedGaugeWitness :
      model.gaugeRelated model.vectorPotential model.vectorPotential) :
    context.NonvacuousFieldFreeMagneticInterferenceAt model := by
  rcases established with
    ⟨_selected, data, circulation, phaseValue, fluxCoupling,
      gaugeInvariant, recombination, phaseReadout, fluxReadout⟩
  exact
    ⟨data, distinctPathWitness, selectedGaugeWitness, circulation, phaseValue,
      fluxCoupling, gaugeInvariant, recombination, phaseReadout, fluxReadout⟩

theorem established_interference_exposes_selected_semantics
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (established : context.EstablishedFieldFreeMagneticInterferenceAt model) :
    context.SelectedFieldFreeMagneticInterferenceSemanticsAt model :=
  established.1

theorem established_interference_exposes_complete_setup
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (established : context.EstablishedFieldFreeMagneticInterferenceAt model) :
    context.SelectedFieldFreeSetupAt model :=
  ⟨established.1, established.2.1⟩

theorem established_interference_exposes_circulation_calculation
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (established : context.EstablishedFieldFreeMagneticInterferenceAt model) :
    context.ClosedCirculationCalculationAt model := by
  rcases established with
    ⟨_selected, _data, circulation, phaseValue, fluxCoupling,
      gaugeInvariant, _recombination, _phaseReadout, _fluxReadout⟩
  exact fun _setup =>
    ⟨circulation, phaseValue, fluxCoupling, gaugeInvariant⟩

theorem established_interference_exposes_interference_calculation
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (established : context.EstablishedFieldFreeMagneticInterferenceAt model) :
    context.InterferenceCalculationAt model := by
  rcases established with
    ⟨_selected, _data, _circulation, _phaseValue, _fluxCoupling,
      _gaugeInvariant, recombination, phaseReadout, _fluxReadout⟩
  exact fun _setup => ⟨recombination, phaseReadout⟩

theorem established_interference_exposes_interpretation_bridge
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (established : context.EstablishedFieldFreeMagneticInterferenceAt model) :
    context.FluxInterpretationBridgeAt model := by
  rcases established with
    ⟨_selected, _data, _circulation, _phaseValue, _fluxCoupling,
      _gaugeInvariant, _recombination, _phaseReadout, fluxReadout⟩
  exact fun _coupling _phase => fluxReadout

theorem established_interference_exposes_gauge_invariant_phase
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (established : context.EstablishedFieldFreeMagneticInterferenceAt model) :
    context.GaugeInvariantClosedLoopPhaseAt model :=
  established.2.2.2.2.2.1

theorem established_interference_exposes_phase_readout
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (established : context.EstablishedFieldFreeMagneticInterferenceAt model) :
    model.interferencePatternDependsOnPhase
      model.interferenceExperiment model.relativePhase :=
  established.2.2.2.2.2.2.2.1

theorem established_interference_exposes_flux_readout
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (established : context.EstablishedFieldFreeMagneticInterferenceAt model) :
    model.interferencePatternDependsOnEnclosedFlux
      model.interferenceExperiment model.enclosedFlux :=
  established.2.2.2.2.2.2.2.2

theorem established_interference_exposes_complete_route
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (established : context.EstablishedFieldFreeMagneticInterferenceAt model) :
    context.FieldFreeMagneticInterferenceRouteApplicableAt model :=
  ⟨context.established_interference_exposes_complete_setup established,
    context.established_interference_exposes_circulation_calculation established,
    context.established_interference_exposes_interference_calculation established,
    context.established_interference_exposes_interpretation_bridge established⟩

theorem established_interference_realizes_every_shared_claim
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (established : context.EstablishedFieldFreeMagneticInterferenceAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  have setup := context.established_interference_exposes_complete_setup established
  have circulation :=
    context.established_interference_exposes_circulation_calculation established
  have interference :=
    context.established_interference_exposes_interference_calculation established
  have bridge :=
    context.established_interference_exposes_interpretation_bridge established
  have route := context.established_interference_exposes_complete_route established
  intro claim
  cases claim with
  | selectedFieldFreeSemantics => exact established.1
  | selectedFieldFreeSetup => exact setup
  | closedCirculationCalculation => exact circulation
  | interferenceCalculation => exact interference
  | fluxInterpretationBridge => exact bridge
  | routeApplicable => exact route
  | gaugeInvariantClosedLoopPhase =>
      exact context.established_interference_exposes_gauge_invariant_phase established
  | phaseDependentInterference =>
      exact context.established_interference_exposes_phase_readout established
  | fluxDependentInterference =>
      exact context.established_interference_exposes_flux_readout established
  | establishedFieldFreeMagneticInterference => exact established

theorem established_interference_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FieldFreeMagneticInterferenceInterpretation
        Theory World System State Region FieldSupport Path Circuit Potential
          Field Flux Phase Experiment)
    (theory : Theory)
    (world : World)
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (established : context.EstablishedFieldFreeMagneticInterferenceAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedFieldFreeMagneticInterferenceAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_interference_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FieldFreeMagneticInterferenceInterpretation
        Theory World System State Region FieldSupport Path Circuit Potential
          Field Flux Phase Experiment}
    {theory : Theory}
    {world : World}
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (grounded :
      context.TheoryModelGroundedFieldFreeMagneticInterferenceAt
        interpretation theory world model) :
    context.FieldFreeMagneticInterferenceRouteApplicableAt model :=
  context.established_interference_exposes_complete_route grounded.1

theorem grounded_interference_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FieldFreeMagneticInterferenceInterpretation
        Theory World System State Region FieldSupport Path Circuit Potential
          Field Flux Phase Experiment}
    {theory : Theory}
    {world : World}
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (grounded :
      context.TheoryModelGroundedFieldFreeMagneticInterferenceAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_interference_transfers_claim_to_theory
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FieldFreeMagneticInterferenceInterpretation
        Theory World System State Region FieldSupport Path Circuit Potential
          Field Flux Phase Experiment)
    (theory : Theory)
    (world : World)
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (grounded :
      context.TheoryModelGroundedFieldFreeMagneticInterferenceAt
        interpretation theory world model)
    (claim : FieldFreeMagneticInterferenceClaim) :
    (context.toTheoryModelContext interpretation).theoryEntails
      (fieldFreeMagneticInterferenceTheoryAt theory model) claim () := by
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    context.established_interference_realizes_every_shared_claim
      grounded.1 claim
  exact
    model_conclusion_transfers_to_theory_through_soundness_bridge
      (context.toTheoryModelContext interpretation)
      model (fieldFreeMagneticInterferenceTheoryAt theory model)
      claim () modelConclusion grounded.2.1

theorem grounded_interference_transfers_claim_to_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FieldFreeMagneticInterferenceInterpretation
        Theory World System State Region FieldSupport Path Circuit Potential
          Field Flux Phase Experiment)
    (theory : Theory)
    (world : World)
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (grounded :
      context.TheoryModelGroundedFieldFreeMagneticInterferenceAt
        interpretation theory world model)
    (claim : FieldFreeMagneticInterferenceClaim) :
    (context.toTheoryModelContext interpretation).trueIn
      (fieldFreeMagneticInterferenceWorldAt world model) claim () := by
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    context.established_interference_realizes_every_shared_claim
      grounded.1 claim
  exact
    model_conclusion_transfers_to_world_through_representation_bridge
      (context.toTheoryModelContext interpretation)
      model (fieldFreeMagneticInterferenceWorldAt world model)
      claim () modelConclusion grounded.2.2

theorem grounded_interference_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FieldFreeMagneticInterferenceInterpretation
        Theory World System State Region FieldSupport Path Circuit Potential
          Field Flux Phase Experiment)
    {theory : Theory}
    {world : World}
    {model :
      FieldFreeMagneticInterferenceModel
        System State Region FieldSupport Path Circuit Potential Field Flux Phase
          Experiment}
    (grounded :
      context.TheoryModelGroundedFieldFreeMagneticInterferenceAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (fieldFreeMagneticInterferenceTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (fieldFreeMagneticInterferenceWorldAt world model) claim () := by
  have _claims :=
    context.established_interference_realizes_every_shared_claim grounded.1
  intro claim
  exact
    ⟨context.grounded_interference_transfers_claim_to_theory
        interpretation theory world grounded claim,
      context.grounded_interference_transfers_claim_to_world
        interpretation theory world grounded claim⟩

namespace Countermodels

def setupWithoutClosedLoopPhase :
    FieldFreeMagneticInterferenceContext
      Unit Unit Unit Unit Unit Unit Bool Unit Unit Bool Unit where
  selectedSystem := ()
  selectedState := ()
  selectedAccessibleRegion := ()
  selectedFieldSupport := ()
  selectedFirstPath := ()
  selectedSecondPath := ()
  selectedClosedCircuit := ()
  selectedVectorPotential := false
  selectedMagneticField := ()
  selectedEnclosedFlux := ()
  selectedRelativePhase := true
  selectedInterferenceExperiment := ()
  chargedQuantumSystem := fun _ => True
  stateBelongsToSystem := fun _ _ => True
  coherentAlternativePaths := fun _ _ _ => True
  pathLiesInAccessibleRegion := fun _ _ => True
  fieldSupportExcludedFromRegion := fun _ _ => True
  magneticFieldSupportedWithin := fun _ _ => True
  magneticFieldVanishesThroughout := fun _ _ => True
  alternativesComposeClosedCircuit := fun _ _ _ => True
  circuitEnclosesFieldSupport := fun _ _ => True
  vectorPotentialDefinedOnRegion := fun _ _ => True
  gaugeRelated := fun _ _ => True
  closedLoopPhaseValue := fun _ _ => false
  circulationEqualsEnclosedFlux := fun _ _ _ => True
  phaseRepresentsFluxCoupling := fun _ _ => True
  experimentRecombinesAlternatives := fun _ _ _ _ => True
  interferencePatternDependsOnPhase := fun _ _ => True
  interferencePatternDependsOnEnclosedFlux := fun _ _ => True

def setupWithoutClosedLoopPhaseModel :=
  setupWithoutClosedLoopPhase.modelAt
    () () () () () () () false () () true ()

theorem field_free_setup_does_not_supply_closed_loop_phase :
    setupWithoutClosedLoopPhase.SelectedFieldFreeSetupAt
        setupWithoutClosedLoopPhaseModel ∧
      ¬setupWithoutClosedLoopPhase.EstablishedFieldFreeMagneticInterferenceAt
        setupWithoutClosedLoopPhaseModel := by
  constructor
  · refine ⟨rfl, ?_⟩
    simp [FieldFreeSetupDataAt, setupWithoutClosedLoopPhaseModel, modelAt,
      calculationModelAt, setupWithoutClosedLoopPhase]
  · intro established
    rcases established with
      ⟨_selected, _data, _circulation, phaseValue, _fluxCoupling,
        _gaugeInvariant, _recombination, _phaseReadout, _fluxReadout⟩
    simp [setupWithoutClosedLoopPhaseModel, modelAt, calculationModelAt,
      setupWithoutClosedLoopPhase] at phaseValue

def phaseWithoutInterferenceReadout :
    FieldFreeMagneticInterferenceContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedState := ()
  selectedAccessibleRegion := ()
  selectedFieldSupport := ()
  selectedFirstPath := ()
  selectedSecondPath := ()
  selectedClosedCircuit := ()
  selectedVectorPotential := ()
  selectedMagneticField := ()
  selectedEnclosedFlux := ()
  selectedRelativePhase := ()
  selectedInterferenceExperiment := ()
  chargedQuantumSystem := fun _ => True
  stateBelongsToSystem := fun _ _ => True
  coherentAlternativePaths := fun _ _ _ => True
  pathLiesInAccessibleRegion := fun _ _ => True
  fieldSupportExcludedFromRegion := fun _ _ => True
  magneticFieldSupportedWithin := fun _ _ => True
  magneticFieldVanishesThroughout := fun _ _ => True
  alternativesComposeClosedCircuit := fun _ _ _ => True
  circuitEnclosesFieldSupport := fun _ _ => True
  vectorPotentialDefinedOnRegion := fun _ _ => True
  gaugeRelated := fun _ _ => True
  closedLoopPhaseValue := fun _ _ => ()
  circulationEqualsEnclosedFlux := fun _ _ _ => True
  phaseRepresentsFluxCoupling := fun _ _ => True
  experimentRecombinesAlternatives := fun _ _ _ _ => True
  interferencePatternDependsOnPhase := fun _ _ => False
  interferencePatternDependsOnEnclosedFlux := fun _ _ => False

def phaseWithoutInterferenceReadoutModel :=
  phaseWithoutInterferenceReadout.modelAt
    () () () () () () () () () () () ()

theorem calculated_phase_does_not_supply_interference_readout :
    phaseWithoutInterferenceReadout.SelectedFieldFreeSetupAt
        phaseWithoutInterferenceReadoutModel ∧
      phaseWithoutInterferenceReadout.ClosedCirculationCalculationAt
        phaseWithoutInterferenceReadoutModel ∧
      ¬phaseWithoutInterferenceReadout.EstablishedFieldFreeMagneticInterferenceAt
        phaseWithoutInterferenceReadoutModel := by
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · simp [FieldFreeSetupDataAt, phaseWithoutInterferenceReadoutModel, modelAt,
      calculationModelAt, phaseWithoutInterferenceReadout]
  · intro _data
    simp [GaugeInvariantClosedLoopPhaseAt,
      phaseWithoutInterferenceReadoutModel, modelAt, calculationModelAt,
      phaseWithoutInterferenceReadout]
  · intro established
    rcases established with
      ⟨_selected, _data, _circulation, _phaseValue, _fluxCoupling,
        _gaugeInvariant, _recombination, phaseReadout, _fluxReadout⟩
    exact phaseReadout

/--
Gauge-invariant representative agreement for the selected flux configuration
does not by itself supply an interferometric observation of that phase.
-/
theorem representative_independent_flux_phase_does_not_supply_interference_readout :
    (phaseWithoutInterferenceReadoutModel
      |>.RepresentativeIndependentSelectedFluxPhaseAt) ∧
      ¬(phaseWithoutInterferenceReadout
        |>.RepresentativeIndependentInterferometricFluxPhaseAt
          phaseWithoutInterferenceReadoutModel) := by
  constructor
  · apply
      phaseWithoutInterferenceReadout
        |>.gauge_invariant_selected_flux_phase_is_representative_independent
          phaseWithoutInterferenceReadoutModel
    · exact
        ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          trivial, trivial, trivial, trivial⟩
    · trivial
    · trivial
    · intro _potential _gaugeRelated
      rfl
  · intro observed
    rcases observed with
      ⟨_setup, _representativeIndependent, _phaseValue, _fluxCoupling,
        _recombination, phaseReadout, _fluxReadout⟩
    exact phaseReadout

def vacuousRoutesWithoutFieldFreeSetup :
    FieldFreeMagneticInterferenceContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedState := ()
  selectedAccessibleRegion := ()
  selectedFieldSupport := ()
  selectedFirstPath := ()
  selectedSecondPath := ()
  selectedClosedCircuit := ()
  selectedVectorPotential := ()
  selectedMagneticField := ()
  selectedEnclosedFlux := ()
  selectedRelativePhase := ()
  selectedInterferenceExperiment := ()
  chargedQuantumSystem := fun _ => False
  stateBelongsToSystem := fun _ _ => True
  coherentAlternativePaths := fun _ _ _ => True
  pathLiesInAccessibleRegion := fun _ _ => True
  fieldSupportExcludedFromRegion := fun _ _ => True
  magneticFieldSupportedWithin := fun _ _ => True
  magneticFieldVanishesThroughout := fun _ _ => True
  alternativesComposeClosedCircuit := fun _ _ _ => True
  circuitEnclosesFieldSupport := fun _ _ => True
  vectorPotentialDefinedOnRegion := fun _ _ => True
  gaugeRelated := fun _ _ => True
  closedLoopPhaseValue := fun _ _ => ()
  circulationEqualsEnclosedFlux := fun _ _ _ => True
  phaseRepresentsFluxCoupling := fun _ _ => True
  experimentRecombinesAlternatives := fun _ _ _ _ => True
  interferencePatternDependsOnPhase := fun _ _ => True
  interferencePatternDependsOnEnclosedFlux := fun _ _ => True

def vacuousRoutesWithoutFieldFreeSetupModel :=
  vacuousRoutesWithoutFieldFreeSetup.modelAt
    () () () () () () () () () () () ()

theorem implication_valued_routes_without_setup_are_not_applicable :
    vacuousRoutesWithoutFieldFreeSetup.ClosedCirculationCalculationAt
        vacuousRoutesWithoutFieldFreeSetupModel ∧
      vacuousRoutesWithoutFieldFreeSetup.InterferenceCalculationAt
        vacuousRoutesWithoutFieldFreeSetupModel ∧
      vacuousRoutesWithoutFieldFreeSetup.FluxInterpretationBridgeAt
        vacuousRoutesWithoutFieldFreeSetupModel ∧
      ¬(vacuousRoutesWithoutFieldFreeSetup
        |>.FieldFreeMagneticInterferenceRouteApplicableAt
          vacuousRoutesWithoutFieldFreeSetupModel) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro data
    exact False.elim data.1
  · intro data
    exact False.elim data.1
  · simp [FluxInterpretationBridgeAt, vacuousRoutesWithoutFieldFreeSetupModel,
      modelAt, calculationModelAt, vacuousRoutesWithoutFieldFreeSetup]
  · intro route
    exact route.1.2.1

/--
The three implication-valued route components can all hold under a false
field-free setup, but they do not exhibit a direct inhabited interference
model.
-/
theorem implication_valued_routes_without_setup_are_not_directly_nonvacuous :
    vacuousRoutesWithoutFieldFreeSetup.ClosedCirculationCalculationAt
        vacuousRoutesWithoutFieldFreeSetupModel ∧
      vacuousRoutesWithoutFieldFreeSetup.InterferenceCalculationAt
        vacuousRoutesWithoutFieldFreeSetupModel ∧
      vacuousRoutesWithoutFieldFreeSetup.FluxInterpretationBridgeAt
        vacuousRoutesWithoutFieldFreeSetupModel ∧
      ¬vacuousRoutesWithoutFieldFreeSetup.NonvacuousFieldFreeMagneticInterferenceAt
        vacuousRoutesWithoutFieldFreeSetupModel := by
  rcases implication_valued_routes_without_setup_are_not_applicable with
    ⟨circulation, interference, bridge, _⟩
  refine ⟨circulation, interference, bridge, ?_⟩
  intro nonvacuous
  exact nonvacuous.1.1

def completedFieldFreeInterference :
    FieldFreeMagneticInterferenceContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedState := ()
  selectedAccessibleRegion := ()
  selectedFieldSupport := ()
  selectedFirstPath := ()
  selectedSecondPath := ()
  selectedClosedCircuit := ()
  selectedVectorPotential := ()
  selectedMagneticField := ()
  selectedEnclosedFlux := ()
  selectedRelativePhase := ()
  selectedInterferenceExperiment := ()
  chargedQuantumSystem := fun _ => True
  stateBelongsToSystem := fun _ _ => True
  coherentAlternativePaths := fun _ _ _ => True
  pathLiesInAccessibleRegion := fun _ _ => True
  fieldSupportExcludedFromRegion := fun _ _ => True
  magneticFieldSupportedWithin := fun _ _ => True
  magneticFieldVanishesThroughout := fun _ _ => True
  alternativesComposeClosedCircuit := fun _ _ _ => True
  circuitEnclosesFieldSupport := fun _ _ => True
  vectorPotentialDefinedOnRegion := fun _ _ => True
  gaugeRelated := fun _ _ => True
  closedLoopPhaseValue := fun _ _ => ()
  circulationEqualsEnclosedFlux := fun _ _ _ => True
  phaseRepresentsFluxCoupling := fun _ _ => True
  experimentRecombinesAlternatives := fun _ _ _ _ => True
  interferencePatternDependsOnPhase := fun _ _ => True
  interferencePatternDependsOnEnclosedFlux := fun _ _ => True

def completedFieldFreeInterferenceModel :=
  completedFieldFreeInterference.modelAt
    () () () () () () () () () () () ()

theorem completed_field_free_interference_is_established :
    completedFieldFreeInterference.EstablishedFieldFreeMagneticInterferenceAt
      completedFieldFreeInterferenceModel := by
  apply completedFieldFreeInterference
    |>.applicable_route_establishes_field_free_magnetic_interference
  refine ⟨⟨rfl, ?_⟩, ?_, ?_, ?_⟩
  · simp [FieldFreeSetupDataAt, completedFieldFreeInterferenceModel, modelAt,
      calculationModelAt, completedFieldFreeInterference]
  · intro _data
    simp [GaugeInvariantClosedLoopPhaseAt,
      completedFieldFreeInterferenceModel, modelAt, calculationModelAt,
      completedFieldFreeInterference]
  · intro _data
    simp [completedFieldFreeInterferenceModel, modelAt, calculationModelAt,
      completedFieldFreeInterference]
  · simp [FluxInterpretationBridgeAt, completedFieldFreeInterferenceModel,
      modelAt, calculationModelAt, completedFieldFreeInterference]

inductive TestTheory where
  | selected
deriving DecidableEq, Repr

inductive TestWorld where
  | selected
deriving DecidableEq, Repr

def rejectedTheoryInterpretation :
    FieldFreeMagneticInterferenceInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesInterferenceModel := fun _ _ => False
  interferenceModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_interference_does_not_supply_theory_model_grounding :
    completedFieldFreeInterference.EstablishedFieldFreeMagneticInterferenceAt
        completedFieldFreeInterferenceModel ∧
      ¬completedFieldFreeInterference.TheoryModelGroundingAt
        rejectedTheoryInterpretation .selected .selected
          completedFieldFreeInterferenceModel := by
  refine ⟨completed_field_free_interference_is_established, ?_⟩
  intro grounding
  exact grounding.1.1.2.2

def allClaimsDeclaredTrue :
    FieldFreeMagneticInterferenceInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesInterferenceModel := fun _ _ => True
  interferenceModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedModelGroundingWithoutInterferenceRoute :
    phaseWithoutInterferenceReadout.TheoryModelGroundingAt
      allClaimsDeclaredTrue .selected .selected
        phaseWithoutInterferenceReadoutModel := by
  apply phaseWithoutInterferenceReadout.theory_model_inputs_establish_grounding
    allClaimsDeclaredTrue
  · exact calculated_phase_does_not_supply_interference_readout.1
  · trivial
  · trivial
  · intro _claim _conclusion
    trivial
  · intro _claim _conclusion
    trivial

theorem theory_model_grounding_does_not_supply_interference_route :
    phaseWithoutInterferenceReadout.TheoryModelGroundingAt
        allClaimsDeclaredTrue .selected .selected
          phaseWithoutInterferenceReadoutModel ∧
      ¬(phaseWithoutInterferenceReadout
        |>.FieldFreeMagneticInterferenceRouteApplicableAt
          phaseWithoutInterferenceReadoutModel) := by
  refine ⟨selectedModelGroundingWithoutInterferenceRoute, ?_⟩
  intro route
  exact (route.2.2.1 route.1.2).2

theorem exact_selection_without_field_free_setup_cannot_ground_model :
    (vacuousRoutesWithoutFieldFreeSetup
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          vacuousRoutesWithoutFieldFreeSetupModel) ∧
      ¬vacuousRoutesWithoutFieldFreeSetup.SelectedFieldFreeSetupAt
        vacuousRoutesWithoutFieldFreeSetupModel ∧
      ¬vacuousRoutesWithoutFieldFreeSetup.TheoryModelGroundingAt
        allClaimsDeclaredTrue .selected .selected
          vacuousRoutesWithoutFieldFreeSetupModel := by
  refine ⟨rfl, ?_, ?_⟩
  · intro setup
    exact setup.2.1
  · intro grounding
    exact
      (vacuousRoutesWithoutFieldFreeSetup
        |>.theory_model_grounding_exposes_selected_field_free_setup
          grounding).2.1

theorem inhabited_field_free_setup_can_ground_without_interference_outputs :
    phaseWithoutInterferenceReadout.TheoryModelGroundingAt
        allClaimsDeclaredTrue .selected .selected
          phaseWithoutInterferenceReadoutModel ∧
      ¬phaseWithoutInterferenceReadout.EstablishedFieldFreeMagneticInterferenceAt
        phaseWithoutInterferenceReadoutModel :=
  ⟨selectedModelGroundingWithoutInterferenceRoute,
    calculated_phase_does_not_supply_interference_readout.2.2⟩

theorem theory_and_world_interference_claims_do_not_reconstruct_route :
    (∀ claim,
      (phaseWithoutInterferenceReadout.toTheoryModelContext
        allClaimsDeclaredTrue).theoryEntails
          (fieldFreeMagneticInterferenceTheoryAt
            TestTheory.selected phaseWithoutInterferenceReadoutModel)
          claim () ∧
        (phaseWithoutInterferenceReadout.toTheoryModelContext
          allClaimsDeclaredTrue).trueIn
            (fieldFreeMagneticInterferenceWorldAt
              TestWorld.selected phaseWithoutInterferenceReadoutModel)
            claim ()) ∧
      ¬(phaseWithoutInterferenceReadout
        |>.EstablishedFieldFreeMagneticInterferenceAt
          phaseWithoutInterferenceReadoutModel) := by
  constructor
  · intro _claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro established
    rcases established with
      ⟨_selected, _data, _circulation, _phaseValue, _fluxCoupling,
        _gaugeInvariant, _recombination, phaseReadout, _fluxReadout⟩
    exact phaseReadout

/-! Exhaustive sensitivity audit for all twelve indices and seventeen families. -/
def selectedFieldFreeSemanticsContext :
    FieldFreeMagneticInterferenceContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedSystem := false
  selectedState := false
  selectedAccessibleRegion := false
  selectedFieldSupport := false
  selectedFirstPath := false
  selectedSecondPath := false
  selectedClosedCircuit := false
  selectedVectorPotential := false
  selectedMagneticField := false
  selectedEnclosedFlux := false
  selectedRelativePhase := false
  selectedInterferenceExperiment := false
  chargedQuantumSystem := fun _ => False
  stateBelongsToSystem := fun _ _ => False
  coherentAlternativePaths := fun _ _ _ => False
  pathLiesInAccessibleRegion := fun _ _ => False
  fieldSupportExcludedFromRegion := fun _ _ => False
  magneticFieldSupportedWithin := fun _ _ => False
  magneticFieldVanishesThroughout := fun _ _ => False
  alternativesComposeClosedCircuit := fun _ _ _ => False
  circuitEnclosesFieldSupport := fun _ _ => False
  vectorPotentialDefinedOnRegion := fun _ _ => False
  gaugeRelated := fun _ _ => False
  closedLoopPhaseValue := fun _ _ => false
  circulationEqualsEnclosedFlux := fun _ _ _ => False
  phaseRepresentsFluxCoupling := fun _ _ => False
  experimentRecombinesAlternatives := fun _ _ _ _ => False
  interferencePatternDependsOnPhase := fun _ _ => False
  interferencePatternDependsOnEnclosedFlux := fun _ _ => False

def selectedFieldFreeSemanticsModel :=
  selectedFieldFreeSemanticsContext.modelAt
    false false false false false false false false false false false false

def changedSystemModel :=
  { selectedFieldFreeSemanticsModel with system := true }

def changedStateModel :=
  { selectedFieldFreeSemanticsModel with state := true }

def changedAccessibleRegionModel :=
  { selectedFieldFreeSemanticsModel with accessibleRegion := true }

def changedFieldSupportModel :=
  { selectedFieldFreeSemanticsModel with fieldSupport := true }

def changedFirstPathModel :=
  { selectedFieldFreeSemanticsModel with firstPath := true }

def changedSecondPathModel :=
  { selectedFieldFreeSemanticsModel with secondPath := true }

def changedClosedCircuitModel :=
  { selectedFieldFreeSemanticsModel with closedCircuit := true }

def changedVectorPotentialModel :=
  { selectedFieldFreeSemanticsModel with vectorPotential := true }

def changedMagneticFieldModel :=
  { selectedFieldFreeSemanticsModel with magneticField := true }

def changedEnclosedFluxModel :=
  { selectedFieldFreeSemanticsModel with enclosedFlux := true }

def changedRelativePhaseModel :=
  { selectedFieldFreeSemanticsModel with relativePhase := true }

def changedInterferenceExperimentModel :=
  { selectedFieldFreeSemanticsModel with interferenceExperiment := true }

def changedChargedQuantumSystemModel :=
  { selectedFieldFreeSemanticsModel with chargedQuantumSystem := fun _ => True }

def changedStateBelongsToSystemModel :=
  { selectedFieldFreeSemanticsModel with
      stateBelongsToSystem := fun _ _ => True }

def changedCoherentAlternativePathsModel :=
  { selectedFieldFreeSemanticsModel with
      coherentAlternativePaths := fun _ _ _ => True }

def changedPathLiesInAccessibleRegionModel :=
  { selectedFieldFreeSemanticsModel with
      pathLiesInAccessibleRegion := fun _ _ => True }

def changedFieldSupportExcludedFromRegionModel :=
  { selectedFieldFreeSemanticsModel with
      fieldSupportExcludedFromRegion := fun _ _ => True }

def changedMagneticFieldSupportedWithinModel :=
  { selectedFieldFreeSemanticsModel with
      magneticFieldSupportedWithin := fun _ _ => True }

def changedMagneticFieldVanishesThroughoutModel :=
  { selectedFieldFreeSemanticsModel with
      magneticFieldVanishesThroughout := fun _ _ => True }

def changedAlternativesComposeClosedCircuitModel :=
  { selectedFieldFreeSemanticsModel with
      alternativesComposeClosedCircuit := fun _ _ _ => True }

def changedCircuitEnclosesFieldSupportModel :=
  { selectedFieldFreeSemanticsModel with
      circuitEnclosesFieldSupport := fun _ _ => True }

def changedVectorPotentialDefinedOnRegionModel :=
  { selectedFieldFreeSemanticsModel with
      vectorPotentialDefinedOnRegion := fun _ _ => True }

def changedGaugeRelatedModel :=
  { selectedFieldFreeSemanticsModel with gaugeRelated := fun _ _ => True }

def changedClosedLoopPhaseValueModel :=
  { selectedFieldFreeSemanticsModel with
      closedLoopPhaseValue := fun _ _ => true }

def changedCirculationEqualsEnclosedFluxModel :=
  { selectedFieldFreeSemanticsModel with
      circulationEqualsEnclosedFlux := fun _ _ _ => True }

def changedPhaseRepresentsFluxCouplingModel :=
  { selectedFieldFreeSemanticsModel with
      phaseRepresentsFluxCoupling := fun _ _ => True }

def changedExperimentRecombinesAlternativesModel :=
  { selectedFieldFreeSemanticsModel with
      experimentRecombinesAlternatives := fun _ _ _ _ => True }

def changedInterferencePatternDependsOnPhaseModel :=
  { selectedFieldFreeSemanticsModel with
      interferencePatternDependsOnPhase := fun _ _ => True }

def changedInterferencePatternDependsOnEnclosedFluxModel :=
  { selectedFieldFreeSemanticsModel with
      interferencePatternDependsOnEnclosedFlux := fun _ _ => True }

theorem selected_field_free_indices_and_relations_are_not_semantically_inert :
    (selectedFieldFreeSemanticsModel ≠ changedSystemModel ∧
      selectedFieldFreeSemanticsModel ≠ changedStateModel ∧
      selectedFieldFreeSemanticsModel ≠ changedAccessibleRegionModel ∧
      selectedFieldFreeSemanticsModel ≠ changedFieldSupportModel ∧
      selectedFieldFreeSemanticsModel ≠ changedFirstPathModel ∧
      selectedFieldFreeSemanticsModel ≠ changedSecondPathModel ∧
      selectedFieldFreeSemanticsModel ≠ changedClosedCircuitModel ∧
      selectedFieldFreeSemanticsModel ≠ changedVectorPotentialModel ∧
      selectedFieldFreeSemanticsModel ≠ changedMagneticFieldModel ∧
      selectedFieldFreeSemanticsModel ≠ changedEnclosedFluxModel ∧
      selectedFieldFreeSemanticsModel ≠ changedRelativePhaseModel ∧
      selectedFieldFreeSemanticsModel ≠ changedInterferenceExperimentModel) ∧
    (¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedChargedQuantumSystemModel) ∧
      ¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedStateBelongsToSystemModel) ∧
      ¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedCoherentAlternativePathsModel) ∧
      ¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedPathLiesInAccessibleRegionModel) ∧
      ¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedFieldSupportExcludedFromRegionModel) ∧
      ¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedMagneticFieldSupportedWithinModel) ∧
      ¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedMagneticFieldVanishesThroughoutModel) ∧
      ¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedAlternativesComposeClosedCircuitModel) ∧
      ¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedCircuitEnclosesFieldSupportModel) ∧
      ¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedVectorPotentialDefinedOnRegionModel) ∧
      ¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedGaugeRelatedModel) ∧
      ¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedClosedLoopPhaseValueModel) ∧
      ¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedCirculationEqualsEnclosedFluxModel) ∧
      ¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedPhaseRepresentsFluxCouplingModel) ∧
      ¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedExperimentRecombinesAlternativesModel) ∧
      ¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedInterferencePatternDependsOnPhaseModel) ∧
      ¬(selectedFieldFreeSemanticsContext
        |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
          changedInterferencePatternDependsOnEnclosedFluxModel)) := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro equality
      have h := congrArg (fun model => model.system) equality
      simp [selectedFieldFreeSemanticsModel, changedSystemModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro equality
      have h := congrArg (fun model => model.state) equality
      simp [selectedFieldFreeSemanticsModel, changedStateModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro equality
      have h := congrArg (fun model => model.accessibleRegion) equality
      simp [selectedFieldFreeSemanticsModel, changedAccessibleRegionModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro equality
      have h := congrArg (fun model => model.fieldSupport) equality
      simp [selectedFieldFreeSemanticsModel, changedFieldSupportModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro equality
      have h := congrArg (fun model => model.firstPath) equality
      simp [selectedFieldFreeSemanticsModel, changedFirstPathModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro equality
      have h := congrArg (fun model => model.secondPath) equality
      simp [selectedFieldFreeSemanticsModel, changedSecondPathModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro equality
      have h := congrArg (fun model => model.closedCircuit) equality
      simp [selectedFieldFreeSemanticsModel, changedClosedCircuitModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro equality
      have h := congrArg (fun model => model.vectorPotential) equality
      simp [selectedFieldFreeSemanticsModel, changedVectorPotentialModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro equality
      have h := congrArg (fun model => model.magneticField) equality
      simp [selectedFieldFreeSemanticsModel, changedMagneticFieldModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro equality
      have h := congrArg (fun model => model.enclosedFlux) equality
      simp [selectedFieldFreeSemanticsModel, changedEnclosedFluxModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro equality
      have h := congrArg (fun model => model.relativePhase) equality
      simp [selectedFieldFreeSemanticsModel, changedRelativePhaseModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro equality
      have h := congrArg (fun model => model.interferenceExperiment) equality
      simp [selectedFieldFreeSemanticsModel,
        changedInterferenceExperimentModel, selectedFieldFreeSemanticsContext,
        modelAt, calculationModelAt] at h
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro retained
      have h := congrArg (fun model => model.chargedQuantumSystem false) retained
      simp [selectedFieldFreeSemanticsModel,
        changedChargedQuantumSystemModel, selectedFieldFreeSemanticsContext,
        modelAt, calculationModelAt] at h
    · intro retained
      have h := congrArg
        (fun model => model.stateBelongsToSystem false false) retained
      simp [selectedFieldFreeSemanticsModel,
        changedStateBelongsToSystemModel, selectedFieldFreeSemanticsContext,
        modelAt, calculationModelAt] at h
    · intro retained
      have h := congrArg
        (fun model => model.coherentAlternativePaths false false false) retained
      simp [selectedFieldFreeSemanticsModel,
        changedCoherentAlternativePathsModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro retained
      have h := congrArg
        (fun model => model.pathLiesInAccessibleRegion false false) retained
      simp [selectedFieldFreeSemanticsModel,
        changedPathLiesInAccessibleRegionModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro retained
      have h := congrArg
        (fun model => model.fieldSupportExcludedFromRegion false false) retained
      simp [selectedFieldFreeSemanticsModel,
        changedFieldSupportExcludedFromRegionModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro retained
      have h := congrArg
        (fun model => model.magneticFieldSupportedWithin false false) retained
      simp [selectedFieldFreeSemanticsModel,
        changedMagneticFieldSupportedWithinModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro retained
      have h := congrArg
        (fun model => model.magneticFieldVanishesThroughout false false) retained
      simp [selectedFieldFreeSemanticsModel,
        changedMagneticFieldVanishesThroughoutModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro retained
      have h := congrArg
        (fun model => model.alternativesComposeClosedCircuit false false false)
          retained
      simp [selectedFieldFreeSemanticsModel,
        changedAlternativesComposeClosedCircuitModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro retained
      have h := congrArg
        (fun model => model.circuitEnclosesFieldSupport false false) retained
      simp [selectedFieldFreeSemanticsModel,
        changedCircuitEnclosesFieldSupportModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro retained
      have h := congrArg
        (fun model => model.vectorPotentialDefinedOnRegion false false) retained
      simp [selectedFieldFreeSemanticsModel,
        changedVectorPotentialDefinedOnRegionModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro retained
      have h := congrArg (fun model => model.gaugeRelated false false) retained
      simp [selectedFieldFreeSemanticsModel, changedGaugeRelatedModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro retained
      have h := congrArg
        (fun model => model.closedLoopPhaseValue false false) retained
      simp [selectedFieldFreeSemanticsModel, changedClosedLoopPhaseValueModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro retained
      have h := congrArg
        (fun model => model.circulationEqualsEnclosedFlux false false false)
          retained
      simp [selectedFieldFreeSemanticsModel,
        changedCirculationEqualsEnclosedFluxModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro retained
      have h := congrArg
        (fun model => model.phaseRepresentsFluxCoupling false false) retained
      simp [selectedFieldFreeSemanticsModel,
        changedPhaseRepresentsFluxCouplingModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro retained
      have h := congrArg
        (fun model =>
          model.experimentRecombinesAlternatives false false false false)
          retained
      simp [selectedFieldFreeSemanticsModel,
        changedExperimentRecombinesAlternativesModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro retained
      have h := congrArg
        (fun model => model.interferencePatternDependsOnPhase false false)
          retained
      simp [selectedFieldFreeSemanticsModel,
        changedInterferencePatternDependsOnPhaseModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h
    · intro retained
      have h := congrArg
        (fun model =>
          model.interferencePatternDependsOnEnclosedFlux false false) retained
      simp [selectedFieldFreeSemanticsModel,
        changedInterferencePatternDependsOnEnclosedFluxModel,
        selectedFieldFreeSemanticsContext, modelAt, calculationModelAt] at h

namespace DirectActivity

/--
Finite witness for the direct field-free magnetic interference route. The two
path roles are distinct Boolean values, each predicate relation recognizes its
selected physical tuple, and the closed-loop phase is gauge-invariant on the
inhabited selected gauge orbit.
-/
def directContext :
    FieldFreeMagneticInterferenceContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedSystem := false
  selectedState := false
  selectedAccessibleRegion := false
  selectedFieldSupport := false
  selectedFirstPath := false
  selectedSecondPath := true
  selectedClosedCircuit := false
  selectedVectorPotential := false
  selectedMagneticField := false
  selectedEnclosedFlux := false
  selectedRelativePhase := false
  selectedInterferenceExperiment := false
  chargedQuantumSystem := fun system => system = false
  stateBelongsToSystem :=
    fun state system => state = false ∧ system = false
  coherentAlternativePaths :=
    fun state first second =>
      state = false ∧ first = false ∧ second = true
  pathLiesInAccessibleRegion :=
    fun _path region => region = false
  fieldSupportExcludedFromRegion :=
    fun support region => support = false ∧ region = false
  magneticFieldSupportedWithin :=
    fun field support => field = false ∧ support = false
  magneticFieldVanishesThroughout :=
    fun field region => field = false ∧ region = false
  alternativesComposeClosedCircuit :=
    fun first second circuit =>
      first = false ∧ second = true ∧ circuit = false
  circuitEnclosesFieldSupport :=
    fun circuit support => circuit = false ∧ support = false
  vectorPotentialDefinedOnRegion :=
    fun potential region => potential = false ∧ region = false
  gaugeRelated :=
    fun first second => first = false ∧ second = false
  closedLoopPhaseValue := fun _ _ => false
  circulationEqualsEnclosedFlux :=
    fun potential circuit flux =>
      potential = false ∧ circuit = false ∧ flux = false
  phaseRepresentsFluxCoupling :=
    fun phase flux => phase = false ∧ flux = false
  experimentRecombinesAlternatives :=
    fun experiment state first second =>
      experiment = false ∧ state = false ∧
        first = false ∧ second = true
  interferencePatternDependsOnPhase :=
    fun experiment phase => experiment = false ∧ phase = false
  interferencePatternDependsOnEnclosedFlux :=
    fun experiment flux => experiment = false ∧ flux = false

def directModel :=
  directContext.modelAt
    false false false false false true false false false false false false

def changedDirectSystemModel :=
  { directModel with system := true }

def changedDirectStateModel :=
  { directModel with state := true }

def changedDirectAccessibleRegionModel :=
  { directModel with accessibleRegion := true }

def changedDirectFieldSupportModel :=
  { directModel with fieldSupport := true }

def changedDirectFirstPathModel :=
  { directModel with firstPath := true }

def changedDirectSecondPathModel :=
  { directModel with secondPath := false }

def changedDirectClosedCircuitModel :=
  { directModel with closedCircuit := true }

def changedDirectVectorPotentialModel :=
  { directModel with vectorPotential := true }

def changedDirectMagneticFieldModel :=
  { directModel with magneticField := true }

def changedDirectEnclosedFluxModel :=
  { directModel with enclosedFlux := true }

def changedDirectRelativePhaseModel :=
  { directModel with relativePhase := true }

def changedDirectInterferenceExperimentModel :=
  { directModel with interferenceExperiment := true }

def changedDirectChargedQuantumSystemModel :=
  { directModel with chargedQuantumSystem := fun _ => False }

def changedDirectStateBelongsToSystemModel :=
  { directModel with stateBelongsToSystem := fun _ _ => False }

def changedDirectCoherentAlternativePathsModel :=
  { directModel with coherentAlternativePaths := fun _ _ _ => False }

def changedDirectPathLiesInAccessibleRegionModel :=
  { directModel with pathLiesInAccessibleRegion := fun _ _ => False }

def changedDirectFieldSupportExcludedFromRegionModel :=
  { directModel with fieldSupportExcludedFromRegion := fun _ _ => False }

def changedDirectMagneticFieldSupportedWithinModel :=
  { directModel with magneticFieldSupportedWithin := fun _ _ => False }

def changedDirectMagneticFieldVanishesThroughoutModel :=
  { directModel with magneticFieldVanishesThroughout := fun _ _ => False }

def changedDirectAlternativesComposeClosedCircuitModel :=
  { directModel with alternativesComposeClosedCircuit := fun _ _ _ => False }

def changedDirectCircuitEnclosesFieldSupportModel :=
  { directModel with circuitEnclosesFieldSupport := fun _ _ => False }

def changedDirectVectorPotentialDefinedOnRegionModel :=
  { directModel with vectorPotentialDefinedOnRegion := fun _ _ => False }

def changedDirectGaugeRelatedModel :=
  { directModel with gaugeRelated := fun _ _ => False }

def changedDirectClosedLoopPhaseValueModel :=
  { directModel with closedLoopPhaseValue := fun _ _ => true }

def changedDirectCirculationEqualsEnclosedFluxModel :=
  { directModel with circulationEqualsEnclosedFlux := fun _ _ _ => False }

def changedDirectPhaseRepresentsFluxCouplingModel :=
  { directModel with phaseRepresentsFluxCoupling := fun _ _ => False }

def changedDirectExperimentRecombinesAlternativesModel :=
  { directModel with experimentRecombinesAlternatives := fun _ _ _ _ => False }

def changedDirectInterferencePatternDependsOnPhaseModel :=
  { directModel with interferencePatternDependsOnPhase := fun _ _ => False }

def changedDirectInterferencePatternDependsOnEnclosedFluxModel :=
  { directModel with
      interferencePatternDependsOnEnclosedFlux := fun _ _ => False }

theorem direct_model_realizes_nonvacuous_field_free_magnetic_interference :
    directContext.NonvacuousFieldFreeMagneticInterferenceAt directModel := by
  simp [
    NonvacuousFieldFreeMagneticInterferenceAt,
    FieldFreeSetupDataAt, GaugeInvariantClosedLoopPhaseAt,
    directModel, directContext, modelAt, calculationModelAt]

theorem direct_model_has_complete_applicable_route :
    directContext.FieldFreeMagneticInterferenceRouteApplicableAt
      directModel := by
  rcases direct_model_realizes_nonvacuous_field_free_magnetic_interference with
    ⟨setup, _distinctPaths, _gaugeWitness, circulation, phaseValue,
      fluxCoupling, gaugeInvariant, recombination, phaseReadout,
        fluxReadout⟩
  exact
    ⟨⟨rfl, setup⟩,
      fun _setup =>
        ⟨circulation, phaseValue, fluxCoupling, gaugeInvariant⟩,
      fun _setup => ⟨recombination, phaseReadout⟩,
      fun _coupling _phaseReadout => fluxReadout⟩

/--
Complete physical output and ordinary structural explanation do not recover
an independently false paper-derivation relation.
-/
theorem
    completed_interference_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    directContext.NonvacuousFieldFreeMagneticInterferenceAt directModel ∧
      directContext.DirectStructuralFieldFreeMagneticInterferenceExplanationAt
        directModel ∧
        ¬directContext.DirectSourceStructuralFieldFreeMagneticInterferenceExplanationAt
          directModel false (fun derivation : Bool => derivation = true) := by
  have nonvacuous :=
    direct_model_realizes_nonvacuous_field_free_magnetic_interference
  refine
    ⟨nonvacuous,
      directContext
        |>.applicable_route_and_witnesses_realize_structural_field_free_magnetic_interference_explanation
          direct_model_has_complete_applicable_route nonvacuous.2.1
            nonvacuous.2.2.1,
      ?_⟩
  intro sourceExplanation
  have sourceRealized :=
    directContext
      |>.source_structural_field_free_magnetic_interference_explanation_exposes_derivation
        sourceExplanation
  exact Bool.noConfusion sourceRealized

inductive SelectedFieldFreeInterferenceIndex where
  | system
  | state
  | accessibleRegion
  | fieldSupport
  | firstPath
  | secondPath
  | closedCircuit
  | vectorPotential
  | magneticField
  | enclosedFlux
  | relativePhase
  | interferenceExperiment
deriving DecidableEq, Repr

def mutateSelectedFieldFreeInterferenceIndex :
    SelectedFieldFreeInterferenceIndex →
      FieldFreeMagneticInterferenceModel
        Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .system => changedDirectSystemModel
  | .state => changedDirectStateModel
  | .accessibleRegion => changedDirectAccessibleRegionModel
  | .fieldSupport => changedDirectFieldSupportModel
  | .firstPath => changedDirectFirstPathModel
  | .secondPath => changedDirectSecondPathModel
  | .closedCircuit => changedDirectClosedCircuitModel
  | .vectorPotential => changedDirectVectorPotentialModel
  | .magneticField => changedDirectMagneticFieldModel
  | .enclosedFlux => changedDirectEnclosedFluxModel
  | .relativePhase => changedDirectRelativePhaseModel
  | .interferenceExperiment => changedDirectInterferenceExperimentModel

inductive FieldFreeInterferenceRetainedFamily where
  | chargedQuantumSystem
  | stateBelongsToSystem
  | coherentAlternativePaths
  | pathLiesInAccessibleRegion
  | fieldSupportExcludedFromRegion
  | magneticFieldSupportedWithin
  | magneticFieldVanishesThroughout
  | alternativesComposeClosedCircuit
  | circuitEnclosesFieldSupport
  | vectorPotentialDefinedOnRegion
  | gaugeRelated
  | closedLoopPhaseValue
  | circulationEqualsEnclosedFlux
  | phaseRepresentsFluxCoupling
  | experimentRecombinesAlternatives
  | interferencePatternDependsOnPhase
  | interferencePatternDependsOnEnclosedFlux
deriving DecidableEq, Repr

def mutateFieldFreeInterferenceRetainedFamily :
    FieldFreeInterferenceRetainedFamily →
      FieldFreeMagneticInterferenceModel
        Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .chargedQuantumSystem => changedDirectChargedQuantumSystemModel
  | .stateBelongsToSystem => changedDirectStateBelongsToSystemModel
  | .coherentAlternativePaths => changedDirectCoherentAlternativePathsModel
  | .pathLiesInAccessibleRegion =>
      changedDirectPathLiesInAccessibleRegionModel
  | .fieldSupportExcludedFromRegion =>
      changedDirectFieldSupportExcludedFromRegionModel
  | .magneticFieldSupportedWithin =>
      changedDirectMagneticFieldSupportedWithinModel
  | .magneticFieldVanishesThroughout =>
      changedDirectMagneticFieldVanishesThroughoutModel
  | .alternativesComposeClosedCircuit =>
      changedDirectAlternativesComposeClosedCircuitModel
  | .circuitEnclosesFieldSupport =>
      changedDirectCircuitEnclosesFieldSupportModel
  | .vectorPotentialDefinedOnRegion =>
      changedDirectVectorPotentialDefinedOnRegionModel
  | .gaugeRelated => changedDirectGaugeRelatedModel
  | .closedLoopPhaseValue => changedDirectClosedLoopPhaseValueModel
  | .circulationEqualsEnclosedFlux =>
      changedDirectCirculationEqualsEnclosedFluxModel
  | .phaseRepresentsFluxCoupling =>
      changedDirectPhaseRepresentsFluxCouplingModel
  | .experimentRecombinesAlternatives =>
      changedDirectExperimentRecombinesAlternativesModel
  | .interferencePatternDependsOnPhase =>
      changedDirectInterferencePatternDependsOnPhaseModel
  | .interferencePatternDependsOnEnclosedFlux =>
      changedDirectInterferencePatternDependsOnEnclosedFluxModel

theorem all_twelve_field_free_interference_indices_change_direct_semantics
    (index : SelectedFieldFreeInterferenceIndex) :
    directContext.NonvacuousFieldFreeMagneticInterferenceAt directModel ∧
      ¬directContext.NonvacuousFieldFreeMagneticInterferenceAt
        (mutateSelectedFieldFreeInterferenceIndex index) := by
  refine
    ⟨direct_model_realizes_nonvacuous_field_free_magnetic_interference, ?_⟩
  cases index <;>
    simp [
      mutateSelectedFieldFreeInterferenceIndex,
      changedDirectSystemModel, changedDirectStateModel,
      changedDirectAccessibleRegionModel, changedDirectFieldSupportModel,
      changedDirectFirstPathModel, changedDirectSecondPathModel,
      changedDirectClosedCircuitModel, changedDirectVectorPotentialModel,
      changedDirectMagneticFieldModel, changedDirectEnclosedFluxModel,
      changedDirectRelativePhaseModel,
      changedDirectInterferenceExperimentModel,
      NonvacuousFieldFreeMagneticInterferenceAt,
      FieldFreeSetupDataAt, GaugeInvariantClosedLoopPhaseAt,
      directModel, directContext, modelAt, calculationModelAt]

theorem all_seventeen_field_free_interference_relation_families_change_direct_semantics
    (family : FieldFreeInterferenceRetainedFamily) :
    directContext.NonvacuousFieldFreeMagneticInterferenceAt directModel ∧
      ¬directContext.NonvacuousFieldFreeMagneticInterferenceAt
        (mutateFieldFreeInterferenceRetainedFamily family) := by
  refine
    ⟨direct_model_realizes_nonvacuous_field_free_magnetic_interference, ?_⟩
  cases family <;>
    simp [
      mutateFieldFreeInterferenceRetainedFamily,
      changedDirectChargedQuantumSystemModel,
      changedDirectStateBelongsToSystemModel,
      changedDirectCoherentAlternativePathsModel,
      changedDirectPathLiesInAccessibleRegionModel,
      changedDirectFieldSupportExcludedFromRegionModel,
      changedDirectMagneticFieldSupportedWithinModel,
      changedDirectMagneticFieldVanishesThroughoutModel,
      changedDirectAlternativesComposeClosedCircuitModel,
      changedDirectCircuitEnclosesFieldSupportModel,
      changedDirectVectorPotentialDefinedOnRegionModel,
      changedDirectGaugeRelatedModel, changedDirectClosedLoopPhaseValueModel,
      changedDirectCirculationEqualsEnclosedFluxModel,
      changedDirectPhaseRepresentsFluxCouplingModel,
      changedDirectExperimentRecombinesAlternativesModel,
      changedDirectInterferencePatternDependsOnPhaseModel,
      changedDirectInterferencePatternDependsOnEnclosedFluxModel,
      NonvacuousFieldFreeMagneticInterferenceAt,
      FieldFreeSetupDataAt, GaugeInvariantClosedLoopPhaseAt,
      directModel, directContext, modelAt, calculationModelAt]

end DirectActivity

inductive PhysicalMagneticSystem where
  | aharonovBohmSplitElectronBeam
  | berryTranslatedChargedBox
  | berryGenericAdiabaticEigenstateCycle
  | scalarFaradayPacketSystem
  | unchargedClassicalControl
deriving DecidableEq, Repr

inductive PhysicalMagneticState where
  | aharonovBohmSplitBeamState
  | berryTranslatedBoxEigenstate
  | berryReferenceBoxEigenstate
  | incoherentElectronBeamState
  | globallyMultivaluedBranchAnsatz
deriving DecidableEq, Repr

inductive PhysicalMagneticRegion where
  | aharonovBohmMultiplyConnectedExterior
  | berryBoxTranslationExterior
  | simplyConnectedBranchPatch
  | excludedMagneticFieldInterior
  | fluxVariationInducedElectricExterior
deriving DecidableEq, Repr

inductive PhysicalMagneticSupport where
  | perfectlyShieldedSolenoid
  | idealInfinitesimalFluxLine
  | exposedMagneticSupport
deriving DecidableEq, Repr

inductive PhysicalMagneticPath where
  | upperElectronBeam
  | lowerElectronBeam
  | transportedBoxPath
  | stationaryReferenceBoxPath
  | nonwindingBoxTranslation
  | fieldCrossingElectronPath
deriving DecidableEq, Repr

inductive PhysicalMagneticCircuit where
  | splitBeamWindingCircuit
  | transportedBoxOnceWindingCircuit
  | nonwindingCircuit
  | unclosedElectronPath
deriving DecidableEq, Repr

inductive PhysicalMagneticPotential where
  | gaussianSolenoidGauge
  | gaussianGaugeEquivalentRepresentative
  | berryDiracPhaseGauge
  | berryGaugeEquivalentRepresentative
  | globallyRemovedMultivaluedGauge
  | identicallyZeroPotential
deriving DecidableEq, Repr

inductive PhysicalMagneticField where
  | confinedSolenoidMagneticField
  | confinedFluxLineMagneticField
  | leakedExteriorMagneticField
  | fluxVariationInducedElectricField
deriving DecidableEq, Repr

inductive PhysicalMagneticFlux where
  | aharonovBohmShieldedSolenoidFlux
  | berryOnceThreadedFlux
  | zeroControlFlux
  | integerFluxQuantum
  | halfIntegerFluxQuantum
deriving DecidableEq, Repr

inductive PhysicalMagneticPhase where
  | aharonovBohmGaussianFluxPhase
  | berryTransportedBoxFluxPhase
  | zeroControlPhase
  | incorrectMissingLightSpeedPhase
  | incorrectlyAdiabaticOnlyPhase
deriving DecidableEq, Repr

inductive PhysicalMagneticExperiment where
  | shieldedSplitElectronInterferometer
  | transportedAndReferenceBoxInterferometer
  | exactFixedFluxScatteringExperiment
  | unrecombinedElectronBeam
  | proposedButUnperformed1959DirectTest
deriving DecidableEq, Repr

inductive PhysicalMagneticSource where
  | aharonovBohm1959GaussianSplitBeamShieldingAndScattering
  | berry1984ExactTranslatedBoxSingleValuedStates
deriving DecidableEq, Repr

inductive PhysicalMagneticSourceBridge where
  | aharonovBohmCoherentSplitElectronBeam
  | aharonovBohmConfinedShieldedSolenoidField
  | aharonovBohmFieldFreeMultiplyConnectedExterior
  | aharonovBohmLocallySimplyConnectedBeamBranches
  | aharonovBohmGlobalGaugeRemovalMultivaluedUnlessQuantized
  | aharonovBohmClosedLoopVectorPotentialCirculation
  | aharonovBohmGaussianChargeFluxOverPlanckAndLightSpeed
  | aharonovBohmPerfectReflectingBarrierPreservesPhase
  | aharonovBohmOppositeBeamCoherentRecombination
  | aharonovBohmExactFixedFluxFractionalBesselScattering
  | aharonovBohmIntegerFluxScatteringVanishes
  | aharonovBohmHalfIntegerFluxScatteringMaximal
  | aharonovBohmDirectFluxExperimentProposedNotReported
  | aharonovBohmInducedElectricTransientCanBeSuppressed
  | aharonovBohmNonlocalFieldAndLocalPotentialAlternativesOpen
  | berryTranslatedChargedBoxOutsideFluxLine
  | berryExactDiracPhaseEigenstate
  | berryWavefunctionSingleValuedLocallyInParticleAndBoxPosition
  | berryEnergySpectrumIndependentOfBoxPosition
  | berryNormalizedStateRemovesAdditionalConnectionTerm
  | berryConnectionCoefficientMinusImaginaryChargeOverPlanck
  | berryOnceThreadedCircuitCirculationEqualsFlux
  | berryChargeFluxOverReducedPlanckConstant
  | berryFluxPhaseIndependentOfEnergyLevel
  | berryBoxTransportDoesNotRequireAdiabaticApproximation
  | berryTransportedAndReferenceBoxRecombination
  | berryOriginalExactScatteringArgumentAcknowledged
  | berryNaiveOppositeSideDiracPhaseNotGloballySingleValued
deriving DecidableEq, Repr

inductive PhysicalMagneticUnitConvention where
  | gaussianChargeFluxOverPlanckAndLightSpeed
  | rationalizedChargeFluxOverPlanck
deriving DecidableEq, Repr

inductive PhysicalMagneticLevel where
  | groundBoxEigenstate
  | excitedBoxEigenstate
deriving DecidableEq, Repr

inductive PhysicalMagneticScopeObligation where
  | sourceSpecificFluxPhaseConvention
  | localBranchGaugeRemoval
  | globalSingleValuedGaugeRemoval
  | exactSingleValuedWavefunction
  | adiabaticTransportRequirement
  | directContemporaryFluxMeasurement
  | fixedFluxExactScattering
  | inducedElectricTransient
  | uniquePotentialOntology
  | futureSuperconductingGaugeObservable
deriving DecidableEq, Repr

inductive PhysicalMagneticScopeStatus where
  | gaussianPhaseIncludesInverseLightSpeed
  | rationalizedTransportPhaseHasNoInverseLightSpeed
  | gaugeRemovableOnEachSimplyConnectedBranch
  | nonquantizedGlobalGaugeRemovalIsMultivalued
  | exactTranslatedBoxStateIsSingleValued
  | transportedBoxApproximationExplicitlyNotRequired
  | direct1959ExperimentProposedButNotReported
  | exactFixedFluxScatteringDerived
  | inducedElectricContaminationBoundedNotAbsent
  | interpretiveAlternativesLeftUnresolved
  | superconductingGaugeObservableDeferred
  | outsideSelectedSourceScope
deriving DecidableEq, Repr

inductive PhysicalMagneticInterpretiveClaim where
  | direct1959MagneticExperimentalConfirmation
  | uniquelyEstablishedLocalPotentialOntology
  | uniquelyEstablishedNonlocalFieldOntology
  | constructedSuperconductingGaugeObservable
  | berryBoxRequiresAdiabaticTransport
deriving DecidableEq, Repr

inductive PhysicalMagneticInterpretiveAlternative where
  | localElectromagneticPotentialOntology
  | nonlocalExcludedFieldOntology
deriving DecidableEq, Repr

def physicalMagneticSourceBridgeAt :
    PhysicalMagneticSource → PhysicalMagneticSourceBridge → Prop
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmCoherentSplitElectronBeam => True
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmConfinedShieldedSolenoidField => True
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmFieldFreeMultiplyConnectedExterior => True
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmLocallySimplyConnectedBeamBranches => True
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmGlobalGaugeRemovalMultivaluedUnlessQuantized => True
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmClosedLoopVectorPotentialCirculation => True
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmGaussianChargeFluxOverPlanckAndLightSpeed => True
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmPerfectReflectingBarrierPreservesPhase => True
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmOppositeBeamCoherentRecombination => True
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmExactFixedFluxFractionalBesselScattering => True
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmIntegerFluxScatteringVanishes => True
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmHalfIntegerFluxScatteringMaximal => True
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmDirectFluxExperimentProposedNotReported => True
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmInducedElectricTransientCanBeSuppressed => True
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmNonlocalFieldAndLocalPotentialAlternativesOpen => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryTranslatedChargedBoxOutsideFluxLine => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryExactDiracPhaseEigenstate => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryWavefunctionSingleValuedLocallyInParticleAndBoxPosition => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryEnergySpectrumIndependentOfBoxPosition => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryNormalizedStateRemovesAdditionalConnectionTerm => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryConnectionCoefficientMinusImaginaryChargeOverPlanck => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryOnceThreadedCircuitCirculationEqualsFlux => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryChargeFluxOverReducedPlanckConstant => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryFluxPhaseIndependentOfEnergyLevel => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryBoxTransportDoesNotRequireAdiabaticApproximation => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryTransportedAndReferenceBoxRecombination => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryOriginalExactScatteringArgumentAcknowledged => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryNaiveOppositeSideDiracPhaseNotGloballySingleValued => True
  | _, _ => False

def physicalMagneticWithheldSourceBridgeAt
    (source : PhysicalMagneticSource)
    (withheld bridge : PhysicalMagneticSourceBridge) : Prop :=
  physicalMagneticSourceBridgeAt source bridge ∧ bridge ≠ withheld

def physicalMagneticUnitConventionAt :
    PhysicalMagneticSource → PhysicalMagneticUnitConvention
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering =>
      .gaussianChargeFluxOverPlanckAndLightSpeed
  | .berry1984ExactTranslatedBoxSingleValuedStates =>
      .rationalizedChargeFluxOverPlanck

def physicalMagneticFluxValueAt : PhysicalMagneticFlux → ℚ
  | .aharonovBohmShieldedSolenoidFlux => 3
  | .berryOnceThreadedFlux => 3
  | .zeroControlFlux => 0
  | .integerFluxQuantum => 1
  | .halfIntegerFluxQuantum => 1 / 2

def physicalMagneticChargeValue : ℚ := 2

def physicalMagneticReducedPlanckValue : ℚ := 1

def physicalMagneticLightSpeedValue : ℚ := 2

def physicalMagneticPhaseValueAt : PhysicalMagneticPhase → ℚ
  | .aharonovBohmGaussianFluxPhase => 3
  | .berryTransportedBoxFluxPhase => 6
  | .zeroControlPhase => 0
  | .incorrectMissingLightSpeedPhase => 6
  | .incorrectlyAdiabaticOnlyPhase => 0

def physicalMagneticExpectedPhaseValueAt
    (source : PhysicalMagneticSource)
    (flux : PhysicalMagneticFlux) : ℚ :=
  match physicalMagneticUnitConventionAt source with
  | .gaussianChargeFluxOverPlanckAndLightSpeed =>
      physicalMagneticChargeValue * physicalMagneticFluxValueAt flux /
        (physicalMagneticReducedPlanckValue * physicalMagneticLightSpeedValue)
  | .rationalizedChargeFluxOverPlanck =>
      physicalMagneticChargeValue * physicalMagneticFluxValueAt flux /
        physicalMagneticReducedPlanckValue

def physicalMagneticWindingNumberAt : PhysicalMagneticCircuit → Nat
  | .splitBeamWindingCircuit => 1
  | .transportedBoxOnceWindingCircuit => 1
  | .nonwindingCircuit => 0
  | .unclosedElectronPath => 0

def physicalMagneticExactScatteringReadoutAt : PhysicalMagneticFlux → ℚ
  | .integerFluxQuantum => 0
  | .halfIntegerFluxQuantum => 1
  | _ => 0

def physicalMagneticExteriorMultiplyConnectedAt :
    PhysicalMagneticSource → PhysicalMagneticRegion → Prop
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmMultiplyConnectedExterior =>
        physicalMagneticSourceBridgeAt
          .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
            .aharonovBohmFieldFreeMultiplyConnectedExterior
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryBoxTranslationExterior =>
        physicalMagneticSourceBridgeAt
          .berry1984ExactTranslatedBoxSingleValuedStates
            .berryTranslatedChargedBoxOutsideFluxLine
  | _, _ => False

def physicalMagneticLocalGaugeRemovalAt :
    PhysicalMagneticSource → PhysicalMagneticPotential →
      PhysicalMagneticPath → Prop
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .gaussianSolenoidGauge, .upperElectronBeam => True
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .gaussianSolenoidGauge, .lowerElectronBeam => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryDiracPhaseGauge, .transportedBoxPath => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryDiracPhaseGauge, .stationaryReferenceBoxPath => True
  | _, _, _ => False

def physicalMagneticGlobalSingleValuedGaugeRemovalAt :
    PhysicalMagneticSource → PhysicalMagneticPotential →
      PhysicalMagneticCircuit → PhysicalMagneticFlux → Prop
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .gaussianSolenoidGauge, .splitBeamWindingCircuit,
        .integerFluxQuantum => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryDiracPhaseGauge, .transportedBoxOnceWindingCircuit,
        .integerFluxQuantum => True
  | _, _, _, _ => False

def physicalMagneticWavefunctionSingleValuedAt :
    PhysicalMagneticSource → PhysicalMagneticState → Prop
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .aharonovBohmSplitBeamState => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryTranslatedBoxEigenstate => True
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryReferenceBoxEigenstate => True
  | _, _ => False

def physicalMagneticAdiabaticRequirementAt :
    PhysicalMagneticSource → PhysicalMagneticSystem → Prop
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .berryGenericAdiabaticEigenstateCycle => True
  | _, _ => False

def physicalMagneticPhaseAtLevel :
    PhysicalMagneticSource → PhysicalMagneticLevel → PhysicalMagneticPhase
  | .berry1984ExactTranslatedBoxSingleValuedStates, _ =>
      .berryTransportedBoxFluxPhase
  | _, _ => .zeroControlPhase

def physicalMagneticScopeStatusAt :
    PhysicalMagneticSource → PhysicalMagneticScopeObligation →
      PhysicalMagneticScopeStatus
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .sourceSpecificFluxPhaseConvention =>
        .gaussianPhaseIncludesInverseLightSpeed
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .localBranchGaugeRemoval =>
        .gaugeRemovableOnEachSimplyConnectedBranch
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .globalSingleValuedGaugeRemoval =>
        .nonquantizedGlobalGaugeRemovalIsMultivalued
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .directContemporaryFluxMeasurement =>
        .direct1959ExperimentProposedButNotReported
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .fixedFluxExactScattering => .exactFixedFluxScatteringDerived
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .inducedElectricTransient =>
        .inducedElectricContaminationBoundedNotAbsent
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .uniquePotentialOntology => .interpretiveAlternativesLeftUnresolved
  | .aharonovBohm1959GaussianSplitBeamShieldingAndScattering,
      .futureSuperconductingGaugeObservable =>
        .superconductingGaugeObservableDeferred
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .sourceSpecificFluxPhaseConvention =>
        .rationalizedTransportPhaseHasNoInverseLightSpeed
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .exactSingleValuedWavefunction =>
        .exactTranslatedBoxStateIsSingleValued
  | .berry1984ExactTranslatedBoxSingleValuedStates,
      .adiabaticTransportRequirement =>
        .transportedBoxApproximationExplicitlyNotRequired
  | _, _ => .outsideSelectedSourceScope

def physicalMagneticInterpretationPossibility :
    PossibilityStatusContext PhysicalMagneticInterpretiveClaim
      PhysicalMagneticSource where
  consideredPossibleAt
    | .direct1959MagneticExperimentalConfirmation,
        .aharonovBohm1959GaussianSplitBeamShieldingAndScattering => True
    | .uniquelyEstablishedLocalPotentialOntology,
        .aharonovBohm1959GaussianSplitBeamShieldingAndScattering => True
    | .uniquelyEstablishedNonlocalFieldOntology,
        .aharonovBohm1959GaussianSplitBeamShieldingAndScattering => True
    | .constructedSuperconductingGaugeObservable,
        .aharonovBohm1959GaussianSplitBeamShieldingAndScattering => True
    | _, _ => False

def physicalMagneticInterpretationEstablishment :
    EstablishmentStatusContext PhysicalMagneticInterpretiveClaim
      PhysicalMagneticSource where
  establishedAt := fun _ _ => False

def physicalMagneticInterpretiveAlternativeSelection :
    AlternativeSelectionStatusContext PhysicalMagneticInterpretiveAlternative
      PhysicalMagneticSource where
  proposedAt
    | .localElectromagneticPotentialOntology,
        .aharonovBohm1959GaussianSplitBeamShieldingAndScattering => True
    | .nonlocalExcludedFieldOntology,
        .aharonovBohm1959GaussianSplitBeamShieldingAndScattering => True
    | _, _ => False
  alternativesDistinctAt := fun first second _ => first ≠ second
  uniquelySelectedAt := fun _ _ => False

def physicalMagneticChargedSystemAt : PhysicalMagneticSystem → Prop
  | .aharonovBohmSplitElectronBeam => True
  | .berryTranslatedChargedBox => True
  | _ => False

def physicalMagneticStateBelongsAt :
    PhysicalMagneticState → PhysicalMagneticSystem → Prop
  | .aharonovBohmSplitBeamState, .aharonovBohmSplitElectronBeam => True
  | .berryTranslatedBoxEigenstate, .berryTranslatedChargedBox => True
  | _, _ => False

def physicalMagneticCoherentAlternativesAt :
    PhysicalMagneticState → PhysicalMagneticPath → PhysicalMagneticPath → Prop
  | .aharonovBohmSplitBeamState,
      .upperElectronBeam, .lowerElectronBeam =>
        physicalMagneticSourceBridgeAt
          .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
            .aharonovBohmCoherentSplitElectronBeam
  | .berryTranslatedBoxEigenstate,
      .transportedBoxPath, .stationaryReferenceBoxPath =>
        physicalMagneticSourceBridgeAt
          .berry1984ExactTranslatedBoxSingleValuedStates
            .berryTranslatedChargedBoxOutsideFluxLine
  | _, _, _ => False

def physicalMagneticPathLiesInRegionAt :
    PhysicalMagneticPath → PhysicalMagneticRegion → Prop
  | .upperElectronBeam, .aharonovBohmMultiplyConnectedExterior => True
  | .lowerElectronBeam, .aharonovBohmMultiplyConnectedExterior => True
  | .transportedBoxPath, .berryBoxTranslationExterior => True
  | .stationaryReferenceBoxPath, .berryBoxTranslationExterior => True
  | _, _ => False

def physicalMagneticSupportExcludedAt :
    PhysicalMagneticSupport → PhysicalMagneticRegion → Prop
  | .perfectlyShieldedSolenoid,
      .aharonovBohmMultiplyConnectedExterior =>
        physicalMagneticSourceBridgeAt
          .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
            .aharonovBohmPerfectReflectingBarrierPreservesPhase
  | .idealInfinitesimalFluxLine, .berryBoxTranslationExterior =>
      physicalMagneticSourceBridgeAt
        .berry1984ExactTranslatedBoxSingleValuedStates
          .berryTranslatedChargedBoxOutsideFluxLine
  | _, _ => False

def physicalMagneticFieldSupportedAt :
    PhysicalMagneticField → PhysicalMagneticSupport → Prop
  | .confinedSolenoidMagneticField, .perfectlyShieldedSolenoid => True
  | .confinedFluxLineMagneticField, .idealInfinitesimalFluxLine => True
  | .leakedExteriorMagneticField, .exposedMagneticSupport => True
  | _, _ => False

def physicalMagneticFieldVanishesAt :
    PhysicalMagneticField → PhysicalMagneticRegion → Prop
  | .confinedSolenoidMagneticField,
      .aharonovBohmMultiplyConnectedExterior => True
  | .confinedFluxLineMagneticField,
      .berryBoxTranslationExterior => True
  | _, _ => False

def physicalMagneticAlternativesComposeAt :
    PhysicalMagneticPath → PhysicalMagneticPath →
      PhysicalMagneticCircuit → Prop
  | .upperElectronBeam, .lowerElectronBeam,
      .splitBeamWindingCircuit => True
  | .transportedBoxPath, .stationaryReferenceBoxPath,
      .transportedBoxOnceWindingCircuit => True
  | _, _, _ => False

def physicalMagneticCircuitEnclosesAt :
    PhysicalMagneticCircuit → PhysicalMagneticSupport → Prop
  | .splitBeamWindingCircuit, .perfectlyShieldedSolenoid => True
  | .transportedBoxOnceWindingCircuit, .idealInfinitesimalFluxLine => True
  | _, _ => False

def physicalMagneticPotentialDefinedAt :
    PhysicalMagneticPotential → PhysicalMagneticRegion → Prop
  | .gaussianSolenoidGauge,
      .aharonovBohmMultiplyConnectedExterior => True
  | .gaussianGaugeEquivalentRepresentative,
      .aharonovBohmMultiplyConnectedExterior => True
  | .berryDiracPhaseGauge, .berryBoxTranslationExterior => True
  | .berryGaugeEquivalentRepresentative,
      .berryBoxTranslationExterior => True
  | _, _ => False

def physicalMagneticGaugeRelatedAt :
    PhysicalMagneticPotential → PhysicalMagneticPotential → Prop
  | .gaussianSolenoidGauge, .gaussianSolenoidGauge => True
  | .gaussianSolenoidGauge, .gaussianGaugeEquivalentRepresentative => True
  | .gaussianGaugeEquivalentRepresentative, .gaussianSolenoidGauge => True
  | .gaussianGaugeEquivalentRepresentative,
      .gaussianGaugeEquivalentRepresentative => True
  | .berryDiracPhaseGauge, .berryDiracPhaseGauge => True
  | .berryDiracPhaseGauge, .berryGaugeEquivalentRepresentative => True
  | .berryGaugeEquivalentRepresentative, .berryDiracPhaseGauge => True
  | .berryGaugeEquivalentRepresentative,
      .berryGaugeEquivalentRepresentative => True
  | _, _ => False

def physicalMagneticClosedLoopPhaseAt :
    PhysicalMagneticPotential → PhysicalMagneticCircuit → PhysicalMagneticPhase
  | .gaussianSolenoidGauge, .splitBeamWindingCircuit =>
      .aharonovBohmGaussianFluxPhase
  | .gaussianGaugeEquivalentRepresentative, .splitBeamWindingCircuit =>
      .aharonovBohmGaussianFluxPhase
  | .berryDiracPhaseGauge, .transportedBoxOnceWindingCircuit =>
      .berryTransportedBoxFluxPhase
  | .berryGaugeEquivalentRepresentative,
      .transportedBoxOnceWindingCircuit => .berryTransportedBoxFluxPhase
  | _, _ => .zeroControlPhase

def physicalMagneticCirculationEqualsFluxAt :
    PhysicalMagneticPotential → PhysicalMagneticCircuit →
      PhysicalMagneticFlux → Prop
  | .gaussianSolenoidGauge, .splitBeamWindingCircuit,
      .aharonovBohmShieldedSolenoidFlux =>
        physicalMagneticSourceBridgeAt
          .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
            .aharonovBohmClosedLoopVectorPotentialCirculation
  | .gaussianGaugeEquivalentRepresentative, .splitBeamWindingCircuit,
      .aharonovBohmShieldedSolenoidFlux => True
  | .berryDiracPhaseGauge, .transportedBoxOnceWindingCircuit,
      .berryOnceThreadedFlux =>
        physicalMagneticSourceBridgeAt
          .berry1984ExactTranslatedBoxSingleValuedStates
            .berryOnceThreadedCircuitCirculationEqualsFlux
  | .berryGaugeEquivalentRepresentative,
      .transportedBoxOnceWindingCircuit, .berryOnceThreadedFlux => True
  | _, _, _ => False

def physicalMagneticPhaseRepresentsFluxAt :
    PhysicalMagneticPhase → PhysicalMagneticFlux → Prop
  | .aharonovBohmGaussianFluxPhase,
      .aharonovBohmShieldedSolenoidFlux =>
        physicalMagneticSourceBridgeAt
          .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
            .aharonovBohmGaussianChargeFluxOverPlanckAndLightSpeed
  | .berryTransportedBoxFluxPhase, .berryOnceThreadedFlux =>
      physicalMagneticSourceBridgeAt
        .berry1984ExactTranslatedBoxSingleValuedStates
          .berryChargeFluxOverReducedPlanckConstant
  | _, _ => False

def physicalMagneticRecombinationAt :
    PhysicalMagneticExperiment → PhysicalMagneticState →
      PhysicalMagneticPath → PhysicalMagneticPath → Prop
  | .shieldedSplitElectronInterferometer,
      .aharonovBohmSplitBeamState, .upperElectronBeam,
        .lowerElectronBeam =>
          physicalMagneticSourceBridgeAt
            .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
              .aharonovBohmOppositeBeamCoherentRecombination
  | .transportedAndReferenceBoxInterferometer,
      .berryTranslatedBoxEigenstate, .transportedBoxPath,
        .stationaryReferenceBoxPath =>
          physicalMagneticSourceBridgeAt
            .berry1984ExactTranslatedBoxSingleValuedStates
              .berryTransportedAndReferenceBoxRecombination
  | _, _, _, _ => False

def physicalMagneticPhaseReadoutAt :
    PhysicalMagneticExperiment → PhysicalMagneticPhase → Prop
  | .shieldedSplitElectronInterferometer,
      .aharonovBohmGaussianFluxPhase => True
  | .transportedAndReferenceBoxInterferometer,
      .berryTransportedBoxFluxPhase => True
  | _, _ => False

def physicalMagneticFluxReadoutAt :
    PhysicalMagneticExperiment → PhysicalMagneticFlux → Prop
  | .shieldedSplitElectronInterferometer,
      .aharonovBohmShieldedSolenoidFlux => True
  | .transportedAndReferenceBoxInterferometer,
      .berryOnceThreadedFlux => True
  | _, _ => False

def physicalAharonovBohmSplitBeamContext :
    FieldFreeMagneticInterferenceContext
      PhysicalMagneticSystem PhysicalMagneticState PhysicalMagneticRegion
        PhysicalMagneticSupport PhysicalMagneticPath PhysicalMagneticCircuit
          PhysicalMagneticPotential PhysicalMagneticField PhysicalMagneticFlux
            PhysicalMagneticPhase PhysicalMagneticExperiment where
  selectedSystem := .aharonovBohmSplitElectronBeam
  selectedState := .aharonovBohmSplitBeamState
  selectedAccessibleRegion := .aharonovBohmMultiplyConnectedExterior
  selectedFieldSupport := .perfectlyShieldedSolenoid
  selectedFirstPath := .upperElectronBeam
  selectedSecondPath := .lowerElectronBeam
  selectedClosedCircuit := .splitBeamWindingCircuit
  selectedVectorPotential := .gaussianSolenoidGauge
  selectedMagneticField := .confinedSolenoidMagneticField
  selectedEnclosedFlux := .aharonovBohmShieldedSolenoidFlux
  selectedRelativePhase := .aharonovBohmGaussianFluxPhase
  selectedInterferenceExperiment := .shieldedSplitElectronInterferometer
  chargedQuantumSystem := physicalMagneticChargedSystemAt
  stateBelongsToSystem := physicalMagneticStateBelongsAt
  coherentAlternativePaths := physicalMagneticCoherentAlternativesAt
  pathLiesInAccessibleRegion := physicalMagneticPathLiesInRegionAt
  fieldSupportExcludedFromRegion := physicalMagneticSupportExcludedAt
  magneticFieldSupportedWithin := physicalMagneticFieldSupportedAt
  magneticFieldVanishesThroughout := physicalMagneticFieldVanishesAt
  alternativesComposeClosedCircuit := physicalMagneticAlternativesComposeAt
  circuitEnclosesFieldSupport := physicalMagneticCircuitEnclosesAt
  vectorPotentialDefinedOnRegion := physicalMagneticPotentialDefinedAt
  gaugeRelated := physicalMagneticGaugeRelatedAt
  closedLoopPhaseValue := physicalMagneticClosedLoopPhaseAt
  circulationEqualsEnclosedFlux := physicalMagneticCirculationEqualsFluxAt
  phaseRepresentsFluxCoupling := physicalMagneticPhaseRepresentsFluxAt
  experimentRecombinesAlternatives := physicalMagneticRecombinationAt
  interferencePatternDependsOnPhase := physicalMagneticPhaseReadoutAt
  interferencePatternDependsOnEnclosedFlux := physicalMagneticFluxReadoutAt

def physicalMagneticSelectedModelAt
    (context :
      FieldFreeMagneticInterferenceContext
        PhysicalMagneticSystem PhysicalMagneticState PhysicalMagneticRegion
          PhysicalMagneticSupport PhysicalMagneticPath PhysicalMagneticCircuit
            PhysicalMagneticPotential PhysicalMagneticField PhysicalMagneticFlux
              PhysicalMagneticPhase PhysicalMagneticExperiment) :=
  context.modelAt context.selectedSystem context.selectedState
    context.selectedAccessibleRegion context.selectedFieldSupport
      context.selectedFirstPath context.selectedSecondPath
        context.selectedClosedCircuit context.selectedVectorPotential
          context.selectedMagneticField context.selectedEnclosedFlux
            context.selectedRelativePhase context.selectedInterferenceExperiment

def physicalAharonovBohmSplitBeamModel :=
  physicalMagneticSelectedModelAt physicalAharonovBohmSplitBeamContext

def physicalBerryTransportedBoxContext :
    FieldFreeMagneticInterferenceContext
      PhysicalMagneticSystem PhysicalMagneticState PhysicalMagneticRegion
        PhysicalMagneticSupport PhysicalMagneticPath PhysicalMagneticCircuit
          PhysicalMagneticPotential PhysicalMagneticField PhysicalMagneticFlux
            PhysicalMagneticPhase PhysicalMagneticExperiment :=
  { physicalAharonovBohmSplitBeamContext with
    selectedSystem := .berryTranslatedChargedBox
    selectedState := .berryTranslatedBoxEigenstate
    selectedAccessibleRegion := .berryBoxTranslationExterior
    selectedFieldSupport := .idealInfinitesimalFluxLine
    selectedFirstPath := .transportedBoxPath
    selectedSecondPath := .stationaryReferenceBoxPath
    selectedClosedCircuit := .transportedBoxOnceWindingCircuit
    selectedVectorPotential := .berryDiracPhaseGauge
    selectedMagneticField := .confinedFluxLineMagneticField
    selectedEnclosedFlux := .berryOnceThreadedFlux
    selectedRelativePhase := .berryTransportedBoxFluxPhase
    selectedInterferenceExperiment := .transportedAndReferenceBoxInterferometer }

def physicalBerryTransportedBoxModel :=
  physicalMagneticSelectedModelAt physicalBerryTransportedBoxContext

def physicalAharonovBohmWithLeakedExteriorFieldContext :=
  { physicalAharonovBohmSplitBeamContext with
    selectedMagneticField := PhysicalMagneticField.leakedExteriorMagneticField }

def physicalAharonovBohmWithLeakedExteriorFieldModel :=
  physicalMagneticSelectedModelAt
    physicalAharonovBohmWithLeakedExteriorFieldContext

def physicalAharonovBohmWithoutWindingCircuitContext :=
  { physicalAharonovBohmSplitBeamContext with
    selectedClosedCircuit := PhysicalMagneticCircuit.nonwindingCircuit }

def physicalAharonovBohmWithoutWindingCircuitModel :=
  physicalMagneticSelectedModelAt
    physicalAharonovBohmWithoutWindingCircuitContext

def physicalAharonovBohmWithGloballyRemovedGaugeContext :=
  { physicalAharonovBohmSplitBeamContext with
    selectedVectorPotential :=
      PhysicalMagneticPotential.globallyRemovedMultivaluedGauge }

def physicalAharonovBohmWithGloballyRemovedGaugeModel :=
  physicalMagneticSelectedModelAt
    physicalAharonovBohmWithGloballyRemovedGaugeContext

def physicalAharonovBohmWithoutLightSpeedFactorContext :=
  { physicalAharonovBohmSplitBeamContext with
    selectedRelativePhase :=
      PhysicalMagneticPhase.incorrectMissingLightSpeedPhase }

def physicalAharonovBohmWithoutLightSpeedFactorModel :=
  physicalMagneticSelectedModelAt
    physicalAharonovBohmWithoutLightSpeedFactorContext

def physicalAharonovBohmWithoutShieldingBridgeContext :=
  { physicalAharonovBohmSplitBeamContext with
    fieldSupportExcludedFromRegion := fun support region =>
      physicalMagneticSupportExcludedAt support region ∧
        physicalMagneticWithheldSourceBridgeAt
          .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
            .aharonovBohmPerfectReflectingBarrierPreservesPhase
              .aharonovBohmPerfectReflectingBarrierPreservesPhase }

def physicalAharonovBohmWithoutShieldingBridgeModel :=
  physicalMagneticSelectedModelAt
    physicalAharonovBohmWithoutShieldingBridgeContext

def physicalAharonovBohmWithoutRecombinationContext :=
  { physicalAharonovBohmSplitBeamContext with
    selectedInterferenceExperiment :=
      PhysicalMagneticExperiment.unrecombinedElectronBeam }

def physicalAharonovBohmWithoutRecombinationModel :=
  physicalMagneticSelectedModelAt
    physicalAharonovBohmWithoutRecombinationContext

def physicalAharonovBohmWithoutFluxContext :=
  { physicalAharonovBohmSplitBeamContext with
    selectedEnclosedFlux := PhysicalMagneticFlux.zeroControlFlux }

def physicalAharonovBohmWithoutFluxModel :=
  physicalMagneticSelectedModelAt physicalAharonovBohmWithoutFluxContext

def physicalBerryWithSplitBeamSubstitutionContext :=
  { physicalBerryTransportedBoxContext with
    selectedSystem := PhysicalMagneticSystem.aharonovBohmSplitElectronBeam }

def physicalBerryWithSplitBeamSubstitutionModel :=
  physicalMagneticSelectedModelAt physicalBerryWithSplitBeamSubstitutionContext

def physicalBerryWithoutOnceThreadedCircuitContext :=
  { physicalBerryTransportedBoxContext with
    selectedClosedCircuit := PhysicalMagneticCircuit.nonwindingCircuit }

def physicalBerryWithoutOnceThreadedCircuitModel :=
  physicalMagneticSelectedModelAt
    physicalBerryWithoutOnceThreadedCircuitContext

def physicalBerryWithMultivaluedStateContext :=
  { physicalBerryTransportedBoxContext with
    selectedState := PhysicalMagneticState.globallyMultivaluedBranchAnsatz }

def physicalBerryWithMultivaluedStateModel :=
  physicalMagneticSelectedModelAt physicalBerryWithMultivaluedStateContext

def physicalBerryWithGaussianConventionSubstitutionContext :=
  { physicalBerryTransportedBoxContext with
    selectedRelativePhase := PhysicalMagneticPhase.aharonovBohmGaussianFluxPhase }

def physicalBerryWithGaussianConventionSubstitutionModel :=
  physicalMagneticSelectedModelAt
    physicalBerryWithGaussianConventionSubstitutionContext

def physicalBerryWithSpuriousAdiabaticRequirementContext :=
  { physicalBerryTransportedBoxContext with
    phaseRepresentsFluxCoupling := fun phase flux =>
      physicalMagneticPhaseRepresentsFluxAt phase flux ∧
        physicalMagneticAdiabaticRequirementAt
          .berry1984ExactTranslatedBoxSingleValuedStates
            .berryTranslatedChargedBox }

def physicalBerryWithSpuriousAdiabaticRequirementModel :=
  physicalMagneticSelectedModelAt
    physicalBerryWithSpuriousAdiabaticRequirementContext

def physicalBerryWithoutNormalizedStateBridgeContext :=
  { physicalBerryTransportedBoxContext with
    phaseRepresentsFluxCoupling := fun phase flux =>
      physicalMagneticPhaseRepresentsFluxAt phase flux ∧
        physicalMagneticWithheldSourceBridgeAt
          .berry1984ExactTranslatedBoxSingleValuedStates
            .berryNormalizedStateRemovesAdditionalConnectionTerm
              .berryNormalizedStateRemovesAdditionalConnectionTerm }

def physicalBerryWithoutNormalizedStateBridgeModel :=
  physicalMagneticSelectedModelAt
    physicalBerryWithoutNormalizedStateBridgeContext

def physicalBerryWithLevelDependentPhaseContext :=
  { physicalBerryTransportedBoxContext with
    phaseRepresentsFluxCoupling := fun phase flux =>
      physicalMagneticPhaseRepresentsFluxAt phase flux ∧
        physicalMagneticPhaseAtLevel
            .berry1984ExactTranslatedBoxSingleValuedStates
              .groundBoxEigenstate ≠
          physicalMagneticPhaseAtLevel
            .berry1984ExactTranslatedBoxSingleValuedStates
              .excitedBoxEigenstate }

def physicalBerryWithLevelDependentPhaseModel :=
  physicalMagneticSelectedModelAt physicalBerryWithLevelDependentPhaseContext

theorem physical_aharonov_bohm_split_beam_interference_is_nonvacuous :
    physicalAharonovBohmSplitBeamContext
      |>.NonvacuousFieldFreeMagneticInterferenceAt
        physicalAharonovBohmSplitBeamModel := by
  simp [NonvacuousFieldFreeMagneticInterferenceAt, FieldFreeSetupDataAt,
    GaugeInvariantClosedLoopPhaseAt, physicalAharonovBohmSplitBeamModel,
    physicalMagneticSelectedModelAt, physicalAharonovBohmSplitBeamContext,
    modelAt, calculationModelAt, physicalMagneticChargedSystemAt,
    physicalMagneticStateBelongsAt, physicalMagneticCoherentAlternativesAt,
    physicalMagneticPathLiesInRegionAt, physicalMagneticSupportExcludedAt,
    physicalMagneticFieldSupportedAt, physicalMagneticFieldVanishesAt,
    physicalMagneticAlternativesComposeAt, physicalMagneticCircuitEnclosesAt,
    physicalMagneticPotentialDefinedAt, physicalMagneticGaugeRelatedAt,
    physicalMagneticClosedLoopPhaseAt, physicalMagneticCirculationEqualsFluxAt,
    physicalMagneticPhaseRepresentsFluxAt, physicalMagneticRecombinationAt,
    physicalMagneticPhaseReadoutAt, physicalMagneticFluxReadoutAt,
    physicalMagneticSourceBridgeAt]
  intro potential related
  cases potential <;> simp at related ⊢

theorem physical_berry_transported_box_interference_is_nonvacuous :
    physicalBerryTransportedBoxContext
      |>.NonvacuousFieldFreeMagneticInterferenceAt
        physicalBerryTransportedBoxModel := by
  simp [NonvacuousFieldFreeMagneticInterferenceAt, FieldFreeSetupDataAt,
    GaugeInvariantClosedLoopPhaseAt, physicalBerryTransportedBoxModel,
    physicalMagneticSelectedModelAt, physicalBerryTransportedBoxContext,
    physicalAharonovBohmSplitBeamContext, modelAt, calculationModelAt,
    physicalMagneticChargedSystemAt, physicalMagneticStateBelongsAt,
    physicalMagneticCoherentAlternativesAt, physicalMagneticPathLiesInRegionAt,
    physicalMagneticSupportExcludedAt, physicalMagneticFieldSupportedAt,
    physicalMagneticFieldVanishesAt, physicalMagneticAlternativesComposeAt,
    physicalMagneticCircuitEnclosesAt, physicalMagneticPotentialDefinedAt,
    physicalMagneticGaugeRelatedAt, physicalMagneticClosedLoopPhaseAt,
    physicalMagneticCirculationEqualsFluxAt, physicalMagneticPhaseRepresentsFluxAt,
    physicalMagneticRecombinationAt, physicalMagneticPhaseReadoutAt,
    physicalMagneticFluxReadoutAt, physicalMagneticSourceBridgeAt]
  intro potential related
  cases potential <;> simp at related ⊢

theorem physical_split_beam_and_transported_box_gauge_phase_covariance_is_nonvacuous :
    LawCovarianceContext.NonvacuousLawCovariant
          physicalAharonovBohmSplitBeamModel.toSelectedGaugePhaseCovarianceContext
            physicalAharonovBohmSplitBeamModel.relativePhase ∧
      LawCovarianceContext.NonvacuousLawCovariant
          physicalBerryTransportedBoxModel.toSelectedGaugePhaseCovarianceContext
            physicalBerryTransportedBoxModel.relativePhase :=
  ⟨physicalAharonovBohmSplitBeamContext
      |>.nonvacuous_interference_realizes_selected_gauge_phase_covariance
        physicalAharonovBohmSplitBeamModel
          physical_aharonov_bohm_split_beam_interference_is_nonvacuous,
    physicalBerryTransportedBoxContext
      |>.nonvacuous_interference_realizes_selected_gauge_phase_covariance
        physicalBerryTransportedBoxModel
          physical_berry_transported_box_interference_is_nonvacuous⟩

theorem gaussian_and_transported_box_flux_phases_are_physically_distinct :
    physicalMagneticPhaseValueAt .aharonovBohmGaussianFluxPhase = 3 ∧
      physicalMagneticPhaseValueAt .berryTransportedBoxFluxPhase = 6 ∧
        physicalMagneticPhaseValueAt .aharonovBohmGaussianFluxPhase =
          physicalMagneticExpectedPhaseValueAt
            .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
              .aharonovBohmShieldedSolenoidFlux ∧
          physicalMagneticPhaseValueAt .berryTransportedBoxFluxPhase =
            physicalMagneticExpectedPhaseValueAt
              .berry1984ExactTranslatedBoxSingleValuedStates
                .berryOnceThreadedFlux ∧
            physicalMagneticPhaseValueAt .aharonovBohmGaussianFluxPhase ≠
              physicalMagneticPhaseValueAt .berryTransportedBoxFluxPhase := by
  norm_num [physicalMagneticPhaseValueAt,
    physicalMagneticExpectedPhaseValueAt, physicalMagneticUnitConventionAt,
    physicalMagneticChargeValue, physicalMagneticFluxValueAt,
    physicalMagneticReducedPlanckValue, physicalMagneticLightSpeedValue]

theorem local_branch_gauge_removal_does_not_supply_global_single_valued_removal :
    physicalMagneticLocalGaugeRemovalAt
          .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
            .gaussianSolenoidGauge .upperElectronBeam ∧
      physicalMagneticLocalGaugeRemovalAt
          .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
            .gaussianSolenoidGauge .lowerElectronBeam ∧
        ¬physicalMagneticGlobalSingleValuedGaugeRemovalAt
            .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
              .gaussianSolenoidGauge .splitBeamWindingCircuit
                .aharonovBohmShieldedSolenoidFlux ∧
          physicalMagneticGlobalSingleValuedGaugeRemovalAt
            .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
              .gaussianSolenoidGauge .splitBeamWindingCircuit
                .integerFluxQuantum := by
  simp [physicalMagneticLocalGaugeRemovalAt,
    physicalMagneticGlobalSingleValuedGaugeRemovalAt]

theorem berry_transported_box_is_exact_single_valued_and_not_adiabatically_required :
    physicalMagneticWavefunctionSingleValuedAt
          .berry1984ExactTranslatedBoxSingleValuedStates
            .berryTranslatedBoxEigenstate ∧
      ¬physicalMagneticWavefunctionSingleValuedAt
          .berry1984ExactTranslatedBoxSingleValuedStates
            .globallyMultivaluedBranchAnsatz ∧
        ¬physicalMagneticAdiabaticRequirementAt
            .berry1984ExactTranslatedBoxSingleValuedStates
              .berryTranslatedChargedBox ∧
          physicalMagneticAdiabaticRequirementAt
            .berry1984ExactTranslatedBoxSingleValuedStates
              .berryGenericAdiabaticEigenstateCycle ∧
            physicalMagneticPhaseAtLevel
                .berry1984ExactTranslatedBoxSingleValuedStates
                  .groundBoxEigenstate =
              physicalMagneticPhaseAtLevel
                .berry1984ExactTranslatedBoxSingleValuedStates
                  .excitedBoxEigenstate := by
  simp [physicalMagneticWavefunctionSingleValuedAt,
    physicalMagneticAdiabaticRequirementAt, physicalMagneticPhaseAtLevel]

theorem aharonov_bohm_experiment_and_ontology_remain_epistemically_open :
    physicalMagneticInterpretationPossibility.TentativeAt
          physicalMagneticInterpretationEstablishment
            .direct1959MagneticExperimentalConfirmation
              .aharonovBohm1959GaussianSplitBeamShieldingAndScattering ∧
      physicalMagneticInterpretationPossibility.TentativeAt
          physicalMagneticInterpretationEstablishment
            .uniquelyEstablishedLocalPotentialOntology
              .aharonovBohm1959GaussianSplitBeamShieldingAndScattering ∧
        physicalMagneticInterpretationPossibility.TentativeAt
          physicalMagneticInterpretationEstablishment
            .uniquelyEstablishedNonlocalFieldOntology
              .aharonovBohm1959GaussianSplitBeamShieldingAndScattering ∧
          physicalMagneticInterpretationPossibility.TentativeAt
            physicalMagneticInterpretationEstablishment
              .constructedSuperconductingGaugeObservable
                .aharonovBohm1959GaussianSplitBeamShieldingAndScattering ∧
            physicalMagneticInterpretiveAlternativeSelection.OpenAlternativePairAt
              .localElectromagneticPotentialOntology
                .nonlocalExcludedFieldOntology
                  .aharonovBohm1959GaussianSplitBeamShieldingAndScattering := by
  simp [PossibilityStatusContext.TentativeAt,
    AlternativeSelectionStatusContext.OpenAlternativePairAt,
    physicalMagneticInterpretationPossibility,
    physicalMagneticInterpretationEstablishment,
    physicalMagneticInterpretiveAlternativeSelection]

theorem magnetic_interference_distinguishes_split_beams_transported_boxes_gauge_topology_and_source_scope :
    physicalAharonovBohmSplitBeamModel.system ≠
        physicalBerryTransportedBoxModel.system ∧
      physicalAharonovBohmSplitBeamModel.state ≠
          physicalBerryTransportedBoxModel.state ∧
        physicalAharonovBohmSplitBeamModel.accessibleRegion ≠
            physicalBerryTransportedBoxModel.accessibleRegion ∧
          physicalAharonovBohmSplitBeamModel.fieldSupport ≠
              physicalBerryTransportedBoxModel.fieldSupport ∧
            physicalAharonovBohmSplitBeamModel.firstPath ≠
                physicalBerryTransportedBoxModel.firstPath ∧
              physicalAharonovBohmSplitBeamModel.secondPath ≠
                  physicalBerryTransportedBoxModel.secondPath ∧
                physicalAharonovBohmSplitBeamModel.closedCircuit ≠
                    physicalBerryTransportedBoxModel.closedCircuit ∧
                  physicalAharonovBohmSplitBeamModel.vectorPotential ≠
                      physicalBerryTransportedBoxModel.vectorPotential ∧
                    physicalAharonovBohmSplitBeamModel.magneticField ≠
                        physicalBerryTransportedBoxModel.magneticField ∧
                      physicalAharonovBohmSplitBeamModel.enclosedFlux ≠
                          physicalBerryTransportedBoxModel.enclosedFlux ∧
                        physicalAharonovBohmSplitBeamModel.relativePhase ≠
                            physicalBerryTransportedBoxModel.relativePhase ∧
                          physicalAharonovBohmSplitBeamModel.interferenceExperiment ≠
                              physicalBerryTransportedBoxModel.interferenceExperiment ∧
                            physicalMagneticUnitConventionAt
                                .aharonovBohm1959GaussianSplitBeamShieldingAndScattering ≠
                              physicalMagneticUnitConventionAt
                                .berry1984ExactTranslatedBoxSingleValuedStates ∧
                              physicalMagneticPhaseValueAt
                                  .aharonovBohmGaussianFluxPhase = 3 ∧
                                physicalMagneticPhaseValueAt
                                    .berryTransportedBoxFluxPhase = 6 ∧
                                  physicalMagneticWindingNumberAt
                                      .splitBeamWindingCircuit = 1 ∧
                                    physicalMagneticWindingNumberAt
                                        .transportedBoxOnceWindingCircuit = 1 ∧
                                      physicalMagneticWindingNumberAt
                                          .nonwindingCircuit = 0 ∧
                                        physicalMagneticExactScatteringReadoutAt
                                            .integerFluxQuantum = 0 ∧
                                          physicalMagneticExactScatteringReadoutAt
                                              .halfIntegerFluxQuantum = 1 ∧
                                            physicalMagneticSourceBridgeAt
                                                .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
                                                  .aharonovBohmGaussianChargeFluxOverPlanckAndLightSpeed ∧
                                              ¬physicalMagneticSourceBridgeAt
                                                  .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
                                                    .berryBoxTransportDoesNotRequireAdiabaticApproximation ∧
                                                physicalMagneticSourceBridgeAt
                                                    .berry1984ExactTranslatedBoxSingleValuedStates
                                                      .berryBoxTransportDoesNotRequireAdiabaticApproximation ∧
                                                  ¬physicalMagneticSourceBridgeAt
                                                      .berry1984ExactTranslatedBoxSingleValuedStates
                                                        .aharonovBohmExactFixedFluxFractionalBesselScattering ∧
                                                    physicalMagneticExteriorMultiplyConnectedAt
                                                        .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
                                                          .aharonovBohmMultiplyConnectedExterior ∧
                                                      physicalMagneticExteriorMultiplyConnectedAt
                                                          .berry1984ExactTranslatedBoxSingleValuedStates
                                                            .berryBoxTranslationExterior ∧
                                                        physicalMagneticLocalGaugeRemovalAt
                                                            .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
                                                              .gaussianSolenoidGauge
                                                                .upperElectronBeam ∧
                                                          ¬physicalMagneticGlobalSingleValuedGaugeRemovalAt
                                                              .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
                                                                .gaussianSolenoidGauge
                                                                  .splitBeamWindingCircuit
                                                                    .aharonovBohmShieldedSolenoidFlux ∧
                                                            physicalMagneticGlobalSingleValuedGaugeRemovalAt
                                                                .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
                                                                  .gaussianSolenoidGauge
                                                                    .splitBeamWindingCircuit
                                                                      .integerFluxQuantum ∧
                                                              physicalMagneticWavefunctionSingleValuedAt
                                                                  .berry1984ExactTranslatedBoxSingleValuedStates
                                                                    .berryTranslatedBoxEigenstate ∧
                                                                ¬physicalMagneticWavefunctionSingleValuedAt
                                                                    .berry1984ExactTranslatedBoxSingleValuedStates
                                                                      .globallyMultivaluedBranchAnsatz ∧
                                                                  ¬physicalMagneticAdiabaticRequirementAt
                                                                      .berry1984ExactTranslatedBoxSingleValuedStates
                                                                        .berryTranslatedChargedBox ∧
                                                                    physicalMagneticAdiabaticRequirementAt
                                                                        .berry1984ExactTranslatedBoxSingleValuedStates
                                                                          .berryGenericAdiabaticEigenstateCycle ∧
                                                                      physicalMagneticPhaseAtLevel
                                                                          .berry1984ExactTranslatedBoxSingleValuedStates
                                                                            .groundBoxEigenstate =
                                                                        physicalMagneticPhaseAtLevel
                                                                          .berry1984ExactTranslatedBoxSingleValuedStates
                                                                            .excitedBoxEigenstate ∧
                                                                        physicalMagneticScopeStatusAt
                                                                            .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
                                                                              .directContemporaryFluxMeasurement =
                                                                                .direct1959ExperimentProposedButNotReported ∧
                                                                          physicalMagneticScopeStatusAt
                                                                              .aharonovBohm1959GaussianSplitBeamShieldingAndScattering
                                                                                .inducedElectricTransient =
                                                                                  .inducedElectricContaminationBoundedNotAbsent ∧
                                                                            physicalMagneticScopeStatusAt
                                                                                .berry1984ExactTranslatedBoxSingleValuedStates
                                                                                  .adiabaticTransportRequirement =
                                                                                    .transportedBoxApproximationExplicitlyNotRequired ∧
                                                                              physicalMagneticInterpretationPossibility.TentativeAt
                                                                                  physicalMagneticInterpretationEstablishment
                                                                                    .direct1959MagneticExperimentalConfirmation
                                                                                      .aharonovBohm1959GaussianSplitBeamShieldingAndScattering ∧
                                                                                physicalMagneticInterpretiveAlternativeSelection.OpenAlternativePairAt
                                                                                    .localElectromagneticPotentialOntology
                                                                                      .nonlocalExcludedFieldOntology
                                                                                        .aharonovBohm1959GaussianSplitBeamShieldingAndScattering ∧
                                                                                  ¬physicalAharonovBohmSplitBeamContext.NonvacuousFieldFreeMagneticInterferenceAt
                                                                                      physicalAharonovBohmWithLeakedExteriorFieldModel ∧
                                                                                    ¬physicalAharonovBohmSplitBeamContext.NonvacuousFieldFreeMagneticInterferenceAt
                                                                                        physicalAharonovBohmWithoutWindingCircuitModel ∧
                                                                                      ¬physicalAharonovBohmSplitBeamContext.NonvacuousFieldFreeMagneticInterferenceAt
                                                                                          physicalAharonovBohmWithGloballyRemovedGaugeModel ∧
                                                                                        ¬physicalAharonovBohmSplitBeamContext.NonvacuousFieldFreeMagneticInterferenceAt
                                                                                            physicalAharonovBohmWithoutLightSpeedFactorModel ∧
                                                                                          ¬physicalAharonovBohmWithoutShieldingBridgeContext.NonvacuousFieldFreeMagneticInterferenceAt
                                                                                              physicalAharonovBohmWithoutShieldingBridgeModel ∧
                                                                                            ¬physicalAharonovBohmSplitBeamContext.NonvacuousFieldFreeMagneticInterferenceAt
                                                                                                physicalAharonovBohmWithoutRecombinationModel ∧
                                                                                              ¬physicalAharonovBohmSplitBeamContext.NonvacuousFieldFreeMagneticInterferenceAt
                                                                                                  physicalAharonovBohmWithoutFluxModel ∧
                                                                                                ¬physicalBerryTransportedBoxContext.NonvacuousFieldFreeMagneticInterferenceAt
                                                                                                    physicalBerryWithSplitBeamSubstitutionModel ∧
                                                                                                  ¬physicalBerryTransportedBoxContext.NonvacuousFieldFreeMagneticInterferenceAt
                                                                                                      physicalBerryWithoutOnceThreadedCircuitModel ∧
                                                                                                    ¬physicalBerryTransportedBoxContext.NonvacuousFieldFreeMagneticInterferenceAt
                                                                                                        physicalBerryWithMultivaluedStateModel ∧
                                                                                                      ¬physicalBerryTransportedBoxContext.NonvacuousFieldFreeMagneticInterferenceAt
                                                                                                          physicalBerryWithGaussianConventionSubstitutionModel ∧
                                                                                                        ¬physicalBerryWithSpuriousAdiabaticRequirementContext.NonvacuousFieldFreeMagneticInterferenceAt
                                                                                                            physicalBerryWithSpuriousAdiabaticRequirementModel ∧
                                                                                                          ¬physicalBerryWithoutNormalizedStateBridgeContext.NonvacuousFieldFreeMagneticInterferenceAt
                                                                                                              physicalBerryWithoutNormalizedStateBridgeModel ∧
                                                                                                            ¬physicalBerryWithLevelDependentPhaseContext.NonvacuousFieldFreeMagneticInterferenceAt
                                                                                                                physicalBerryWithLevelDependentPhaseModel ∧
                                                                                                              physicalAharonovBohmSplitBeamContext.EstablishedFieldFreeMagneticInterferenceAt
                                                                                                                  physicalAharonovBohmSplitBeamModel ∧
                                                                                                                physicalBerryTransportedBoxContext.EstablishedFieldFreeMagneticInterferenceAt
                                                                                                                  physicalBerryTransportedBoxModel := by
  have aharonovBohmNonvacuous :=
    physical_aharonov_bohm_split_beam_interference_is_nonvacuous
  have berryNonvacuous :=
    physical_berry_transported_box_interference_is_nonvacuous
  simp [NonvacuousFieldFreeMagneticInterferenceAt,
    EstablishedFieldFreeMagneticInterferenceAt, FieldFreeSetupDataAt,
    SelectedFieldFreeMagneticInterferenceSemanticsAt,
    GaugeInvariantClosedLoopPhaseAt, physicalAharonovBohmSplitBeamModel,
    physicalBerryTransportedBoxModel,
    physicalAharonovBohmWithLeakedExteriorFieldModel,
    physicalAharonovBohmWithoutWindingCircuitModel,
    physicalAharonovBohmWithGloballyRemovedGaugeModel,
    physicalAharonovBohmWithoutLightSpeedFactorModel,
    physicalAharonovBohmWithoutShieldingBridgeModel,
    physicalAharonovBohmWithoutRecombinationModel,
    physicalAharonovBohmWithoutFluxModel,
    physicalBerryWithSplitBeamSubstitutionModel,
    physicalBerryWithoutOnceThreadedCircuitModel,
    physicalBerryWithMultivaluedStateModel,
    physicalBerryWithGaussianConventionSubstitutionModel,
    physicalBerryWithSpuriousAdiabaticRequirementModel,
    physicalBerryWithoutNormalizedStateBridgeModel,
    physicalBerryWithLevelDependentPhaseModel,
    physicalMagneticSelectedModelAt,
    physicalAharonovBohmWithLeakedExteriorFieldContext,
    physicalAharonovBohmWithoutWindingCircuitContext,
    physicalAharonovBohmWithGloballyRemovedGaugeContext,
    physicalAharonovBohmWithoutLightSpeedFactorContext,
    physicalAharonovBohmWithoutShieldingBridgeContext,
    physicalAharonovBohmWithoutRecombinationContext,
    physicalAharonovBohmWithoutFluxContext,
    physicalBerryWithSplitBeamSubstitutionContext,
    physicalBerryWithoutOnceThreadedCircuitContext,
    physicalBerryWithMultivaluedStateContext,
    physicalBerryWithGaussianConventionSubstitutionContext,
    physicalBerryWithSpuriousAdiabaticRequirementContext,
    physicalBerryWithoutNormalizedStateBridgeContext,
    physicalBerryWithLevelDependentPhaseContext,
    physicalBerryTransportedBoxContext,
    physicalAharonovBohmSplitBeamContext, modelAt, calculationModelAt,
    physicalMagneticChargedSystemAt, physicalMagneticStateBelongsAt,
    physicalMagneticCoherentAlternativesAt, physicalMagneticPathLiesInRegionAt,
    physicalMagneticSupportExcludedAt, physicalMagneticFieldSupportedAt,
    physicalMagneticFieldVanishesAt, physicalMagneticAlternativesComposeAt,
    physicalMagneticCircuitEnclosesAt, physicalMagneticPotentialDefinedAt,
    physicalMagneticGaugeRelatedAt, physicalMagneticClosedLoopPhaseAt,
    physicalMagneticCirculationEqualsFluxAt, physicalMagneticPhaseRepresentsFluxAt,
    physicalMagneticRecombinationAt, physicalMagneticPhaseReadoutAt,
    physicalMagneticFluxReadoutAt, physicalMagneticSourceBridgeAt,
    physicalMagneticWithheldSourceBridgeAt,
    physicalMagneticUnitConventionAt, physicalMagneticPhaseValueAt,
    physicalMagneticWindingNumberAt,
    physicalMagneticExactScatteringReadoutAt,
    physicalMagneticExteriorMultiplyConnectedAt,
    physicalMagneticLocalGaugeRemovalAt,
    physicalMagneticGlobalSingleValuedGaugeRemovalAt,
    physicalMagneticWavefunctionSingleValuedAt,
    physicalMagneticAdiabaticRequirementAt,
    physicalMagneticPhaseAtLevel, physicalMagneticScopeStatusAt,
    PossibilityStatusContext.TentativeAt,
    AlternativeSelectionStatusContext.OpenAlternativePairAt,
    physicalMagneticInterpretationPossibility,
    physicalMagneticInterpretationEstablishment,
    physicalMagneticInterpretiveAlternativeSelection]
  constructor
  · intro potential related
    cases potential <;> simp at related ⊢
  · intro potential related
    cases potential <;> simp at related ⊢

end Countermodels

end FieldFreeMagneticInterferenceContext

end PhysicsLogic.Framework
