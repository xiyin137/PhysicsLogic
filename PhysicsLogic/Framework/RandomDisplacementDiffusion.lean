import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.NormNum

/-!
# Random Displacement and Diffusion

Einstein 1905, Smoluchowski 1906, and Linde-Linde-Mezhlumian 1993 derive
stochastic spreading from different paper-local models. Einstein uses a
symmetric transition law and a Taylor expansion; Smoluchowski uses collision
imbalance and persistent random flights; Linde-Linde-Mezhlumian use
random-phase scalar-field increments and a Langevin/Fokker-Planck
description. They nevertheless share one narrow inference.

A stochastic displacement description is valid in a declared regime, its
coarse steps are controlled, a paper-local condition excludes directional
bias, and the model's inter-step dependence is controlled for the calculation.
One paper-local calculation establishes linear mean-square growth and
root-time root-mean-square spreading. A logically separate paper-local
calculation establishes diffusive transport. The framework does not impose an
order between those calculations: Einstein derives the diffusion equation
before solving for the spread, Smoluchowski uses the spread in a later
gas-kinetic diffusion argument, and Linde-Linde-Mezhlumian present both the
step-counting spread and the comoving diffusion equation before adding the
logically distinct physical-volume branching term.

The abstract route does not impose a transition kernel, collision law,
Gaussian distribution, diffusion equation, drag law, or numerical factor.
The actual-displacement refinement below separately supplies normalized
probability laws, vector increments, and their integrated moments. It keeps
raw second moments distinct from centered variances and retains cross-step
moments unless independence and centering actually remove them.

The proof-free calculation model retains both the selected objects and the
paper-local predicates that give those objects their stochastic meaning.
Consequently, changing the validity domain, step controls, spread laws, or
transport relation changes the model rather than silently changing an
external interpretation of the same model.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe uDescription uSystem uStep uTime uRegime uTheory uWorld uDerivation

/--
Proof-free selected data constrained by one complete random-displacement
route. It contains no validity, stochastic-control, spread, or transport
proposition.
-/
structure ControlledRandomDisplacementConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (StepModel : Type uStep)
    (Time : Type uTime)
    (Regime : Type uRegime) where
  description : Description
  system : System
  stepModel : StepModel
  time : Time
  regime : Regime

/-!
The source-sensitive constraint retains the ordinary controlled-displacement
constraint together with one typed paper-local derivation and an independent
proposition saying whether that derivation obtains. It stores no stochastic
setup, spread, or transport proof.
-/
structure RandomDisplacementDiffusionDerivationConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (StepModel : Type uStep)
    (Time : Type uTime)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  displacementConstraint :
    ControlledRandomDisplacementConstraint
      Description System StepModel Time Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected spreading and transport phenomenon. Its type is distinct from
the controlled-step constraint so a declared diffusion output cannot explain
itself.
-/
structure DiffusiveSpreadingPhenomenon
    (Description : Type uDescription)
    (System : Type uSystem)
    (StepModel : Type uStep)
    (Time : Type uTime)
    (Regime : Type uRegime) where
  description : Description
  system : System
  stepModel : StepModel
  time : Time
  regime : Regime

/--
The stochastic calculation model is data-only. It selects a description,
physical system, coarse step model, observation time, and regime, together
with the exact proposition-valued relations used by the paper. It stores no
proof of setup control, spreading, transport, theory use, or representation.
-/
structure RandomDisplacementModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (StepModel : Type uStep)
    (Time : Type uTime)
    (Regime : Type uRegime) where
  description : Description
  system : System
  stepModel : StepModel
  time : Time
  regime : Regime
  validAt : Description → Regime → Prop
  coarseStepDescriptionControlled :
    Description → System → StepModel → Time → Regime → Prop
  directionalBiasControlled :
    System → StepModel → Regime → Prop
  interStepDependenceControlled :
    System → StepModel → Time → Regime → Prop
  meanSquareDisplacementLinear :
    System → StepModel → Time → Regime → Prop
  rmsDisplacementSquareRoot :
    System → StepModel → Time → Regime → Prop
  diffusiveTransport :
    Description → System → Regime → Prop

namespace RandomDisplacementModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {StepModel : Type uStep}
  {Time : Type uTime}
  {Regime : Type uRegime}

/--
The complete inhabited diffusion route, stated directly on all five selected
physical values and all seven retained relation families. Unlike the
implication-valued calculation contracts below, every setup condition and
every calculated output holds at the same selected model.
-/
def NonvacuousRandomDisplacementDiffusionAt
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) : Prop :=
  model.validAt model.description model.regime ∧
    model.coarseStepDescriptionControlled
      model.description model.system model.stepModel model.time model.regime ∧
    model.directionalBiasControlled
      model.system model.stepModel model.regime ∧
    model.interStepDependenceControlled
      model.system model.stepModel model.time model.regime ∧
    model.meanSquareDisplacementLinear
      model.system model.stepModel model.time model.regime ∧
    model.rmsDisplacementSquareRoot
      model.system model.stepModel model.time model.regime ∧
    model.diffusiveTransport
      model.description model.system model.regime

def selectedControlledRandomDisplacementConstraint
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) :
    ControlledRandomDisplacementConstraint
      Description System StepModel Time Regime where
  description := model.description
  system := model.system
  stepModel := model.stepModel
  time := model.time
  regime := model.regime

/-- The selected controlled-displacement constraint with one source route. -/
def selectedRandomDisplacementDiffusionDerivationConstraint
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    RandomDisplacementDiffusionDerivationConstraint
      Description System StepModel Time Regime Derivation where
  displacementConstraint :=
    model.selectedControlledRandomDisplacementConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedDiffusiveSpreadingPhenomenon
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) :
    DiffusiveSpreadingPhenomenon
      Description System StepModel Time Regime where
  description := model.description
  system := model.system
  stepModel := model.stepModel
  time := model.time
  regime := model.regime

/-- Direct selected diffusion outputs without setup or calculation contracts. -/
def SelectedDiffusiveSpreadingPhenomenonAt
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) : Prop :=
  model.meanSquareDisplacementLinear
      model.system model.stepModel model.time model.regime ∧
    model.rmsDisplacementSquareRoot
        model.system model.stepModel model.time model.regime ∧
      model.diffusiveTransport
        model.description model.system model.regime

end RandomDisplacementModel

/-- A paper-local theory role paired with the selected stochastic model. -/
structure RandomDisplacementTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (StepModel : Type uStep)
    (Time : Type uTime)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    RandomDisplacementModel Description System StepModel Time Regime

/--
A paper-local represented-world role kept distinct from the stochastic model
and the theory that describes it.
-/
structure RandomDisplacementWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (StepModel : Type uStep)
    (Time : Type uTime)
    (Regime : Type uRegime) where
  world : World
  model :
    RandomDisplacementModel Description System StepModel Time Regime

/--
The two spread laws are direct model conclusions. The diffusion claim has a
model-level controlled-displacement meaning and requires the separate
transport calculation before it holds in the theory or represented world.
-/
inductive RandomDisplacementClaim where
  | selectedRandomDisplacementData
  | linearMeanSquareGrowth
  | rootTimeRmsSpread
  | diffusiveTransport

/--
Paper-local interpretation of a controlled random-displacement model.

The shared framework does not determine which physical theory uses the model,
which displacement process it represents, or what its calculated claims mean
at theory and world level.
-/
structure RandomDisplacementInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (StepModel : Type uStep)
    (Time : Type uTime)
    (Regime : Type uRegime) where
  theoryUsesRandomDisplacementModel :
    Theory →
      RandomDisplacementModel
        Description System StepModel Time Regime → Prop
  randomDisplacementModelRepresentsWorld :
    RandomDisplacementModel
      Description System StepModel Time Regime →
        World → Prop
  theoryClaim :
    Theory →
      RandomDisplacementModel
        Description System StepModel Time Regime →
          RandomDisplacementClaim → Prop
  physicalClaim :
    World →
      RandomDisplacementModel
        Description System StepModel Time Regime →
          RandomDisplacementClaim → Prop

def randomDisplacementTheoryAt
    {Theory : Type uTheory}
    {Description : Type uDescription}
    {System : Type uSystem}
    {StepModel : Type uStep}
    {Time : Type uTime}
    {Regime : Type uRegime}
    (theory : Theory)
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) :
    RandomDisplacementTheory
      Theory Description System StepModel Time Regime :=
  ⟨theory, model⟩

def randomDisplacementWorldAt
    {World : Type uWorld}
    {Description : Type uDescription}
    {System : Type uSystem}
    {StepModel : Type uStep}
    {Time : Type uTime}
    {Regime : Type uRegime}
    (world : World)
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) :
    RandomDisplacementWorld
      World Description System StepModel Time Regime :=
  ⟨world, model⟩

structure RandomDisplacementDiffusionContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (StepModel : Type uStep)
    (Time : Type uTime)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedStepModel : StepModel
  selectedTime : Time
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  coarseStepDescriptionControlled :
    Description → System → StepModel → Time → Regime → Prop
  directionalBiasControlled :
    System → StepModel → Regime → Prop
  interStepDependenceControlled :
    System → StepModel → Time → Regime → Prop
  meanSquareDisplacementLinear :
    System → StepModel → Time → Regime → Prop
  rmsDisplacementSquareRoot :
    System → StepModel → Time → Regime → Prop
  diffusiveTransport :
    Description → System → Regime → Prop

namespace RandomDisplacementDiffusionContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {StepModel : Type uStep}
  {Time : Type uTime}
  {Regime : Type uRegime}
  (context :
    RandomDisplacementDiffusionContext
      Description System StepModel Time Regime)

def calculationModelAt
    (description : Description)
    (system : System)
    (stepModel : StepModel)
    (time : Time)
    (regime : Regime) :
    RandomDisplacementModel Description System StepModel Time Regime where
  description := description
  system := system
  stepModel := stepModel
  time := time
  regime := regime
  validAt := context.validity.validAt
  coarseStepDescriptionControlled :=
    context.coarseStepDescriptionControlled
  directionalBiasControlled := context.directionalBiasControlled
  interStepDependenceControlled := context.interStepDependenceControlled
  meanSquareDisplacementLinear := context.meanSquareDisplacementLinear
  rmsDisplacementSquareRoot := context.rmsDisplacementSquareRoot
  diffusiveTransport := context.diffusiveTransport

/--
The unique random-displacement model fixed by the context's five selected
physical values and seven paper-local relation families.
-/
def selectedModel :
    RandomDisplacementModel Description System StepModel Time Regime :=
  context.calculationModelAt
    context.selectedDescription context.selectedSystem context.selectedStepModel
      context.selectedTime context.selectedRegime

def SelectedRandomDisplacementSemanticsAt
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) : Prop :=
  model = context.selectedModel

/-- The claim-facing selected-data proposition is exact selected semantics. -/
def SelectedRandomDisplacementDataAt
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) : Prop :=
  context.SelectedRandomDisplacementSemanticsAt model

def RandomDisplacementSetupAt
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) : Prop :=
  context.SelectedRandomDisplacementDataAt model ∧
    model.validAt model.description model.regime ∧
      model.coarseStepDescriptionControlled
        model.description model.system model.stepModel
          model.time model.regime ∧
        model.directionalBiasControlled
          model.system model.stepModel model.regime ∧
          model.interStepDependenceControlled
            model.system model.stepModel model.time model.regime

/--
The paper-local probabilistic, geometric, or differential-equation
calculation. The stochastic setup is an input, not a replacement for it.
-/
def SpreadCalculationAt
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) : Prop :=
  context.RandomDisplacementSetupAt model →
    model.meanSquareDisplacementLinear
        model.system model.stepModel model.time model.regime ∧
      model.rmsDisplacementSquareRoot
        model.system model.stepModel model.time model.regime

/--
The paper-local calculation or physical inference establishing diffusive
transport. It is independent in the shared interface from the spread
calculation because the two benchmark papers derive the outputs in different
orders.
-/
def DiffusiveTransportCalculationAt
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) : Prop :=
  context.RandomDisplacementSetupAt model →
    model.diffusiveTransport
      model.description model.system model.regime

def RandomDisplacementDiffusionRouteApplicableAt
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) : Prop :=
  context.RandomDisplacementSetupAt model ∧
    context.SpreadCalculationAt model ∧
      context.DiffusiveTransportCalculationAt model

/-!
The structural projection is route-bounded. Satisfaction requires the exact
selected model, its controlled unbiased/dependence-qualified setup, both
paper-local calculations, and the selected regime. The projection says
nothing about objective chance, Gaussianity, microscopic mechanism, or
physical-volume branching.
-/
def toStructuralExplanationContext
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) :
    StructuralExplanationContext
      (RandomDisplacementModel Description System StepModel Time Regime)
      (ControlledRandomDisplacementConstraint
        Description System StepModel Time Regime)
      (DiffusiveSpreadingPhenomenon
        Description System StepModel Time Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedControlledRandomDisplacementConstraint ∧
        regime = model.regime ∧
          context.RandomDisplacementDiffusionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedDiffusiveSpreadingPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedDiffusiveSpreadingPhenomenonAt

/-- The complete selected route structurally explains its diffusion outputs. -/
def RouteStructuralRandomDisplacementExplanationAt
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedDiffusiveSpreadingPhenomenon model.regime

/-!
Source-sensitive structural semantics. The selected model, ordinary
controlled-displacement constraint, complete diffusion route, and phenomenon
agree with the neutral projection. Constraint satisfaction additionally
requires one independently realized paper-local derivation, so common linear
variance, root-time spread, and diffusive transport do not identify a
transition-law expansion, persistent collision flight, or stochastic-field
Langevin/Fokker-Planck route.
-/
def toSourceSensitiveStructuralExplanationContext
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (RandomDisplacementModel Description System StepModel Time Regime)
      (RandomDisplacementDiffusionDerivationConstraint
        Description System StepModel Time Regime Derivation)
      (DiffusiveSpreadingPhenomenon
        Description System StepModel Time Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedRandomDisplacementDiffusionDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.RandomDisplacementDiffusionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedDiffusiveSpreadingPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedDiffusiveSpreadingPhenomenonAt

/-- A source-sensitive explanation of the selected diffusion phenomenon. -/
def RouteSourceStructuralRandomDisplacementExplanationAt
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains model
    model.selectedDiffusiveSpreadingPhenomenon model.regime

def EstablishedRandomDisplacementDiffusionAt
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) : Prop :=
  context.SelectedRandomDisplacementSemanticsAt model ∧
    model.NonvacuousRandomDisplacementDiffusionAt

/-- The exact technical meaning of each shared claim at the selected model. -/
def ClaimHoldsAt
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) :
    RandomDisplacementClaim → Prop
  | .selectedRandomDisplacementData =>
      context.SelectedRandomDisplacementDataAt model
  | .linearMeanSquareGrowth =>
      model.meanSquareDisplacementLinear
        model.system model.stepModel model.time model.regime
  | .rootTimeRmsSpread =>
      model.rmsDisplacementSquareRoot
        model.system model.stepModel model.time model.regime
  | .diffusiveTransport =>
      model.diffusiveTransport
        model.description model.system model.regime

/--
Interpret the controlled stochastic model and its calculated spread laws
without identifying model consequence, theory consequence, and truth of the
represented physical diffusion process.
-/
def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RandomDisplacementInterpretation
        Theory World Description System StepModel Time Regime) :
    TheoryModelContext
      (RandomDisplacementWorld
        World Description System StepModel Time Regime)
      (RandomDisplacementTheory
        Theory Description System StepModel Time Regime)
      (RandomDisplacementModel
        Description System StepModel Time Regime)
      RandomDisplacementClaim
      Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.RandomDisplacementSetupAt model ∧
        interpretation.theoryUsesRandomDisplacementModel
          theory.theory model
  represents model world _ :=
    model = world.model ∧
      context.RandomDisplacementSetupAt model ∧
        interpretation.randomDisplacementModelRepresentsWorld
          model world.world
  modelEntails model claim _ :=
    context.ClaimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesRandomDisplacementModel
        theory.theory theory.model ∧
      interpretation.theoryClaim
        theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.randomDisplacementModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim
        world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RandomDisplacementInterpretation
        Theory World Description System StepModel Time Regime)
    (theory : Theory)
    (world : World)
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model
      (randomDisplacementTheoryAt theory model)
      ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model
        (randomDisplacementWorldAt world model)
        ())

def TheoryModelGroundedRandomDisplacementDiffusionAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RandomDisplacementInterpretation
        Theory World Description System StepModel Time Regime)
    (theory : Theory)
    (world : World)
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime) : Prop :=
  context.EstablishedRandomDisplacementDiffusionAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

theorem setup_spread_and_transport_calculations_make_route_applicable
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (setup : context.RandomDisplacementSetupAt model)
    (calculation : context.SpreadCalculationAt model)
    (transportCalculation :
      context.DiffusiveTransportCalculationAt model) :
    context.RandomDisplacementDiffusionRouteApplicableAt model :=
  ⟨setup, calculation, transportCalculation⟩

/-- The applicable route directly establishes all three diffusion outputs. -/
theorem applicable_route_establishes_diffusive_spreading_phenomenon
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (applicable :
      context.RandomDisplacementDiffusionRouteApplicableAt model) :
    model.SelectedDiffusiveSpreadingPhenomenonAt := by
  rcases applicable with ⟨setup, spreadCalculation, transportCalculation⟩
  have spread := spreadCalculation setup
  exact ⟨spread.1, spread.2, transportCalculation setup⟩

/--
The exact controlled-step route is a satisfied structural constraint that
necessitates the selected spreading and transport phenomenon.
-/
theorem applicable_route_realizes_structural_random_displacement_explanation
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (applicable :
      context.RandomDisplacementDiffusionRouteApplicableAt model) :
    context.RouteStructuralRandomDisplacementExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedControlledRandomDisplacementConstraint
        model.selectedDiffusiveSpreadingPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context.applicable_route_establishes_diffusive_spreading_phenomenon
          candidateRoute⟩

/-!
A realized paper-local derivation and the complete applicable route yield the
source-sensitive structural explanation directly, without consuming an
established shared diffusion endpoint or the ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_random_displacement_explanation
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.RandomDisplacementDiffusionRouteApplicableAt model) :
    context.RouteSourceStructuralRandomDisplacementExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedRandomDisplacementDiffusionDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedDiffusiveSpreadingPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, _source, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context.applicable_route_establishes_diffusive_spreading_phenomenon
          candidateRoute⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_random_displacement_explanation_exposes_derivation
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralRandomDisplacementExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary controlled-
step random-displacement explanation.
-/
theorem
    source_structural_random_displacement_explanation_entails_ordinary_explanation
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralRandomDisplacementExplanationAt
        model sourceDerivation derivationObtains) :
    context.RouteStructuralRandomDisplacementExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context.applicable_route_realizes_structural_random_displacement_explanation
      satisfied.2.2.2.2

/-- Structural explanation entails the exact selected diffusion outputs. -/
theorem structural_random_displacement_explanation_entails_phenomenon
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (explanation :
      context.RouteStructuralRandomDisplacementExplanationAt model) :
    model.SelectedDiffusiveSpreadingPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedDiffusiveSpreadingPhenomenon model.regime explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_random_displacement_diffusion
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (applicable :
      context.RandomDisplacementDiffusionRouteApplicableAt model) :
    context.EstablishedRandomDisplacementDiffusionAt model := by
  rcases applicable with ⟨setup, calculation, transportCalculation⟩
  have spread := calculation setup
  exact
    ⟨setup.1,
      setup.2.1, setup.2.2.1, setup.2.2.2.1, setup.2.2.2.2,
      spread.1, spread.2, transportCalculation setup⟩

/--
The established endpoint is exactly selected, inhabited stochastic semantics.
It stores neither implication-valued calculation nor paper-local route order.
-/
theorem established_diffusion_iff_selected_nonvacuous_semantics
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime} :
    context.EstablishedRandomDisplacementDiffusionAt model ↔
      context.SelectedRandomDisplacementSemanticsAt model ∧
        model.NonvacuousRandomDisplacementDiffusionAt :=
  Iff.rfl

/--
An established diffusion result exposes one inhabited controlled-step route
with both spread laws and diffusive transport. This adds no transition law,
collision model, probability distribution, diffusion coefficient, or field
equation beyond the relations retained by the shared model.
-/
theorem established_diffusion_exhibits_nonvacuous_random_displacement_route
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (established :
      context.EstablishedRandomDisplacementDiffusionAt model) :
    model.NonvacuousRandomDisplacementDiffusionAt :=
  established.2

theorem established_diffusion_exposes_selected_semantics
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (established :
      context.EstablishedRandomDisplacementDiffusionAt model) :
    context.SelectedRandomDisplacementSemanticsAt model :=
  established.1

theorem established_diffusion_realizes_every_shared_claim
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (established :
      context.EstablishedRandomDisplacementDiffusionAt model) :
    ∀ claim,
      context.ClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedRandomDisplacementData => exact established.1
  | linearMeanSquareGrowth => exact established.2.2.2.2.2.1
  | rootTimeRmsSpread => exact established.2.2.2.2.2.2.1
  | diffusiveTransport => exact established.2.2.2.2.2.2.2

/--
Ground one exactly selected and physically admissible stochastic-displacement
setup through explicit theory-use, world-representation, and conditional
claim-transfer bridges. No spread calculation, transport calculation, route,
or established diffusion result is consumed.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RandomDisplacementInterpretation
        Theory World Description System StepModel Time Regime)
    (theory : Theory)
    (world : World)
    (model :
      RandomDisplacementModel
        Description System StepModel Time Regime)
    (setup : context.RandomDisplacementSetupAt model)
    (theoryUses :
      interpretation.theoryUsesRandomDisplacementModel theory model)
    (represents :
      interpretation.randomDisplacementModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion⟩
  · constructor
    · exact ⟨rfl, setup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion⟩

/-- Every valid grounding exposes the exact inhabited pre-output setup. -/
theorem grounding_exposes_random_displacement_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      RandomDisplacementInterpretation
        Theory World Description System StepModel Time Regime}
    {theory : Theory}
    {world : World}
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.RandomDisplacementSetupAt model :=
  grounding.1.1.2.1

theorem established_diffusion_and_grounding_establish_theory_model_grounded_diffusion
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RandomDisplacementInterpretation
        Theory World Description System StepModel Time Regime)
    {theory : Theory}
    {world : World}
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (established :
      context.EstablishedRandomDisplacementDiffusionAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedRandomDisplacementDiffusionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem established_route_exposes_complete_setup
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (established :
      context.EstablishedRandomDisplacementDiffusionAt model) :
    context.RandomDisplacementSetupAt model :=
  ⟨established.1,
    established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2.1⟩

theorem established_route_exposes_selected_random_displacement_data
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (established :
      context.EstablishedRandomDisplacementDiffusionAt model) :
    context.SelectedRandomDisplacementDataAt model :=
  established.1

theorem established_route_exposes_stochastic_controls
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (established :
      context.EstablishedRandomDisplacementDiffusionAt model) :
    model.directionalBiasControlled
        model.system model.stepModel model.regime ∧
      model.interStepDependenceControlled
        model.system model.stepModel model.time model.regime :=
  ⟨established.2.2.2.1, established.2.2.2.2.1⟩

theorem established_route_exposes_validity_and_step_control
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (established :
      context.EstablishedRandomDisplacementDiffusionAt model) :
    model.validAt model.description model.regime ∧
      model.coarseStepDescriptionControlled
        model.description model.system model.stepModel
          model.time model.regime :=
  ⟨established.2.1, established.2.2.1⟩

theorem established_route_exposes_spread_calculation
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (established :
      context.EstablishedRandomDisplacementDiffusionAt model) :
    context.SpreadCalculationAt model := by
  intro _setup
  exact
    ⟨established.2.2.2.2.2.1,
      established.2.2.2.2.2.2.1⟩

theorem established_route_exposes_diffusive_transport_calculation
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (established :
      context.EstablishedRandomDisplacementDiffusionAt model) :
    context.DiffusiveTransportCalculationAt model := by
  intro _setup
  exact established.2.2.2.2.2.2.2

theorem established_route_exposes_spread_and_diffusion
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (established :
      context.EstablishedRandomDisplacementDiffusionAt model) :
    model.meanSquareDisplacementLinear
        model.system model.stepModel model.time model.regime ∧
      model.rmsDisplacementSquareRoot
        model.system model.stepModel model.time model.regime ∧
      model.diffusiveTransport
        model.description model.system model.regime :=
  ⟨established.2.2.2.2.2.1,
    established.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2⟩

theorem established_route_exposes_complete_route
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (established :
      context.EstablishedRandomDisplacementDiffusionAt model) :
    context.RandomDisplacementDiffusionRouteApplicableAt model :=
  ⟨context.established_route_exposes_complete_setup established,
    context.established_route_exposes_spread_calculation established,
    context.established_route_exposes_diffusive_transport_calculation
      established⟩

theorem grounded_diffusion_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      RandomDisplacementInterpretation
        Theory World Description System StepModel Time Regime}
    {theory : Theory}
    {world : World}
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (grounded :
      context.TheoryModelGroundedRandomDisplacementDiffusionAt
        interpretation theory world model) :
    context.RandomDisplacementDiffusionRouteApplicableAt model :=
  context.established_route_exposes_complete_route grounded.1

theorem grounded_diffusion_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      RandomDisplacementInterpretation
        Theory World Description System StepModel Time Regime}
    {theory : Theory}
    {world : World}
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (grounded :
      context.TheoryModelGroundedRandomDisplacementDiffusionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_diffusion_transfers_all_selected_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      RandomDisplacementInterpretation
        Theory World Description System StepModel Time Regime}
    {theory : Theory}
    {world : World}
    {model :
      RandomDisplacementModel
        Description System StepModel Time Regime}
    (grounded :
      context.TheoryModelGroundedRandomDisplacementDiffusionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (randomDisplacementTheoryAt theory model)
          claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (randomDisplacementWorldAt world model)
          claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    context.established_diffusion_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model
        (randomDisplacementTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model
        (randomDisplacementWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

end RandomDisplacementDiffusionContext

namespace StochasticDisplacement

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory

universe uSample

abbrev Vector (dimension : Nat) := Fin dimension -> Real

def squaredLength {dimension : Nat} (displacement : Vector dimension) : Real :=
  ∑ axis, displacement axis ^ 2

def dotProduct {dimension : Nat} (first second : Vector dimension) : Real :=
  ∑ axis, first axis * second axis

/-- A displacement observable and its underlying law at one observation
time do not specify a joint trajectory law. -/
structure Observation (Sample : Type uSample) [MeasurableSpace Sample] (dimension : Nat) where
  law : Measure Sample
  displacement : Sample -> Vector dimension

namespace Observation

variable {Sample : Type uSample} [MeasurableSpace Sample] {dimension : Nat}

def meanSquare (observation : Observation Sample dimension) : Real :=
  ∫ sample, squaredLength (observation.displacement sample) ∂observation.law

def rms (observation : Observation Sample dimension) : Real :=
  Real.sqrt observation.meanSquare

def meanVector (observation : Observation Sample dimension) : Vector dimension :=
  fun axis => ∫ sample, observation.displacement sample axis ∂observation.law

def centeredMeanSquare (observation : Observation Sample dimension) : Real :=
  ∫ sample, squaredLength (observation.displacement sample - observation.meanVector) ∂observation.law

def PhysicalAt (observation : Observation Sample dimension) : Prop :=
  IsProbabilityMeasure observation.law /\
    ∀ axis : Fin dimension, MemLp (fun sample => observation.displacement sample axis) 2 observation.law

/-- Positive mean-square displacement from the reference point, not positive
central variance and not a claim of ontic randomness. -/
def NonvacuousSpreadingAt (observation : Observation Sample dimension) : Prop :=
  observation.PhysicalAt /\ 0 < observation.meanSquare

def PositiveDispersionAt (observation : Observation Sample dimension) : Prop :=
  observation.PhysicalAt /\ 0 < observation.centeredMeanSquare

theorem zero_mean_identifies_raw_and_centered_second_moments
    (observation : Observation Sample dimension) (centered : observation.meanVector = 0) :
    observation.centeredMeanSquare = observation.meanSquare := by
  simp only [centeredMeanSquare, centered, sub_zero, meanSquare]

theorem mean_square_nonnegative (observation : Observation Sample dimension) :
    0 <= observation.meanSquare :=
  integral_nonneg fun sample => Finset.sum_nonneg fun axis _ =>
    sq_nonneg (observation.displacement sample axis)

theorem rms_squared_is_mean_square (observation : Observation Sample dimension) :
    observation.rms ^ 2 = observation.meanSquare :=
  Real.sq_sqrt observation.mean_square_nonnegative

theorem physical_positive_moment_realizes_nonvacuous_spreading
    (observation : Observation Sample dimension) (physical : observation.PhysicalAt)
    (positive : 0 < observation.meanSquare) : observation.NonvacuousSpreadingAt :=
  ⟨physical, positive⟩

end Observation

/-- The law and increments are data. Probability normalization,
integrability, independence, and angular averaging are separate conditions. -/
structure Process (Sample : Type uSample) [MeasurableSpace Sample] (dimension : Nat) where
  law : Measure Sample
  increment : Nat -> Sample -> Vector dimension

variable {Sample : Type uSample} [MeasurableSpace Sample] {dimension : Nat}

def prefixDisplacement (process : Process Sample dimension) (count : Nat)
    (sample : Sample) : Vector dimension :=
  fun axis => ∑ step ∈ Finset.range count, process.increment step sample axis

def observationAt (process : Process Sample dimension) (count : Nat) : Observation Sample dimension where
  law := process.law
  displacement := prefixDisplacement process count

def meanSquareDisplacement (process : Process Sample dimension) (count : Nat) : Real :=
  ∫ sample, squaredLength (prefixDisplacement process count sample) ∂process.law

def rmsDisplacement (process : Process Sample dimension) (count : Nat) : Real :=
  Real.sqrt (meanSquareDisplacement process count)

theorem observed_prefix_retains_actual_moments (process : Process Sample dimension) (count : Nat) :
    (observationAt process count).meanSquare = meanSquareDisplacement process count /\
      (observationAt process count).rms = rmsDisplacement process count := ⟨rfl, rfl⟩

def stepCrossMoment (process : Process Sample dimension) (first second : Nat) : Real :=
  ∫ sample, dotProduct (process.increment first sample) (process.increment second sample) ∂process.law

def SquareIntegrableStepsAt (process : Process Sample dimension) (count : Nat) : Prop :=
  ∀ step ∈ Finset.range count, ∀ axis : Fin dimension,
    MemLp (fun sample => process.increment step sample axis) 2 process.law

def ProbabilityMomentDataAt (process : Process Sample dimension) (count : Nat) : Prop :=
  IsProbabilityMeasure process.law /\ SquareIntegrableStepsAt process count

def CenteredStepsAt (process : Process Sample dimension) (count : Nat) : Prop :=
  ∀ step ∈ Finset.range count, ∀ axis : Fin dimension,
    (∫ sample, process.increment step sample axis ∂process.law) = 0

def PairwiseIndependentStepsAt (process : Process Sample dimension) (count : Nat) : Prop :=
  ∀ first ∈ Finset.range count, ∀ second ∈ Finset.range count, first ≠ second ->
    IndepFun (process.increment first) (process.increment second) process.law

def NonvacuousMomentSpreadingAt (process : Process Sample dimension) (count : Nat) : Prop :=
  ProbabilityMomentDataAt process count /\ 0 < count /\ 0 < meanSquareDisplacement process count

theorem probability_moment_data_gives_physical_prefix_observation
    (process : Process Sample dimension) (count : Nat) (physical : ProbabilityMomentDataAt process count) :
    (observationAt process count).PhysicalAt := by
  refine ⟨physical.1, ?_⟩
  intro axis
  exact memLp_finset_sum _ (fun step stepMem => physical.2 step stepMem axis)

theorem nonvacuous_process_spread_retains_actual_observation
    (process : Process Sample dimension) (count : Nat) (spread : NonvacuousMomentSpreadingAt process count) :
    (observationAt process count).NonvacuousSpreadingAt :=
  ⟨probability_moment_data_gives_physical_prefix_observation process count spread.1, spread.2.2⟩

theorem squared_length_nonnegative (displacement : Vector dimension) :
    0 <= squaredLength displacement :=
  Finset.sum_nonneg fun axis _ => sq_nonneg (displacement axis)

theorem mean_square_displacement_nonnegative (process : Process Sample dimension) (count : Nat) :
    0 <= meanSquareDisplacement process count :=
  integral_nonneg fun sample => squared_length_nonnegative (prefixDisplacement process count sample)

theorem rms_squared_is_actual_mean_square (process : Process Sample dimension) (count : Nat) :
    rmsDisplacement process count ^ 2 = meanSquareDisplacement process count :=
  Real.sq_sqrt (mean_square_displacement_nonnegative process count)

theorem squared_prefix_is_sum_of_pair_products (process : Process Sample dimension)
    (count : Nat) (sample : Sample) :
    squaredLength (prefixDisplacement process count sample) =
      ∑ first ∈ Finset.range count, ∑ second ∈ Finset.range count,
        dotProduct (process.increment first sample) (process.increment second sample) := by
  simp only [squaredLength, prefixDisplacement, dotProduct, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro first _firstMem
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem step_pair_product_is_integrable (process : Process Sample dimension) (count : Nat)
    (moments : SquareIntegrableStepsAt process count)
    (first second : Nat) (firstMem : first ∈ Finset.range count) (secondMem : second ∈ Finset.range count) :
    Integrable (fun sample =>
      dotProduct (process.increment first sample) (process.increment second sample)) process.law := by
  apply integrable_finset_sum
  intro axis _axisMem
  exact (moments first firstMem axis).integrable_mul (moments second secondMem axis)

/-- This is a raw second-moment identity. It does not assume that the
increments have zero means or that independent collisions erase persistence. -/
theorem mean_square_is_sum_of_actual_cross_moments (process : Process Sample dimension)
    (count : Nat) (moments : SquareIntegrableStepsAt process count) :
    meanSquareDisplacement process count =
      ∑ first ∈ Finset.range count, ∑ second ∈ Finset.range count,
        stepCrossMoment process first second := by
  unfold meanSquareDisplacement
  simp_rw [squared_prefix_is_sum_of_pair_products]
  rw [integral_finset_sum _ (fun first firstMem =>
    integrable_finset_sum _ (fun second secondMem =>
      step_pair_product_is_integrable process count moments first second firstMem secondMem))]
  apply Finset.sum_congr rfl
  intro first firstMem
  exact integral_finset_sum _ (fun second secondMem =>
    step_pair_product_is_integrable process count moments first second firstMem secondMem)

theorem cross_moment_is_symmetric (process : Process Sample dimension) (first second : Nat) :
    stepCrossMoment process first second = stepCrossMoment process second first := by
  unfold stepCrossMoment dotProduct
  simp only [mul_comm]

theorem square_integrable_steps_restrict_to_prefix (process : Process Sample dimension)
    (count larger : Nat) (prefixBound : count <= larger)
    (moments : SquareIntegrableStepsAt process larger) : SquareIntegrableStepsAt process count := by
  intro step stepMem axis
  exact moments step (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp stepMem) prefixBound)) axis

theorem mean_square_successor_retains_cross_moments (process : Process Sample dimension)
    (count : Nat) (moments : SquareIntegrableStepsAt process (count + 1)) :
    meanSquareDisplacement process (count + 1) = meanSquareDisplacement process count +
      stepCrossMoment process count count +
        2 * ∑ step ∈ Finset.range count, stepCrossMoment process step count := by
  rw [mean_square_is_sum_of_actual_cross_moments process (count + 1) moments,
    mean_square_is_sum_of_actual_cross_moments process count
      (square_integrable_steps_restrict_to_prefix process count (count + 1) (by omega) moments)]
  rw [Finset.sum_range_succ]
  simp_rw [Finset.sum_range_succ]
  rw [Finset.sum_add_distrib]
  have symmetric : (∑ step ∈ Finset.range count, stepCrossMoment process count step) =
      ∑ step ∈ Finset.range count, stepCrossMoment process step count := by
    apply Finset.sum_congr rfl
    intro step _stepMem
    exact cross_moment_is_symmetric process count step
  rw [symmetric]
  ring

theorem uncorrelated_steps_give_additive_mean_square (process : Process Sample dimension)
    (count : Nat) (moments : SquareIntegrableStepsAt process count)
    (uncorrelated : ∀ first ∈ Finset.range count, ∀ second ∈ Finset.range count,
      first ≠ second -> stepCrossMoment process first second = 0) :
    meanSquareDisplacement process count =
      ∑ step ∈ Finset.range count, stepCrossMoment process step step := by
  rw [mean_square_is_sum_of_actual_cross_moments process count moments]
  apply Finset.sum_congr rfl
  intro first firstMem
  apply Finset.sum_eq_single first
  · intro second secondMem different
    exact uncorrelated first firstMem second secondMem (Ne.symm different)
  · exact fun missing => (missing firstMem).elim

theorem common_uncorrelated_step_moment_gives_linear_spread (process : Process Sample dimension)
    (count : Nat) (moments : SquareIntegrableStepsAt process count) (stepMoment : Real)
    (sameMoment : ∀ step ∈ Finset.range count, stepCrossMoment process step step = stepMoment)
    (uncorrelated : ∀ first ∈ Finset.range count, ∀ second ∈ Finset.range count,
      first ≠ second -> stepCrossMoment process first second = 0) :
    meanSquareDisplacement process count = (count : Real) * stepMoment := by
  rw [uncorrelated_steps_give_additive_mean_square process count moments uncorrelated]
  simp only [Finset.sum_congr rfl sameMoment, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem independent_centered_steps_have_zero_cross_moment (process : Process Sample dimension)
    (count : Nat) (physical : ProbabilityMomentDataAt process count)
    (centered : CenteredStepsAt process count)
    (independent : PairwiseIndependentStepsAt process count)
    (first second : Nat) (firstMem : first ∈ Finset.range count) (secondMem : second ∈ Finset.range count)
    (different : first ≠ second) : stepCrossMoment process first second = 0 := by
  letI := physical.1
  unfold stepCrossMoment dotProduct
  rw [integral_finset_sum (f := fun axis sample =>
    process.increment first sample axis * process.increment second sample axis) Finset.univ (fun axis _ =>
    (physical.2 first firstMem axis).integrable_mul (physical.2 second secondMem axis))]
  apply Finset.sum_eq_zero
  intro axis _axisMem
  have coordinateIndependent := (independent first firstMem second secondMem different).comp
    (measurable_pi_apply axis) (measurable_pi_apply axis)
  simpa only [Function.comp_apply, centered first firstMem axis, zero_mul] using
    coordinateIndependent.integral_fun_mul_eq_mul_integral
    (physical.2 first firstMem axis).aestronglyMeasurable
    (physical.2 second secondMem axis).aestronglyMeasurable

theorem independent_centered_steps_give_linear_mean_square (process : Process Sample dimension)
    (count : Nat) (physical : ProbabilityMomentDataAt process count)
    (centered : CenteredStepsAt process count)
    (independent : PairwiseIndependentStepsAt process count) (stepMoment : Real)
    (sameMoment : ∀ step ∈ Finset.range count, stepCrossMoment process step step = stepMoment) :
    meanSquareDisplacement process count = (count : Real) * stepMoment :=
  common_uncorrelated_step_moment_gives_linear_spread process count physical.2 stepMoment sameMoment
    (fun first firstMem second secondMem different =>
      independent_centered_steps_have_zero_cross_moment process count physical centered independent
        first second firstMem secondMem different)

theorem positive_independent_step_moments_realize_nonvacuous_spreading (process : Process Sample dimension)
    (count : Nat) (physical : ProbabilityMomentDataAt process count) (nonempty : 0 < count)
    (centered : CenteredStepsAt process count)
    (independent : PairwiseIndependentStepsAt process count) (stepMoment : Real) (positive : 0 < stepMoment)
    (sameMoment : ∀ step ∈ Finset.range count, stepCrossMoment process step step = stepMoment) :
    NonvacuousMomentSpreadingAt process count := by
  refine ⟨physical, nonempty, ?_⟩
  rw [independent_centered_steps_give_linear_mean_square process count physical centered independent stepMoment sameMoment]
  exact mul_pos (Nat.cast_pos.mpr nonempty) positive

theorem nonnegative_cross_moments_and_one_positive_step_give_positive_spread
    (process : Process Sample dimension) (count : Nat) (moments : SquareIntegrableStepsAt process count)
    (nonempty : 0 < count)
    (nonnegative : ∀ first ∈ Finset.range count, ∀ second ∈ Finset.range count,
      0 <= stepCrossMoment process first second)
    (positive : 0 < stepCrossMoment process 0 0) :
    0 < meanSquareDisplacement process count := by
  have zeroMem : 0 ∈ Finset.range count := Finset.mem_range.mpr nonempty
  rw [mean_square_is_sum_of_actual_cross_moments process count moments]
  apply Finset.sum_pos' (fun first firstMem =>
    Finset.sum_nonneg (fun second secondMem => nonnegative first firstMem second secondMem))
  exact ⟨0, zeroMem, Finset.sum_pos' (nonnegative 0 zeroMem) ⟨0, zeroMem, positive⟩⟩

end

end StochasticDisplacement

namespace RandomDisplacementDiffusionContext

namespace Countermodels

inductive TestRegime where
  | selected
  | outside
deriving DecidableEq

def dependenceControlledButBiased :
    RandomDisplacementDiffusionContext
      Unit Unit Unit Unit TestRegime where
  selectedDescription := ()
  selectedSystem := ()
  selectedStepModel := ()
  selectedTime := ()
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  coarseStepDescriptionControlled := fun _ _ _ _ _ => True
  directionalBiasControlled := fun _ _ _ => False
  interStepDependenceControlled := fun _ _ _ _ => True
  meanSquareDisplacementLinear := fun _ _ _ _ => True
  rmsDisplacementSquareRoot := fun _ _ _ _ => True
  diffusiveTransport := fun _ _ _ => True

def dependenceControlledButBiasedModel :=
  dependenceControlledButBiased.selectedModel

theorem dependence_control_does_not_supply_directional_bias_control :
    dependenceControlledButBiasedModel.interStepDependenceControlled
        () () () .selected ∧
      ¬dependenceControlledButBiased.RandomDisplacementSetupAt
        dependenceControlledButBiasedModel := by
  exact ⟨trivial, fun setup => setup.2.2.2.1⟩

/--
All terminal diffusion outputs may obtain while missing directional-bias
control blocks both the complete route and structural explanation.
-/
theorem
    diffusion_outputs_without_bias_control_do_not_realize_structural_explanation :
    (dependenceControlledButBiased.toStructuralExplanationContext
      dependenceControlledButBiasedModel).phenomenonObtains
        dependenceControlledButBiasedModel
          (dependenceControlledButBiasedModel
            |>.selectedDiffusiveSpreadingPhenomenon)
        dependenceControlledButBiasedModel.regime ∧
      ¬(dependenceControlledButBiased
        |>.RandomDisplacementDiffusionRouteApplicableAt
          dependenceControlledButBiasedModel) ∧
        ¬(dependenceControlledButBiased
          |>.RouteStructuralRandomDisplacementExplanationAt
            dependenceControlledButBiasedModel) := by
  have phenomenon :
      (dependenceControlledButBiased.toStructuralExplanationContext
        dependenceControlledButBiasedModel).phenomenonObtains
          dependenceControlledButBiasedModel
            (dependenceControlledButBiasedModel
              |>.selectedDiffusiveSpreadingPhenomenon)
          dependenceControlledButBiasedModel.regime :=
    ⟨rfl, rfl, rfl, trivial, trivial, trivial⟩
  have noRoute :
      ¬(dependenceControlledButBiased
        |>.RandomDisplacementDiffusionRouteApplicableAt
          dependenceControlledButBiasedModel) := by
    intro route
    exact route.1.2.2.2.1
  have noExplanation :
      ¬(dependenceControlledButBiased
        |>.RouteStructuralRandomDisplacementExplanationAt
          dependenceControlledButBiasedModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact ⟨phenomenon, noRoute, noExplanation⟩

def controlledWithoutSpreadCalculation :
    RandomDisplacementDiffusionContext
      Unit Unit Unit Unit TestRegime where
  selectedDescription := ()
  selectedSystem := ()
  selectedStepModel := ()
  selectedTime := ()
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  coarseStepDescriptionControlled := fun _ _ _ _ _ => True
  directionalBiasControlled := fun _ _ _ => True
  interStepDependenceControlled := fun _ _ _ _ => True
  meanSquareDisplacementLinear := fun _ _ _ _ => False
  rmsDisplacementSquareRoot := fun _ _ _ _ => False
  diffusiveTransport := fun _ _ _ => False

def controlledWithoutSpreadModel :=
  controlledWithoutSpreadCalculation.selectedModel

theorem stochastic_setup_does_not_supply_spread_calculation :
    controlledWithoutSpreadCalculation.RandomDisplacementSetupAt
        controlledWithoutSpreadModel ∧
      ¬controlledWithoutSpreadCalculation.SpreadCalculationAt
        controlledWithoutSpreadModel := by
  constructor
  · exact
      ⟨rfl,
        trivial, trivial, trivial, trivial⟩
  · intro calculation
    exact
      (calculation
        ⟨rfl,
          trivial, trivial, trivial, trivial⟩).1

def spreadWithoutDiffusion :
    RandomDisplacementDiffusionContext
      Unit Unit Unit Unit TestRegime where
  selectedDescription := ()
  selectedSystem := ()
  selectedStepModel := ()
  selectedTime := ()
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  coarseStepDescriptionControlled := fun _ _ _ _ _ => True
  directionalBiasControlled := fun _ _ _ => True
  interStepDependenceControlled := fun _ _ _ _ => True
  meanSquareDisplacementLinear := fun _ _ _ _ => True
  rmsDisplacementSquareRoot := fun _ _ _ _ => True
  diffusiveTransport := fun _ _ _ => False

def spreadWithoutDiffusionModel :=
  spreadWithoutDiffusion.selectedModel

theorem spread_calculation_does_not_supply_diffusive_transport_calculation :
    spreadWithoutDiffusion.SpreadCalculationAt
        spreadWithoutDiffusionModel ∧
      ¬spreadWithoutDiffusion.DiffusiveTransportCalculationAt
        spreadWithoutDiffusionModel := by
  constructor
  · intro setup
    exact ⟨trivial, trivial⟩
  · intro transportCalculation
    exact
      transportCalculation
        ⟨rfl,
          trivial, trivial, trivial, trivial⟩

/--
Linear mean-square and root-time rms spreading do not constitute the complete
diffusive phenomenon or its structural explanation without transport.
-/
theorem spread_outputs_without_transport_do_not_realize_structural_explanation :
    spreadWithoutDiffusionModel.meanSquareDisplacementLinear
        () () () .selected ∧
      spreadWithoutDiffusionModel.rmsDisplacementSquareRoot
          () () () .selected ∧
        ¬spreadWithoutDiffusionModel.SelectedDiffusiveSpreadingPhenomenonAt ∧
          ¬(spreadWithoutDiffusion
            |>.RandomDisplacementDiffusionRouteApplicableAt
              spreadWithoutDiffusionModel) ∧
            ¬(spreadWithoutDiffusion
              |>.RouteStructuralRandomDisplacementExplanationAt
                spreadWithoutDiffusionModel) := by
  have noPhenomenon :
      ¬spreadWithoutDiffusionModel.SelectedDiffusiveSpreadingPhenomenonAt := by
    intro phenomenon
    exact phenomenon.2.2
  have noRoute :
      ¬(spreadWithoutDiffusion
        |>.RandomDisplacementDiffusionRouteApplicableAt
          spreadWithoutDiffusionModel) := by
    intro route
    exact route.2.2 route.1
  have noExplanation :
      ¬(spreadWithoutDiffusion
        |>.RouteStructuralRandomDisplacementExplanationAt
          spreadWithoutDiffusionModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact ⟨trivial, trivial, noPhenomenon, noRoute, noExplanation⟩

def vacuousCalculationsWithoutSetup :
    RandomDisplacementDiffusionContext
      Unit Unit Unit Unit TestRegime where
  selectedDescription := ()
  selectedSystem := ()
  selectedStepModel := ()
  selectedTime := ()
  selectedRegime := .selected
  validity := { validAt := fun _ _ => False }
  coarseStepDescriptionControlled := fun _ _ _ _ _ => False
  directionalBiasControlled := fun _ _ _ => False
  interStepDependenceControlled := fun _ _ _ _ => False
  meanSquareDisplacementLinear := fun _ _ _ _ => False
  rmsDisplacementSquareRoot := fun _ _ _ _ => False
  diffusiveTransport := fun _ _ _ => False

def vacuousCalculationsWithoutSetupModel :=
  vacuousCalculationsWithoutSetup.selectedModel

theorem implication_valued_calculations_without_setup_are_not_applicable :
    vacuousCalculationsWithoutSetup.SpreadCalculationAt
        vacuousCalculationsWithoutSetupModel ∧
      vacuousCalculationsWithoutSetup.DiffusiveTransportCalculationAt
        vacuousCalculationsWithoutSetupModel ∧
      ¬vacuousCalculationsWithoutSetup.RandomDisplacementSetupAt
        vacuousCalculationsWithoutSetupModel ∧
      ¬(vacuousCalculationsWithoutSetup
        |>.RandomDisplacementDiffusionRouteApplicableAt
          vacuousCalculationsWithoutSetupModel) ∧
      ¬(vacuousCalculationsWithoutSetup
        |>.EstablishedRandomDisplacementDiffusionAt
          vacuousCalculationsWithoutSetupModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.2.1
  · intro setup
    exact False.elim setup.2.1
  · intro setup
    exact setup.2.1
  · intro applicable
    exact applicable.1.2.1
  · intro established
    exact established.2.1

def selectedRegimeOnly :
    RandomDisplacementDiffusionContext
      Unit Unit Unit Unit TestRegime where
  selectedDescription := ()
  selectedSystem := ()
  selectedStepModel := ()
  selectedTime := ()
  selectedRegime := .selected
  validity := {
    validAt := fun _ regime => regime = .selected }
  coarseStepDescriptionControlled :=
    fun _ _ _ _ regime => regime = .selected
  directionalBiasControlled := fun _ _ regime => regime = .selected
  interStepDependenceControlled :=
    fun _ _ _ regime => regime = .selected
  meanSquareDisplacementLinear :=
    fun _ _ _ regime => regime = .selected
  rmsDisplacementSquareRoot :=
    fun _ _ _ regime => regime = .selected
  diffusiveTransport := fun _ _ regime => regime = .selected

def selectedRegimeModel :=
  selectedRegimeOnly.selectedModel

def outsideRegimeModel :=
  selectedRegimeOnly.calculationModelAt
    () () () () TestRegime.outside

theorem established_diffusion_in_one_regime_does_not_transfer_automatically :
    selectedRegimeOnly.EstablishedRandomDisplacementDiffusionAt
        selectedRegimeModel ∧
      ¬selectedRegimeOnly.EstablishedRandomDisplacementDiffusionAt
        outsideRegimeModel := by
  simp [EstablishedRandomDisplacementDiffusionAt,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    SelectedRandomDisplacementSemanticsAt, selectedRegimeModel,
    outsideRegimeModel, selectedModel, calculationModelAt, selectedRegimeOnly]

/-!
The common route, established diffusion endpoint, and ordinary structural
explanation do not determine whether Einstein's transition-law derivation,
Smoluchowski's persistent-flight derivation, or the stochastic-inflation
Langevin/Fokker-Planck derivation obtained.
-/
theorem
    completed_diffusion_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    selectedRegimeOnly.RandomDisplacementDiffusionRouteApplicableAt
        selectedRegimeModel ∧
      selectedRegimeOnly.EstablishedRandomDisplacementDiffusionAt
          selectedRegimeModel ∧
        selectedRegimeOnly.RouteStructuralRandomDisplacementExplanationAt
            selectedRegimeModel ∧
          ¬selectedRegimeOnly.RouteSourceStructuralRandomDisplacementExplanationAt
            selectedRegimeModel () (fun _ : Unit => False) := by
  have applicable :
      selectedRegimeOnly.RandomDisplacementDiffusionRouteApplicableAt
        selectedRegimeModel := by
    have setup :
        selectedRegimeOnly.RandomDisplacementSetupAt
          selectedRegimeModel :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact
      ⟨setup, (fun _setup => ⟨rfl, rfl⟩), (fun _setup => rfl)⟩
  have established :=
    selectedRegimeOnly
      |>.applicable_route_establishes_random_displacement_diffusion applicable
  have ordinary :=
    selectedRegimeOnly
      |>.applicable_route_realizes_structural_random_displacement_explanation
        applicable
  refine ⟨applicable, established, ordinary, ?_⟩
  intro sourced
  exact
    selectedRegimeOnly
      |>.source_structural_random_displacement_explanation_exposes_derivation
        sourced

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def rejectedTheoryInterpretation :
    RandomDisplacementInterpretation
      TestTheory TestWorld Unit Unit Unit Unit TestRegime where
  theoryUsesRandomDisplacementModel := fun _ _ => True
  randomDisplacementModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .selectedRandomDisplacementData => True
    | .linearMeanSquareGrowth => True
    | .rootTimeRmsSpread => True
    | .diffusiveTransport => False
  physicalClaim := fun _ _ _ => True

/--
A complete spread-and-transport calculation does not by itself identify the
physical theory or represented displacement process.
-/
theorem completed_diffusion_does_not_supply_theory_model_grounding :
    selectedRegimeOnly.EstablishedRandomDisplacementDiffusionAt
        selectedRegimeModel ∧
      ¬selectedRegimeOnly.TheoryModelGroundingAt
        rejectedTheoryInterpretation .selected .selected
          selectedRegimeModel := by
  refine
    ⟨(established_diffusion_in_one_regime_does_not_transfer_automatically).1,
      ?_⟩
  intro grounding
  have modelConclusion :
      (selectedRegimeOnly.toTheoryModelContext
        rejectedTheoryInterpretation).modelEntails
          selectedRegimeModel
          .diffusiveTransport () :=
    rfl
  exact (grounding.1.2 .diffusiveTransport modelConclusion).2

def declaredClaimsInterpretation :
    RandomDisplacementInterpretation
      TestTheory TestWorld Unit Unit Unit Unit TestRegime where
  theoryUsesRandomDisplacementModel := fun _ _ => True
  randomDisplacementModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredGroundingWithoutDiffusionRoute :
    controlledWithoutSpreadCalculation.TheoryModelGroundingAt
      declaredClaimsInterpretation
      .selected .selected controlledWithoutSpreadModel := by
  apply
    controlledWithoutSpreadCalculation
      |>.theory_model_inputs_establish_grounding
        declaredClaimsInterpretation
      .selected .selected controlledWithoutSpreadModel
  · exact
      stochastic_setup_does_not_supply_spread_calculation.1
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_diffusion_route :
    controlledWithoutSpreadCalculation.TheoryModelGroundingAt
        declaredClaimsInterpretation
        .selected .selected controlledWithoutSpreadModel ∧
      ¬(controlledWithoutSpreadCalculation
        |>.RandomDisplacementDiffusionRouteApplicableAt
          controlledWithoutSpreadModel) :=
  ⟨declaredGroundingWithoutDiffusionRoute,
    fun route =>
      stochastic_setup_does_not_supply_spread_calculation.2 route.2.1⟩

/--
Declaring the spread and diffusion claims true in a theory and world does not
reconstruct the missing spread calculation.
-/
theorem theory_and_world_diffusion_claims_do_not_reconstruct_route :
    let semantics :=
      controlledWithoutSpreadCalculation.toTheoryModelContext
        declaredClaimsInterpretation
    let theory :=
      randomDisplacementTheoryAt
        TestTheory.selected controlledWithoutSpreadModel
    let world :=
      randomDisplacementWorldAt
        TestWorld.selected controlledWithoutSpreadModel
    (∀ claim, semantics.theoryEntails theory claim ()) ∧
      (∀ claim, semantics.trueIn world claim ()) ∧
        ¬(controlledWithoutSpreadCalculation
          |>.EstablishedRandomDisplacementDiffusionAt
            controlledWithoutSpreadModel) := by
  dsimp
  constructor
  · intro _claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro _claim
      exact ⟨trivial, trivial⟩
    · intro established
      exact
        theory_model_grounding_does_not_supply_diffusion_route.2
          (controlledWithoutSpreadCalculation
            |>.established_route_exposes_complete_route established)

/--
Exact selection alone cannot ground a stochastic model whose declared
validity and control premises are false, even when every external claim is
declared true.
-/
theorem exact_selection_without_inhabited_setup_cannot_ground_model :
    vacuousCalculationsWithoutSetup.SelectedRandomDisplacementSemanticsAt
        vacuousCalculationsWithoutSetupModel ∧
      ¬vacuousCalculationsWithoutSetup.TheoryModelGroundingAt
        declaredClaimsInterpretation
        .selected .selected vacuousCalculationsWithoutSetupModel := by
  constructor
  · rfl
  · intro grounding
    exact grounding.1.1.2.1.2.1

/--
An exact inhabited pre-output setup can be grounded before either stochastic
calculation succeeds; grounding does not manufacture the missing route.
-/
theorem inhabited_setup_can_be_grounded_without_diffusion_outputs :
    controlledWithoutSpreadCalculation.RandomDisplacementSetupAt
        controlledWithoutSpreadModel ∧
      controlledWithoutSpreadCalculation.TheoryModelGroundingAt
        declaredClaimsInterpretation
        .selected .selected controlledWithoutSpreadModel ∧
      ¬(controlledWithoutSpreadCalculation
        |>.RandomDisplacementDiffusionRouteApplicableAt
          controlledWithoutSpreadModel) :=
  ⟨stochastic_setup_does_not_supply_spread_calculation.1,
    declaredGroundingWithoutDiffusionRoute,
    theory_model_grounding_does_not_supply_diffusion_route.2⟩

def selectedDataContext :
    RandomDisplacementDiffusionContext
      Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedStepModel := false
  selectedTime := false
  selectedRegime := false
  validity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  coarseStepDescriptionControlled :=
    fun description system stepModel time regime =>
      description = false ∧ system = false ∧ stepModel = false ∧
        time = false ∧ regime = false
  directionalBiasControlled := fun system stepModel regime =>
    system = false ∧ stepModel = false ∧ regime = false
  interStepDependenceControlled := fun system stepModel time regime =>
    system = false ∧ stepModel = false ∧ time = false ∧ regime = false
  meanSquareDisplacementLinear := fun system stepModel time regime =>
    system = false ∧ stepModel = false ∧ time = false ∧ regime = false
  rmsDisplacementSquareRoot := fun system stepModel time regime =>
    system = false ∧ stepModel = false ∧ time = false ∧ regime = false
  diffusiveTransport := fun description system regime =>
    description = false ∧ system = false ∧ regime = false

def selectedDataModel :=
  selectedDataContext.selectedModel

def changedDescriptionModel :
    RandomDisplacementModel Bool Bool Bool Bool Bool :=
  { selectedDataModel with description := true }

def changedSystemModel :
    RandomDisplacementModel Bool Bool Bool Bool Bool :=
  { selectedDataModel with system := true }

def changedStepModel :
    RandomDisplacementModel Bool Bool Bool Bool Bool :=
  { selectedDataModel with stepModel := true }

def changedTimeModel :
    RandomDisplacementModel Bool Bool Bool Bool Bool :=
  { selectedDataModel with time := true }

def changedRegimeModel :
    RandomDisplacementModel Bool Bool Bool Bool Bool :=
  { selectedDataModel with regime := true }

def changedValidityModel :
    RandomDisplacementModel Bool Bool Bool Bool Bool :=
  { selectedDataModel with validAt := fun _ _ => False }

def changedStepControlModel :
    RandomDisplacementModel Bool Bool Bool Bool Bool :=
  { selectedDataModel with
      coarseStepDescriptionControlled := fun _ _ _ _ _ => False }

def changedDirectionalBiasModel :
    RandomDisplacementModel Bool Bool Bool Bool Bool :=
  { selectedDataModel with
      directionalBiasControlled := fun _ _ _ => False }

def changedDependenceModel :
    RandomDisplacementModel Bool Bool Bool Bool Bool :=
  { selectedDataModel with
      interStepDependenceControlled := fun _ _ _ _ => False }

def changedMeanSquareModel :
    RandomDisplacementModel Bool Bool Bool Bool Bool :=
  { selectedDataModel with
      meanSquareDisplacementLinear := fun _ _ _ _ => False }

def changedRmsModel :
    RandomDisplacementModel Bool Bool Bool Bool Bool :=
  { selectedDataModel with
      rmsDisplacementSquareRoot := fun _ _ _ _ => False }

def changedTransportModel :
    RandomDisplacementModel Bool Bool Bool Bool Bool :=
  { selectedDataModel with
      diffusiveTransport := fun _ _ _ => False }

theorem selected_data_model_realizes_nonvacuous_random_displacement_route :
    selectedDataContext.SelectedRandomDisplacementSemanticsAt
        selectedDataModel ∧
      selectedDataModel.NonvacuousRandomDisplacementDiffusionAt := by
  constructor
  · rfl
  · simp [RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
      selectedDataModel, selectedDataContext, selectedModel,
      calculationModelAt]

inductive SelectedRandomDisplacementIndex where
  | description
  | system
  | stepModel
  | time
  | regime
deriving DecidableEq, Repr

def mutateSelectedRandomDisplacementIndex :
    SelectedRandomDisplacementIndex →
      RandomDisplacementModel Bool Bool Bool Bool Bool
  | .description => changedDescriptionModel
  | .system => changedSystemModel
  | .stepModel => changedStepModel
  | .time => changedTimeModel
  | .regime => changedRegimeModel

inductive RandomDisplacementRelationComponent where
  | validity
  | coarseStepControl
  | directionalBias
  | interStepDependence
  | meanSquareGrowth
  | rmsSpread
  | diffusiveTransport
deriving DecidableEq, Repr

def mutateRandomDisplacementRelation :
    RandomDisplacementRelationComponent →
      RandomDisplacementModel Bool Bool Bool Bool Bool
  | .validity => changedValidityModel
  | .coarseStepControl => changedStepControlModel
  | .directionalBias => changedDirectionalBiasModel
  | .interStepDependence => changedDependenceModel
  | .meanSquareGrowth => changedMeanSquareModel
  | .rmsSpread => changedRmsModel
  | .diffusiveTransport => changedTransportModel

theorem all_five_selected_random_displacement_indices_change_route_used_semantics
    (index : SelectedRandomDisplacementIndex) :
    selectedDataModel.NonvacuousRandomDisplacementDiffusionAt ∧
      ¬((mutateSelectedRandomDisplacementIndex index)
        |>.NonvacuousRandomDisplacementDiffusionAt) := by
  refine
    ⟨selected_data_model_realizes_nonvacuous_random_displacement_route.2, ?_⟩
  cases index <;>
    simp [mutateSelectedRandomDisplacementIndex, changedDescriptionModel,
      changedSystemModel, changedStepModel, changedTimeModel,
      changedRegimeModel,
      RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
      selectedDataModel, selectedDataContext, selectedModel,
      calculationModelAt]

theorem all_seven_random_displacement_relation_families_change_route_used_semantics
    (component : RandomDisplacementRelationComponent) :
    selectedDataModel.NonvacuousRandomDisplacementDiffusionAt ∧
      ¬((mutateRandomDisplacementRelation component)
        |>.NonvacuousRandomDisplacementDiffusionAt) := by
  refine
    ⟨selected_data_model_realizes_nonvacuous_random_displacement_route.2, ?_⟩
  cases component <;>
    simp [mutateRandomDisplacementRelation, changedValidityModel,
      changedStepControlModel, changedDirectionalBiasModel,
      changedDependenceModel, changedMeanSquareModel, changedRmsModel,
      changedTransportModel,
      RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
      selectedDataModel, selectedDataContext, selectedModel,
      calculationModelAt]

theorem all_five_selected_indices_are_observable :
    selectedDataContext.SelectedRandomDisplacementSemanticsAt
        selectedDataModel ∧
      (¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedSystemModel) ∧
      (¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedStepModel) ∧
      (¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedTimeModel) ∧
      ¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.description) selected
    simp [changedDescriptionModel, selectedDataModel, selectedModel,
      selectedDataContext, calculationModelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.system) selected
    simp [changedSystemModel, selectedDataModel, selectedModel,
      selectedDataContext, calculationModelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.stepModel) selected
    simp [changedStepModel, selectedDataModel, selectedModel,
      selectedDataContext, calculationModelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.time) selected
    simp [changedTimeModel, selectedDataModel, selectedModel,
      selectedDataContext, calculationModelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, selectedDataModel, selectedModel,
      selectedDataContext, calculationModelAt] at changed

theorem selected_validity_controls_spread_and_transport_relations_are_not_semantically_inert :
    selectedDataContext.SelectedRandomDisplacementSemanticsAt
        selectedDataModel ∧
      ¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedValidityModel ∧
      ¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedStepControlModel ∧
      ¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedDirectionalBiasModel ∧
      ¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedDependenceModel ∧
      ¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedMeanSquareModel ∧
      ¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedRmsModel ∧
      ¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedTransportModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg (fun model => model.validAt false false) selected
    simp [changedValidityModel, selectedDataModel, selectedModel,
      calculationModelAt, selectedDataContext] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.coarseStepDescriptionControlled
            false false false false false)
        selected
    simp [changedStepControlModel, selectedDataModel, selectedModel,
      calculationModelAt, selectedDataContext] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.directionalBiasControlled false false false)
        selected
    simp [changedDirectionalBiasModel, selectedDataModel, selectedModel,
      calculationModelAt, selectedDataContext] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.interStepDependenceControlled false false false false)
        selected
    simp [changedDependenceModel, selectedDataModel, selectedModel,
      calculationModelAt, selectedDataContext] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.meanSquareDisplacementLinear false false false false)
        selected
    simp [changedMeanSquareModel, selectedDataModel, selectedModel,
      calculationModelAt, selectedDataContext] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.rmsDisplacementSquareRoot false false false false)
        selected
    simp [changedRmsModel, selectedDataModel, selectedModel,
      calculationModelAt, selectedDataContext] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.diffusiveTransport false false false)
        selected
    simp [changedTransportModel, selectedDataModel, selectedModel,
      calculationModelAt, selectedDataContext] at atFalse

theorem selected_random_displacement_indices_and_relations_are_not_semantically_inert :
    (selectedDataContext.SelectedRandomDisplacementSemanticsAt
        selectedDataModel ∧
      (¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedSystemModel) ∧
      (¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedStepModel) ∧
      (¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedTimeModel) ∧
      ¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedRegimeModel) ∧
    (selectedDataContext.SelectedRandomDisplacementSemanticsAt
        selectedDataModel ∧
      ¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedValidityModel ∧
      ¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedStepControlModel ∧
      ¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedDirectionalBiasModel ∧
      ¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedDependenceModel ∧
      ¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedMeanSquareModel ∧
      ¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedRmsModel ∧
      ¬selectedDataContext.SelectedRandomDisplacementSemanticsAt
        changedTransportModel) :=
  ⟨all_five_selected_indices_are_observable,
    selected_validity_controls_spread_and_transport_relations_are_not_semantically_inert⟩

inductive PhysicalDiffusionDescription where
  | brownianSuspension
  | inflationaryComoving
deriving DecidableEq, Repr

inductive PhysicalDiffusionSystem where
  | suspendedParticle
  | coarseGrainedInflaton
deriving DecidableEq, Repr

inductive PhysicalDiffusionStep where
  | molecularImpulse
  | biasedImpulse
  | inflationaryKick
deriving DecidableEq, Repr

inductive PhysicalDiffusionTime where
  | initial
  | observed
  | inflationaryObservation
deriving DecidableEq, Repr

inductive PhysicalDiffusionRegime where
  | diluteSuspension
  | smallParticleFlight
  | largeParticleStokes
  | stochasticInflation
deriving DecidableEq, Repr

def physicalBrownianDiffusionContext :
    RandomDisplacementDiffusionContext
      PhysicalDiffusionDescription PhysicalDiffusionSystem
        PhysicalDiffusionStep PhysicalDiffusionTime PhysicalDiffusionRegime where
  selectedDescription := .brownianSuspension
  selectedSystem := .suspendedParticle
  selectedStepModel := .molecularImpulse
  selectedTime := .observed
  selectedRegime := .diluteSuspension
  validity.validAt
    | .brownianSuspension, .diluteSuspension => True
    | .brownianSuspension, .smallParticleFlight => True
    | .brownianSuspension, .largeParticleStokes => True
    | .inflationaryComoving, .stochasticInflation => True
    | _, _ => False
  coarseStepDescriptionControlled
    | .brownianSuspension, .suspendedParticle, .molecularImpulse,
        .observed, .diluteSuspension => True
    | .brownianSuspension, .suspendedParticle, .biasedImpulse,
        .observed, .diluteSuspension => True
    | .brownianSuspension, .suspendedParticle, .molecularImpulse,
        .observed, .smallParticleFlight => True
    | .brownianSuspension, .suspendedParticle, .molecularImpulse,
        .observed, .largeParticleStokes => True
    | .inflationaryComoving, .coarseGrainedInflaton, .inflationaryKick,
        .inflationaryObservation, .stochasticInflation => True
    | _, _, _, _, _ => False
  directionalBiasControlled
    | .suspendedParticle, .molecularImpulse, .diluteSuspension => True
    | .suspendedParticle, .molecularImpulse, .smallParticleFlight => True
    | .suspendedParticle, .molecularImpulse, .largeParticleStokes => True
    | .coarseGrainedInflaton, .inflationaryKick, .stochasticInflation => True
    | _, _, _ => False
  interStepDependenceControlled
    | .suspendedParticle, .molecularImpulse, .observed,
        .diluteSuspension => True
    | .suspendedParticle, .biasedImpulse, .observed,
        .diluteSuspension => True
    | .suspendedParticle, .molecularImpulse, .observed,
        .smallParticleFlight => True
    | .suspendedParticle, .molecularImpulse, .observed,
        .largeParticleStokes => True
    | .coarseGrainedInflaton, .inflationaryKick,
        .inflationaryObservation, .stochasticInflation => True
    | _, _, _, _ => False
  meanSquareDisplacementLinear
    | .suspendedParticle, .molecularImpulse, .observed,
        .diluteSuspension => True
    | .suspendedParticle, .molecularImpulse, .observed,
        .smallParticleFlight => True
    | .suspendedParticle, .molecularImpulse, .observed,
        .largeParticleStokes => True
    | .coarseGrainedInflaton, .inflationaryKick,
        .inflationaryObservation, .stochasticInflation => True
    | _, _, _, _ => False
  rmsDisplacementSquareRoot
    | .suspendedParticle, .molecularImpulse, .observed,
        .diluteSuspension => True
    | .suspendedParticle, .molecularImpulse, .observed,
        .smallParticleFlight => True
    | .suspendedParticle, .molecularImpulse, .observed,
        .largeParticleStokes => True
    | .coarseGrainedInflaton, .inflationaryKick,
        .inflationaryObservation, .stochasticInflation => True
    | _, _, _, _ => False
  diffusiveTransport
    | .brownianSuspension, .suspendedParticle, .diluteSuspension => True
    | .brownianSuspension, .suspendedParticle, .smallParticleFlight => True
    | .brownianSuspension, .suspendedParticle, .largeParticleStokes => True
    | .inflationaryComoving, .coarseGrainedInflaton,
        .stochasticInflation => True
    | _, _, _ => False

def physicalBrownianDiffusionModel :=
  physicalBrownianDiffusionContext.selectedModel

def physicalBiasedImpulseContext :
    RandomDisplacementDiffusionContext
      PhysicalDiffusionDescription PhysicalDiffusionSystem
        PhysicalDiffusionStep PhysicalDiffusionTime PhysicalDiffusionRegime :=
  { physicalBrownianDiffusionContext with
      selectedStepModel := .biasedImpulse }

def physicalBiasedImpulseModel := physicalBiasedImpulseContext.selectedModel

def physicalSpreadWithoutTransportContext :
    RandomDisplacementDiffusionContext
      PhysicalDiffusionDescription PhysicalDiffusionSystem
        PhysicalDiffusionStep PhysicalDiffusionTime PhysicalDiffusionRegime :=
  { physicalBrownianDiffusionContext with
      diffusiveTransport
        | .inflationaryComoving, .coarseGrainedInflaton,
            .stochasticInflation => True
        | _, _, _ => False }

def physicalSpreadWithoutTransportModel :=
  physicalSpreadWithoutTransportContext.selectedModel

def inflationaryDiffusionControlContext :
    RandomDisplacementDiffusionContext
      PhysicalDiffusionDescription PhysicalDiffusionSystem
        PhysicalDiffusionStep PhysicalDiffusionTime PhysicalDiffusionRegime :=
  { physicalBrownianDiffusionContext with
      selectedDescription := .inflationaryComoving
      selectedSystem := .coarseGrainedInflaton
      selectedStepModel := .inflationaryKick
      selectedTime := .inflationaryObservation
      selectedRegime := .stochasticInflation }

def inflationaryDiffusionControlModel :=
  inflationaryDiffusionControlContext.selectedModel

theorem
    stochastic_diffusion_distinguishes_systems_steps_times_bias_and_transport_controls :
    physicalBrownianDiffusionModel.system ≠
        inflationaryDiffusionControlModel.system ∧
      physicalBrownianDiffusionModel.stepModel ≠
          inflationaryDiffusionControlModel.stepModel ∧
        physicalBrownianDiffusionModel.time ≠ .initial ∧
          physicalBiasedImpulseModel.interStepDependenceControlled
              .suspendedParticle .biasedImpulse .observed
                .diluteSuspension ∧
            ¬physicalBiasedImpulseModel.directionalBiasControlled
                .suspendedParticle .biasedImpulse .diluteSuspension ∧
              ¬physicalBiasedImpulseContext.RandomDisplacementSetupAt
                  physicalBiasedImpulseModel ∧
                physicalSpreadWithoutTransportModel.meanSquareDisplacementLinear
                    .suspendedParticle .molecularImpulse .observed
                      .diluteSuspension ∧
                  physicalSpreadWithoutTransportModel.rmsDisplacementSquareRoot
                      .suspendedParticle .molecularImpulse .observed
                        .diluteSuspension ∧
                    ¬physicalSpreadWithoutTransportModel.diffusiveTransport
                        .brownianSuspension .suspendedParticle
                          .diluteSuspension ∧
                      physicalBrownianDiffusionContext.EstablishedRandomDisplacementDiffusionAt
                          physicalBrownianDiffusionModel ∧
                        inflationaryDiffusionControlContext.EstablishedRandomDisplacementDiffusionAt
                            inflationaryDiffusionControlModel := by
  simp [physicalBrownianDiffusionModel, physicalBrownianDiffusionContext,
    physicalBiasedImpulseContext, physicalBiasedImpulseModel,
    physicalSpreadWithoutTransportContext, physicalSpreadWithoutTransportModel,
    inflationaryDiffusionControlContext, inflationaryDiffusionControlModel,
    RandomDisplacementSetupAt, SelectedRandomDisplacementDataAt,
    SelectedRandomDisplacementSemanticsAt,
    EstablishedRandomDisplacementDiffusionAt,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    selectedModel, calculationModelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalDiffusionSource where
  | einstein1905TransitionAndOsmosis
  | smoluchowski1906PersistentCollision
  | lindeLindeMezhlumian1993StochasticInflation
deriving DecidableEq, Repr

inductive PhysicalDiffusionMechanism where
  | symmetricTransitionGaussian
  | osmoticStokesFluxBalance
  | smallParticlePersistentFlight
  | largeParticleRelaxationDrag
  | comovingHubbleNoise
  | physicalVolumeBranching
deriving DecidableEq, Repr

inductive PhysicalDiffusionDistribution where
  | oneDimensionalGaussian
  | persistentFlightProjection
  | comovingInflatonDensity
  | physicalVolumeInflatonDensity
deriving DecidableEq, Repr

inductive PhysicalDiffusionScopeClaim where
  | einsteinOneDimensionalGaussianSpread
  | einsteinOsmoticStokesCoefficient
  | smoluchowskiPersistentMassCancellation
  | smoluchowskiApproximateLargeParticleSpread
  | inflationaryComovingDiffusion
  | inflationaryVolumeBranching
  | exactCollisionImpulseCancellation
  | persistentFlightExactMicroscopicDynamics
  | exactSmoluchowskiEinsteinCoefficientAgreement
  | ordinaryComovingDiffusionAutomaticallyBranches
  | clockIndependentStationaryVolumeDistribution
  | resolvedPlanckBoundaryDynamics
  | universalUnqualifiedHydrodynamicDrag
deriving DecidableEq, Repr

def physicalSmoluchowskiSmallParticleDiffusionContext :
    RandomDisplacementDiffusionContext
      PhysicalDiffusionDescription PhysicalDiffusionSystem
        PhysicalDiffusionStep PhysicalDiffusionTime PhysicalDiffusionRegime :=
  { physicalBrownianDiffusionContext with
    selectedRegime := .smallParticleFlight }

def physicalSmoluchowskiSmallParticleDiffusionModel :=
  physicalSmoluchowskiSmallParticleDiffusionContext.selectedModel

def physicalSmoluchowskiLargeParticleDiffusionContext :
    RandomDisplacementDiffusionContext
      PhysicalDiffusionDescription PhysicalDiffusionSystem
        PhysicalDiffusionStep PhysicalDiffusionTime PhysicalDiffusionRegime :=
  { physicalBrownianDiffusionContext with
    selectedRegime := .largeParticleStokes }

def physicalSmoluchowskiLargeParticleDiffusionModel :=
  physicalSmoluchowskiLargeParticleDiffusionContext.selectedModel

structure PhysicalSourceDiffusionReadout where
  source : PhysicalDiffusionSource
  mechanism : PhysicalDiffusionMechanism
  model :
    RandomDisplacementModel
      PhysicalDiffusionDescription PhysicalDiffusionSystem
        PhysicalDiffusionStep PhysicalDiffusionTime PhysicalDiffusionRegime
  distribution : PhysicalDiffusionDistribution
  comparisonDistribution : PhysicalDiffusionDistribution
  physicalSpatialDimension : Nat
  observedCoordinateDimension : Nat
  stepDurationValue : Real
  observationDurationValue : Real
  stepVarianceValue : Real
  diffusionCoefficientValue : Real
  meanSquareDisplacementValue : Real
  rmsDisplacementSquaredValue : Real
  numberDensityValue : Real
  numberDensityGradientValue : Real
  forcePerParticleValue : Real
  gasConstantValue : Real
  temperatureValue : Real
  molecularCountValue : Real
  mobilityValue : Real
  dragValue : Real
  particleMassValue : Real
  comparisonParticleMassValue : Real
  molecularMassValue : Real
  molecularSpeedValue : Real
  particleSpeedValue : Real
  comparisonParticleSpeedValue : Real
  collisionRateValue : Real
  collisionCountValue : Real
  directionDeflectionDeltaValue : Real
  persistentSegmentLengthValue : Real
  relaxationTimeValue : Real
  effectiveFreePathValue : Real
  selectedMassDisplacementSquaredValue : Real
  comparisonMassDisplacementSquaredValue : Real
  smoluchowskiComparisonSquaredValue : Real
  einsteinComparisonSquaredValue : Real
  hubbleValue : Real
  hubbleSquareRootValue : Real
  piNormalizationValue : Real
  hubbleStepAmplitudeValue : Real
  whiteNoiseAmplitudeValue : Real
  varianceGrowthRateValue : Real
  potentialGradientValue : Real
  classicalDriftValue : Real
  stochasticConventionValue : Real
  comovingDiffusionContributionValue : Real
  comovingDriftContributionValue : Real
  comovingDensityDerivativeValue : Real
  physicalVolumeDensityValue : Real
  physicalVolumeBranchingContributionValue : Real
  physicalVolumeDensityDerivativeValue : Real
  transitionLawNormalized : Bool
  transitionLawSymmetric : Bool
  independentMesoscopicSteps : Bool
  controlledTransitionTaylorTruncation : Bool
  pointSourceInitialCondition : Bool
  gaussianSolutionCalculated : Bool
  osmoticEquilibriumRetained : Bool
  hydrodynamicStokesRegimeRetained : Bool
  molecularCountRecoverable : Bool
  finiteCollisionImbalanceRetained : Bool
  collisionImpulsesCancelExactly : Bool
  directionPersistenceRetained : Bool
  equipartitionRetained : Bool
  persistentFlightExactMicroscopicDynamics : Bool
  exactSmoluchowskiEinsteinCoefficientAgreement : Bool
  randomHubblePhasesRetained : Bool
  comovingProbabilityNormalized : Bool
  physicalVolumeProbabilityNormalized : Bool
  stationaryDistributionClockIndependent : Bool
  planckBoundaryDynamicsResolved : Bool

noncomputable section

def physicalEinstein1905TransitionReadout : PhysicalSourceDiffusionReadout where
  source := .einstein1905TransitionAndOsmosis
  mechanism := .symmetricTransitionGaussian
  model := physicalBrownianDiffusionModel
  distribution := .oneDimensionalGaussian
  comparisonDistribution := .persistentFlightProjection
  physicalSpatialDimension := 3
  observedCoordinateDimension := 1
  stepDurationValue := 1
  observationDurationValue := 4
  stepVarianceValue := 4
  diffusionCoefficientValue := 2
  meanSquareDisplacementValue := 16
  rmsDisplacementSquaredValue := 16
  numberDensityValue := 2
  numberDensityGradientValue := 1
  forcePerParticleValue := 1
  gasConstantValue := 4
  temperatureValue := 1
  molecularCountValue := 2
  mobilityValue := 1
  dragValue := 1
  particleMassValue := 4
  comparisonParticleMassValue := 1
  molecularMassValue := 1
  molecularSpeedValue := 18
  particleSpeedValue := 9
  comparisonParticleSpeedValue := 18
  collisionRateValue := 144
  collisionCountValue := 144
  directionDeflectionDeltaValue := (9 / 128 : Real)
  persistentSegmentLengthValue := (1 / 16 : Real)
  relaxationTimeValue := 2
  effectiveFreePathValue := 18
  selectedMassDisplacementSquaredValue := 16
  comparisonMassDisplacementSquaredValue := 16
  smoluchowskiComparisonSquaredValue := 64
  einsteinComparisonSquaredValue := 27
  hubbleValue := 4
  hubbleSquareRootValue := 2
  piNormalizationValue := 2
  hubbleStepAmplitudeValue := 1
  whiteNoiseAmplitudeValue := 2
  varianceGrowthRateValue := 4
  potentialGradientValue := 6
  classicalDriftValue := (-1 / 2 : Real)
  stochasticConventionValue := (1 / 2 : Real)
  comovingDiffusionContributionValue := 4
  comovingDriftContributionValue := 1
  comovingDensityDerivativeValue := 5
  physicalVolumeDensityValue := 2
  physicalVolumeBranchingContributionValue := 0
  physicalVolumeDensityDerivativeValue := 5
  transitionLawNormalized := true
  transitionLawSymmetric := true
  independentMesoscopicSteps := true
  controlledTransitionTaylorTruncation := true
  pointSourceInitialCondition := true
  gaussianSolutionCalculated := true
  osmoticEquilibriumRetained := true
  hydrodynamicStokesRegimeRetained := true
  molecularCountRecoverable := true
  finiteCollisionImbalanceRetained := false
  collisionImpulsesCancelExactly := false
  directionPersistenceRetained := false
  equipartitionRetained := false
  persistentFlightExactMicroscopicDynamics := false
  exactSmoluchowskiEinsteinCoefficientAgreement := false
  randomHubblePhasesRetained := false
  comovingProbabilityNormalized := false
  physicalVolumeProbabilityNormalized := false
  stationaryDistributionClockIndependent := false
  planckBoundaryDynamicsResolved := false

def physicalEinstein1905OsmoticReadout :=
  { physicalEinstein1905TransitionReadout with
    mechanism := .osmoticStokesFluxBalance }

def physicalSmoluchowski1906SmallParticleReadout :=
  { physicalEinstein1905TransitionReadout with
    source := .smoluchowski1906PersistentCollision
    mechanism := .smallParticlePersistentFlight
    model := physicalSmoluchowskiSmallParticleDiffusionModel
    distribution := .persistentFlightProjection
    comparisonDistribution := .oneDimensionalGaussian
    observedCoordinateDimension := 2
    stepDurationValue := (1 / 144 : Real)
    observationDurationValue := 1
    finiteCollisionImbalanceRetained := true
    directionPersistenceRetained := true
    equipartitionRetained := true }

def physicalSmoluchowski1906LargeParticleReadout :=
  { physicalSmoluchowski1906SmallParticleReadout with
    mechanism := .largeParticleRelaxationDrag
    model := physicalSmoluchowskiLargeParticleDiffusionModel
    molecularSpeedValue := 6
    particleSpeedValue := 3
    dragValue := 8
    relaxationTimeValue := (1 / 2 : Real)
    effectiveFreePathValue := (3 / 2 : Real)
    meanSquareDisplacementValue := 9
    rmsDisplacementSquaredValue := 9 }

def physicalLLM1993ComovingDiffusionReadout :=
  { physicalEinstein1905TransitionReadout with
    source := .lindeLindeMezhlumian1993StochasticInflation
    mechanism := .comovingHubbleNoise
    model := inflationaryDiffusionControlModel
    distribution := .comovingInflatonDensity
    comparisonDistribution := .physicalVolumeInflatonDensity
    physicalSpatialDimension := 1
    observedCoordinateDimension := 1
    stepDurationValue := (1 / 4 : Real)
    observationDurationValue := 2
    stepVarianceValue := 1
    meanSquareDisplacementValue := 8
    rmsDisplacementSquaredValue := 8
    randomHubblePhasesRetained := true
    comovingProbabilityNormalized := true }

def physicalLLM1993VolumeBranchingReadout :=
  { physicalLLM1993ComovingDiffusionReadout with
    mechanism := .physicalVolumeBranching
    physicalVolumeBranchingContributionValue := 24
    physicalVolumeDensityDerivativeValue := 29 }

def PhysicalEinsteinSymmetricTransitionAt
    (readout : PhysicalSourceDiffusionReadout) : Prop :=
  readout.source = .einstein1905TransitionAndOsmosis ∧
    readout.mechanism = .symmetricTransitionGaussian ∧
      readout.model.NonvacuousRandomDisplacementDiffusionAt ∧
        readout.distribution = .oneDimensionalGaussian ∧
          readout.observedCoordinateDimension = 1 ∧
            0 < readout.stepDurationValue ∧
              0 < readout.observationDurationValue ∧
                readout.transitionLawNormalized = true ∧
                  readout.transitionLawSymmetric = true ∧
                    readout.independentMesoscopicSteps = true ∧
                      readout.controlledTransitionTaylorTruncation = true ∧
                        readout.diffusionCoefficientValue =
                            readout.stepVarianceValue /
                              (2 * readout.stepDurationValue) ∧
                          readout.pointSourceInitialCondition = true ∧
                            readout.gaussianSolutionCalculated = true ∧
                              readout.meanSquareDisplacementValue =
                                2 * readout.diffusionCoefficientValue *
                                  readout.observationDurationValue ∧
                                readout.rmsDisplacementSquaredValue =
                                  readout.meanSquareDisplacementValue

def PhysicalEinsteinOsmoticStokesBalanceAt
    (readout : PhysicalSourceDiffusionReadout) : Prop :=
  readout.source = .einstein1905TransitionAndOsmosis ∧
    readout.mechanism = .osmoticStokesFluxBalance ∧
      readout.model.NonvacuousRandomDisplacementDiffusionAt ∧
        readout.osmoticEquilibriumRetained = true ∧
          readout.hydrodynamicStokesRegimeRetained = true ∧
            0 < readout.gasConstantValue ∧
              0 < readout.temperatureValue ∧
                0 < readout.molecularCountValue ∧
                  0 < readout.mobilityValue ∧
                    0 < readout.dragValue ∧
                      readout.mobilityValue * readout.dragValue = 1 ∧
                        readout.forcePerParticleValue *
                            readout.numberDensityValue =
                          (readout.gasConstantValue *
                              readout.temperatureValue /
                                readout.molecularCountValue) *
                            readout.numberDensityGradientValue ∧
                          readout.diffusionCoefficientValue =
                            (readout.gasConstantValue *
                                readout.temperatureValue /
                                  readout.molecularCountValue) *
                              readout.mobilityValue ∧
                            readout.numberDensityValue *
                                  readout.mobilityValue *
                                    readout.forcePerParticleValue =
                              readout.diffusionCoefficientValue *
                                readout.numberDensityGradientValue ∧
                              readout.molecularCountRecoverable = true

def PhysicalSmoluchowskiPersistentFlightAt
    (readout : PhysicalSourceDiffusionReadout) : Prop :=
  readout.source = .smoluchowski1906PersistentCollision ∧
    readout.mechanism = .smallParticlePersistentFlight ∧
      readout.model.NonvacuousRandomDisplacementDiffusionAt ∧
        readout.model.regime = .smallParticleFlight ∧
          readout.physicalSpatialDimension = 3 ∧
            readout.observedCoordinateDimension = 2 ∧
              readout.finiteCollisionImbalanceRetained = true ∧
                readout.collisionImpulsesCancelExactly = false ∧
                  readout.directionPersistenceRetained = true ∧
                    readout.equipartitionRetained = true ∧
                      readout.particleMassValue *
                          readout.particleSpeedValue ^ 2 =
                        readout.molecularMassValue *
                          readout.molecularSpeedValue ^ 2 ∧
                        readout.collisionCountValue =
                          readout.collisionRateValue *
                            readout.observationDurationValue ∧
                          1 < readout.collisionCountValue *
                              readout.directionDeflectionDeltaValue ∧
                            readout.directionDeflectionDeltaValue =
                              (9 / 32 : Real) *
                                (readout.molecularMassValue /
                                  readout.particleMassValue) ∧
                              readout.particleMassValue ≠
                                  readout.comparisonParticleMassValue ∧
                                readout.selectedMassDisplacementSquaredValue =
                                  readout.comparisonMassDisplacementSquaredValue ∧
                                  readout.persistentFlightExactMicroscopicDynamics =
                                    false

def PhysicalSmoluchowskiLargeParticleRelaxationAt
    (readout : PhysicalSourceDiffusionReadout) : Prop :=
  readout.source = .smoluchowski1906PersistentCollision ∧
    readout.mechanism = .largeParticleRelaxationDrag ∧
      readout.model.NonvacuousRandomDisplacementDiffusionAt ∧
        readout.model.regime = .largeParticleStokes ∧
          readout.hydrodynamicStokesRegimeRetained = true ∧
            readout.equipartitionRetained = true ∧
              0 < readout.dragValue ∧
                readout.relaxationTimeValue =
                    readout.particleMassValue / readout.dragValue ∧
                  readout.effectiveFreePathValue =
                      readout.particleSpeedValue *
                        readout.relaxationTimeValue ∧
                    readout.meanSquareDisplacementValue =
                        readout.particleSpeedValue ^ 2 *
                          (2 * readout.relaxationTimeValue) ∧
                      64 * readout.einsteinComparisonSquaredValue =
                          27 * readout.smoluchowskiComparisonSquaredValue ∧
                        readout.einsteinComparisonSquaredValue <
                            readout.smoluchowskiComparisonSquaredValue ∧
                          readout.exactSmoluchowskiEinsteinCoefficientAgreement =
                            false

def PhysicalLLMComovingHubbleNoiseAt
    (readout : PhysicalSourceDiffusionReadout) : Prop :=
  readout.source = .lindeLindeMezhlumian1993StochasticInflation ∧
    (readout.mechanism = .comovingHubbleNoise ∨
      readout.mechanism = .physicalVolumeBranching) ∧
      readout.model.NonvacuousRandomDisplacementDiffusionAt ∧
        readout.distribution = .comovingInflatonDensity ∧
          readout.comparisonDistribution = .physicalVolumeInflatonDensity ∧
            0 < readout.hubbleValue ∧
              0 < readout.piNormalizationValue ∧
                readout.hubbleSquareRootValue ^ 2 = readout.hubbleValue ∧
                  readout.stepDurationValue = 1 / readout.hubbleValue ∧
                    readout.hubbleStepAmplitudeValue =
                        readout.hubbleValue /
                          (2 * readout.piNormalizationValue) ∧
                      readout.whiteNoiseAmplitudeValue =
                          readout.hubbleValue *
                            readout.hubbleSquareRootValue /
                              (2 * readout.piNormalizationValue) ∧
                        readout.varianceGrowthRateValue =
                            readout.hubbleValue ^ 3 /
                              (4 * readout.piNormalizationValue ^ 2) ∧
                          readout.diffusionCoefficientValue =
                              readout.hubbleValue ^ 3 /
                                (8 * readout.piNormalizationValue ^ 2) ∧
                            readout.varianceGrowthRateValue =
                                2 * readout.diffusionCoefficientValue ∧
                              readout.classicalDriftValue =
                                  -(readout.potentialGradientValue /
                                    (3 * readout.hubbleValue)) ∧
                                readout.stochasticConventionValue =
                                    (1 / 2 : Real) ∧
                                  readout.randomHubblePhasesRetained = true ∧
                                    readout.comovingProbabilityNormalized = true ∧
                                      readout.comovingDensityDerivativeValue =
                                          readout.comovingDiffusionContributionValue +
                                            readout.comovingDriftContributionValue ∧
                                        readout.planckBoundaryDynamicsResolved =
                                          false

def PhysicalLLMPhysicalVolumeBranchingAt
    (readout : PhysicalSourceDiffusionReadout) : Prop :=
  PhysicalLLMComovingHubbleNoiseAt readout ∧
    readout.mechanism = .physicalVolumeBranching ∧
      0 < readout.physicalVolumeDensityValue ∧
        readout.physicalVolumeBranchingContributionValue =
          3 * readout.hubbleValue *
            readout.physicalVolumeDensityValue ∧
          readout.physicalVolumeDensityDerivativeValue =
            readout.comovingDensityDerivativeValue +
              readout.physicalVolumeBranchingContributionValue ∧
            readout.physicalVolumeProbabilityNormalized = false ∧
              readout.stationaryDistributionClockIndependent = false

def physicalEinsteinSymmetryErasedControl :=
  { physicalEinstein1905TransitionReadout with transitionLawSymmetric := false }
def physicalEinsteinIndependenceErasedControl :=
  { physicalEinstein1905TransitionReadout with
    independentMesoscopicSteps := false }
def physicalEinsteinFactorTwoErasedControl :=
  { physicalEinstein1905TransitionReadout with
    diffusionCoefficientValue := 4 }
def physicalEinsteinThreeDimensionalProjectionClaimedControl :=
  { physicalEinstein1905TransitionReadout with
    observedCoordinateDimension := 3 }
def physicalEinsteinPointSourceErasedControl :=
  { physicalEinstein1905TransitionReadout with
    pointSourceInitialCondition := false }
def physicalEinsteinOsmoticBalanceErasedControl :=
  { physicalEinstein1905OsmoticReadout with
    osmoticEquilibriumRetained := false }
def physicalEinsteinHydrodynamicRegimeErasedControl :=
  { physicalEinstein1905OsmoticReadout with
    hydrodynamicStokesRegimeRetained := false }
def physicalEinsteinMolecularCountErasedControl :=
  { physicalEinstein1905OsmoticReadout with molecularCountValue := 0 }
def physicalSmoluchowskiCollisionCancellationClaimedControl :=
  { physicalSmoluchowski1906SmallParticleReadout with
    collisionImpulsesCancelExactly := true }
def physicalSmoluchowskiPersistenceErasedControl :=
  { physicalSmoluchowski1906SmallParticleReadout with
    directionPersistenceRetained := false }
def physicalSmoluchowskiEquipartitionErasedControl :=
  { physicalSmoluchowski1906SmallParticleReadout with
    equipartitionRetained := false }
def physicalSmoluchowskiMassCancellationErasedControl :=
  { physicalSmoluchowski1906SmallParticleReadout with
    comparisonMassDisplacementSquaredValue := 4 }
def physicalSmoluchowskiExactMicroscopicPathClaimedControl :=
  { physicalSmoluchowski1906SmallParticleReadout with
    persistentFlightExactMicroscopicDynamics := true }
def physicalSmoluchowskiRelaxationErasedControl :=
  { physicalSmoluchowski1906LargeParticleReadout with
    relaxationTimeValue := 1 }
def physicalSmoluchowskiEinsteinCoefficientConflatedControl :=
  { physicalSmoluchowski1906LargeParticleReadout with
    exactSmoluchowskiEinsteinCoefficientAgreement := true }
def physicalLLMHubbleStepAmplitudeErasedControl :=
  { physicalLLM1993ComovingDiffusionReadout with
    hubbleStepAmplitudeValue := 2 }
def physicalLLMVarianceFactorTwoErasedControl :=
  { physicalLLM1993ComovingDiffusionReadout with
    varianceGrowthRateValue := 2 }
def physicalLLMItoConventionSubstitutedControl :=
  { physicalLLM1993ComovingDiffusionReadout with
    stochasticConventionValue := 1 }
def physicalLLMComovingAndPhysicalMeasureConflatedControl :=
  { physicalLLM1993ComovingDiffusionReadout with
    comparisonDistribution := .comovingInflatonDensity }
def physicalLLMBranchingErasedControl :=
  { physicalLLM1993VolumeBranchingReadout with
    physicalVolumeBranchingContributionValue := 0 }
def physicalLLMClockIndependenceClaimedControl :=
  { physicalLLM1993VolumeBranchingReadout with
    stationaryDistributionClockIndependent := true }
def physicalLLMPlanckBoundaryResolvedControl :=
  { physicalLLM1993ComovingDiffusionReadout with
    planckBoundaryDynamicsResolved := true }

def physicalDiffusionPossibility :
    PossibilityStatusContext PhysicalDiffusionScopeClaim PhysicalDiffusionSource where
  consideredPossibleAt
    | .persistentFlightExactMicroscopicDynamics,
        .smoluchowski1906PersistentCollision => True
    | .clockIndependentStationaryVolumeDistribution,
        .lindeLindeMezhlumian1993StochasticInflation => True
    | .resolvedPlanckBoundaryDynamics,
        .lindeLindeMezhlumian1993StochasticInflation => True
    | .universalUnqualifiedHydrodynamicDrag,
        .einstein1905TransitionAndOsmosis => True
    | _, _ => False

def physicalDiffusionEstablishment :
    EstablishmentStatusContext PhysicalDiffusionScopeClaim PhysicalDiffusionSource where
  establishedAt
    | .einsteinOneDimensionalGaussianSpread,
        .einstein1905TransitionAndOsmosis => True
    | .einsteinOsmoticStokesCoefficient,
        .einstein1905TransitionAndOsmosis => True
    | .smoluchowskiPersistentMassCancellation,
        .smoluchowski1906PersistentCollision => True
    | .smoluchowskiApproximateLargeParticleSpread,
        .smoluchowski1906PersistentCollision => True
    | .inflationaryComovingDiffusion,
        .lindeLindeMezhlumian1993StochasticInflation => True
    | .inflationaryVolumeBranching,
        .lindeLindeMezhlumian1993StochasticInflation => True
    | _, _ => False

theorem physical_einstein_symmetric_gaussian_diffusion_is_nonvacuous :
    PhysicalEinsteinSymmetricTransitionAt
        physicalEinstein1905TransitionReadout ∧
      physicalEinstein1905TransitionReadout.meanSquareDisplacementValue =
        16 := by
  norm_num [PhysicalEinsteinSymmetricTransitionAt,
    physicalEinstein1905TransitionReadout,
    physicalBrownianDiffusionModel, physicalBrownianDiffusionContext,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    selectedModel, calculationModelAt]
  all_goals rfl

theorem physical_einstein_osmotic_stokes_balance_is_nonvacuous :
    PhysicalEinsteinOsmoticStokesBalanceAt
        physicalEinstein1905OsmoticReadout ∧
      physicalEinstein1905OsmoticReadout.diffusionCoefficientValue = 2 := by
  norm_num [PhysicalEinsteinOsmoticStokesBalanceAt,
    physicalEinstein1905OsmoticReadout,
    physicalEinstein1905TransitionReadout,
    physicalBrownianDiffusionModel, physicalBrownianDiffusionContext,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    selectedModel, calculationModelAt]
  all_goals rfl

theorem physical_smoluchowski_persistent_flight_is_nonvacuous :
    PhysicalSmoluchowskiPersistentFlightAt
        physicalSmoluchowski1906SmallParticleReadout ∧
      physicalSmoluchowski1906SmallParticleReadout.selectedMassDisplacementSquaredValue =
          16 := by
  norm_num [PhysicalSmoluchowskiPersistentFlightAt,
    physicalSmoluchowski1906SmallParticleReadout,
    physicalEinstein1905TransitionReadout,
    physicalSmoluchowskiSmallParticleDiffusionModel,
    physicalSmoluchowskiSmallParticleDiffusionContext,
    physicalBrownianDiffusionContext,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    selectedModel, calculationModelAt]

theorem physical_smoluchowski_large_particle_relaxation_is_nonvacuous :
    PhysicalSmoluchowskiLargeParticleRelaxationAt
        physicalSmoluchowski1906LargeParticleReadout ∧
      physicalSmoluchowski1906LargeParticleReadout.einsteinComparisonSquaredValue =
          27 ∧
        physicalSmoluchowski1906LargeParticleReadout.smoluchowskiComparisonSquaredValue =
            64 := by
  norm_num [PhysicalSmoluchowskiLargeParticleRelaxationAt,
    physicalSmoluchowski1906LargeParticleReadout,
    physicalSmoluchowski1906SmallParticleReadout,
    physicalEinstein1905TransitionReadout,
    physicalSmoluchowskiLargeParticleDiffusionModel,
    physicalSmoluchowskiLargeParticleDiffusionContext,
    physicalBrownianDiffusionContext,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    selectedModel, calculationModelAt]
  all_goals rfl

theorem physical_llm_comoving_hubble_noise_is_nonvacuous :
    PhysicalLLMComovingHubbleNoiseAt
        physicalLLM1993ComovingDiffusionReadout ∧
      physicalLLM1993ComovingDiffusionReadout.diffusionCoefficientValue =
        2 := by
  norm_num [PhysicalLLMComovingHubbleNoiseAt,
    physicalLLM1993ComovingDiffusionReadout,
    physicalEinstein1905TransitionReadout,
    inflationaryDiffusionControlModel, inflationaryDiffusionControlContext,
    physicalBrownianDiffusionContext,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    selectedModel, calculationModelAt]
  exact ⟨rfl, rfl, rfl⟩

theorem physical_llm_physical_volume_branching_is_nonvacuous :
    PhysicalLLMPhysicalVolumeBranchingAt
        physicalLLM1993VolumeBranchingReadout ∧
      physicalLLM1993VolumeBranchingReadout.physicalVolumeBranchingContributionValue =
          24 := by
  norm_num [PhysicalLLMPhysicalVolumeBranchingAt,
    PhysicalLLMComovingHubbleNoiseAt,
    physicalLLM1993VolumeBranchingReadout,
    physicalLLM1993ComovingDiffusionReadout,
    physicalEinstein1905TransitionReadout,
    inflationaryDiffusionControlModel, inflationaryDiffusionControlContext,
    physicalBrownianDiffusionContext,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    selectedModel, calculationModelAt]
  exact ⟨rfl, rfl, rfl⟩

theorem einstein_symmetric_independent_steps_retain_the_factor_two_variance :
    physicalEinstein1905TransitionReadout.stepVarianceValue =
        2 * physicalEinstein1905TransitionReadout.diffusionCoefficientValue *
          physicalEinstein1905TransitionReadout.stepDurationValue ∧
      ¬PhysicalEinsteinSymmetricTransitionAt
          physicalEinsteinSymmetryErasedControl ∧
        ¬PhysicalEinsteinSymmetricTransitionAt
            physicalEinsteinIndependenceErasedControl ∧
          ¬PhysicalEinsteinSymmetricTransitionAt
              physicalEinsteinFactorTwoErasedControl := by
  norm_num [PhysicalEinsteinSymmetricTransitionAt,
    physicalEinsteinSymmetryErasedControl,
    physicalEinsteinIndependenceErasedControl,
    physicalEinsteinFactorTwoErasedControl,
    physicalEinstein1905TransitionReadout,
    physicalBrownianDiffusionModel, physicalBrownianDiffusionContext,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    selectedModel, calculationModelAt]

theorem einstein_gaussian_is_a_one_coordinate_point_source_prediction :
    physicalEinstein1905TransitionReadout.physicalSpatialDimension = 3 ∧
      physicalEinstein1905TransitionReadout.observedCoordinateDimension =
          1 ∧
        ¬PhysicalEinsteinSymmetricTransitionAt
          physicalEinsteinThreeDimensionalProjectionClaimedControl ∧
          ¬PhysicalEinsteinSymmetricTransitionAt
            physicalEinsteinPointSourceErasedControl := by
  norm_num [PhysicalEinsteinSymmetricTransitionAt,
    physicalEinsteinThreeDimensionalProjectionClaimedControl,
    physicalEinsteinPointSourceErasedControl,
    physicalEinstein1905TransitionReadout,
    physicalBrownianDiffusionModel, physicalBrownianDiffusionContext,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    selectedModel, calculationModelAt]

theorem einstein_osmotic_drag_and_molecular_count_are_independent_inputs :
    PhysicalEinsteinOsmoticStokesBalanceAt
        physicalEinstein1905OsmoticReadout ∧
      ¬PhysicalEinsteinOsmoticStokesBalanceAt
        physicalEinsteinOsmoticBalanceErasedControl ∧
        ¬PhysicalEinsteinOsmoticStokesBalanceAt
          physicalEinsteinHydrodynamicRegimeErasedControl ∧
          ¬PhysicalEinsteinOsmoticStokesBalanceAt
            physicalEinsteinMolecularCountErasedControl := by
  constructor
  · exact physical_einstein_osmotic_stokes_balance_is_nonvacuous.1
  · norm_num [PhysicalEinsteinOsmoticStokesBalanceAt,
      physicalEinsteinOsmoticBalanceErasedControl,
      physicalEinsteinHydrodynamicRegimeErasedControl,
      physicalEinsteinMolecularCountErasedControl,
      physicalEinstein1905OsmoticReadout,
      physicalEinstein1905TransitionReadout,
      physicalBrownianDiffusionModel, physicalBrownianDiffusionContext,
      RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
      selectedModel, calculationModelAt]

theorem smoluchowski_finite_imbalance_is_not_exact_impulse_cancellation :
    physicalSmoluchowski1906SmallParticleReadout.finiteCollisionImbalanceRetained =
        true ∧
      physicalSmoluchowski1906SmallParticleReadout.collisionImpulsesCancelExactly =
          false ∧
        ¬PhysicalSmoluchowskiPersistentFlightAt
          physicalSmoluchowskiCollisionCancellationClaimedControl := by
  norm_num [PhysicalSmoluchowskiPersistentFlightAt,
    physicalSmoluchowskiCollisionCancellationClaimedControl,
    physicalSmoluchowski1906SmallParticleReadout,
    physicalEinstein1905TransitionReadout,
    physicalSmoluchowskiSmallParticleDiffusionModel,
    physicalSmoluchowskiSmallParticleDiffusionContext,
    physicalBrownianDiffusionContext,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    selectedModel, calculationModelAt]

theorem smoluchowski_persistence_and_equipartition_cancel_particle_mass :
    physicalSmoluchowski1906SmallParticleReadout.particleMassValue ≠
        physicalSmoluchowski1906SmallParticleReadout.comparisonParticleMassValue ∧
      physicalSmoluchowski1906SmallParticleReadout.selectedMassDisplacementSquaredValue =
        physicalSmoluchowski1906SmallParticleReadout.comparisonMassDisplacementSquaredValue ∧
        ¬PhysicalSmoluchowskiPersistentFlightAt
          physicalSmoluchowskiPersistenceErasedControl ∧
          ¬PhysicalSmoluchowskiPersistentFlightAt
            physicalSmoluchowskiEquipartitionErasedControl ∧
            ¬PhysicalSmoluchowskiPersistentFlightAt
              physicalSmoluchowskiMassCancellationErasedControl := by
  norm_num [PhysicalSmoluchowskiPersistentFlightAt,
    physicalSmoluchowskiPersistenceErasedControl,
    physicalSmoluchowskiEquipartitionErasedControl,
    physicalSmoluchowskiMassCancellationErasedControl,
    physicalSmoluchowski1906SmallParticleReadout,
    physicalEinstein1905TransitionReadout,
    physicalSmoluchowskiSmallParticleDiffusionModel,
    physicalSmoluchowskiSmallParticleDiffusionContext,
    physicalBrownianDiffusionContext,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    selectedModel, calculationModelAt]

theorem smoluchowski_persistent_flight_is_a_controlled_not_exact_model :
    physicalSmoluchowski1906SmallParticleReadout.persistentFlightExactMicroscopicDynamics =
        false ∧
      ¬PhysicalSmoluchowskiPersistentFlightAt
        physicalSmoluchowskiExactMicroscopicPathClaimedControl := by
  norm_num [PhysicalSmoluchowskiPersistentFlightAt,
    physicalSmoluchowskiExactMicroscopicPathClaimedControl,
    physicalSmoluchowski1906SmallParticleReadout,
    physicalEinstein1905TransitionReadout,
    physicalSmoluchowskiSmallParticleDiffusionModel,
    physicalSmoluchowskiSmallParticleDiffusionContext,
    physicalBrownianDiffusionContext,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    selectedModel, calculationModelAt]

theorem smoluchowski_large_particle_prefactor_differs_from_einstein :
    64 * physicalSmoluchowski1906LargeParticleReadout.einsteinComparisonSquaredValue =
        27 * physicalSmoluchowski1906LargeParticleReadout.smoluchowskiComparisonSquaredValue ∧
      physicalSmoluchowski1906LargeParticleReadout.einsteinComparisonSquaredValue <
        physicalSmoluchowski1906LargeParticleReadout.smoluchowskiComparisonSquaredValue ∧
        ¬PhysicalSmoluchowskiLargeParticleRelaxationAt
          physicalSmoluchowskiRelaxationErasedControl ∧
          ¬PhysicalSmoluchowskiLargeParticleRelaxationAt
            physicalSmoluchowskiEinsteinCoefficientConflatedControl := by
  norm_num [PhysicalSmoluchowskiLargeParticleRelaxationAt,
    physicalSmoluchowskiRelaxationErasedControl,
    physicalSmoluchowskiEinsteinCoefficientConflatedControl,
    physicalSmoluchowski1906LargeParticleReadout,
    physicalSmoluchowski1906SmallParticleReadout,
    physicalEinstein1905TransitionReadout,
    physicalSmoluchowskiLargeParticleDiffusionModel,
    physicalSmoluchowskiLargeParticleDiffusionContext,
    physicalBrownianDiffusionContext,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    selectedModel, calculationModelAt]

theorem llm_hubble_kick_noise_and_diffusion_have_distinct_coefficients :
    physicalLLM1993ComovingDiffusionReadout.hubbleStepAmplitudeValue = 1 ∧
      physicalLLM1993ComovingDiffusionReadout.whiteNoiseAmplitudeValue =
          2 ∧
        physicalLLM1993ComovingDiffusionReadout.varianceGrowthRateValue =
            4 ∧
          physicalLLM1993ComovingDiffusionReadout.diffusionCoefficientValue =
              2 ∧
            ¬PhysicalLLMComovingHubbleNoiseAt
                physicalLLMHubbleStepAmplitudeErasedControl ∧
              ¬PhysicalLLMComovingHubbleNoiseAt
                physicalLLMVarianceFactorTwoErasedControl := by
  norm_num [PhysicalLLMComovingHubbleNoiseAt,
    physicalLLMHubbleStepAmplitudeErasedControl,
    physicalLLMVarianceFactorTwoErasedControl,
    physicalLLM1993ComovingDiffusionReadout,
    physicalEinstein1905TransitionReadout,
    inflationaryDiffusionControlModel, inflationaryDiffusionControlContext,
    physicalBrownianDiffusionContext,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    selectedModel, calculationModelAt]

theorem llm_stratonovich_convention_and_comoving_measure_are_independent :
    physicalLLM1993ComovingDiffusionReadout.stochasticConventionValue =
        (1 / 2 : Real) ∧
      ¬PhysicalLLMComovingHubbleNoiseAt
        physicalLLMItoConventionSubstitutedControl ∧
        ¬PhysicalLLMComovingHubbleNoiseAt
          physicalLLMComovingAndPhysicalMeasureConflatedControl := by
  norm_num [PhysicalLLMComovingHubbleNoiseAt,
    physicalLLMItoConventionSubstitutedControl,
    physicalLLMComovingAndPhysicalMeasureConflatedControl,
    physicalLLM1993ComovingDiffusionReadout,
    physicalEinstein1905TransitionReadout,
    inflationaryDiffusionControlModel, inflationaryDiffusionControlContext,
    physicalBrownianDiffusionContext,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    selectedModel, calculationModelAt]
  all_goals simp_all

theorem llm_comoving_diffusion_does_not_automatically_branch :
    PhysicalLLMComovingHubbleNoiseAt
        physicalLLM1993ComovingDiffusionReadout ∧
      ¬PhysicalLLMPhysicalVolumeBranchingAt
        physicalLLM1993ComovingDiffusionReadout ∧
        ¬PhysicalLLMPhysicalVolumeBranchingAt
          physicalLLMBranchingErasedControl := by
  constructor
  · exact physical_llm_comoving_hubble_noise_is_nonvacuous.1
  · norm_num [PhysicalLLMPhysicalVolumeBranchingAt,
      PhysicalLLMComovingHubbleNoiseAt,
      physicalLLMBranchingErasedControl,
      physicalLLM1993VolumeBranchingReadout,
      physicalLLM1993ComovingDiffusionReadout,
      physicalEinstein1905TransitionReadout,
      inflationaryDiffusionControlModel, inflationaryDiffusionControlContext,
      physicalBrownianDiffusionContext,
      RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
      selectedModel, calculationModelAt]

theorem llm_physical_volume_reproduction_adds_three_hubble_density :
    physicalLLM1993VolumeBranchingReadout.physicalVolumeBranchingContributionValue =
      3 * physicalLLM1993VolumeBranchingReadout.hubbleValue *
        physicalLLM1993VolumeBranchingReadout.physicalVolumeDensityValue ∧
      physicalLLM1993VolumeBranchingReadout.comovingDensityDerivativeValue =
          5 ∧
        physicalLLM1993VolumeBranchingReadout.physicalVolumeDensityDerivativeValue =
            29 := by
  norm_num [physicalLLM1993VolumeBranchingReadout,
    physicalLLM1993ComovingDiffusionReadout,
    physicalEinstein1905TransitionReadout]

theorem llm_clock_independence_and_planck_boundary_remain_unestablished :
    ¬PhysicalLLMPhysicalVolumeBranchingAt
        physicalLLMClockIndependenceClaimedControl ∧
      ¬PhysicalLLMComovingHubbleNoiseAt
        physicalLLMPlanckBoundaryResolvedControl ∧
        physicalDiffusionPossibility.TentativeAt
          physicalDiffusionEstablishment
          .clockIndependentStationaryVolumeDistribution
            .lindeLindeMezhlumian1993StochasticInflation ∧
          physicalDiffusionPossibility.TentativeAt
            physicalDiffusionEstablishment .resolvedPlanckBoundaryDynamics
              .lindeLindeMezhlumian1993StochasticInflation := by
  norm_num [PhysicalLLMPhysicalVolumeBranchingAt,
    PhysicalLLMComovingHubbleNoiseAt,
    physicalLLMClockIndependenceClaimedControl,
    physicalLLMPlanckBoundaryResolvedControl,
    physicalLLM1993VolumeBranchingReadout,
    physicalLLM1993ComovingDiffusionReadout,
    physicalEinstein1905TransitionReadout,
    inflationaryDiffusionControlModel, inflationaryDiffusionControlContext,
    physicalBrownianDiffusionContext,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    PossibilityStatusContext.TentativeAt,
    physicalDiffusionPossibility, physicalDiffusionEstablishment,
    selectedModel, calculationModelAt]

theorem symmetric_transitions_persistent_flights_and_hubble_noise_are_distinct :
    physicalEinstein1905TransitionReadout.source ≠
        physicalSmoluchowski1906SmallParticleReadout.source ∧
      physicalSmoluchowski1906SmallParticleReadout.source ≠
          physicalLLM1993ComovingDiffusionReadout.source ∧
        physicalEinstein1905TransitionReadout.mechanism ≠
            physicalSmoluchowski1906SmallParticleReadout.mechanism ∧
          physicalSmoluchowski1906SmallParticleReadout.mechanism ≠
              physicalLLM1993ComovingDiffusionReadout.mechanism ∧
            physicalSmoluchowski1906SmallParticleReadout.model.regime ≠
              physicalSmoluchowski1906LargeParticleReadout.model.regime := by
  simp [physicalEinstein1905TransitionReadout,
    physicalSmoluchowski1906SmallParticleReadout,
    physicalSmoluchowski1906LargeParticleReadout,
    physicalLLM1993ComovingDiffusionReadout,
    physicalSmoluchowskiSmallParticleDiffusionModel,
    physicalSmoluchowskiSmallParticleDiffusionContext,
    physicalSmoluchowskiLargeParticleDiffusionModel,
    physicalSmoluchowskiLargeParticleDiffusionContext,
    selectedModel, calculationModelAt]

theorem diffusion_source_overclaims_remain_epistemically_open :
    physicalDiffusionPossibility.TentativeAt physicalDiffusionEstablishment
        .persistentFlightExactMicroscopicDynamics
          .smoluchowski1906PersistentCollision ∧
      physicalDiffusionPossibility.TentativeAt physicalDiffusionEstablishment
          .universalUnqualifiedHydrodynamicDrag
            .einstein1905TransitionAndOsmosis ∧
        ¬physicalDiffusionEstablishment.establishedAt
            .exactCollisionImpulseCancellation
              .smoluchowski1906PersistentCollision ∧
          ¬physicalDiffusionEstablishment.establishedAt
              .exactSmoluchowskiEinsteinCoefficientAgreement
                .smoluchowski1906PersistentCollision ∧
            ¬physicalDiffusionEstablishment.establishedAt
                .ordinaryComovingDiffusionAutomaticallyBranches
                  .lindeLindeMezhlumian1993StochasticInflation := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalDiffusionPossibility, physicalDiffusionEstablishment]

theorem
    diffusion_sources_distinguish_gaussian_osmotic_persistence_hubble_noise_and_volume_branching :
    PhysicalEinsteinSymmetricTransitionAt
        physicalEinstein1905TransitionReadout ∧
      PhysicalEinsteinOsmoticStokesBalanceAt
          physicalEinstein1905OsmoticReadout ∧
        PhysicalSmoluchowskiPersistentFlightAt
            physicalSmoluchowski1906SmallParticleReadout ∧
          PhysicalSmoluchowskiLargeParticleRelaxationAt
              physicalSmoluchowski1906LargeParticleReadout ∧
            PhysicalLLMComovingHubbleNoiseAt
                physicalLLM1993ComovingDiffusionReadout ∧
              PhysicalLLMPhysicalVolumeBranchingAt
                  physicalLLM1993VolumeBranchingReadout ∧
                ¬PhysicalLLMPhysicalVolumeBranchingAt
                    physicalLLM1993ComovingDiffusionReadout ∧
                  physicalSmoluchowski1906LargeParticleReadout.einsteinComparisonSquaredValue <
                    physicalSmoluchowski1906LargeParticleReadout.smoluchowskiComparisonSquaredValue ∧
                    physicalDiffusionPossibility.TentativeAt
                        physicalDiffusionEstablishment
                        .resolvedPlanckBoundaryDynamics
                          .lindeLindeMezhlumian1993StochasticInflation := by
  exact ⟨physical_einstein_symmetric_gaussian_diffusion_is_nonvacuous.1,
    physical_einstein_osmotic_stokes_balance_is_nonvacuous.1,
    physical_smoluchowski_persistent_flight_is_nonvacuous.1,
    physical_smoluchowski_large_particle_relaxation_is_nonvacuous.1,
    physical_llm_comoving_hubble_noise_is_nonvacuous.1,
    physical_llm_physical_volume_branching_is_nonvacuous.1,
    llm_comoving_diffusion_does_not_automatically_branch.2.1,
    smoluchowski_large_particle_prefactor_differs_from_einstein.2.1,
    llm_clock_independence_and_planck_boundary_remain_unestablished.2.2.2⟩

end

end Countermodels

end RandomDisplacementDiffusionContext

end PhysicsLogic.Framework
