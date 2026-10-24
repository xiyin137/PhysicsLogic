import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.Dynamics
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic

/-!
# Complete-Integral Dynamics

Hamilton 1834 and Jacobi 1837 independently realize the same narrow
technical inference. A selected scalar function satisfies a selected
first-order characteristic equation, and its selected parameter family is
complete for reconstruction. Separate
paper-local calculations identify configuration derivatives with momentum
data and parameter derivatives with trajectory-selection constants. Further
paper-local calculations show that the selected trajectory solves the
selected dynamics and that the family supplies complete motion integrals.

The framework does not define an action, Hamiltonian, symplectic form,
canonical transformation, energy conservation, endpoint equation, Kepler
orbit, or general characteristic ODE system. Those remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.Dynamics
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uDescription uSystem uConfiguration uMotion uMomentum uTime
  uScalarFunction uEquation uParameterFamily uConstantFamily uRegime
  uTheory uWorld uDerivation

/--
The selected complete-integral data used before reconstructing a motion. This
proof-free structure contains no claim that the characteristic solves the
first-order equation, that the parameter family is complete, or that the
selected motion has been recovered.
-/
structure CompleteIntegralReconstructionConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Configuration : Type uConfiguration)
    (Motion : Type uMotion)
    (Momentum : Type uMomentum)
    (Time : Type uTime)
    (ScalarFunction : Type uScalarFunction)
    (Equation : Type uEquation)
    (ParameterFamily : Type uParameterFamily)
    (ConstantFamily : Type uConstantFamily)
    (Regime : Type uRegime) where
  description : Description
  system : System
  initialConfiguration : Configuration
  finalConfiguration : Configuration
  motion : Motion
  momentum : Momentum
  elapsedTime : Time
  characteristic : ScalarFunction
  equation : Equation
  parameters : ParameterFamily
  constants : ConstantFamily
  regime : Regime

/--
The selected motion and complete motion-integral family obtained from one
complete-integral reconstruction route.
-/
structure CompleteMotionReconstructionPhenomenon
    (Description : Type uDescription)
    (System : Type uSystem)
    (Motion : Type uMotion)
    (ScalarFunction : Type uScalarFunction)
    (ParameterFamily : Type uParameterFamily)
    (ConstantFamily : Type uConstantFamily)
    (Regime : Type uRegime) where
  description : Description
  system : System
  motion : Motion
  characteristic : ScalarFunction
  parameters : ParameterFamily
  constants : ConstantFamily
  regime : Regime

structure CompleteIntegralDynamicsModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (Configuration : Type uConfiguration)
    (Motion : Type uMotion)
    (Momentum : Type uMomentum)
    (Time : Type uTime)
    (ScalarFunction : Type uScalarFunction)
    (Equation : Type uEquation)
    (ParameterFamily : Type uParameterFamily)
    (ConstantFamily : Type uConstantFamily)
    (Regime : Type uRegime) where
  description : Description
  system : System
  initialConfiguration : Configuration
  finalConfiguration : Configuration
  motion : Motion
  momentum : Momentum
  elapsedTime : Time
  characteristic : ScalarFunction
  equation : Equation
  parameters : ParameterFamily
  constants : ConstantFamily
  regime : Regime
  validAt : Description -> Regime -> Prop
  systemDescribedByAt : System -> Description -> Regime -> Prop
  evolvesAt :
    Time -> Configuration -> Configuration -> System -> Regime -> Prop
  firstOrderEquationForAt :
    Equation -> ScalarFunction -> System -> Regime -> Prop
  parameterFamilyCompleteAt :
    ScalarFunction -> Equation -> ParameterFamily -> Regime -> Prop
  configurationDerivativeRepresentsMomentumAt :
    ScalarFunction -> Configuration -> Momentum -> Regime -> Prop
  parameterDerivativesSelectMotionAt :
    ScalarFunction -> ParameterFamily -> ConstantFamily -> Motion ->
      Regime -> Prop
  selectedMotionSolvesDynamicsAt :
    Motion -> System -> Description -> Regime -> Prop
  completeMotionIntegralsAt :
    ScalarFunction -> ParameterFamily -> ConstantFamily -> System ->
      Regime -> Prop

/--
Proof-free source constraint for one paper-local complete-integral
derivation. It stores the exact selected model, a typed derivation token, and
the proposition-valued interpretation of that token, but no proof that the
derivation obtains and no reconstructed-motion output.
-/
structure CompleteIntegralDynamicsSourceConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Configuration : Type uConfiguration)
    (Motion : Type uMotion)
    (Momentum : Type uMomentum)
    (Time : Type uTime)
    (ScalarFunction : Type uScalarFunction)
    (Equation : Type uEquation)
    (ParameterFamily : Type uParameterFamily)
    (ConstantFamily : Type uConstantFamily)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    CompleteIntegralDynamicsModel
      Description System Configuration Motion Momentum Time ScalarFunction
        Equation ParameterFamily ConstantFamily Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

namespace CompleteIntegralDynamicsModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Configuration : Type uConfiguration}
  {Motion : Type uMotion}
  {Momentum : Type uMomentum}
  {Time : Type uTime}
  {ScalarFunction : Type uScalarFunction}
  {Equation : Type uEquation}
  {ParameterFamily : Type uParameterFamily}
  {ConstantFamily : Type uConstantFamily}
  {Regime : Type uRegime}
  (model :
    CompleteIntegralDynamicsModel
      Description System Configuration Motion Momentum Time ScalarFunction
        Equation ParameterFamily ConstantFamily Regime)

/--
The complete-integral route is physically active when the selected evolution,
equation, complete parameter family, both derivative readouts, recovered
motion, and complete family of motion integrals all hold at the retained
physical indices.
-/
def NonvacuousCompleteIntegralDynamicsAt : Prop :=
  model.validAt model.description model.regime ∧
    model.systemDescribedByAt model.system model.description model.regime ∧
      model.evolvesAt model.elapsedTime model.initialConfiguration
          model.finalConfiguration model.system model.regime ∧
        model.firstOrderEquationForAt
            model.equation model.characteristic model.system model.regime ∧
          model.parameterFamilyCompleteAt
              model.characteristic model.equation model.parameters model.regime ∧
            model.configurationDerivativeRepresentsMomentumAt
                model.characteristic model.finalConfiguration model.momentum
                  model.regime ∧
              model.parameterDerivativesSelectMotionAt
                  model.characteristic model.parameters model.constants
                    model.motion model.regime ∧
                model.selectedMotionSolvesDynamicsAt
                    model.motion model.system model.description model.regime ∧
                  model.completeMotionIntegralsAt
                    model.characteristic model.parameters model.constants
                      model.system model.regime

def selectedCompleteIntegralReconstructionConstraint :
    CompleteIntegralReconstructionConstraint
      Description System Configuration Motion Momentum Time ScalarFunction
        Equation ParameterFamily ConstantFamily Regime where
  description := model.description
  system := model.system
  initialConfiguration := model.initialConfiguration
  finalConfiguration := model.finalConfiguration
  motion := model.motion
  momentum := model.momentum
  elapsedTime := model.elapsedTime
  characteristic := model.characteristic
  equation := model.equation
  parameters := model.parameters
  constants := model.constants
  regime := model.regime

/-- Exact proof-free source constraint selected by a model and derivation. -/
def selectedCompleteIntegralDynamicsSourceConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    CompleteIntegralDynamicsSourceConstraint
      Description System Configuration Motion Momentum Time ScalarFunction
        Equation ParameterFamily ConstantFamily Regime Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedCompleteMotionReconstructionPhenomenon :
    CompleteMotionReconstructionPhenomenon
      Description System Motion ScalarFunction ParameterFamily ConstantFamily
        Regime where
  description := model.description
  system := model.system
  motion := model.motion
  characteristic := model.characteristic
  parameters := model.parameters
  constants := model.constants
  regime := model.regime

/-- The reconstructed-motion output, separated from the route deriving it. -/
def CompleteMotionReconstructionAt : Prop :=
  model.selectedMotionSolvesDynamicsAt
      model.motion model.system model.description model.regime ∧
    model.completeMotionIntegralsAt
      model.characteristic model.parameters model.constants model.system
        model.regime

end CompleteIntegralDynamicsModel

structure CompleteIntegralDynamicsTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Configuration : Type uConfiguration)
    (Motion : Type uMotion)
    (Momentum : Type uMomentum)
    (Time : Type uTime)
    (ScalarFunction : Type uScalarFunction)
    (Equation : Type uEquation)
    (ParameterFamily : Type uParameterFamily)
    (ConstantFamily : Type uConstantFamily)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    CompleteIntegralDynamicsModel
      Description System Configuration Motion Momentum Time ScalarFunction
        Equation ParameterFamily ConstantFamily Regime

structure CompleteIntegralDynamicsWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Configuration : Type uConfiguration)
    (Motion : Type uMotion)
    (Momentum : Type uMomentum)
    (Time : Type uTime)
    (ScalarFunction : Type uScalarFunction)
    (Equation : Type uEquation)
    (ParameterFamily : Type uParameterFamily)
    (ConstantFamily : Type uConstantFamily)
    (Regime : Type uRegime) where
  world : World
  model :
    CompleteIntegralDynamicsModel
      Description System Configuration Motion Momentum Time ScalarFunction
        Equation ParameterFamily ConstantFamily Regime

inductive CompleteIntegralDynamicsClaim where
  | selectedCompleteIntegralSemantics
  | validDescription
  | selectedSystem
  | selectedEvolution
  | selectedFirstOrderEquation
  | completeParameterFamily
  | completeIntegral
  | momentumReadoutCalculation
  | representedMomentum
  | parameterSelectionCalculation
  | selectedMotion
  | dynamicsRecoveryCalculation
  | motionSolvesDynamics
  | completenessCalculation
  | completeMotionIntegrals
  | routeApplicable
  | establishedCompleteIntegralDynamics
deriving DecidableEq, Repr

structure CompleteIntegralDynamicsInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Configuration : Type uConfiguration)
    (Motion : Type uMotion)
    (Momentum : Type uMomentum)
    (Time : Type uTime)
    (ScalarFunction : Type uScalarFunction)
    (Equation : Type uEquation)
    (ParameterFamily : Type uParameterFamily)
    (ConstantFamily : Type uConstantFamily)
    (Regime : Type uRegime) where
  theoryUsesCompleteIntegralModel :
    Theory ->
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime -> Prop
  completeIntegralModelRepresentsWorld :
    CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      CompleteIntegralDynamicsModel
          Description System Configuration Motion Momentum Time ScalarFunction
            Equation ParameterFamily ConstantFamily Regime ->
        CompleteIntegralDynamicsClaim -> Prop
  physicalClaim :
    World ->
      CompleteIntegralDynamicsModel
          Description System Configuration Motion Momentum Time ScalarFunction
            Equation ParameterFamily ConstantFamily Regime ->
        CompleteIntegralDynamicsClaim -> Prop

structure CompleteIntegralDynamicsContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (Configuration : Type uConfiguration)
    (Motion : Type uMotion)
    (Momentum : Type uMomentum)
    (Time : Type uTime)
    (ScalarFunction : Type uScalarFunction)
    (Equation : Type uEquation)
    (ParameterFamily : Type uParameterFamily)
    (ConstantFamily : Type uConstantFamily)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedInitialConfiguration : Configuration
  selectedFinalConfiguration : Configuration
  selectedMotion : Motion
  selectedMomentum : Momentum
  selectedElapsedTime : Time
  selectedCharacteristic : ScalarFunction
  selectedEquation : Equation
  selectedParameters : ParameterFamily
  selectedConstants : ConstantFamily
  selectedRegime : Regime
  validAt : Description -> Regime -> Prop
  systemDescribedByAt : System -> Description -> Regime -> Prop
  evolvesAt :
    Time -> Configuration -> Configuration -> System -> Regime -> Prop
  firstOrderEquationForAt :
    Equation -> ScalarFunction -> System -> Regime -> Prop
  parameterFamilyCompleteAt :
    ScalarFunction -> Equation -> ParameterFamily -> Regime -> Prop
  configurationDerivativeRepresentsMomentumAt :
    ScalarFunction -> Configuration -> Momentum -> Regime -> Prop
  parameterDerivativesSelectMotionAt :
    ScalarFunction -> ParameterFamily -> ConstantFamily -> Motion ->
      Regime -> Prop
  selectedMotionSolvesDynamicsAt :
    Motion -> System -> Description -> Regime -> Prop
  completeMotionIntegralsAt :
    ScalarFunction -> ParameterFamily -> ConstantFamily -> System ->
      Regime -> Prop

namespace CompleteIntegralDynamicsContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Configuration : Type uConfiguration}
  {Motion : Type uMotion}
  {Momentum : Type uMomentum}
  {Time : Type uTime}
  {ScalarFunction : Type uScalarFunction}
  {Equation : Type uEquation}
  {ParameterFamily : Type uParameterFamily}
  {ConstantFamily : Type uConstantFamily}
  {Regime : Type uRegime}
  (context :
    CompleteIntegralDynamicsContext
      Description System Configuration Motion Momentum Time ScalarFunction
        Equation ParameterFamily ConstantFamily Regime)

def modelAt :
    CompleteIntegralDynamicsModel
      Description System Configuration Motion Momentum Time ScalarFunction
        Equation ParameterFamily ConstantFamily Regime where
  description := context.selectedDescription
  system := context.selectedSystem
  initialConfiguration := context.selectedInitialConfiguration
  finalConfiguration := context.selectedFinalConfiguration
  motion := context.selectedMotion
  momentum := context.selectedMomentum
  elapsedTime := context.selectedElapsedTime
  characteristic := context.selectedCharacteristic
  equation := context.selectedEquation
  parameters := context.selectedParameters
  constants := context.selectedConstants
  regime := context.selectedRegime
  validAt := context.validAt
  systemDescribedByAt := context.systemDescribedByAt
  evolvesAt := context.evolvesAt
  firstOrderEquationForAt := context.firstOrderEquationForAt
  parameterFamilyCompleteAt := context.parameterFamilyCompleteAt
  configurationDerivativeRepresentsMomentumAt :=
    context.configurationDerivativeRepresentsMomentumAt
  parameterDerivativesSelectMotionAt :=
    context.parameterDerivativesSelectMotionAt
  selectedMotionSolvesDynamicsAt := context.selectedMotionSolvesDynamicsAt
  completeMotionIntegralsAt := context.completeMotionIntegralsAt

def SelectedCompleteIntegralSemanticsAt
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) : Prop :=
  model = context.modelAt

def toParadigmDynamics
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) :
    Dynamics Configuration Time where
  evolves time initial final :=
    model.evolvesAt time initial final model.system model.regime

/-- A complete integral requires both the selected first-order equation and
enough parameter content for reconstruction. The two obligations are kept
separate because neither paper treats a bare PDE solution as complete. -/
def CompleteIntegralAt
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) : Prop :=
  model.firstOrderEquationForAt
      model.equation model.characteristic model.system model.regime ∧
    model.parameterFamilyCompleteAt
      model.characteristic model.equation model.parameters model.regime

def CompleteIntegralSetupAt
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) : Prop :=
  context.SelectedCompleteIntegralSemanticsAt model ∧
    model.validAt model.description model.regime ∧
      model.systemDescribedByAt model.system model.description model.regime ∧
      (toParadigmDynamics model).evolves
        model.elapsedTime model.initialConfiguration model.finalConfiguration ∧
      model.firstOrderEquationForAt
        model.equation model.characteristic model.system model.regime ∧
      model.parameterFamilyCompleteAt
        model.characteristic model.equation model.parameters model.regime

def MomentumReadoutCalculationAt
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) : Prop :=
  context.CompleteIntegralSetupAt model ->
    model.configurationDerivativeRepresentsMomentumAt
      model.characteristic model.finalConfiguration model.momentum model.regime

def ParameterSelectionCalculationAt
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) : Prop :=
  context.CompleteIntegralSetupAt model ->
    model.parameterDerivativesSelectMotionAt
      model.characteristic model.parameters model.constants model.motion
        model.regime

def DynamicsRecoveryCalculationAt
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) : Prop :=
  context.CompleteIntegralSetupAt model ->
    model.configurationDerivativeRepresentsMomentumAt
        model.characteristic model.finalConfiguration model.momentum
          model.regime ->
      model.parameterDerivativesSelectMotionAt
          model.characteristic model.parameters model.constants model.motion
            model.regime ->
        model.selectedMotionSolvesDynamicsAt
          model.motion model.system model.description model.regime

def CompletenessCalculationAt
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) : Prop :=
  context.CompleteIntegralSetupAt model ->
    model.selectedMotionSolvesDynamicsAt
        model.motion model.system model.description model.regime ->
      model.completeMotionIntegralsAt
        model.characteristic model.parameters model.constants model.system
          model.regime

def CompleteIntegralDynamicsRouteApplicableAt
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) : Prop :=
  context.CompleteIntegralSetupAt model ∧
    context.MomentumReadoutCalculationAt model ∧
      context.ParameterSelectionCalculationAt model ∧
        context.DynamicsRecoveryCalculationAt model ∧
          context.CompletenessCalculationAt model

/-!
The structural projection is route-bounded. A selected motion and a family of
motion integrals can be declared independently, but they are explained here
only when the exact complete-integral setup and all four paper-local
calculation contracts form the applicable route. The constraint contains no
reconstruction output and no uniqueness premise.
-/
def toStructuralExplanationContext
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) :
    StructuralExplanationContext
      (CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime)
      (CompleteIntegralReconstructionConstraint
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime)
      (CompleteMotionReconstructionPhenomenon
        Description System Motion ScalarFunction ParameterFamily ConstantFamily
          Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedCompleteIntegralReconstructionConstraint ∧
        regime = model.regime ∧
          context.CompleteIntegralDynamicsRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedCompleteMotionReconstructionPhenomenon ∧
        regime = model.regime ∧
          candidate.CompleteMotionReconstructionAt

/-!
The source-sensitive projection additionally requires one realized typed
paper derivation. The exact physical route and explained phenomenon remain
those of the ordinary complete-integral projection.
-/
def toSourceStructuralExplanationContext
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime)
      (CompleteIntegralDynamicsSourceConstraint
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime Derivation)
      (CompleteMotionReconstructionPhenomenon
        Description System Motion ScalarFunction ParameterFamily ConstantFamily
          Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedCompleteIntegralDynamicsSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedCompleteIntegralReconstructionConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/--
The complete selected route structurally explains the recovered motion and
complete family of motion integrals, but not deterministic uniqueness.
-/
def RouteStructuralCompleteIntegralReconstructionExplanationAt
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedCompleteMotionReconstructionPhenomenon model.regime

/-- Source-sensitive explanation by one typed paper-local derivation. -/
def SourceStructuralCompleteIntegralReconstructionExplanationAt
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedCompleteMotionReconstructionPhenomenon model.regime

def EstablishedCompleteIntegralDynamicsAt
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) : Prop :=
  context.SelectedCompleteIntegralSemanticsAt model ∧
    model.NonvacuousCompleteIntegralDynamicsAt

theorem established_complete_integral_dynamics_iff_selected_semantics_and_nonvacuous
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime} :
    context.EstablishedCompleteIntegralDynamicsAt model ↔
      context.SelectedCompleteIntegralSemanticsAt model ∧
        model.NonvacuousCompleteIntegralDynamicsAt := by
  rfl

def ClaimHoldsAt
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) :
    CompleteIntegralDynamicsClaim -> Prop
  | .selectedCompleteIntegralSemantics =>
      context.SelectedCompleteIntegralSemanticsAt model
  | .validDescription => model.validAt model.description model.regime
  | .selectedSystem =>
      model.systemDescribedByAt model.system model.description model.regime
  | .selectedEvolution =>
      (toParadigmDynamics model).evolves
        model.elapsedTime model.initialConfiguration model.finalConfiguration
  | .selectedFirstOrderEquation =>
      model.firstOrderEquationForAt
        model.equation model.characteristic model.system model.regime
  | .completeParameterFamily =>
      model.parameterFamilyCompleteAt
        model.characteristic model.equation model.parameters model.regime
  | .completeIntegral =>
      CompleteIntegralAt model
  | .momentumReadoutCalculation =>
      context.MomentumReadoutCalculationAt model
  | .representedMomentum =>
      model.configurationDerivativeRepresentsMomentumAt
        model.characteristic model.finalConfiguration model.momentum model.regime
  | .parameterSelectionCalculation =>
      context.ParameterSelectionCalculationAt model
  | .selectedMotion =>
      model.parameterDerivativesSelectMotionAt
        model.characteristic model.parameters model.constants model.motion
          model.regime
  | .dynamicsRecoveryCalculation =>
      context.DynamicsRecoveryCalculationAt model
  | .motionSolvesDynamics =>
      model.selectedMotionSolvesDynamicsAt
        model.motion model.system model.description model.regime
  | .completenessCalculation => context.CompletenessCalculationAt model
  | .completeMotionIntegrals =>
      model.completeMotionIntegralsAt
        model.characteristic model.parameters model.constants model.system
          model.regime
  | .routeApplicable =>
      context.CompleteIntegralDynamicsRouteApplicableAt model
  | .establishedCompleteIntegralDynamics =>
      context.EstablishedCompleteIntegralDynamicsAt model

def completeIntegralTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) :
    CompleteIntegralDynamicsTheory
      Theory Description System Configuration Motion Momentum Time
        ScalarFunction Equation ParameterFamily ConstantFamily Regime :=
  ⟨theory, model⟩

def completeIntegralWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) :
    CompleteIntegralDynamicsWorld
      World Description System Configuration Motion Momentum Time
        ScalarFunction Equation ParameterFamily ConstantFamily Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CompleteIntegralDynamicsInterpretation
        Theory World Description System Configuration Motion Momentum Time
          ScalarFunction Equation ParameterFamily ConstantFamily Regime) :
    TheoryModelContext
      (CompleteIntegralDynamicsWorld
        World Description System Configuration Motion Momentum Time
          ScalarFunction Equation ParameterFamily ConstantFamily Regime)
      (CompleteIntegralDynamicsTheory
        Theory Description System Configuration Motion Momentum Time
          ScalarFunction Equation ParameterFamily ConstantFamily Regime)
      (CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime)
      CompleteIntegralDynamicsClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedCompleteIntegralSemanticsAt model ∧
        context.CompleteIntegralSetupAt model ∧
          interpretation.theoryUsesCompleteIntegralModel theory.theory model
  represents model world _ :=
    model = world.model ∧
      context.SelectedCompleteIntegralSemanticsAt model ∧
        context.CompleteIntegralSetupAt model ∧
          interpretation.completeIntegralModelRepresentsWorld model world.world
  modelEntails model claim _ :=
    context.SelectedCompleteIntegralSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesCompleteIntegralModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.completeIntegralModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CompleteIntegralDynamicsInterpretation
        Theory World Description System Configuration Motion Momentum Time
          ScalarFunction Equation ParameterFamily ConstantFamily Regime)
    (theory : Theory) (world : World)
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (completeIntegralTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (completeIntegralWorldAt world model) ()

def TheoryModelGroundedCompleteIntegralDynamicsAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CompleteIntegralDynamicsInterpretation
        Theory World Description System Configuration Motion Momentum Time
          ScalarFunction Equation ParameterFamily ConstantFamily Regime)
    (theory : Theory) (world : World)
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) : Prop :=
  context.EstablishedCompleteIntegralDynamicsAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CompleteIntegralDynamicsInterpretation
        Theory World Description System Configuration Motion Momentum Time
          ScalarFunction Equation ParameterFamily ConstantFamily Regime)
    {theory : Theory} {world : World}
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (selected : context.SelectedCompleteIntegralSemanticsAt model)
    (setup : context.CompleteIntegralSetupAt model)
    (theoryUse :
      interpretation.theoryUsesCompleteIntegralModel theory model)
    (worldRepresentation :
      interpretation.completeIntegralModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.ClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      forall claim,
        context.ClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (completeIntegralTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (completeIntegralWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem inputs_make_complete_integral_route_applicable
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (setup : context.CompleteIntegralSetupAt model)
    (momentum : context.MomentumReadoutCalculationAt model)
    (selection : context.ParameterSelectionCalculationAt model)
    (dynamics : context.DynamicsRecoveryCalculationAt model)
    (completeness : context.CompletenessCalculationAt model) :
    context.CompleteIntegralDynamicsRouteApplicableAt model :=
  ⟨setup, momentum, selection, dynamics, completeness⟩

theorem applicable_route_establishes_complete_integral_dynamics
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (route : context.CompleteIntegralDynamicsRouteApplicableAt model) :
    context.EstablishedCompleteIntegralDynamicsAt model := by
  obtain ⟨setup, momentumCalculation, selectionCalculation,
    dynamicsCalculation, completenessCalculation⟩ := route
  obtain ⟨selected, valid, described, evolution, equation, completeFamily⟩ :=
    setup
  have setup : context.CompleteIntegralSetupAt model :=
    ⟨selected, valid, described, evolution, equation, completeFamily⟩
  have momentum := momentumCalculation setup
  have selection := selectionCalculation setup
  have solves := dynamicsCalculation setup momentum selection
  have complete := completenessCalculation setup solves
  exact
    ⟨selected, valid, described, evolution, equation, completeFamily,
      momentum, selection, solves, complete⟩

/--
The selected complete-integral constraint necessitates the reconstructed
motion and complete motion-integral family. This isolates the shared bridge
used by both ordinary and source-sensitive explanations.
-/
theorem
    selected_complete_integral_constraint_necessitates_reconstruction_outputs
    (model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime) :
    (context.toStructuralExplanationContext model)
      |>.ConstraintNecessitates
        model.selectedCompleteIntegralReconstructionConstraint
          model.selectedCompleteMotionReconstructionPhenomenon model.regime := by
  intro candidate satisfied
  rcases satisfied with
    ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
  rcases candidateRoute with
    ⟨setup, momentumCalculation, selectionCalculation,
      dynamicsCalculation, completenessCalculation⟩
  have momentum := momentumCalculation setup
  have selection := selectionCalculation setup
  have solves := dynamicsCalculation setup momentum selection
  have complete := completenessCalculation setup solves
  exact ⟨rfl, rfl, rfl, solves, complete⟩

/--
The complete-integral setup and calculation contracts necessitate the selected
reconstructed motion. The proof applies each calculation in source order and
does not consume the output-led established endpoint.
-/
theorem applicable_route_realizes_structural_complete_integral_reconstruction
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (route : context.CompleteIntegralDynamicsRouteApplicableAt model) :
    context.RouteStructuralCompleteIntegralReconstructionExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedCompleteIntegralReconstructionConstraint
        model.selectedCompleteMotionReconstructionPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, route⟩
  · exact
      context.selected_complete_integral_constraint_necessitates_reconstruction_outputs
        model

/--
A realized paper derivation and the raw applicable route explain the selected
reconstruction without consuming an established or nonvacuous endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_structural_complete_integral_reconstruction
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.CompleteIntegralDynamicsRouteApplicableAt model) :
    context.SourceStructuralCompleteIntegralReconstructionExplanationAt model
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedCompleteIntegralDynamicsSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedCompleteMotionReconstructionPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized, ⟨rfl, rfl, rfl, route⟩⟩
  · intro candidate satisfied
    exact
      context
        |>.selected_complete_integral_constraint_necessitates_reconstruction_outputs
          model candidate satisfied.2.2.2.2

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_complete_integral_reconstruction_explanation_exposes_derivation
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralCompleteIntegralReconstructionExplanationAt model
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary complete-
integral reconstruction explanation.
-/
theorem
    source_structural_complete_integral_reconstruction_explanation_entails_ordinary_explanation
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralCompleteIntegralReconstructionExplanationAt model
        sourceDerivation derivationObtains) :
    context.RouteStructuralCompleteIntegralReconstructionExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  have ordinarySatisfies := satisfied.2.2.2.2
  exact
    context.applicable_route_realizes_structural_complete_integral_reconstruction
      ordinarySatisfies.2.2.2

/-- Structural explanation entails both selected reconstruction outputs. -/
theorem structural_complete_integral_reconstruction_entails_outputs
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (explanation :
      context.RouteStructuralCompleteIntegralReconstructionExplanationAt
        model) :
    model.CompleteMotionReconstructionAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedCompleteMotionReconstructionPhenomenon model.regime
          explanation
  exact obtains.2.2.2

/-- Source-sensitive explanation entails both reconstruction outputs. -/
theorem source_structural_complete_integral_reconstruction_entails_outputs
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralCompleteIntegralReconstructionExplanationAt model
        sourceDerivation derivationObtains) :
    model.CompleteMotionReconstructionAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedCompleteMotionReconstructionPhenomenon model.regime
        explanation
  exact obtains.2.2.2

theorem established_complete_integral_dynamics_exhibits_nonvacuous_reconstruction
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (established : context.EstablishedCompleteIntegralDynamicsAt model) :
    model.NonvacuousCompleteIntegralDynamicsAt :=
  established.2

theorem established_complete_integral_dynamics_realizes_every_shared_claim
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (established : context.EstablishedCompleteIntegralDynamicsAt model) :
    forall claim, context.ClaimHoldsAt model claim := by
  obtain ⟨selected, direct⟩ := established
  obtain ⟨valid, described, evolution, equation, completeFamily, momentum,
    selection, solves, complete⟩ := direct
  have setup : context.CompleteIntegralSetupAt model :=
    ⟨selected, valid, described, evolution, equation, completeFamily⟩
  have momentumCalculation : context.MomentumReadoutCalculationAt model :=
    fun _setup => momentum
  have selectionCalculation : context.ParameterSelectionCalculationAt model :=
    fun _setup => selection
  have dynamicsCalculation : context.DynamicsRecoveryCalculationAt model :=
    fun _setup _momentum _selection => solves
  have completenessCalculation : context.CompletenessCalculationAt model :=
    fun _setup _solves => complete
  have route : context.CompleteIntegralDynamicsRouteApplicableAt model :=
    ⟨setup, momentumCalculation, selectionCalculation, dynamicsCalculation,
      completenessCalculation⟩
  intro claim
  cases claim with
  | selectedCompleteIntegralSemantics => exact selected
  | validDescription => exact valid
  | selectedSystem => exact described
  | selectedEvolution => exact evolution
  | selectedFirstOrderEquation => exact equation
  | completeParameterFamily => exact completeFamily
  | completeIntegral => exact ⟨equation, completeFamily⟩
  | momentumReadoutCalculation => exact momentumCalculation
  | representedMomentum => exact momentum
  | parameterSelectionCalculation => exact selectionCalculation
  | selectedMotion => exact selection
  | dynamicsRecoveryCalculation => exact dynamicsCalculation
  | motionSolvesDynamics => exact solves
  | completenessCalculation => exact completenessCalculation
  | completeMotionIntegrals => exact complete
  | routeApplicable => exact route
  | establishedCompleteIntegralDynamics =>
      exact
        ⟨selected, valid, described, evolution, equation, completeFamily,
          momentum, selection, solves, complete⟩

theorem established_complete_integral_dynamics_exposes_selected_semantics
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (established : context.EstablishedCompleteIntegralDynamicsAt model) :
    context.SelectedCompleteIntegralSemanticsAt model :=
  established.1

theorem established_complete_integral_dynamics_exposes_paradigm_evolution
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (established : context.EstablishedCompleteIntegralDynamicsAt model) :
    (toParadigmDynamics model).evolves
      model.elapsedTime model.initialConfiguration model.finalConfiguration :=
  established.2.2.2.1

/--
The completed reconstruction supplies an actual forward continuation at the
selected time and initial configuration. It does not assert uniqueness.
-/
theorem established_complete_integral_dynamics_realizes_forward_existence
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (established : context.EstablishedCompleteIntegralDynamicsAt model) :
    (toParadigmDynamics model).HasForwardEvolutionAt
      model.elapsedTime model.initialConfiguration :=
  ⟨model.finalConfiguration,
    context.established_complete_integral_dynamics_exposes_paradigm_evolution
      established⟩

theorem established_complete_integral_dynamics_exposes_complete_setup
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (established : context.EstablishedCompleteIntegralDynamicsAt model) :
    context.CompleteIntegralSetupAt model :=
  ⟨established.1, established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2.1,
    established.2.2.2.2.2.1⟩

theorem established_complete_integral_dynamics_exposes_complete_route
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (established : context.EstablishedCompleteIntegralDynamicsAt model) :
    context.CompleteIntegralDynamicsRouteApplicableAt model :=
  ⟨context.established_complete_integral_dynamics_exposes_complete_setup
      established,
    (fun _setup => established.2.2.2.2.2.2.1),
    (fun _setup => established.2.2.2.2.2.2.2.1),
    (fun _setup _momentum _selection =>
      established.2.2.2.2.2.2.2.2.1),
    (fun _setup _solves => established.2.2.2.2.2.2.2.2.2)⟩

theorem established_complete_integral_dynamics_exposes_complete_integral
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (established : context.EstablishedCompleteIntegralDynamicsAt model) :
    CompleteIntegralAt model :=
  ⟨established.2.2.2.2.1, established.2.2.2.2.2.1⟩

theorem established_complete_integral_dynamics_exposes_derivative_readouts
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (established : context.EstablishedCompleteIntegralDynamicsAt model) :
    model.configurationDerivativeRepresentsMomentumAt
        model.characteristic model.finalConfiguration model.momentum
          model.regime ∧
      model.parameterDerivativesSelectMotionAt
        model.characteristic model.parameters model.constants model.motion
          model.regime :=
  ⟨established.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2.1⟩

theorem established_complete_integral_dynamics_recovers_motion_and_completeness
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (established : context.EstablishedCompleteIntegralDynamicsAt model) :
    model.selectedMotionSolvesDynamicsAt
        model.motion model.system model.description model.regime ∧
      model.completeMotionIntegralsAt
        model.characteristic model.parameters model.constants model.system
          model.regime :=
  ⟨established.2.2.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2.2.2⟩

theorem established_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CompleteIntegralDynamicsInterpretation
        Theory World Description System Configuration Motion Momentum Time
          ScalarFunction Equation ParameterFamily ConstantFamily Regime}
    {theory : Theory} {world : World}
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (established : context.EstablishedCompleteIntegralDynamicsAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedCompleteIntegralDynamicsAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_complete_integral_dynamics_transfers_all_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CompleteIntegralDynamicsInterpretation
        Theory World Description System Configuration Motion Momentum Time
          ScalarFunction Equation ParameterFamily ConstantFamily Regime}
    {theory : Theory} {world : World}
    {model :
      CompleteIntegralDynamicsModel
        Description System Configuration Motion Momentum Time ScalarFunction
          Equation ParameterFamily ConstantFamily Regime}
    (grounded :
      context.TheoryModelGroundedCompleteIntegralDynamicsAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (completeIntegralTheoryAt theory model) claim ()) ∧
      (context.toTheoryModelContext interpretation
        |>.trueIn
          (completeIntegralWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨context.established_complete_integral_dynamics_exposes_selected_semantics
        grounded.1,
      context.established_complete_integral_dynamics_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (completeIntegralTheoryAt theory model) claim () modelConclusion
          grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (completeIntegralWorldAt world model) claim () modelConclusion
          grounded.2.2⟩

end CompleteIntegralDynamicsContext

namespace CompleteIntegralDynamicsCountermodels

def incompleteFamilyContext :
    CompleteIntegralDynamicsContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedInitialConfiguration := ()
  selectedFinalConfiguration := ()
  selectedMotion := ()
  selectedMomentum := ()
  selectedElapsedTime := ()
  selectedCharacteristic := ()
  selectedEquation := ()
  selectedParameters := ()
  selectedConstants := ()
  selectedRegime := ()
  validAt := fun _ _ => True
  systemDescribedByAt := fun _ _ _ => True
  evolvesAt := fun _ _ _ _ _ => True
  firstOrderEquationForAt := fun _ _ _ _ => True
  parameterFamilyCompleteAt := fun _ _ _ _ => False
  configurationDerivativeRepresentsMomentumAt := fun _ _ _ _ => True
  parameterDerivativesSelectMotionAt := fun _ _ _ _ _ => True
  selectedMotionSolvesDynamicsAt := fun _ _ _ _ => True
  completeMotionIntegralsAt := fun _ _ _ _ _ => True

def incompleteFamilyModel := incompleteFamilyContext.modelAt

theorem first_order_solution_without_complete_parameter_family_is_not_complete :
    incompleteFamilyModel.firstOrderEquationForAt
        incompleteFamilyModel.equation incompleteFamilyModel.characteristic
        incompleteFamilyModel.system incompleteFamilyModel.regime ∧
      ¬incompleteFamilyModel.parameterFamilyCompleteAt
        incompleteFamilyModel.characteristic incompleteFamilyModel.equation
        incompleteFamilyModel.parameters incompleteFamilyModel.regime ∧
      ¬CompleteIntegralDynamicsContext.CompleteIntegralAt
        incompleteFamilyModel := by
  exact ⟨trivial, by simp [incompleteFamilyModel, incompleteFamilyContext,
    CompleteIntegralDynamicsContext.modelAt], fun complete => complete.2⟩

def equationlessCompleteFamilyContext :=
  { incompleteFamilyContext with
    firstOrderEquationForAt := fun _ _ _ _ => False
    parameterFamilyCompleteAt := fun _ _ _ _ => True }

def equationlessCompleteFamilyModel :=
  equationlessCompleteFamilyContext.modelAt

theorem complete_parameter_family_without_first_order_solution_is_not_complete :
    equationlessCompleteFamilyModel.parameterFamilyCompleteAt
        equationlessCompleteFamilyModel.characteristic
        equationlessCompleteFamilyModel.equation
        equationlessCompleteFamilyModel.parameters
        equationlessCompleteFamilyModel.regime ∧
      ¬equationlessCompleteFamilyModel.firstOrderEquationForAt
        equationlessCompleteFamilyModel.equation
        equationlessCompleteFamilyModel.characteristic
        equationlessCompleteFamilyModel.system
        equationlessCompleteFamilyModel.regime ∧
      ¬CompleteIntegralDynamicsContext.CompleteIntegralAt
        equationlessCompleteFamilyModel := by
  exact ⟨trivial, by simp [equationlessCompleteFamilyModel,
    equationlessCompleteFamilyContext, incompleteFamilyContext,
    CompleteIntegralDynamicsContext.modelAt], fun complete => complete.1⟩

theorem implication_valued_calculations_without_complete_parameter_family_are_not_applicable :
    incompleteFamilyContext.MomentumReadoutCalculationAt
        incompleteFamilyModel ∧
      incompleteFamilyContext.ParameterSelectionCalculationAt
          incompleteFamilyModel ∧
        incompleteFamilyContext.DynamicsRecoveryCalculationAt
            incompleteFamilyModel ∧
          incompleteFamilyContext.CompletenessCalculationAt
              incompleteFamilyModel ∧
            ¬incompleteFamilyContext.CompleteIntegralDynamicsRouteApplicableAt
              incompleteFamilyModel := by
  have noSetup :
      ¬incompleteFamilyContext.CompleteIntegralSetupAt
        incompleteFamilyModel := by
    intro setup
    exact setup.2.2.2.2.2
  exact
    ⟨fun setup => False.elim (noSetup setup),
      fun setup => False.elim (noSetup setup),
      fun setup _ _ => False.elim (noSetup setup),
      fun setup _ => False.elim (noSetup setup),
      fun route => noSetup route.1⟩

def completeContext :
    CompleteIntegralDynamicsContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedInitialConfiguration := ()
  selectedFinalConfiguration := ()
  selectedMotion := ()
  selectedMomentum := ()
  selectedElapsedTime := ()
  selectedCharacteristic := ()
  selectedEquation := ()
  selectedParameters := ()
  selectedConstants := ()
  selectedRegime := ()
  validAt := fun _ _ => True
  systemDescribedByAt := fun _ _ _ => True
  evolvesAt := fun _ _ _ _ _ => True
  firstOrderEquationForAt := fun _ _ _ _ => True
  parameterFamilyCompleteAt := fun _ _ _ _ => True
  configurationDerivativeRepresentsMomentumAt := fun _ _ _ _ => True
  parameterDerivativesSelectMotionAt := fun _ _ _ _ _ => True
  selectedMotionSolvesDynamicsAt := fun _ _ _ _ => True
  completeMotionIntegralsAt := fun _ _ _ _ _ => True

def completeModel := completeContext.modelAt

def completeRoute :
    completeContext.CompleteIntegralDynamicsRouteApplicableAt completeModel := by
  apply completeContext.inputs_make_complete_integral_route_applicable
  · exact ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩
  · intro _
    trivial
  · intro _
    trivial
  · intro _ _ _
    trivial
  · intro _ _
    trivial

def completeEstablished :
    completeContext.EstablishedCompleteIntegralDynamicsAt completeModel :=
  completeContext.applicable_route_establishes_complete_integral_dynamics
    completeRoute

/-- Terminal reconstruction outputs do not reconstruct an invalid setup. -/
def reconstructionOutputsWithoutSetupContext :=
  { completeContext with validAt := fun _ _ => False }

def reconstructionOutputsWithoutSetupModel :=
  reconstructionOutputsWithoutSetupContext.modelAt

theorem
    complete_reconstruction_outputs_without_valid_setup_do_not_realize_structural_explanation :
    (reconstructionOutputsWithoutSetupContext.toStructuralExplanationContext
        reconstructionOutputsWithoutSetupModel).phenomenonObtains
          reconstructionOutputsWithoutSetupModel
            (reconstructionOutputsWithoutSetupModel.selectedCompleteMotionReconstructionPhenomenon)
            reconstructionOutputsWithoutSetupModel.regime ∧
      ¬(reconstructionOutputsWithoutSetupContext
          |>.CompleteIntegralDynamicsRouteApplicableAt
            reconstructionOutputsWithoutSetupModel) ∧
        ¬(reconstructionOutputsWithoutSetupContext
            |>.RouteStructuralCompleteIntegralReconstructionExplanationAt
              reconstructionOutputsWithoutSetupModel) := by
  have phenomenon :
      (reconstructionOutputsWithoutSetupContext.toStructuralExplanationContext
          reconstructionOutputsWithoutSetupModel).phenomenonObtains
            reconstructionOutputsWithoutSetupModel
              (reconstructionOutputsWithoutSetupModel.selectedCompleteMotionReconstructionPhenomenon)
              reconstructionOutputsWithoutSetupModel.regime := by
    exact ⟨rfl, rfl, rfl, trivial, trivial⟩
  have noRoute :
      ¬(reconstructionOutputsWithoutSetupContext
          |>.CompleteIntegralDynamicsRouteApplicableAt
            reconstructionOutputsWithoutSetupModel) := by
    intro route
    have valid := route.1.2.1
    change False at valid
    exact valid
  have noExplanation :
      ¬(reconstructionOutputsWithoutSetupContext
          |>.RouteStructuralCompleteIntegralReconstructionExplanationAt
            reconstructionOutputsWithoutSetupModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact ⟨phenomenon, noRoute, noExplanation⟩

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def rejectingInterpretation :
    CompleteIntegralDynamicsInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit
        Unit where
  theoryUsesCompleteIntegralModel := fun _ _ => False
  completeIntegralModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_technical_route_does_not_supply_theory_model_grounding :
    completeContext.EstablishedCompleteIntegralDynamicsAt completeModel ∧
      ¬completeContext.TheoryModelGroundingAt
        rejectingInterpretation .selected .selected completeModel := by
  refine ⟨completeEstablished, ?_⟩
  intro grounding
  exact grounding.1.1.2.2.2

def declaredInterpretation :
    CompleteIntegralDynamicsInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit
        Unit where
  theoryUsesCompleteIntegralModel := fun _ _ => True
  completeIntegralModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def setupWithoutTechnicalOutputsContext :=
  { completeContext with
    configurationDerivativeRepresentsMomentumAt := fun _ _ _ _ => False
    parameterDerivativesSelectMotionAt := fun _ _ _ _ _ => False
    selectedMotionSolvesDynamicsAt := fun _ _ _ _ => False
    completeMotionIntegralsAt := fun _ _ _ _ _ => False }

def setupWithoutTechnicalOutputsModel :=
  setupWithoutTechnicalOutputsContext.modelAt

def setupWithoutTechnicalOutputs :
    setupWithoutTechnicalOutputsContext.CompleteIntegralSetupAt
      setupWithoutTechnicalOutputsModel := by
  exact ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩

def groundingWithoutTechnicalRoute :
    setupWithoutTechnicalOutputsContext.TheoryModelGroundingAt
      declaredInterpretation .selected .selected
        setupWithoutTechnicalOutputsModel := by
  apply setupWithoutTechnicalOutputsContext.theory_model_inputs_establish_grounding
    declaredInterpretation
  · rfl
  · exact setupWithoutTechnicalOutputs
  · trivial
  · trivial
  · intro _ _
    trivial
  · intro _ _
    trivial

theorem theory_model_grounding_requires_complete_integral_setup :
    ¬incompleteFamilyContext.TheoryModelGroundingAt
      declaredInterpretation .selected .selected incompleteFamilyModel := by
  intro grounding
  have setup :
      incompleteFamilyContext.CompleteIntegralSetupAt incompleteFamilyModel :=
    grounding.1.1.2.2.1
  exact setup.2.2.2.2.2

theorem theory_model_grounding_does_not_supply_technical_outputs :
    setupWithoutTechnicalOutputsContext.TheoryModelGroundingAt
        declaredInterpretation .selected .selected
          setupWithoutTechnicalOutputsModel ∧
      ¬setupWithoutTechnicalOutputsModel.configurationDerivativeRepresentsMomentumAt
          setupWithoutTechnicalOutputsModel.characteristic
          setupWithoutTechnicalOutputsModel.finalConfiguration
          setupWithoutTechnicalOutputsModel.momentum
          setupWithoutTechnicalOutputsModel.regime ∧
      ¬setupWithoutTechnicalOutputsModel.parameterDerivativesSelectMotionAt
          setupWithoutTechnicalOutputsModel.characteristic
          setupWithoutTechnicalOutputsModel.parameters
          setupWithoutTechnicalOutputsModel.constants
          setupWithoutTechnicalOutputsModel.motion
          setupWithoutTechnicalOutputsModel.regime ∧
      ¬setupWithoutTechnicalOutputsModel.selectedMotionSolvesDynamicsAt
          setupWithoutTechnicalOutputsModel.motion
          setupWithoutTechnicalOutputsModel.system
          setupWithoutTechnicalOutputsModel.description
          setupWithoutTechnicalOutputsModel.regime ∧
      ¬setupWithoutTechnicalOutputsModel.completeMotionIntegralsAt
          setupWithoutTechnicalOutputsModel.characteristic
          setupWithoutTechnicalOutputsModel.parameters
          setupWithoutTechnicalOutputsModel.constants
          setupWithoutTechnicalOutputsModel.system
          setupWithoutTechnicalOutputsModel.regime := by
  refine ⟨groundingWithoutTechnicalRoute, ?_, ?_, ?_, ?_⟩ <;>
    simp [setupWithoutTechnicalOutputsModel,
      setupWithoutTechnicalOutputsContext, completeContext,
      CompleteIntegralDynamicsContext.modelAt]

theorem theory_model_grounding_does_not_supply_complete_integral_route :
    setupWithoutTechnicalOutputsContext.TheoryModelGroundingAt
        declaredInterpretation .selected .selected
          setupWithoutTechnicalOutputsModel ∧
      ¬setupWithoutTechnicalOutputsContext.CompleteIntegralDynamicsRouteApplicableAt
        setupWithoutTechnicalOutputsModel := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact theory_model_grounding_does_not_supply_technical_outputs.2.1
    (route.2.1 route.1)

theorem theory_model_grounding_does_not_supply_nonvacuous_or_established_result :
    setupWithoutTechnicalOutputsContext.TheoryModelGroundingAt
        declaredInterpretation .selected .selected
          setupWithoutTechnicalOutputsModel ∧
      ¬setupWithoutTechnicalOutputsModel.NonvacuousCompleteIntegralDynamicsAt ∧
      ¬setupWithoutTechnicalOutputsContext.EstablishedCompleteIntegralDynamicsAt
        setupWithoutTechnicalOutputsModel := by
  refine ⟨groundingWithoutTechnicalRoute, ?_, ?_⟩
  · intro direct
    exact theory_model_grounding_does_not_supply_technical_outputs.2.1
      direct.2.2.2.2.2.1
  · intro established
    exact theory_model_grounding_does_not_supply_technical_outputs.2.1
      established.2.2.2.2.2.2.1

def momentumWithoutParameterSelectionContext :
    CompleteIntegralDynamicsContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedInitialConfiguration := ()
  selectedFinalConfiguration := ()
  selectedMotion := ()
  selectedMomentum := ()
  selectedElapsedTime := ()
  selectedCharacteristic := ()
  selectedEquation := ()
  selectedParameters := ()
  selectedConstants := ()
  selectedRegime := ()
  validAt := fun _ _ => True
  systemDescribedByAt := fun _ _ _ => True
  evolvesAt := fun _ _ _ _ _ => True
  firstOrderEquationForAt := fun _ _ _ _ => True
  parameterFamilyCompleteAt := fun _ _ _ _ => True
  configurationDerivativeRepresentsMomentumAt := fun _ _ _ _ => True
  parameterDerivativesSelectMotionAt := fun _ _ _ _ _ => False
  selectedMotionSolvesDynamicsAt := fun _ _ _ _ => False
  completeMotionIntegralsAt := fun _ _ _ _ _ => False

def momentumWithoutParameterSelectionModel :=
  momentumWithoutParameterSelectionContext.modelAt

theorem represented_momentum_does_not_select_or_solve_a_trajectory :
    momentumWithoutParameterSelectionContext.CompleteIntegralSetupAt
        momentumWithoutParameterSelectionModel ∧
      momentumWithoutParameterSelectionModel.configurationDerivativeRepresentsMomentumAt
        momentumWithoutParameterSelectionModel.characteristic
        momentumWithoutParameterSelectionModel.finalConfiguration
        momentumWithoutParameterSelectionModel.momentum
        momentumWithoutParameterSelectionModel.regime ∧
      ¬momentumWithoutParameterSelectionModel.parameterDerivativesSelectMotionAt
        momentumWithoutParameterSelectionModel.characteristic
        momentumWithoutParameterSelectionModel.parameters
        momentumWithoutParameterSelectionModel.constants
        momentumWithoutParameterSelectionModel.motion
        momentumWithoutParameterSelectionModel.regime ∧
      ¬momentumWithoutParameterSelectionModel.selectedMotionSolvesDynamicsAt
        momentumWithoutParameterSelectionModel.motion
        momentumWithoutParameterSelectionModel.system
        momentumWithoutParameterSelectionModel.description
        momentumWithoutParameterSelectionModel.regime := by
  exact ⟨⟨rfl, trivial, trivial, trivial, trivial, trivial⟩,
    trivial, by simp [momentumWithoutParameterSelectionModel,
      momentumWithoutParameterSelectionContext,
      CompleteIntegralDynamicsContext.modelAt],
    by simp [momentumWithoutParameterSelectionModel,
      momentumWithoutParameterSelectionContext,
      CompleteIntegralDynamicsContext.modelAt]⟩

def selectionContext :
    CompleteIntegralDynamicsContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := true
  selectedSystem := true
  selectedInitialConfiguration := true
  selectedFinalConfiguration := true
  selectedMotion := true
  selectedMomentum := true
  selectedElapsedTime := true
  selectedCharacteristic := true
  selectedEquation := true
  selectedParameters := true
  selectedConstants := true
  selectedRegime := true
  validAt := fun description regime =>
    description = true ∧ regime = true
  systemDescribedByAt := fun system description regime =>
    system = true ∧ description = true ∧ regime = true
  evolvesAt := fun time initial final system regime =>
    time = true ∧ initial = true ∧ final = true ∧ system = true ∧
      regime = true
  firstOrderEquationForAt := fun equation characteristic system regime =>
    equation = true ∧ characteristic = true ∧ system = true ∧ regime = true
  parameterFamilyCompleteAt := fun characteristic equation parameters regime =>
    characteristic = true ∧ equation = true ∧ parameters = true ∧
      regime = true
  configurationDerivativeRepresentsMomentumAt :=
    fun characteristic configuration momentum regime =>
      characteristic = true ∧ configuration = true ∧ momentum = true ∧
        regime = true
  parameterDerivativesSelectMotionAt :=
    fun characteristic parameters constants motion regime =>
      characteristic = true ∧ parameters = true ∧ constants = true ∧
        motion = true ∧ regime = true
  selectedMotionSolvesDynamicsAt := fun motion system description regime =>
    motion = true ∧ system = true ∧ description = true ∧ regime = true
  completeMotionIntegralsAt :=
    fun characteristic parameters constants system regime =>
      characteristic = true ∧ parameters = true ∧ constants = true ∧
        system = true ∧ regime = true

def selectionModel := selectionContext.modelAt

theorem selection_model_realizes_nonvacuous_complete_integral_route :
    selectionContext.EstablishedCompleteIntegralDynamicsAt selectionModel ∧
      selectionModel.NonvacuousCompleteIntegralDynamicsAt := by
  have established :
      selectionContext.EstablishedCompleteIntegralDynamicsAt
        selectionModel := by
    simp [CompleteIntegralDynamicsContext.EstablishedCompleteIntegralDynamicsAt,
      CompleteIntegralDynamicsModel.NonvacuousCompleteIntegralDynamicsAt,
      CompleteIntegralDynamicsContext.SelectedCompleteIntegralSemanticsAt,
      selectionModel, selectionContext,
      CompleteIntegralDynamicsContext.modelAt]
  exact
    ⟨established,
      selectionContext
        |>.established_complete_integral_dynamics_exhibits_nonvacuous_reconstruction
          established⟩

def selectionCompleteIntegralRoute :
    selectionContext.CompleteIntegralDynamicsRouteApplicableAt
      selectionModel := by
  apply selectionContext.inputs_make_complete_integral_route_applicable
  · exact
      ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
        ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
        ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro _setup
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro _setup
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro _setup _momentum _selection
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro _setup _solves
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def selectionCompleteIntegralEstablished :
    selectionContext.EstablishedCompleteIntegralDynamicsAt selectionModel :=
  selectionContext
    |>.applicable_route_establishes_complete_integral_dynamics
      selectionCompleteIntegralRoute

/--
A completed reconstruction and its full shared route do not manufacture a
paper-local derivation. Thus Hamilton's and Jacobi's output-equivalent routes
remain source-distinct.
-/
theorem
    complete_reconstruction_and_route_without_source_derivation_have_no_source_structural_explanation :
    selectionContext.EstablishedCompleteIntegralDynamicsAt selectionModel ∧
      selectionContext.CompleteIntegralDynamicsRouteApplicableAt
          selectionModel ∧
        ((selectionContext.toSourceStructuralExplanationContext
            selectionModel () (fun _ : Unit => False))
          |>.phenomenonObtains selectionModel
            selectionModel.selectedCompleteMotionReconstructionPhenomenon
              selectionModel.regime) ∧
          ¬(selectionContext
            |>.SourceStructuralCompleteIntegralReconstructionExplanationAt
              selectionModel () (fun _ : Unit => False)) := by
  have outputs : selectionModel.CompleteMotionReconstructionAt :=
    selectionContext
      |>.established_complete_integral_dynamics_recovers_motion_and_completeness
        selectionCompleteIntegralEstablished
  have phenomenon :
      (selectionContext.toSourceStructuralExplanationContext
          selectionModel () (fun _ : Unit => False))
        |>.phenomenonObtains selectionModel
          selectionModel.selectedCompleteMotionReconstructionPhenomenon
            selectionModel.regime :=
    ⟨rfl, rfl, rfl, outputs⟩
  refine
    ⟨selectionCompleteIntegralEstablished, selectionCompleteIntegralRoute,
      phenomenon, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/-!
A complete-integral reconstruction provides one selected continuation but the
shared route contains no premise excluding a second continuation. This finite
model keeps every technical relation active while making the projected
dynamics branch at the selected time and initial configuration.
-/

def branchingSelectionContext :=
  { selectionContext with
      evolvesAt := fun time initial _final system regime =>
        time = true ∧ initial = true ∧ system = true ∧ regime = true }

def branchingSelectionModel := branchingSelectionContext.modelAt

def branchingCompleteIntegralRoute :
    branchingSelectionContext.CompleteIntegralDynamicsRouteApplicableAt
      branchingSelectionModel := by
  apply branchingSelectionContext.inputs_make_complete_integral_route_applicable
  · exact
      ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
        ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
        ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro _setup
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro _setup
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro _setup _momentum _selection
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro _setup _solves
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def branchingCompleteIntegralEstablished :
    branchingSelectionContext.EstablishedCompleteIntegralDynamicsAt
      branchingSelectionModel := by
  refine ⟨rfl, ?_⟩
  exact
    ⟨⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

theorem complete_integral_reconstruction_can_coexist_with_forward_branching :
    let dynamics :=
      CompleteIntegralDynamicsContext.toParadigmDynamics
        branchingSelectionModel
    branchingSelectionContext.EstablishedCompleteIntegralDynamicsAt
        branchingSelectionModel ∧
      dynamics.HasForwardEvolutionAt true true ∧
        dynamics.ForwardBranchingAt true true ∧
          ¬dynamics.ForwardDeterministicAt true true ∧
            ¬dynamics.UniqueForwardEvolutionAt true true := by
  let dynamics :=
    CompleteIntegralDynamicsContext.toParadigmDynamics
      branchingSelectionModel
  have firstEvolution : dynamics.evolves true true false := by
    exact ⟨rfl, rfl, rfl, rfl⟩
  have secondEvolution : dynamics.evolves true true true := by
    exact ⟨rfl, rfl, rfl, rfl⟩
  have distinct : (false : Bool) ≠ true := by decide
  have branching : dynamics.ForwardBranchingAt true true :=
    ⟨false, true, firstEvolution, secondEvolution, distinct⟩
  have existence : dynamics.HasForwardEvolutionAt true true :=
    branchingSelectionContext
      |>.established_complete_integral_dynamics_realizes_forward_existence
        branchingCompleteIntegralEstablished
  refine ⟨branchingCompleteIntegralEstablished, existence, branching, ?_, ?_⟩
  · intro deterministic
    exact distinct
      (deterministic false true firstEvolution secondEvolution)
  · intro unique
    exact
      (unique_forward_evolution_excludes_branching_at
        dynamics true true unique) branching

theorem
    structural_complete_integral_reconstruction_can_coexist_with_forward_branching :
    let dynamics :=
      CompleteIntegralDynamicsContext.toParadigmDynamics
        branchingSelectionModel
    (branchingSelectionContext
      |>.RouteStructuralCompleteIntegralReconstructionExplanationAt
        branchingSelectionModel) ∧
      dynamics.ForwardBranchingAt true true ∧
        ¬dynamics.ForwardDeterministicAt true true ∧
          ¬dynamics.UniqueForwardEvolutionAt true true := by
  let dynamics :=
    CompleteIntegralDynamicsContext.toParadigmDynamics
      branchingSelectionModel
  have explanation :=
    branchingSelectionContext
      |>.applicable_route_realizes_structural_complete_integral_reconstruction
        branchingCompleteIntegralRoute
  have firstEvolution : dynamics.evolves true true false := by
    exact ⟨rfl, rfl, rfl, rfl⟩
  have secondEvolution : dynamics.evolves true true true := by
    exact ⟨rfl, rfl, rfl, rfl⟩
  have distinct : (false : Bool) ≠ true := by decide
  have branching : dynamics.ForwardBranchingAt true true :=
    ⟨false, true, firstEvolution, secondEvolution, distinct⟩
  refine ⟨explanation, branching, ?_, ?_⟩
  · intro deterministic
    exact distinct
      (deterministic false true firstEvolution secondEvolution)
  · intro unique
    exact
      (unique_forward_evolution_excludes_branching_at
        dynamics true true unique) branching

inductive SelectedIndex where
  | description
  | system
  | initialConfiguration
  | finalConfiguration
  | motion
  | momentum
  | elapsedTime
  | characteristic
  | equation
  | parameters
  | constants
  | regime
deriving DecidableEq, Repr

def mutateSelectedIndex : SelectedIndex ->
    CompleteIntegralDynamicsModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .description => { selectionModel with description := false }
  | .system => { selectionModel with system := false }
  | .initialConfiguration =>
      { selectionModel with initialConfiguration := false }
  | .finalConfiguration =>
      { selectionModel with finalConfiguration := false }
  | .motion => { selectionModel with motion := false }
  | .momentum => { selectionModel with momentum := false }
  | .elapsedTime => { selectionModel with elapsedTime := false }
  | .characteristic => { selectionModel with characteristic := false }
  | .equation => { selectionModel with equation := false }
  | .parameters => { selectionModel with parameters := false }
  | .constants => { selectionModel with constants := false }
  | .regime => { selectionModel with regime := false }

def selectedIndexValue
    (index : SelectedIndex)
    (model :
      CompleteIntegralDynamicsModel
        Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool) : Bool :=
  match index with
  | .description => model.description
  | .system => model.system
  | .initialConfiguration => model.initialConfiguration
  | .finalConfiguration => model.finalConfiguration
  | .motion => model.motion
  | .momentum => model.momentum
  | .elapsedTime => model.elapsedTime
  | .characteristic => model.characteristic
  | .equation => model.equation
  | .parameters => model.parameters
  | .constants => model.constants
  | .regime => model.regime

theorem selected_complete_integral_indices_are_distinct
    (index : SelectedIndex) :
    ¬selectionContext.SelectedCompleteIntegralSemanticsAt
      (mutateSelectedIndex index) := by
  intro selected
  change mutateSelectedIndex index = selectionModel at selected
  have sameValue := congrArg (selectedIndexValue index) selected
  cases index <;>
    simp [mutateSelectedIndex, selectedIndexValue, selectionModel,
      selectionContext, CompleteIntegralDynamicsContext.modelAt] at sameValue

inductive RelationFamily where
  | validAt
  | systemDescribedByAt
  | evolvesAt
  | firstOrderEquationForAt
  | parameterFamilyCompleteAt
  | configurationDerivativeRepresentsMomentumAt
  | parameterDerivativesSelectMotionAt
  | selectedMotionSolvesDynamicsAt
  | completeMotionIntegralsAt
deriving DecidableEq, Repr

def mutateRelation : RelationFamily ->
    CompleteIntegralDynamicsModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .validAt => { selectionModel with validAt := fun _ _ => False }
  | .systemDescribedByAt =>
      { selectionModel with systemDescribedByAt := fun _ _ _ => False }
  | .evolvesAt =>
      { selectionModel with evolvesAt := fun _ _ _ _ _ => False }
  | .firstOrderEquationForAt =>
      { selectionModel with firstOrderEquationForAt := fun _ _ _ _ => False }
  | .parameterFamilyCompleteAt =>
      { selectionModel with parameterFamilyCompleteAt := fun _ _ _ _ => False }
  | .configurationDerivativeRepresentsMomentumAt =>
      { selectionModel with
          configurationDerivativeRepresentsMomentumAt := fun _ _ _ _ => False }
  | .parameterDerivativesSelectMotionAt =>
      { selectionModel with
          parameterDerivativesSelectMotionAt := fun _ _ _ _ _ => False }
  | .selectedMotionSolvesDynamicsAt =>
      { selectionModel with
          selectedMotionSolvesDynamicsAt := fun _ _ _ _ => False }
  | .completeMotionIntegralsAt =>
      { selectionModel with
          completeMotionIntegralsAt := fun _ _ _ _ _ => False }

def relationWitness
    (relation : RelationFamily)
    (model :
      CompleteIntegralDynamicsModel
        Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool) : Prop :=
  match relation with
  | .validAt => model.validAt true true
  | .systemDescribedByAt => model.systemDescribedByAt true true true
  | .evolvesAt => model.evolvesAt true true true true true
  | .firstOrderEquationForAt =>
      model.firstOrderEquationForAt true true true true
  | .parameterFamilyCompleteAt =>
      model.parameterFamilyCompleteAt true true true true
  | .configurationDerivativeRepresentsMomentumAt =>
      model.configurationDerivativeRepresentsMomentumAt true true true true
  | .parameterDerivativesSelectMotionAt =>
      model.parameterDerivativesSelectMotionAt true true true true true
  | .selectedMotionSolvesDynamicsAt =>
      model.selectedMotionSolvesDynamicsAt true true true true
  | .completeMotionIntegralsAt =>
      model.completeMotionIntegralsAt true true true true true

theorem selected_complete_integral_relations_are_not_semantically_inert
    (relation : RelationFamily) :
    ¬selectionContext.SelectedCompleteIntegralSemanticsAt
      (mutateRelation relation) := by
  intro selected
  change mutateRelation relation = selectionModel at selected
  have sameRelation := congrArg (relationWitness relation) selected
  cases relation <;>
    simp [relationWitness, mutateRelation, selectionModel, selectionContext,
      CompleteIntegralDynamicsContext.modelAt] at sameRelation

theorem selected_complete_integral_model_retains_every_component :
    (forall index,
      ¬selectionContext.SelectedCompleteIntegralSemanticsAt
        (mutateSelectedIndex index)) ∧
      (forall relation,
        ¬selectionContext.SelectedCompleteIntegralSemanticsAt
          (mutateRelation relation)) :=
  ⟨selected_complete_integral_indices_are_distinct,
    selected_complete_integral_relations_are_not_semantically_inert⟩

theorem all_twelve_selected_complete_integral_indices_change_route_used_semantics
    (index : SelectedIndex) :
    selectionModel.NonvacuousCompleteIntegralDynamicsAt ∧
      ¬(mutateSelectedIndex index).NonvacuousCompleteIntegralDynamicsAt := by
  refine
    ⟨selection_model_realizes_nonvacuous_complete_integral_route.2, ?_⟩
  cases index <;>
    simp [CompleteIntegralDynamicsModel.NonvacuousCompleteIntegralDynamicsAt,
      mutateSelectedIndex, selectionModel, selectionContext,
      CompleteIntegralDynamicsContext.modelAt]

theorem all_nine_complete_integral_relations_change_route_used_semantics
    (relation : RelationFamily) :
    selectionModel.NonvacuousCompleteIntegralDynamicsAt ∧
      ¬(mutateRelation relation).NonvacuousCompleteIntegralDynamicsAt := by
  refine
    ⟨selection_model_realizes_nonvacuous_complete_integral_route.2, ?_⟩
  cases relation <;>
    simp [CompleteIntegralDynamicsModel.NonvacuousCompleteIntegralDynamicsAt,
      mutateRelation, selectionModel, selectionContext,
      CompleteIntegralDynamicsContext.modelAt]

inductive PhysicalClassicalSource where
  | hamiltonGeneralMethod1834
  | jacobiPDEReduction1837
deriving DecidableEq, Repr

inductive PhysicalClassicalDescription where
  | conservedLivingForceEndpointAction
  | timeDependentArbitraryCompleteIntegralMechanics
deriving DecidableEq, Repr

inductive PhysicalClassicalSystem where
  | conservativeAttractingRepellingParticles
  | explicitlyTimeDependentMechanicalPotential
  | conservationCompatibleConstrainedForeignAgency
  | nonconservativeExcludedControl
deriving DecidableEq, Repr

inductive PhysicalClassicalConfiguration where
  | initialEndpoint
  | finalEndpoint
  | collapsedEndpointControl
deriving DecidableEq, Repr

inductive PhysicalClassicalMotion where
  | dynamicallyPossibleEndpointVariedMotion
  | arbitraryCompleteIntegralSelectedMotion
  | geometricallyAdmissibleDynamicallyImpossibleStationaryVariation
deriving DecidableEq, Repr

inductive PhysicalClassicalMomentum where
  | signedHamiltonFinalEndpointMomentum
  | jacobiConfigurationDerivativeMomentum
  | wrongInitialEndpointSignControl
deriving DecidableEq, Repr

inductive PhysicalClassicalTime where
  | energyDerivativeElapsedTime
  | explicitlyTimeDependentEvolution
deriving DecidableEq, Repr

inductive PhysicalClassicalScalar where
  | hamiltonEndpointCharacteristicAction
  | jacobiArbitraryCompleteIntegral
  | jacobiEndpointPrincipalFunctionControl
deriving DecidableEq, Repr

inductive PhysicalClassicalEquation where
  | hamiltonFinalEndpointCharacteristicEquation
  | jacobiTimeDependentHamiltonJacobiEquation
  | hamiltonSecondEndpointEquationControl
deriving DecidableEq, Repr

inductive PhysicalClassicalParameters where
  | hamiltonSixIndependentEndpointParameters
  | jacobiCompleteCoordinateParameterFamily
  | incompleteZeroRankFamilyControl
deriving DecidableEq, Repr

inductive PhysicalClassicalConstants where
  | hamiltonEndpointIntegrationConstants
  | jacobiParameterDerivativeTrajectoryConstants
deriving DecidableEq, Repr

inductive PhysicalClassicalRegime where
  | conservedLivingForceVaryingAction
  | explicitlyTimeDependentCompleteIntegralRecovery
  | conservationCompatibleConstrainedAgency
  | nonconservativeMethodExclusion
  | autonomousEnergyReduction
  | fixedEndpointStationaryComparison
deriving DecidableEq, Repr

inductive PhysicalClassicalSourceBridge where
  | hamiltonVaryingActionRetainsFinalMinusInitialPlusTimeEnergy
  | hamiltonFinalAndInitialMomentumDerivativesHaveOppositeSigns
  | hamiltonEnergyDerivativeRecoversElapsedTime
  | hamiltonStationaryVariationIsDynamicallyImpossible
  | hamiltonVaryingComparisonIsDynamicallyPossible
  | hamiltonRequiresBothLivingForceAndVaryingAction
  | hamiltonConservativeForeignAgenciesRemainAdmissible
  | hamiltonNonconservativeSystemsAreOutsideScope
  | hamiltonFinalAndInitialCharacteristicEquationsAreSeparate
  | hamiltonTernaryFullAndRelativeIntegralsAreNineAndSix
  | hamiltonPentagonTenDistancesMinusOneConditionGiveNine
  | jacobiEndpointPrincipalDerivesTimeDependentEquation
  | jacobiSelectsAnArbitraryCompleteIntegralNotTheEndpointPrincipal
  | jacobiCompleteFamilyRequiresIndependentParametersAndFullRank
  | jacobiParameterDerivativeEqualsTrajectoryConstant
  | jacobiVelocityMomentumAndNewtonRecoveryAreSeparate
  | jacobiTimeDependentForcesAllowNonconservedEnergy
  | jacobiSecondHamiltonEndpointEquationIsSufficientNotNecessary
  | jacobiAutonomousReductionRequiresTimeIndependentForces
  | jacobiGeneralPfaffProblemDoesNotCollapseToOneCharacteristicSystem
deriving DecidableEq, Repr

inductive PhysicalClassicalInterpretiveClaim where
  | sourceQualifiedCompleteIntegralRecoveryEstablished
  | stationaryActionAloneSuppliesHamiltonVaryingAction
  | finalEndpointMomentumDeterminesInitialMomentumSign
  | endpointPrincipalMustEqualJacobiArbitraryCompleteIntegral
  | everyFirstOrderSolutionIsACompleteIntegral
  | explicitlyTimeDependentPotentialConservesEnergy
  | jacobiRecoveryRequiresHamiltonSecondEndpointEquation
  | completeIntegralRecoveryImpliesForwardUniqueness
  | hamiltonMethodCoversNonconservativeForces
  | allPfaffProblemsReduceToOneCharacteristicSystem
deriving DecidableEq, Repr

structure PhysicalCompleteIntegralReadout where
  source : PhysicalClassicalSource
  particleMass : Real
  configurationDimension : Nat
  independentParameterCount : Nat
  parameterJacobianRank : Nat
  finalMomentumValue : Real
  initialMomentumValue : Real
  finalEndpointDerivative : Real
  initialEndpointDerivative : Real
  finalMomentumEndpointPairing : Real
  initialMomentumEndpointPairing : Real
  actionVariationValue : Real
  energyVariationValue : Real
  elapsedTimeValue : Real
  energyDerivativeValue : Real
  coordinateDerivativeValue : Real
  velocityValue : Real
  accelerationValue : Real
  potentialDerivativeValue : Real
  potentialValue : Real
  timeDerivativeValue : Real
  importedKineticSumValue : Real
  explicitTimeDerivativeValue : Real
  energyDriftValue : Real
  parameterDerivativeValue : Real
  trajectoryConstantValue : Real
  livingForceConserved : Bool
  foreignAgencyCompatibleWithLivingForce : Bool
  stationaryVariationGeometricallyAdmissible : Bool
  stationaryVariationDynamicallyPossible : Bool
  varyingComparisonDynamicallyPossible : Bool
  endpointPrincipalAvailable : Bool
  arbitraryCompleteIntegralAvailable : Bool
  firstCharacteristicEquationSatisfied : Bool
  secondEndpointEquationSatisfied : Bool
  selectedMotionRecovered : Bool
  completeMotionIntegralsRecovered : Bool
  pentagonDistanceCount : Nat
  pentagonIndependentConditionCount : Nat
  fullTernaryIntegralCount : Nat
  relativeTernaryIntegralCount : Nat

noncomputable def physicalHamiltonCompleteIntegralReadout :
    PhysicalCompleteIntegralReadout where
  source := .hamiltonGeneralMethod1834
  particleMass := 2
  configurationDimension := 6
  independentParameterCount := 6
  parameterJacobianRank := 6
  finalMomentumValue := 2
  initialMomentumValue := 3
  finalEndpointDerivative := 2
  initialEndpointDerivative := -3
  finalMomentumEndpointPairing := 4
  initialMomentumEndpointPairing := 1
  actionVariationValue := 5
  energyVariationValue := 1
  elapsedTimeValue := 2
  energyDerivativeValue := 2
  coordinateDerivativeValue := 2
  velocityValue := 1
  accelerationValue := 1
  potentialDerivativeValue := 2
  potentialValue := 1
  timeDerivativeValue := 0
  importedKineticSumValue := 2
  explicitTimeDerivativeValue := 0
  energyDriftValue := 0
  parameterDerivativeValue := 3
  trajectoryConstantValue := 3
  livingForceConserved := true
  foreignAgencyCompatibleWithLivingForce := true
  stationaryVariationGeometricallyAdmissible := true
  stationaryVariationDynamicallyPossible := false
  varyingComparisonDynamicallyPossible := true
  endpointPrincipalAvailable := true
  arbitraryCompleteIntegralAvailable := false
  firstCharacteristicEquationSatisfied := true
  secondEndpointEquationSatisfied := true
  selectedMotionRecovered := true
  completeMotionIntegralsRecovered := true
  pentagonDistanceCount := 10
  pentagonIndependentConditionCount := 1
  fullTernaryIntegralCount := 9
  relativeTernaryIntegralCount := 6

noncomputable def physicalJacobiCompleteIntegralReadout :
    PhysicalCompleteIntegralReadout where
  source := .jacobiPDEReduction1837
  particleMass := 2
  configurationDimension := 3
  independentParameterCount := 3
  parameterJacobianRank := 3
  finalMomentumValue := 2
  initialMomentumValue := 3
  finalEndpointDerivative := 2
  initialEndpointDerivative := -3
  finalMomentumEndpointPairing := 0
  initialMomentumEndpointPairing := 0
  actionVariationValue := 0
  energyVariationValue := 0
  elapsedTimeValue := 2
  energyDerivativeValue := 2
  coordinateDerivativeValue := 2
  velocityValue := 1
  accelerationValue := 1
  potentialDerivativeValue := 2
  potentialValue := 2
  timeDerivativeValue := 1
  importedKineticSumValue := 2
  explicitTimeDerivativeValue := 1
  energyDriftValue := 1
  parameterDerivativeValue := 3
  trajectoryConstantValue := 3
  livingForceConserved := false
  foreignAgencyCompatibleWithLivingForce := false
  stationaryVariationGeometricallyAdmissible := false
  stationaryVariationDynamicallyPossible := false
  varyingComparisonDynamicallyPossible := false
  endpointPrincipalAvailable := true
  arbitraryCompleteIntegralAvailable := true
  firstCharacteristicEquationSatisfied := true
  secondEndpointEquationSatisfied := false
  selectedMotionRecovered := true
  completeMotionIntegralsRecovered := true
  pentagonDistanceCount := 0
  pentagonIndependentConditionCount := 0
  fullTernaryIntegralCount := 0
  relativeTernaryIntegralCount := 0

noncomputable def physicalClassicalReadoutAt :
    PhysicalClassicalSource → PhysicalCompleteIntegralReadout
  | .hamiltonGeneralMethod1834 => physicalHamiltonCompleteIntegralReadout
  | .jacobiPDEReduction1837 => physicalJacobiCompleteIntegralReadout

def physicalClassicalDescriptionAt :
    PhysicalClassicalSource → PhysicalClassicalDescription
  | .hamiltonGeneralMethod1834 => .conservedLivingForceEndpointAction
  | .jacobiPDEReduction1837 =>
      .timeDependentArbitraryCompleteIntegralMechanics

def physicalClassicalSystemAt :
    PhysicalClassicalSource → PhysicalClassicalSystem
  | .hamiltonGeneralMethod1834 => .conservativeAttractingRepellingParticles
  | .jacobiPDEReduction1837 => .explicitlyTimeDependentMechanicalPotential

def physicalClassicalMotionAt :
    PhysicalClassicalSource → PhysicalClassicalMotion
  | .hamiltonGeneralMethod1834 => .dynamicallyPossibleEndpointVariedMotion
  | .jacobiPDEReduction1837 => .arbitraryCompleteIntegralSelectedMotion

def physicalClassicalMomentumAt :
    PhysicalClassicalSource → PhysicalClassicalMomentum
  | .hamiltonGeneralMethod1834 => .signedHamiltonFinalEndpointMomentum
  | .jacobiPDEReduction1837 => .jacobiConfigurationDerivativeMomentum

def physicalClassicalTimeAt :
    PhysicalClassicalSource → PhysicalClassicalTime
  | .hamiltonGeneralMethod1834 => .energyDerivativeElapsedTime
  | .jacobiPDEReduction1837 => .explicitlyTimeDependentEvolution

def physicalClassicalScalarAt :
    PhysicalClassicalSource → PhysicalClassicalScalar
  | .hamiltonGeneralMethod1834 => .hamiltonEndpointCharacteristicAction
  | .jacobiPDEReduction1837 => .jacobiArbitraryCompleteIntegral

def physicalClassicalEquationAt :
    PhysicalClassicalSource → PhysicalClassicalEquation
  | .hamiltonGeneralMethod1834 =>
      .hamiltonFinalEndpointCharacteristicEquation
  | .jacobiPDEReduction1837 => .jacobiTimeDependentHamiltonJacobiEquation

def physicalClassicalParametersAt :
    PhysicalClassicalSource → PhysicalClassicalParameters
  | .hamiltonGeneralMethod1834 => .hamiltonSixIndependentEndpointParameters
  | .jacobiPDEReduction1837 => .jacobiCompleteCoordinateParameterFamily

def physicalClassicalConstantsAt :
    PhysicalClassicalSource → PhysicalClassicalConstants
  | .hamiltonGeneralMethod1834 => .hamiltonEndpointIntegrationConstants
  | .jacobiPDEReduction1837 => .jacobiParameterDerivativeTrajectoryConstants

def physicalClassicalRegimeAt :
    PhysicalClassicalSource → PhysicalClassicalRegime
  | .hamiltonGeneralMethod1834 => .conservedLivingForceVaryingAction
  | .jacobiPDEReduction1837 =>
      .explicitlyTimeDependentCompleteIntegralRecovery

def PhysicalHamiltonEndpointVariationAt
    (readout : PhysicalCompleteIntegralReadout) : Prop :=
  readout.source = .hamiltonGeneralMethod1834 ∧
    0 < readout.particleMass ∧
      readout.configurationDimension = 6 ∧
        readout.independentParameterCount = readout.configurationDimension ∧
          readout.parameterJacobianRank = readout.configurationDimension ∧
            readout.finalEndpointDerivative = readout.finalMomentumValue ∧
              readout.initialEndpointDerivative = -readout.initialMomentumValue ∧
                readout.actionVariationValue =
                    readout.finalMomentumEndpointPairing -
                      readout.initialMomentumEndpointPairing +
                        readout.elapsedTimeValue *
                          readout.energyVariationValue ∧
                  readout.energyDerivativeValue = readout.elapsedTimeValue ∧
                    readout.livingForceConserved = true ∧
                      readout.stationaryVariationGeometricallyAdmissible = true ∧
                        readout.stationaryVariationDynamicallyPossible = false ∧
                          readout.varyingComparisonDynamicallyPossible = true ∧
                            readout.firstCharacteristicEquationSatisfied = true ∧
                              readout.secondEndpointEquationSatisfied = true ∧
                                readout.selectedMotionRecovered = true ∧
                                  readout.completeMotionIntegralsRecovered = true ∧
                                    readout.pentagonDistanceCount -
                                        readout.pentagonIndependentConditionCount =
                                          9 ∧
                                      readout.fullTernaryIntegralCount = 9 ∧
                                        readout.relativeTernaryIntegralCount = 6

def PhysicalHamiltonConservativeMethodScopeAt
    (readout : PhysicalCompleteIntegralReadout) : Prop :=
  readout.source = .hamiltonGeneralMethod1834 ∧
    readout.livingForceConserved = true ∧
      readout.foreignAgencyCompatibleWithLivingForce = true ∧
        readout.varyingComparisonDynamicallyPossible = true

def PhysicalJacobiTimeDependentRecoveryAt
    (readout : PhysicalCompleteIntegralReadout) : Prop :=
  readout.source = .jacobiPDEReduction1837 ∧
    0 < readout.particleMass ∧
      0 < readout.configurationDimension ∧
        readout.independentParameterCount = readout.configurationDimension ∧
          readout.parameterJacobianRank = readout.configurationDimension ∧
            readout.endpointPrincipalAvailable = true ∧
              readout.arbitraryCompleteIntegralAvailable = true ∧
                readout.potentialValue =
                    readout.timeDerivativeValue +
                      (1 / 2 : Real) * readout.importedKineticSumValue ∧
                  readout.finalMomentumValue = readout.coordinateDerivativeValue ∧
                    readout.velocityValue =
                        readout.coordinateDerivativeValue / readout.particleMass ∧
                      readout.parameterDerivativeValue =
                          readout.trajectoryConstantValue ∧
                        readout.particleMass * readout.accelerationValue =
                            readout.potentialDerivativeValue ∧
                          readout.firstCharacteristicEquationSatisfied = true ∧
                            readout.explicitTimeDerivativeValue ≠ 0 ∧
                              readout.energyDriftValue ≠ 0 ∧
                                readout.selectedMotionRecovered = true ∧
                                  readout.completeMotionIntegralsRecovered = true

def PhysicalJacobiAutonomousReductionAt
    (readout : PhysicalCompleteIntegralReadout) : Prop :=
  readout.source = .jacobiPDEReduction1837 ∧
    readout.explicitTimeDerivativeValue = 0 ∧
      readout.energyDriftValue = 0 ∧
        readout.firstCharacteristicEquationSatisfied = true ∧
          readout.independentParameterCount = readout.configurationDimension

def PhysicalSourceCompleteIntegralReadoutAt
    (source : PhysicalClassicalSource)
    (readout : PhysicalCompleteIntegralReadout) : Prop :=
  (source = .hamiltonGeneralMethod1834 ∧
      PhysicalHamiltonEndpointVariationAt readout) ∨
    (source = .jacobiPDEReduction1837 ∧
      PhysicalJacobiTimeDependentRecoveryAt readout)

noncomputable def physicalCompleteIntegralContextAt
    (source : PhysicalClassicalSource) :
    CompleteIntegralDynamicsContext
      PhysicalClassicalDescription PhysicalClassicalSystem
        PhysicalClassicalConfiguration PhysicalClassicalMotion
          PhysicalClassicalMomentum PhysicalClassicalTime
            PhysicalClassicalScalar PhysicalClassicalEquation
              PhysicalClassicalParameters PhysicalClassicalConstants
                PhysicalClassicalRegime where
  selectedDescription := physicalClassicalDescriptionAt source
  selectedSystem := physicalClassicalSystemAt source
  selectedInitialConfiguration := .initialEndpoint
  selectedFinalConfiguration := .finalEndpoint
  selectedMotion := physicalClassicalMotionAt source
  selectedMomentum := physicalClassicalMomentumAt source
  selectedElapsedTime := physicalClassicalTimeAt source
  selectedCharacteristic := physicalClassicalScalarAt source
  selectedEquation := physicalClassicalEquationAt source
  selectedParameters := physicalClassicalParametersAt source
  selectedConstants := physicalClassicalConstantsAt source
  selectedRegime := physicalClassicalRegimeAt source
  validAt := fun description regime =>
    description = physicalClassicalDescriptionAt source ∧
      regime = physicalClassicalRegimeAt source ∧
        PhysicalSourceCompleteIntegralReadoutAt
          source (physicalClassicalReadoutAt source)
  systemDescribedByAt := fun system description regime =>
    system = physicalClassicalSystemAt source ∧
      description = physicalClassicalDescriptionAt source ∧
        regime = physicalClassicalRegimeAt source
  evolvesAt := fun time initial final system regime =>
    time = physicalClassicalTimeAt source ∧
      initial = .initialEndpoint ∧
        final = .finalEndpoint ∧
          system = physicalClassicalSystemAt source ∧
            regime = physicalClassicalRegimeAt source ∧
              0 < (physicalClassicalReadoutAt source).elapsedTimeValue
  firstOrderEquationForAt := fun equation characteristic system regime =>
    equation = physicalClassicalEquationAt source ∧
      characteristic = physicalClassicalScalarAt source ∧
        system = physicalClassicalSystemAt source ∧
          regime = physicalClassicalRegimeAt source ∧
            (physicalClassicalReadoutAt source).firstCharacteristicEquationSatisfied =
              true
  parameterFamilyCompleteAt := fun characteristic equation parameters regime =>
    characteristic = physicalClassicalScalarAt source ∧
      equation = physicalClassicalEquationAt source ∧
        parameters = physicalClassicalParametersAt source ∧
          regime = physicalClassicalRegimeAt source ∧
            (physicalClassicalReadoutAt source).independentParameterCount =
                (physicalClassicalReadoutAt source).configurationDimension ∧
              (physicalClassicalReadoutAt source).parameterJacobianRank =
                (physicalClassicalReadoutAt source).configurationDimension
  configurationDerivativeRepresentsMomentumAt :=
    fun characteristic configuration momentum regime =>
      characteristic = physicalClassicalScalarAt source ∧
        configuration = .finalEndpoint ∧
          momentum = physicalClassicalMomentumAt source ∧
            regime = physicalClassicalRegimeAt source ∧
              (physicalClassicalReadoutAt source).coordinateDerivativeValue =
                (physicalClassicalReadoutAt source).finalMomentumValue
  parameterDerivativesSelectMotionAt :=
    fun characteristic parameters constants motion regime =>
      characteristic = physicalClassicalScalarAt source ∧
        parameters = physicalClassicalParametersAt source ∧
          constants = physicalClassicalConstantsAt source ∧
            motion = physicalClassicalMotionAt source ∧
              regime = physicalClassicalRegimeAt source ∧
                (physicalClassicalReadoutAt source).parameterDerivativeValue =
                  (physicalClassicalReadoutAt source).trajectoryConstantValue
  selectedMotionSolvesDynamicsAt := fun motion system description regime =>
    motion = physicalClassicalMotionAt source ∧
      system = physicalClassicalSystemAt source ∧
        description = physicalClassicalDescriptionAt source ∧
          regime = physicalClassicalRegimeAt source ∧
            (physicalClassicalReadoutAt source).selectedMotionRecovered = true
  completeMotionIntegralsAt :=
    fun characteristic parameters constants system regime =>
      characteristic = physicalClassicalScalarAt source ∧
        parameters = physicalClassicalParametersAt source ∧
          constants = physicalClassicalConstantsAt source ∧
            system = physicalClassicalSystemAt source ∧
              regime = physicalClassicalRegimeAt source ∧
                (physicalClassicalReadoutAt source).completeMotionIntegralsRecovered =
                  true

noncomputable def physicalHamiltonCompleteIntegralContext :=
  physicalCompleteIntegralContextAt .hamiltonGeneralMethod1834

noncomputable def physicalJacobiCompleteIntegralContext :=
  physicalCompleteIntegralContextAt .jacobiPDEReduction1837

noncomputable def physicalCompleteIntegralModelAt
    (source : PhysicalClassicalSource) :
    CompleteIntegralDynamicsModel
      PhysicalClassicalDescription PhysicalClassicalSystem
        PhysicalClassicalConfiguration PhysicalClassicalMotion
          PhysicalClassicalMomentum PhysicalClassicalTime
            PhysicalClassicalScalar PhysicalClassicalEquation
              PhysicalClassicalParameters PhysicalClassicalConstants
                PhysicalClassicalRegime :=
  (physicalCompleteIntegralContextAt source).modelAt

noncomputable def physicalHamiltonCompleteIntegralModel :=
  physicalCompleteIntegralModelAt .hamiltonGeneralMethod1834

noncomputable def physicalJacobiCompleteIntegralModel :=
  physicalCompleteIntegralModelAt .jacobiPDEReduction1837

def PhysicalSourceCompleteIntegralDynamicsAt
    (source : PhysicalClassicalSource)
    (readout : PhysicalCompleteIntegralReadout)
    (model : CompleteIntegralDynamicsModel
      PhysicalClassicalDescription PhysicalClassicalSystem
        PhysicalClassicalConfiguration PhysicalClassicalMotion
          PhysicalClassicalMomentum PhysicalClassicalTime
            PhysicalClassicalScalar PhysicalClassicalEquation
              PhysicalClassicalParameters PhysicalClassicalConstants
                PhysicalClassicalRegime) : Prop :=
  model.description = physicalClassicalDescriptionAt source ∧
    model.system = physicalClassicalSystemAt source ∧
      model.characteristic = physicalClassicalScalarAt source ∧
        model.equation = physicalClassicalEquationAt source ∧
          PhysicalSourceCompleteIntegralReadoutAt source readout ∧
            model.NonvacuousCompleteIntegralDynamicsAt

def physicalClassicalSourceBridges :
    PhysicalClassicalSource → List PhysicalClassicalSourceBridge
  | .hamiltonGeneralMethod1834 =>
      [.hamiltonVaryingActionRetainsFinalMinusInitialPlusTimeEnergy,
        .hamiltonFinalAndInitialMomentumDerivativesHaveOppositeSigns,
        .hamiltonEnergyDerivativeRecoversElapsedTime,
        .hamiltonStationaryVariationIsDynamicallyImpossible,
        .hamiltonVaryingComparisonIsDynamicallyPossible,
        .hamiltonRequiresBothLivingForceAndVaryingAction,
        .hamiltonConservativeForeignAgenciesRemainAdmissible,
        .hamiltonNonconservativeSystemsAreOutsideScope,
        .hamiltonFinalAndInitialCharacteristicEquationsAreSeparate,
        .hamiltonTernaryFullAndRelativeIntegralsAreNineAndSix,
        .hamiltonPentagonTenDistancesMinusOneConditionGiveNine]
  | .jacobiPDEReduction1837 =>
      [.jacobiEndpointPrincipalDerivesTimeDependentEquation,
        .jacobiSelectsAnArbitraryCompleteIntegralNotTheEndpointPrincipal,
        .jacobiCompleteFamilyRequiresIndependentParametersAndFullRank,
        .jacobiParameterDerivativeEqualsTrajectoryConstant,
        .jacobiVelocityMomentumAndNewtonRecoveryAreSeparate,
        .jacobiTimeDependentForcesAllowNonconservedEnergy,
        .jacobiSecondHamiltonEndpointEquationIsSufficientNotNecessary,
        .jacobiAutonomousReductionRequiresTimeIndependentForces,
        .jacobiGeneralPfaffProblemDoesNotCollapseToOneCharacteristicSystem]

def physicalClassicalSourceBridgeAt
    (source : PhysicalClassicalSource)
    (bridge : PhysicalClassicalSourceBridge) : Prop :=
  bridge ∈ physicalClassicalSourceBridges source

def physicalClassicalInterpretationPossibility :
    PossibilityStatusContext
      PhysicalClassicalInterpretiveClaim PhysicalClassicalSource where
  consideredPossibleAt := fun claim source =>
    (claim = .stationaryActionAloneSuppliesHamiltonVaryingAction ∧
        source = .hamiltonGeneralMethod1834) ∨
      (claim = .finalEndpointMomentumDeterminesInitialMomentumSign ∧
          source = .hamiltonGeneralMethod1834) ∨
        (claim = .hamiltonMethodCoversNonconservativeForces ∧
            source = .hamiltonGeneralMethod1834) ∨
          (claim = .endpointPrincipalMustEqualJacobiArbitraryCompleteIntegral ∧
              source = .jacobiPDEReduction1837) ∨
            (claim = .everyFirstOrderSolutionIsACompleteIntegral ∧
                source = .jacobiPDEReduction1837) ∨
              (claim = .explicitlyTimeDependentPotentialConservesEnergy ∧
                  source = .jacobiPDEReduction1837) ∨
                (claim = .jacobiRecoveryRequiresHamiltonSecondEndpointEquation ∧
                    source = .jacobiPDEReduction1837) ∨
                  (claim = .completeIntegralRecoveryImpliesForwardUniqueness ∧
                      source = .jacobiPDEReduction1837) ∨
                    (claim = .allPfaffProblemsReduceToOneCharacteristicSystem ∧
                        source = .jacobiPDEReduction1837)

def physicalClassicalInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalClassicalInterpretiveClaim PhysicalClassicalSource where
  establishedAt := fun claim _source =>
    claim = .sourceQualifiedCompleteIntegralRecoveryEstablished

theorem physical_hamilton_signed_endpoint_action_recovery_is_nonvacuous :
    PhysicalSourceCompleteIntegralDynamicsAt .hamiltonGeneralMethod1834
      physicalHamiltonCompleteIntegralReadout
        physicalHamiltonCompleteIntegralModel := by
  norm_num [PhysicalSourceCompleteIntegralDynamicsAt,
    CompleteIntegralDynamicsModel.NonvacuousCompleteIntegralDynamicsAt,
    physicalHamiltonCompleteIntegralModel, physicalCompleteIntegralModelAt,
    CompleteIntegralDynamicsContext.modelAt,
    physicalCompleteIntegralContextAt, physicalClassicalDescriptionAt,
    physicalClassicalSystemAt, physicalClassicalMotionAt,
    physicalClassicalMomentumAt, physicalClassicalTimeAt,
    physicalClassicalScalarAt, physicalClassicalEquationAt,
    physicalClassicalParametersAt, physicalClassicalConstantsAt,
    physicalClassicalRegimeAt, physicalClassicalReadoutAt,
    PhysicalSourceCompleteIntegralReadoutAt,
    PhysicalHamiltonEndpointVariationAt,
    physicalHamiltonCompleteIntegralReadout]
  left
  change (5 : Real) = (3 : Real) + 2
  norm_num

theorem physical_jacobi_time_dependent_complete_integral_recovery_is_nonvacuous :
    PhysicalSourceCompleteIntegralDynamicsAt .jacobiPDEReduction1837
      physicalJacobiCompleteIntegralReadout
        physicalJacobiCompleteIntegralModel := by
  norm_num [PhysicalSourceCompleteIntegralDynamicsAt,
    CompleteIntegralDynamicsModel.NonvacuousCompleteIntegralDynamicsAt,
    physicalJacobiCompleteIntegralModel, physicalCompleteIntegralModelAt,
    CompleteIntegralDynamicsContext.modelAt,
    physicalCompleteIntegralContextAt, physicalClassicalDescriptionAt,
    physicalClassicalSystemAt, physicalClassicalMotionAt,
    physicalClassicalMomentumAt, physicalClassicalTimeAt,
    physicalClassicalScalarAt, physicalClassicalEquationAt,
    physicalClassicalParametersAt, physicalClassicalConstantsAt,
    physicalClassicalRegimeAt, physicalClassicalReadoutAt,
    PhysicalSourceCompleteIntegralReadoutAt,
    PhysicalJacobiTimeDependentRecoveryAt,
    physicalJacobiCompleteIntegralReadout]

noncomputable def physicalHamiltonWrongInitialMomentumSign :=
  { physicalHamiltonCompleteIntegralReadout with
    initialEndpointDerivative := 3 }

noncomputable def physicalHamiltonWrongActionVariationSign :=
  { physicalHamiltonCompleteIntegralReadout with
    actionVariationValue := 7 }

noncomputable def physicalHamiltonStationaryAsDynamicallyPossible :=
  { physicalHamiltonCompleteIntegralReadout with
    stationaryVariationDynamicallyPossible := true }

noncomputable def physicalHamiltonIncompleteParameterFamily :=
  { physicalHamiltonCompleteIntegralReadout with
    independentParameterCount := 5
    parameterJacobianRank := 5 }

noncomputable def physicalHamiltonMissingInitialCharacteristicEquation :=
  { physicalHamiltonCompleteIntegralReadout with
    secondEndpointEquationSatisfied := false }

noncomputable def physicalHamiltonNonconservativeForces :=
  { physicalHamiltonCompleteIntegralReadout with
    livingForceConserved := false
    foreignAgencyCompatibleWithLivingForce := false }

noncomputable def physicalJacobiMissingArbitraryCompleteIntegral :=
  { physicalJacobiCompleteIntegralReadout with
    arbitraryCompleteIntegralAvailable := false }

noncomputable def physicalJacobiIncompleteParameterFamily :=
  { physicalJacobiCompleteIntegralReadout with
    independentParameterCount := 2
    parameterJacobianRank := 2 }

noncomputable def physicalJacobiWrongHamiltonJacobiBalance :=
  { physicalJacobiCompleteIntegralReadout with potentialValue := 1 }

noncomputable def physicalJacobiWrongParameterDerivative :=
  { physicalJacobiCompleteIntegralReadout with parameterDerivativeValue := 4 }

noncomputable def physicalJacobiWithSecondEndpointEquation :=
  { physicalJacobiCompleteIntegralReadout with
    secondEndpointEquationSatisfied := true }

noncomputable def physicalJacobiAutonomousEnergyControl :=
  { physicalJacobiCompleteIntegralReadout with
    explicitTimeDerivativeValue := 0
    energyDriftValue := 0 }

theorem
    hamilton_endpoint_signs_stationary_comparisons_completeness_and_scope_are_independent :
    PhysicalHamiltonEndpointVariationAt
        physicalHamiltonCompleteIntegralReadout ∧
      ¬PhysicalHamiltonEndpointVariationAt
          physicalHamiltonWrongInitialMomentumSign ∧
        ¬PhysicalHamiltonEndpointVariationAt
            physicalHamiltonWrongActionVariationSign ∧
          ¬PhysicalHamiltonEndpointVariationAt
              physicalHamiltonStationaryAsDynamicallyPossible ∧
            ¬PhysicalHamiltonEndpointVariationAt
                physicalHamiltonIncompleteParameterFamily ∧
              ¬PhysicalHamiltonEndpointVariationAt
                  physicalHamiltonMissingInitialCharacteristicEquation ∧
                PhysicalHamiltonConservativeMethodScopeAt
                    physicalHamiltonCompleteIntegralReadout ∧
                  ¬PhysicalHamiltonConservativeMethodScopeAt
                    physicalHamiltonNonconservativeForces := by
  norm_num [PhysicalHamiltonEndpointVariationAt,
    PhysicalHamiltonConservativeMethodScopeAt,
    physicalHamiltonCompleteIntegralReadout,
    physicalHamiltonWrongInitialMomentumSign,
    physicalHamiltonWrongActionVariationSign,
    physicalHamiltonStationaryAsDynamicallyPossible,
    physicalHamiltonIncompleteParameterFamily,
    physicalHamiltonMissingInitialCharacteristicEquation,
    physicalHamiltonNonconservativeForces]
  constructor
  · change (5 : Real) = (3 : Real) + 2
    norm_num
  · change ¬((7 : Real) = (3 : Real) + 2)
    norm_num

theorem
    jacobi_arbitrary_integrals_parameter_constants_and_time_dependent_energy_are_independent :
    PhysicalJacobiTimeDependentRecoveryAt
        physicalJacobiCompleteIntegralReadout ∧
      ¬PhysicalJacobiTimeDependentRecoveryAt
          physicalJacobiMissingArbitraryCompleteIntegral ∧
        ¬PhysicalJacobiTimeDependentRecoveryAt
            physicalJacobiIncompleteParameterFamily ∧
          ¬PhysicalJacobiTimeDependentRecoveryAt
              physicalJacobiWrongHamiltonJacobiBalance ∧
            ¬PhysicalJacobiTimeDependentRecoveryAt
                physicalJacobiWrongParameterDerivative ∧
              physicalJacobiCompleteIntegralReadout.livingForceConserved = false ∧
                physicalJacobiCompleteIntegralReadout.energyDriftValue ≠ 0 ∧
                  physicalJacobiCompleteIntegralReadout.secondEndpointEquationSatisfied =
                      false ∧
                    PhysicalJacobiTimeDependentRecoveryAt
                      physicalJacobiWithSecondEndpointEquation := by
  norm_num [PhysicalJacobiTimeDependentRecoveryAt,
    physicalJacobiCompleteIntegralReadout,
    physicalJacobiMissingArbitraryCompleteIntegral,
    physicalJacobiIncompleteParameterFamily,
    physicalJacobiWrongHamiltonJacobiBalance,
    physicalJacobiWrongParameterDerivative,
    physicalJacobiWithSecondEndpointEquation]

theorem
    jacobi_autonomous_energy_reduction_and_explicit_time_dependence_are_distinct :
    PhysicalJacobiTimeDependentRecoveryAt
        physicalJacobiCompleteIntegralReadout ∧
      ¬PhysicalJacobiAutonomousReductionAt
          physicalJacobiCompleteIntegralReadout ∧
        PhysicalJacobiAutonomousReductionAt
            physicalJacobiAutonomousEnergyControl ∧
          ¬PhysicalJacobiTimeDependentRecoveryAt
              physicalJacobiAutonomousEnergyControl := by
  norm_num [PhysicalJacobiTimeDependentRecoveryAt,
    PhysicalJacobiAutonomousReductionAt,
    physicalJacobiCompleteIntegralReadout,
    physicalJacobiAutonomousEnergyControl]

theorem classical_complete_integral_source_overclaims_remain_epistemically_open :
    physicalClassicalInterpretationPossibility.TentativeAt
        physicalClassicalInterpretationEstablishment
          .stationaryActionAloneSuppliesHamiltonVaryingAction
            .hamiltonGeneralMethod1834 ∧
      physicalClassicalInterpretationPossibility.TentativeAt
          physicalClassicalInterpretationEstablishment
            .finalEndpointMomentumDeterminesInitialMomentumSign
              .hamiltonGeneralMethod1834 ∧
        physicalClassicalInterpretationPossibility.TentativeAt
            physicalClassicalInterpretationEstablishment
              .hamiltonMethodCoversNonconservativeForces
                .hamiltonGeneralMethod1834 ∧
          physicalClassicalInterpretationPossibility.TentativeAt
              physicalClassicalInterpretationEstablishment
                .endpointPrincipalMustEqualJacobiArbitraryCompleteIntegral
                  .jacobiPDEReduction1837 ∧
            physicalClassicalInterpretationPossibility.TentativeAt
                physicalClassicalInterpretationEstablishment
                  .everyFirstOrderSolutionIsACompleteIntegral
                    .jacobiPDEReduction1837 ∧
              physicalClassicalInterpretationPossibility.TentativeAt
                  physicalClassicalInterpretationEstablishment
                    .explicitlyTimeDependentPotentialConservesEnergy
                      .jacobiPDEReduction1837 ∧
                physicalClassicalInterpretationPossibility.TentativeAt
                    physicalClassicalInterpretationEstablishment
                      .jacobiRecoveryRequiresHamiltonSecondEndpointEquation
                        .jacobiPDEReduction1837 ∧
                  physicalClassicalInterpretationPossibility.TentativeAt
                      physicalClassicalInterpretationEstablishment
                        .completeIntegralRecoveryImpliesForwardUniqueness
                          .jacobiPDEReduction1837 ∧
                    physicalClassicalInterpretationPossibility.TentativeAt
                        physicalClassicalInterpretationEstablishment
                          .allPfaffProblemsReduceToOneCharacteristicSystem
                            .jacobiPDEReduction1837 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalClassicalInterpretationPossibility,
    physicalClassicalInterpretationEstablishment]

theorem
    complete_integral_dynamics_distinguishes_hamilton_endpoint_actions_jacobi_arbitrary_integrals_and_time_dependence :
    PhysicalSourceCompleteIntegralDynamicsAt .hamiltonGeneralMethod1834
        physicalHamiltonCompleteIntegralReadout
          physicalHamiltonCompleteIntegralModel ∧
      PhysicalSourceCompleteIntegralDynamicsAt .jacobiPDEReduction1837
          physicalJacobiCompleteIntegralReadout
            physicalJacobiCompleteIntegralModel ∧
        physicalHamiltonCompleteIntegralModel.characteristic ≠
            physicalJacobiCompleteIntegralModel.characteristic ∧
          physicalHamiltonCompleteIntegralReadout.finalEndpointDerivative = 2 ∧
            physicalHamiltonCompleteIntegralReadout.initialEndpointDerivative =
                -3 ∧
              physicalHamiltonCompleteIntegralReadout.actionVariationValue = 5 ∧
                physicalHamiltonCompleteIntegralReadout.independentParameterCount =
                    6 ∧
                  physicalHamiltonCompleteIntegralReadout.pentagonDistanceCount =
                      10 ∧
                    physicalHamiltonCompleteIntegralReadout.pentagonIndependentConditionCount =
                        1 ∧
                      physicalHamiltonCompleteIntegralReadout.fullTernaryIntegralCount =
                          9 ∧
                        physicalHamiltonCompleteIntegralReadout.relativeTernaryIntegralCount =
                            6 ∧
                          physicalJacobiCompleteIntegralReadout.energyDriftValue ≠ 0 ∧
                            physicalJacobiCompleteIntegralReadout.secondEndpointEquationSatisfied =
                                false ∧
                              ¬PhysicalHamiltonEndpointVariationAt
                                  physicalHamiltonWrongInitialMomentumSign ∧
                                ¬PhysicalHamiltonConservativeMethodScopeAt
                                    physicalHamiltonNonconservativeForces ∧
                                  ¬PhysicalJacobiTimeDependentRecoveryAt
                                      physicalJacobiMissingArbitraryCompleteIntegral ∧
                                    ¬PhysicalJacobiTimeDependentRecoveryAt
                                        physicalJacobiWrongParameterDerivative ∧
                                      physicalClassicalSourceBridgeAt
                                          .hamiltonGeneralMethod1834
                                            .hamiltonVaryingActionRetainsFinalMinusInitialPlusTimeEnergy ∧
                                        ¬physicalClassicalSourceBridgeAt
                                            .hamiltonGeneralMethod1834
                                              .jacobiTimeDependentForcesAllowNonconservedEnergy ∧
                                          physicalClassicalSourceBridgeAt
                                              .jacobiPDEReduction1837
                                                .jacobiSecondHamiltonEndpointEquationIsSufficientNotNecessary := by
  refine
    ⟨physical_hamilton_signed_endpoint_action_recovery_is_nonvacuous,
      physical_jacobi_time_dependent_complete_integral_recovery_is_nonvacuous,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change
      PhysicalClassicalScalar.hamiltonEndpointCharacteristicAction ≠
        .jacobiArbitraryCompleteIntegral
    decide
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · norm_num [physicalJacobiCompleteIntegralReadout]
  · rfl
  · exact
      hamilton_endpoint_signs_stationary_comparisons_completeness_and_scope_are_independent.2.1
  · exact
      hamilton_endpoint_signs_stationary_comparisons_completeness_and_scope_are_independent.2.2.2.2.2.2.2
  · exact
      jacobi_arbitrary_integrals_parameter_constants_and_time_dependent_energy_are_independent.2.1
  · exact
      jacobi_arbitrary_integrals_parameter_constants_and_time_dependent_energy_are_independent.2.2.2.2.1
  · simp [physicalClassicalSourceBridgeAt, physicalClassicalSourceBridges]
  · simp [physicalClassicalSourceBridgeAt, physicalClassicalSourceBridges]
  · simp [physicalClassicalSourceBridgeAt, physicalClassicalSourceBridges]

end CompleteIntegralDynamicsCountermodels

end PhysicsLogic.Framework
