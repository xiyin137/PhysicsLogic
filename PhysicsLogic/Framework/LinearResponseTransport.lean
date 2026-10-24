import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ReductionAndEmergence
import PhysicsLogic.Paradigm.ResponseCausality
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear Response Transport

Nakano 1956 and Kubo 1957 independently use the same narrow technical
inference.  An equilibrium system is placed in a declared linear-response
regime, an admissible time-dependent force acts on it, and a selected flux is
observed.  Separate paper-local calculations establish:

* a paper-local causal-response claim whose current clients separately
  realize nonvacuous retarded temporal support;
* representation of that kernel by an equilibrium correlation;
* a transport coefficient obtained from the kernel family.

The abstract transport interface does not define Hamiltonians, current
operators, thermal traces, spectral decompositions, relaxation times,
conductivity tensors, susceptibilities, or Green functions.  Those remain
paper-local.  `KernelArgument` is deliberately neutral: one paper may use a
time-domain kernel while another uses its frequency-domain representation.
The eight shared claims retain the exact selected semantics and the complete
setup-calculation-output route.
Their theory and world interpretations assert applicability and soundness of
the selected calculation, not that a physical conductor literally performs
the derivation.

The historical field name `causalLinearResponseAt` is not accepted as causal
semantics by itself. An explicit composition theorem reaches
`Paradigm.ResponseCausality.RetardedResponseAt` only through a paper-local
bridge from the retained causal-response fact. Nakano and Kubo supply that
bridge from their independently checked temporal-support calculations. The
framework keeps the field paper-neutral because its `KernelArgument` may be a
time variable in one client and a frequency variable in another.

The separate `RetardedLinearResponse` namespace supplies actual scalar
past-time convolution, measure-valued impulse probes, and a positive-time
Fourier readout. Nakano's (1)/(5) and Forster-Nelson-Stephen's retarded velocity
response independently need these operations. Their integrability and
nonzero-response contracts do not imply the broader equilibrium-to-transport
route above, an experimental observation, or a fluctuation-dissipation law.
Regular kernels have no distributional contact term; impulse witnesses
exclude equal source and response times without assigning a physical value
to an endpoint convention.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Philosophy.TheoryModel

universe
  uSystem uRegime uTemperature uProtocol uForce uFlux
  uKernelArgument uKernel uTransport uTheory uWorld uResponseTime uDerivation

/--
The proof-free equilibrium response side of a transport derivation. It retains
the selected equilibrium system and response-kernel family but no calculation
or transport proof.
-/
structure EquilibriumCorrelationResponseDescription
    (System : Type uSystem) (Regime : Type uRegime)
    (Temperature : Type uTemperature) (Protocol : Type uProtocol)
    (Force : Type uForce) (Flux : Type uFlux)
    (KernelArgument : Type uKernelArgument)
    (KernelValue : Type uKernel) where
  system : System
  regime : Regime
  temperature : Temperature
  protocol : Protocol
  force : Force
  flux : Flux
  selectedKernelSector : KernelArgument → Prop
  responseKernel : KernelArgument → KernelValue

/-!
The source-sensitive reduction retains the selected equilibrium-response
description together with one typed paper-local derivation and its
proposition-valued realization relation. It stores no response, correlation,
or transport proof.
-/
structure LinearResponseTransportDerivationSourceConstraint
    (System : Type uSystem) (Regime : Type uRegime)
    (Temperature : Type uTemperature) (Protocol : Type uProtocol)
    (Force : Type uForce) (Flux : Type uFlux)
    (KernelArgument : Type uKernelArgument)
    (KernelValue : Type uKernel) (Derivation : Type uDerivation) where
  equilibriumResponse :
    EquilibriumCorrelationResponseDescription
      System Regime Temperature Protocol Force Flux KernelArgument KernelValue
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- The proof-free driven transport description selected by the route. -/
structure DrivenLinearTransportDescription
    (System : Type uSystem) (Regime : Type uRegime)
    (Protocol : Type uProtocol) (Force : Type uForce) (Flux : Type uFlux)
    (TransportValue : Type uTransport) where
  system : System
  regime : Regime
  protocol : Protocol
  force : Force
  flux : Flux
  transportValue : TransportValue

/-- The selected represented transport behavior, distinct from either description. -/
structure ScopedLinearTransportBehavior
    (System : Type uSystem) (Regime : Type uRegime)
    (Protocol : Type uProtocol) (Force : Type uForce) (Flux : Type uFlux)
    (TransportValue : Type uTransport) where
  system : System
  regime : Regime
  protocol : Protocol
  force : Force
  flux : Flux
  transportValue : TransportValue

/--
The selected response calculation is proof-free data. It retains its physical
indices together with every relation, value map, and calculation predicate
used by the shared route.
-/
structure LinearResponseTransportCalculationModel
    (System : Type uSystem) (Regime : Type uRegime)
    (Temperature : Type uTemperature) (Protocol : Type uProtocol)
    (Force : Type uForce) (Flux : Type uFlux)
    (KernelArgument : Type uKernelArgument)
    (KernelValue : Type uKernel) (TransportValue : Type uTransport) where
  system : System
  regime : Regime
  temperature : Temperature
  protocol : Protocol
  force : Force
  flux : Flux
  selectedKernelSector : KernelArgument → Prop
  responseKernelAt :
    System → Flux → Force → KernelArgument → KernelValue
  transportValueAt :
    System → Flux → Force → TransportValue
  validAt : System → Regime → Prop
  equilibriumAt : System → Temperature → Regime → Prop
  linearResponseRegimeAt : System → Regime → Prop
  protocolAdmissibleAt : Protocol → Force → System → Regime → Prop
  fluxReadoutSelectedAt : Flux → System → Regime → Prop
  causalLinearResponseAt :
    System → Protocol → Force → Flux → Regime → Prop
  equilibriumCorrelationRepresentsKernelAt :
    KernelValue → System → Flux → Force → KernelArgument → Regime → Prop
  transportFromKernelFamilyAt :
    TransportValue → (KernelArgument → KernelValue) →
      System → Flux → Force → Regime → Prop
  transportValueRepresentsAt :
    TransportValue → System → Flux → Force → Regime → Prop
  responseCalculation : System → Prop
  equilibriumKernelCalculation : System → Prop
  transportCalculation : System → Prop

/-- The containing response theory is distinct from its selected model. -/
structure LinearResponseTransportTheory
    (Theory : Type uTheory)
    (System : Type uSystem) (Regime : Type uRegime)
    (Temperature : Type uTemperature) (Protocol : Type uProtocol)
    (Force : Type uForce) (Flux : Type uFlux)
    (KernelArgument : Type uKernelArgument)
    (KernelValue : Type uKernel) (TransportValue : Type uTransport) where
  theory : Theory
  calculation :
    LinearResponseTransportCalculationModel
      System Regime Temperature Protocol Force Flux
        KernelArgument KernelValue TransportValue

/--
The represented driven equilibrium system is distinct from both the model and
the theory using it.
-/
structure LinearResponseTransportWorld
    (World : Type uWorld)
    (System : Type uSystem) (Regime : Type uRegime)
    (Temperature : Type uTemperature) (Protocol : Type uProtocol)
    (Force : Type uForce) (Flux : Type uFlux)
    (KernelArgument : Type uKernelArgument)
    (KernelValue : Type uKernel) (TransportValue : Type uTransport) where
  world : World
  calculation :
    LinearResponseTransportCalculationModel
      System Regime Temperature Protocol Force Flux
        KernelArgument KernelValue TransportValue

/--
The complete shared content of the Nakano and Kubo transport routes.
Paper-local theory and world interpretations state that the selected setup
and calculations are applicable and sound; they do not identify a physical
system with the act of performing a symbolic calculation.
-/
inductive LinearResponseTransportClaim where
  | selectedLinearResponseTransportSemantics
  | selectedEquilibriumLinearResponseSetup
  | responseCalculation
  | equilibriumKernelCalculation
  | transportCalculation
  | causalResponse
  | equilibriumKernelRepresentation
  | transportReadout
deriving DecidableEq, Repr

/--
Paper-local meanings for model use and physical representation. The theory
and world predicates are separate because a model consequence does not
automatically become either a theory consequence or a physical fact.
-/
structure LinearResponseTransportInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (System : Type uSystem) (Regime : Type uRegime)
    (Temperature : Type uTemperature) (Protocol : Type uProtocol)
    (Force : Type uForce) (Flux : Type uFlux)
    (KernelArgument : Type uKernelArgument)
    (KernelValue : Type uKernel) (TransportValue : Type uTransport) where
  theoryUsesLinearResponseModel :
    Theory →
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue →
      Prop
  linearResponseModelRepresentsWorld :
    LinearResponseTransportCalculationModel
      System Regime Temperature Protocol Force Flux
        KernelArgument KernelValue TransportValue →
      World → Prop
  theoryClaim :
    Theory →
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue →
      LinearResponseTransportClaim → Prop
  physicalClaim :
    World →
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue →
      LinearResponseTransportClaim → Prop

def linearResponseTransportTheoryAt
    {Theory : Type uTheory}
    {System : Type uSystem} {Regime : Type uRegime}
    {Temperature : Type uTemperature} {Protocol : Type uProtocol}
    {Force : Type uForce} {Flux : Type uFlux}
    {KernelArgument : Type uKernelArgument}
    {KernelValue : Type uKernel} {TransportValue : Type uTransport}
    (theory : Theory)
    (calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue) :
    LinearResponseTransportTheory
      Theory System Regime Temperature Protocol Force Flux
        KernelArgument KernelValue TransportValue :=
  ⟨theory, calculation⟩

def linearResponseTransportWorldAt
    {World : Type uWorld}
    {System : Type uSystem} {Regime : Type uRegime}
    {Temperature : Type uTemperature} {Protocol : Type uProtocol}
    {Force : Type uForce} {Flux : Type uFlux}
    {KernelArgument : Type uKernelArgument}
    {KernelValue : Type uKernel} {TransportValue : Type uTransport}
    (world : World)
    (calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue) :
    LinearResponseTransportWorld
      World System Regime Temperature Protocol Force Flux
        KernelArgument KernelValue TransportValue :=
  ⟨world, calculation⟩

structure LinearResponseTransportContext
    (System : Type uSystem) (Regime : Type uRegime)
    (Temperature : Type uTemperature) (Protocol : Type uProtocol)
    (Force : Type uForce) (Flux : Type uFlux)
    (KernelArgument : Type uKernelArgument)
    (KernelValue : Type uKernel) (TransportValue : Type uTransport) where
  validity : ValidityContext System Regime
  selectedSystem : System
  selectedRegime : Regime
  selectedTemperature : Temperature
  selectedProtocol : Protocol
  selectedForce : Force
  selectedFlux : Flux
  selectedKernelSector : KernelArgument → Prop

  responseKernelAt :
    System → Flux → Force → KernelArgument → KernelValue
  transportValueAt :
    System → Flux → Force → TransportValue

  equilibriumAt : System → Temperature → Regime → Prop
  linearResponseRegimeAt : System → Regime → Prop
  protocolAdmissibleAt : Protocol → Force → System → Regime → Prop
  fluxReadoutSelectedAt : Flux → System → Regime → Prop

  causalLinearResponseAt :
    System → Protocol → Force → Flux → Regime → Prop
  equilibriumCorrelationRepresentsKernelAt :
    KernelValue → System → Flux → Force → KernelArgument → Regime → Prop
  transportFromKernelFamilyAt :
    TransportValue → (KernelArgument → KernelValue) →
      System → Flux → Force → Regime → Prop
  transportValueRepresentsAt :
    TransportValue → System → Flux → Force → Regime → Prop

  responseCalculation : System → Prop
  equilibriumKernelCalculation : System → Prop
  transportCalculation : System → Prop

namespace LinearResponseTransportCalculationModel

variable
  {System : Type uSystem} {Regime : Type uRegime}
  {Temperature : Type uTemperature} {Protocol : Type uProtocol}
  {Force : Type uForce} {Flux : Type uFlux}
  {KernelArgument : Type uKernelArgument}
  {KernelValue : Type uKernel} {TransportValue : Type uTransport}
  (model :
    LinearResponseTransportCalculationModel
      System Regime Temperature Protocol Force Flux
        KernelArgument KernelValue TransportValue)

/-- Exact proof-free equilibrium-correlation description selected by the model. -/
def selectedEquilibriumCorrelationResponseDescription :
    EquilibriumCorrelationResponseDescription
      System Regime Temperature Protocol Force Flux KernelArgument KernelValue where
  system := model.system
  regime := model.regime
  temperature := model.temperature
  protocol := model.protocol
  force := model.force
  flux := model.flux
  selectedKernelSector := model.selectedKernelSector
  responseKernel := fun argument =>
    model.responseKernelAt model.system model.flux model.force argument

/-- The exact source-sensitive transport constraint selected by this model. -/
def selectedLinearResponseTransportDerivationSourceConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    LinearResponseTransportDerivationSourceConstraint
      System Regime Temperature Protocol Force Flux KernelArgument KernelValue
        Derivation where
  equilibriumResponse := model.selectedEquilibriumCorrelationResponseDescription
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- Exact driven transport description selected by the model. -/
def selectedDrivenLinearTransportDescription :
    DrivenLinearTransportDescription
      System Regime Protocol Force Flux TransportValue where
  system := model.system
  regime := model.regime
  protocol := model.protocol
  force := model.force
  flux := model.flux
  transportValue :=
    model.transportValueAt model.system model.flux model.force

/-- Exact represented transport behavior selected by the model. -/
def selectedScopedLinearTransportBehavior :
    ScopedLinearTransportBehavior
      System Regime Protocol Force Flux TransportValue where
  system := model.system
  regime := model.regime
  protocol := model.protocol
  force := model.force
  flux := model.flux
  transportValue :=
    model.transportValueAt model.system model.flux model.force

/--
The declared kernel sector contains an actual argument. This prevents the
sector-wide equilibrium-correlation claim from holding only because its
domain is empty.
-/
def ActiveKernelSector : Prop :=
  ∃ argument, model.selectedKernelSector argument

def Setup : Prop :=
  model.validAt model.system model.regime ∧
    model.equilibriumAt model.system model.temperature model.regime ∧
      model.linearResponseRegimeAt model.system model.regime ∧
        model.protocolAdmissibleAt
            model.protocol model.force model.system model.regime ∧
          model.fluxReadoutSelectedAt model.flux model.system model.regime ∧
            model.ActiveKernelSector

def ResponseBridge : Prop :=
  model.responseCalculation model.system →
    model.causalLinearResponseAt
      model.system model.protocol model.force model.flux model.regime

def EquilibriumKernelBridge : Prop :=
  model.equilibriumKernelCalculation model.system →
    ∀ argument,
      model.selectedKernelSector argument →
        model.equilibriumCorrelationRepresentsKernelAt
          (model.responseKernelAt
            model.system model.flux model.force argument)
          model.system model.flux model.force argument model.regime

def TransportBridge : Prop :=
  model.transportCalculation model.system →
    model.transportFromKernelFamilyAt
        (model.transportValueAt model.system model.flux model.force)
        (fun argument =>
          model.responseKernelAt
            model.system model.flux model.force argument)
        model.system model.flux model.force model.regime ∧
      model.transportValueRepresentsAt
        (model.transportValueAt model.system model.flux model.force)
        model.system model.flux model.force model.regime

def TechnicalRouteApplicable : Prop :=
  model.Setup ∧
    model.responseCalculation model.system ∧
      model.equilibriumKernelCalculation model.system ∧
        model.transportCalculation model.system ∧
          model.ResponseBridge ∧
            model.EquilibriumKernelBridge ∧
              model.TransportBridge

def CausalResponse : Prop :=
  model.causalLinearResponseAt
    model.system model.protocol model.force model.flux model.regime

def EquilibriumKernelRepresentation : Prop :=
  ∀ argument,
    model.selectedKernelSector argument →
      model.equilibriumCorrelationRepresentsKernelAt
        (model.responseKernelAt
          model.system model.flux model.force argument)
        model.system model.flux model.force argument model.regime

def TransportReadout : Prop :=
  model.transportFromKernelFamilyAt
      (model.transportValueAt model.system model.flux model.force)
      (fun argument =>
        model.responseKernelAt model.system model.flux model.force argument)
      model.system model.flux model.force model.regime ∧
    model.transportValueRepresentsAt
      (model.transportValueAt model.system model.flux model.force)
      model.system model.flux model.force model.regime

/--
The direct, nonvacuous linear-response transport result. The setup contains
an actual kernel argument, while the three supplied calculations and their
causal-response, equilibrium-kernel, and transport outputs hold directly. No
implication-valued route bridge is stored here.
-/
def NonvacuousLinearResponseTransportAt : Prop :=
  model.Setup ∧
    model.responseCalculation model.system ∧
      model.equilibriumKernelCalculation model.system ∧
        model.transportCalculation model.system ∧
          model.CausalResponse ∧
            model.EquilibriumKernelRepresentation ∧
              model.TransportReadout

/-!
The derivational projection follows the common source order. Realization
requires the inhabited equilibrium linear-response setup. Microscopic support
retains all three calculations, their bridge laws, and the actual causal and
equilibrium-kernel outputs. The driven description exhibits only the selected
transport readout. This is a reduction of one scoped transport calculation,
not a reduction of the complete equilibrium and nonequilibrium theories.
-/
def toDerivationalReductionContext :
    RealizationContext
      (EquilibriumCorrelationResponseDescription
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue)
      (DrivenLinearTransportDescription
        System Regime Protocol Force Flux TransportValue)
      (ScopedLinearTransportBehavior
        System Regime Protocol Force Flux TransportValue) where
  realizes := fun equilibriumDescription drivenDescription =>
    equilibriumDescription =
        model.selectedEquilibriumCorrelationResponseDescription ∧
      drivenDescription = model.selectedDrivenLinearTransportDescription ∧
        model.Setup
  microSupports := fun equilibriumDescription behavior =>
    equilibriumDescription =
        model.selectedEquilibriumCorrelationResponseDescription ∧
      behavior = model.selectedScopedLinearTransportBehavior ∧
        model.responseCalculation model.system ∧
          model.equilibriumKernelCalculation model.system ∧
            model.transportCalculation model.system ∧
              model.ResponseBridge ∧
                model.EquilibriumKernelBridge ∧
                  model.TransportBridge ∧
                    model.CausalResponse ∧
                      model.EquilibriumKernelRepresentation
  macroExhibits := fun drivenDescription behavior =>
    drivenDescription = model.selectedDrivenLinearTransportDescription ∧
      behavior = model.selectedScopedLinearTransportBehavior ∧
        model.TransportReadout

/--
One actual equilibrium/driven pair, the derivation bridge, direct microscopic
support, and represented transport readout.
-/
def DirectEquilibriumTransportDerivationalReductionAt : Prop :=
  model.toDerivationalReductionContext.DerivationBridge ∧
    model.toDerivationalReductionContext.realizes
        model.selectedEquilibriumCorrelationResponseDescription
          model.selectedDrivenLinearTransportDescription ∧
      model.toDerivationalReductionContext.microSupports
          model.selectedEquilibriumCorrelationResponseDescription
            model.selectedScopedLinearTransportBehavior ∧
        model.toDerivationalReductionContext.macroExhibits
          model.selectedDrivenLinearTransportDescription
            model.selectedScopedLinearTransportBehavior

/-!
The source-sensitive projection replaces the ordinary equilibrium-response
description by the typed derivation constraint. The driven description and
transport behavior remain unchanged, so a common transport readout does not
identify Nakano's time-domain kernel calculation with Kubo's canonical
response, relaxation, and frequency-domain correlation derivation.
-/
def toSourceSensitiveDerivationalReductionContext
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    RealizationContext
      (LinearResponseTransportDerivationSourceConstraint
        System Regime Temperature Protocol Force Flux KernelArgument KernelValue
          Derivation)
      (DrivenLinearTransportDescription
        System Regime Protocol Force Flux TransportValue)
      (ScopedLinearTransportBehavior
        System Regime Protocol Force Flux TransportValue) where
  realizes := fun sourceDescription drivenDescription =>
    sourceDescription =
        model.selectedLinearResponseTransportDerivationSourceConstraint
          sourceDerivation derivationObtains ∧
      drivenDescription = model.selectedDrivenLinearTransportDescription ∧
        model.Setup
  microSupports := fun sourceDescription behavior =>
    sourceDescription =
        model.selectedLinearResponseTransportDerivationSourceConstraint
          sourceDerivation derivationObtains ∧
      behavior = model.selectedScopedLinearTransportBehavior ∧
        derivationObtains sourceDerivation ∧
          model.responseCalculation model.system ∧
            model.equilibriumKernelCalculation model.system ∧
              model.transportCalculation model.system ∧
                model.ResponseBridge ∧
                  model.EquilibriumKernelBridge ∧
                    model.TransportBridge ∧
                      model.CausalResponse ∧
                        model.EquilibriumKernelRepresentation
  macroExhibits := fun drivenDescription behavior =>
    drivenDescription = model.selectedDrivenLinearTransportDescription ∧
      behavior = model.selectedScopedLinearTransportBehavior ∧
        model.TransportReadout

/-- One source-sensitive equilibrium-to-transport derivational reduction. -/
def DirectSourceEquilibriumTransportDerivationalReductionAt
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  let sourceContext :=
    model.toSourceSensitiveDerivationalReductionContext
      sourceDerivation derivationObtains
  sourceContext.DerivationBridge ∧
    sourceContext.realizes
        (model.selectedLinearResponseTransportDerivationSourceConstraint
          sourceDerivation derivationObtains)
        model.selectedDrivenLinearTransportDescription ∧
      sourceContext.microSupports
          (model.selectedLinearResponseTransportDerivationSourceConstraint
            sourceDerivation derivationObtains)
          model.selectedScopedLinearTransportBehavior ∧
        sourceContext.macroExhibits
          model.selectedDrivenLinearTransportDescription
            model.selectedScopedLinearTransportBehavior

/--
Compose a completed transport calculation with explicit paper-local temporal
support semantics. The bridge is a theorem hypothesis because the neutral
technical field `causalLinearResponseAt` is not itself a definition of
retarded response.
-/
theorem nonvacuous_transport_with_retarded_response_semantics_realizes_retarded_response
    {ResponseTime : Type uResponseTime}
    (responseCausality :
      PhysicsLogic.Paradigm.ResponseCausality.ResponseCausalityContext
        System Protocol Force Flux ResponseTime Regime)
    (transport : model.NonvacuousLinearResponseTransportAt)
    (retardedBridge :
      model.CausalResponse →
        responseCausality.RetardedResponseAt
          model.protocol model.force model.flux model.system model.regime) :
    responseCausality.RetardedResponseAt
      model.protocol model.force model.flux model.system model.regime :=
  retardedBridge transport.2.2.2.2.1

end LinearResponseTransportCalculationModel

namespace LinearResponseTransportContext

variable
  {System : Type uSystem} {Regime : Type uRegime}
  {Temperature : Type uTemperature} {Protocol : Type uProtocol}
  {Force : Type uForce} {Flux : Type uFlux}
  {KernelArgument : Type uKernelArgument}
  {KernelValue : Type uKernel} {TransportValue : Type uTransport}
  (context :
    LinearResponseTransportContext
      System Regime Temperature Protocol Force Flux KernelArgument
        KernelValue TransportValue)

/-- The exact proof-free calculation model induced by this context. -/
def calculationModel :
    LinearResponseTransportCalculationModel
      System Regime Temperature Protocol Force Flux
        KernelArgument KernelValue TransportValue where
  system := context.selectedSystem
  regime := context.selectedRegime
  temperature := context.selectedTemperature
  protocol := context.selectedProtocol
  force := context.selectedForce
  flux := context.selectedFlux
  selectedKernelSector := context.selectedKernelSector
  responseKernelAt := context.responseKernelAt
  transportValueAt := context.transportValueAt
  validAt := context.validity.validAt
  equilibriumAt := context.equilibriumAt
  linearResponseRegimeAt := context.linearResponseRegimeAt
  protocolAdmissibleAt := context.protocolAdmissibleAt
  fluxReadoutSelectedAt := context.fluxReadoutSelectedAt
  causalLinearResponseAt := context.causalLinearResponseAt
  equilibriumCorrelationRepresentsKernelAt :=
    context.equilibriumCorrelationRepresentsKernelAt
  transportFromKernelFamilyAt := context.transportFromKernelFamilyAt
  transportValueRepresentsAt := context.transportValueRepresentsAt
  responseCalculation := context.responseCalculation
  equilibriumKernelCalculation := context.equilibriumKernelCalculation
  transportCalculation := context.transportCalculation

/--
The selected model is exactly the physical data, relations, value maps, and
calculation predicates declared by the paper-local adapter.
-/
def SelectedLinearResponseTransportSemanticsAt
    (model :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue) : Prop :=
  model = context.calculationModel

def SetupAt
    (_context :
      LinearResponseTransportContext
        System Regime Temperature Protocol Force Flux KernelArgument
          KernelValue TransportValue)
    (model :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue) : Prop :=
  model.Setup

def ResponseBridgeAt
    (_context :
      LinearResponseTransportContext
        System Regime Temperature Protocol Force Flux KernelArgument
          KernelValue TransportValue)
    (model :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue) : Prop :=
  model.ResponseBridge

def EquilibriumKernelBridgeAt
    (_context :
      LinearResponseTransportContext
        System Regime Temperature Protocol Force Flux KernelArgument
          KernelValue TransportValue)
    (model :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue) : Prop :=
  model.EquilibriumKernelBridge

def TransportBridgeAt
    (_context :
      LinearResponseTransportContext
        System Regime Temperature Protocol Force Flux KernelArgument
          KernelValue TransportValue)
    (model :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue) : Prop :=
  model.TransportBridge

def RouteApplicableAt
    (model :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue) : Prop :=
  context.SelectedLinearResponseTransportSemanticsAt model ∧
    model.TechnicalRouteApplicable

/--
Ordinary structural semantics for the selected linear-response transport
route. Satisfaction retains the exact proof-free equilibrium-response
description and complete raw route, while the explained phenomenon is the
selected scoped transport behavior with its direct nonvacuous endpoint.
This is distinct from the derivational-reduction relation below.
-/
def toStructuralExplanationContext
    (calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue) :
    StructuralExplanationContext
      (LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
      (EquilibriumCorrelationResponseDescription
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue)
      (ScopedLinearTransportBehavior
        System Regime Protocol Force Flux TransportValue)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = calculation ∧
      constraint =
          calculation.selectedEquilibriumCorrelationResponseDescription ∧
        scope = () ∧
          context.RouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = calculation ∧
      phenomenon = calculation.selectedScopedLinearTransportBehavior ∧
        scope = () ∧
          candidate.NonvacuousLinearResponseTransportAt

/-- Ordinary structural explanation of one selected transport route. -/
def DirectStructuralLinearResponseTransportExplanationAt
    (calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue) : Prop :=
  (context.toStructuralExplanationContext calculation)
    |>.StructurallyExplains calculation
      calculation.selectedScopedLinearTransportBehavior ()

/--
Source-sensitive structural semantics for one selected transport route. The
source constraint retains a typed paper-local derivation and its raw
proposition-valued realization relation; it stores no established transport
endpoint or ordinary explanation.
-/
def toSourceStructuralExplanationContext
    (calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
      (LinearResponseTransportDerivationSourceConstraint
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue Derivation)
      (ScopedLinearTransportBehavior
        System Regime Protocol Force Flux TransportValue)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = calculation ∧
      constraint =
          calculation.selectedLinearResponseTransportDerivationSourceConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            context.RouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = calculation ∧
      phenomenon = calculation.selectedScopedLinearTransportBehavior ∧
        scope = () ∧
          candidate.NonvacuousLinearResponseTransportAt

/-- Source-sensitive structural explanation of one selected transport route. -/
def DirectSourceStructuralLinearResponseTransportExplanationAt
    (calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      calculation sourceDerivation derivationObtains)
    |>.StructurallyExplains calculation
      calculation.selectedScopedLinearTransportBehavior ()

def EstablishedLinearResponseTransportAt
    (model :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue) : Prop :=
  context.SelectedLinearResponseTransportSemanticsAt model ∧
    model.NonvacuousLinearResponseTransportAt

theorem established_transport_iff_selected_and_nonvacuous
    {model :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue} :
    context.EstablishedLinearResponseTransportAt model ↔
      context.SelectedLinearResponseTransportSemanticsAt model ∧
        model.NonvacuousLinearResponseTransportAt :=
  Iff.rfl

/-- The exact technical meaning of every shared claim. -/
def ClaimHoldsAt
    (model :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
    (claim : LinearResponseTransportClaim) : Prop :=
  match claim with
  | .selectedLinearResponseTransportSemantics =>
      context.SelectedLinearResponseTransportSemanticsAt model
  | .selectedEquilibriumLinearResponseSetup => model.Setup
  | .responseCalculation =>
      model.responseCalculation model.system
  | .equilibriumKernelCalculation =>
      model.equilibriumKernelCalculation model.system
  | .transportCalculation =>
      model.transportCalculation model.system
  | .causalResponse => model.CausalResponse
  | .equilibriumKernelRepresentation =>
      model.EquilibriumKernelRepresentation
  | .transportReadout => model.TransportReadout

/--
Interpret the selected response calculation without identifying it with its
containing theory or represented driven equilibrium system.
-/
def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LinearResponseTransportInterpretation
        Theory World System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue) :
    TheoryModelContext
      (LinearResponseTransportWorld
        World System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
      (LinearResponseTransportTheory
        Theory System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
      (LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
      LinearResponseTransportClaim
      Unit where
  modelOf calculation theoryUse :=
    theoryUse.calculation = calculation ∧
      context.SelectedLinearResponseTransportSemanticsAt calculation ∧
        calculation.Setup ∧
          interpretation.theoryUsesLinearResponseModel
            theoryUse.theory calculation
  represents calculation representedWorld _scope :=
    representedWorld.calculation = calculation ∧
      context.SelectedLinearResponseTransportSemanticsAt calculation ∧
        calculation.Setup ∧
          interpretation.linearResponseModelRepresentsWorld
            calculation representedWorld.world
  modelEntails calculation claim _scope :=
    context.SelectedLinearResponseTransportSemanticsAt calculation ∧
      context.ClaimHoldsAt calculation claim
  theoryEntails theoryUse claim _scope :=
    interpretation.theoryUsesLinearResponseModel
        theoryUse.theory theoryUse.calculation ∧
      interpretation.theoryClaim
        theoryUse.theory theoryUse.calculation claim
  trueIn representedWorld claim _scope :=
    interpretation.linearResponseModelRepresentsWorld
        representedWorld.calculation representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.calculation claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LinearResponseTransportInterpretation
        Theory World System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
    (theory : Theory)
    (world : World)
    (calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue) : Prop :=
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory
        calculation
        (linearResponseTransportTheoryAt theory calculation) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        calculation
        (linearResponseTransportWorldAt world calculation) ())

def TheoryModelGroundedLinearResponseTransportAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LinearResponseTransportInterpretation
        Theory World System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
    (theory : Theory)
    (world : World)
    (calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue) : Prop :=
  context.EstablishedLinearResponseTransportAt calculation ∧
    context.TheoryModelGroundingAt
      interpretation theory world calculation

theorem setup_calculations_and_bridges_make_route_applicable
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (selected :
      context.SelectedLinearResponseTransportSemanticsAt calculation)
    (setup : calculation.Setup)
    (response : calculation.responseCalculation calculation.system)
    (kernel : calculation.equilibriumKernelCalculation calculation.system)
    (transport : calculation.transportCalculation calculation.system)
    (responseBridge : calculation.ResponseBridge)
    (kernelBridge : calculation.EquilibriumKernelBridge)
    (transportBridge : calculation.TransportBridge) :
    context.RouteApplicableAt calculation :=
  ⟨selected, setup, response, kernel, transport,
    responseBridge, kernelBridge, transportBridge⟩

theorem applicable_route_establishes_linear_response_transport
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (applicable : context.RouteApplicableAt calculation) :
    context.EstablishedLinearResponseTransportAt calculation := by
  rcases applicable with
    ⟨selected, setup, response, kernel, transport,
      responseBridge, kernelBridge, transportBridge⟩
  rcases transportBridge transport with
    ⟨fromKernel, representsTransport⟩
  exact
    ⟨selected, setup, response, kernel, transport,
      responseBridge response, kernelBridge kernel,
      fromKernel, representsTransport⟩

/--
The complete raw transport route structurally explains its selected scoped
behavior without consuming an established endpoint or a derivational
reduction bundle.
-/
theorem
    applicable_route_realizes_structural_linear_response_transport_explanation
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (applicable : context.RouteApplicableAt calculation) :
    context.DirectStructuralLinearResponseTransportExplanationAt
      calculation := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext calculation)
    calculation
    calculation.selectedEquilibriumCorrelationResponseDescription
    calculation.selectedScopedLinearTransportBehavior ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _scope, candidateRoute⟩
    rcases candidateRoute with
      ⟨_selected, setup, response, kernel, transport,
        responseBridge, kernelBridge, transportBridge⟩
    exact
      ⟨rfl, rfl, rfl, setup, response, kernel, transport,
        responseBridge response, kernelBridge kernel,
        transportBridge transport⟩

/--
A realized typed paper derivation and complete raw route structurally explain
the selected transport behavior without consuming an established endpoint or
the ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_linear_response_transport_explanation
    (calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.RouteApplicableAt calculation) :
    context.DirectSourceStructuralLinearResponseTransportExplanationAt
      calculation sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      calculation sourceDerivation derivationObtains)
    calculation
    (calculation.selectedLinearResponseTransportDerivationSourceConstraint
      sourceDerivation derivationObtains)
    calculation.selectedScopedLinearTransportBehavior ()
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _scope, _sourceRealized,
        candidateRoute⟩
    rcases candidateRoute with
      ⟨_selected, setup, response, kernel, transport,
        responseBridge, kernelBridge, transportBridge⟩
    exact
      ⟨rfl, rfl, rfl, setup, response, kernel, transport,
        responseBridge response, kernelBridge kernel,
        transportBridge transport⟩

/-- A source-sensitive structural explanation exposes its paper derivation. -/
theorem
    source_structural_linear_response_transport_explanation_exposes_derivation
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralLinearResponseTransportExplanationAt
        calculation sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/--
Forgetting paper-local provenance retains the ordinary structural transport
explanation, while the selected route and scoped behavior stay fixed.
-/
theorem
    source_structural_linear_response_transport_explanation_entails_ordinary_explanation
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralLinearResponseTransportExplanationAt
        calculation sourceDerivation derivationObtains) :
    context.DirectStructuralLinearResponseTransportExplanationAt
      calculation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_linear_response_transport_explanation
        satisfies.2.2.2.2

/-- Structural explanation entails the direct nonvacuous transport endpoint. -/
theorem
    structural_linear_response_transport_explanation_entails_nonvacuous_transport
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (explanation :
      context.DirectStructuralLinearResponseTransportExplanationAt
        calculation) :
    calculation.NonvacuousLinearResponseTransportAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext calculation)
      calculation calculation.selectedScopedLinearTransportBehavior ()
        explanation
  exact obtains.2.2.2

/--
The source-ordered equilibrium response, correlation, and transport route
directly realizes a scoped derivational reduction. No established or
nonvacuous terminal wrapper is consumed.
-/
theorem applicable_route_realizes_equilibrium_transport_derivational_reduction
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (applicable : context.RouteApplicableAt calculation) :
    calculation.DirectEquilibriumTransportDerivationalReductionAt := by
  rcases applicable with
    ⟨_selected, setup, response, kernel, transport,
      responseBridge, kernelBridge, transportBridge⟩
  have causalResponse := responseBridge response
  have equilibriumKernel := kernelBridge kernel
  have transportReadout := transportBridge transport
  refine
    ⟨?_, ⟨rfl, rfl, setup⟩,
      ⟨rfl, rfl, response, kernel, transport,
        responseBridge, kernelBridge, transportBridge,
          causalResponse, equilibriumKernel⟩,
      ⟨rfl, rfl, transportReadout⟩⟩
  intro equilibriumDescription drivenDescription behavior realizes supports
  rcases realizes with ⟨rfl, rfl, _candidateSetup⟩
  rcases supports with
    ⟨_selectedEquilibrium, rfl, _response, _kernel,
      candidateTransport, _responseBridge, _kernelBridge,
        candidateTransportBridge, _causalResponse,
          _equilibriumKernel⟩
  exact ⟨rfl, rfl, candidateTransportBridge candidateTransport⟩

/--
A realized paper-local derivation and complete raw response/correlation route
establish the source-sensitive reduction without consuming the ordinary
reduction, an established transport endpoint, or a nonvacuous wrapper.
-/
theorem
    source_derivation_and_applicable_route_realize_source_equilibrium_transport_derivational_reduction
    (calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.RouteApplicableAt calculation) :
    calculation.DirectSourceEquilibriumTransportDerivationalReductionAt
      sourceDerivation derivationObtains := by
  rcases applicable with
    ⟨_selected, setup, response, kernel, transport,
      responseBridge, kernelBridge, transportBridge⟩
  have causalResponse := responseBridge response
  have equilibriumKernel := kernelBridge kernel
  have transportReadout := transportBridge transport
  refine
    ⟨?_, ⟨rfl, rfl, setup⟩,
      ⟨rfl, rfl, sourceRealized, response, kernel, transport,
        responseBridge, kernelBridge, transportBridge,
          causalResponse, equilibriumKernel⟩,
      ⟨rfl, rfl, transportReadout⟩⟩
  intro sourceDescription drivenDescription behavior realizes supports
  rcases realizes with ⟨rfl, rfl, _candidateSetup⟩
  rcases supports with
    ⟨_selectedSource, rfl, _sourceRealized, _response, _kernel,
      candidateTransport, _responseBridge, _kernelBridge,
        candidateTransportBridge, _causalResponse,
          _equilibriumKernel⟩
  exact ⟨rfl, rfl, candidateTransportBridge candidateTransport⟩

/-- A source-sensitive reduction exposes its paper-local derivation. -/
theorem
    source_equilibrium_transport_derivational_reduction_exposes_source_derivation
    (calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      calculation.DirectSourceEquilibriumTransportDerivationalReductionAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation :=
  reduction.2.2.1.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary equilibrium-
transport derivational reduction.
-/
theorem
    source_equilibrium_transport_derivational_reduction_entails_ordinary_reduction
    (calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (sourceReduction :
      calculation.DirectSourceEquilibriumTransportDerivationalReductionAt
        sourceDerivation derivationObtains) :
    calculation.DirectEquilibriumTransportDerivationalReductionAt := by
  rcases sourceReduction with
    ⟨sourceBridge, sourceRealizes, sourceSupports, sourceExhibits⟩
  rcases sourceRealizes with
    ⟨_selectedSource, _selectedTarget, setup⟩
  rcases sourceSupports with
    ⟨_selectedSourceAgain, _selectedBehavior, sourceRealized,
      response, kernel, transport, responseBridge, kernelBridge,
        transportBridge, causalResponse, equilibriumKernel⟩
  refine
    ⟨?_, ⟨rfl, rfl, setup⟩,
      ⟨rfl, rfl, response, kernel, transport,
        responseBridge, kernelBridge, transportBridge,
          causalResponse, equilibriumKernel⟩,
      sourceExhibits⟩
  intro equilibriumDescription drivenDescription behavior realizes supports
  rcases realizes with
    ⟨_ordinarySource, targetEq, candidateSetup⟩
  rcases supports with
    ⟨_ordinarySourceAgain, behaviorEq, candidateResponse, candidateKernel,
      candidateTransport, candidateResponseBridge, candidateKernelBridge,
        candidateTransportBridge, candidateCausalResponse,
          candidateEquilibriumKernel⟩
  exact
    sourceBridge
      (calculation.selectedLinearResponseTransportDerivationSourceConstraint
        sourceDerivation derivationObtains)
      drivenDescription behavior
      ⟨rfl, targetEq, candidateSetup⟩
      ⟨rfl, behaviorEq, sourceRealized, candidateResponse, candidateKernel,
        candidateTransport, candidateResponseBridge, candidateKernelBridge,
          candidateTransportBridge, candidateCausalResponse,
            candidateEquilibriumKernel⟩

/-- A direct reduction exposes the exact represented transport readout. -/
theorem equilibrium_transport_derivational_reduction_exposes_transport_readout
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (reduction :
      calculation.DirectEquilibriumTransportDerivationalReductionAt) :
    calculation.TransportReadout := by
  rcases reduction with ⟨_bridge, _realizes, _supports, macroExhibits⟩
  exact macroExhibits.2.2

/-- A source-sensitive reduction exposes the exact transport readout. -/
theorem
    source_equilibrium_transport_derivational_reduction_exposes_transport_readout
    (calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      calculation.DirectSourceEquilibriumTransportDerivationalReductionAt
        sourceDerivation derivationObtains) :
    calculation.TransportReadout := by
  exact reduction.2.2.2.2.2

theorem established_transport_exhibits_nonvacuous_kernel_route
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (established :
      context.EstablishedLinearResponseTransportAt calculation) :
    calculation.NonvacuousLinearResponseTransportAt :=
  established.2

theorem established_transport_with_retarded_response_semantics_realizes_retarded_response
    {ResponseTime : Type uResponseTime}
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (responseCausality :
      PhysicsLogic.Paradigm.ResponseCausality.ResponseCausalityContext
        System Protocol Force Flux ResponseTime Regime)
    (established :
      context.EstablishedLinearResponseTransportAt calculation)
    (retardedBridge :
      calculation.CausalResponse →
        responseCausality.RetardedResponseAt
          calculation.protocol calculation.force calculation.flux
            calculation.system calculation.regime) :
    responseCausality.RetardedResponseAt
      calculation.protocol calculation.force calculation.flux
        calculation.system calculation.regime :=
  calculation
    |>.nonvacuous_transport_with_retarded_response_semantics_realizes_retarded_response
      responseCausality established.2 retardedBridge

theorem established_transport_realizes_every_shared_claim
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (established :
      context.EstablishedLinearResponseTransportAt calculation) :
    ∀ claim, context.ClaimHoldsAt calculation claim := by
  intro claim
  cases claim with
  | selectedLinearResponseTransportSemantics => exact established.1
  | selectedEquilibriumLinearResponseSetup => exact established.2.1
  | responseCalculation => exact established.2.2.1
  | equilibriumKernelCalculation => exact established.2.2.2.1
  | transportCalculation => exact established.2.2.2.2.1
  | causalResponse => exact established.2.2.2.2.2.1
  | equilibriumKernelRepresentation => exact established.2.2.2.2.2.2.1
  | transportReadout => exact established.2.2.2.2.2.2.2

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LinearResponseTransportInterpretation
        Theory World System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
    (theory : Theory)
    (world : World)
    (calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
    (selected :
      context.SelectedLinearResponseTransportSemanticsAt calculation)
    (setup : calculation.Setup)
    (theoryUses :
      interpretation.theoryUsesLinearResponseModel theory calculation)
    (represents :
      interpretation.linearResponseModelRepresentsWorld calculation world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt calculation claim →
          interpretation.theoryClaim theory calculation claim)
    (physicalTransfer :
      ∀ claim,
        context.ClaimHoldsAt calculation claim →
          interpretation.physicalClaim world calculation claim) :
    context.TheoryModelGroundingAt
      interpretation theory world calculation := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        calculation
        (linearResponseTransportTheoryAt theory calculation) () ∧
      semantics.ModelConclusionsAreWorldSound
        calculation
        (linearResponseTransportWorldAt world calculation) ()
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LinearResponseTransportInterpretation
        Theory World System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    {theory : Theory}
    {world : World}
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world calculation) :
    calculation.Setup :=
  grounding.1.1.2.2.1

theorem established_transport_and_grounding_establish_theory_model_grounded_transport
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LinearResponseTransportInterpretation
        Theory World System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue)
    {theory : Theory}
    {world : World}
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (established :
      context.EstablishedLinearResponseTransportAt calculation)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world calculation) :
    context.TheoryModelGroundedLinearResponseTransportAt
      interpretation theory world calculation :=
  ⟨established, grounding⟩

theorem grounded_transport_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LinearResponseTransportInterpretation
        Theory World System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    {theory : Theory}
    {world : World}
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (grounded :
      context.TheoryModelGroundedLinearResponseTransportAt
        interpretation theory world calculation) :
    context.RouteApplicableAt calculation := by
  rcases grounded.1 with
    ⟨selected, setup, response, kernel, transport,
      causalResponse, equilibriumKernel, transportReadout⟩
  exact
    ⟨selected, setup, response, kernel, transport,
      fun _supplied => causalResponse,
      fun _supplied => equilibriumKernel,
      fun _supplied => transportReadout⟩

theorem grounded_transport_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LinearResponseTransportInterpretation
        Theory World System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    {theory : Theory}
    {world : World}
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (grounded :
      context.TheoryModelGroundedLinearResponseTransportAt
        interpretation theory world calculation) :
    context.TheoryModelGroundingAt
      interpretation theory world calculation :=
  grounded.2

theorem grounded_transport_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LinearResponseTransportInterpretation
        Theory World System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    {theory : Theory}
    {world : World}
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (grounded :
      context.TheoryModelGroundedLinearResponseTransportAt
        interpretation theory world calculation) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
          |>.theoryEntails
            (linearResponseTransportTheoryAt theory calculation)
            claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (linearResponseTransportWorldAt world calculation)
            claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails
          calculation claim () :=
    ⟨grounded.1.1,
      context.established_transport_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        calculation
        (linearResponseTransportTheoryAt theory calculation)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        calculation
        (linearResponseTransportWorldAt world calculation)
        claim () modelConclusion grounded.2.2⟩

theorem established_transport_exposes_selected_semantics
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (established :
      context.EstablishedLinearResponseTransportAt calculation) :
    context.SelectedLinearResponseTransportSemanticsAt calculation :=
  established.1

theorem established_transport_exposes_causal_response
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (established :
      context.EstablishedLinearResponseTransportAt calculation) :
    calculation.CausalResponse :=
  established.2.2.2.2.2.1

theorem established_transport_exposes_setup_and_calculations
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (established :
      context.EstablishedLinearResponseTransportAt calculation) :
    calculation.Setup ∧
      calculation.responseCalculation calculation.system ∧
        calculation.equilibriumKernelCalculation calculation.system ∧
          calculation.transportCalculation calculation.system :=
  ⟨established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2.1⟩

theorem established_transport_exposes_equilibrium_kernel
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (established :
      context.EstablishedLinearResponseTransportAt calculation) :
    calculation.EquilibriumKernelRepresentation :=
  established.2.2.2.2.2.2.1

theorem established_transport_exposes_transport_readout
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (established :
      context.EstablishedLinearResponseTransportAt calculation) :
    calculation.TransportReadout :=
  established.2.2.2.2.2.2.2

theorem established_transport_exposes_route_bridges
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (established :
      context.EstablishedLinearResponseTransportAt calculation) :
    calculation.ResponseBridge ∧
      calculation.EquilibriumKernelBridge ∧
        calculation.TransportBridge := by
  exact
    ⟨fun _supplied =>
        context.established_transport_exposes_causal_response established,
      fun _supplied =>
        context.established_transport_exposes_equilibrium_kernel established,
      fun _supplied =>
        context.established_transport_exposes_transport_readout established⟩

theorem established_transport_exposes_complete_route
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (established :
      context.EstablishedLinearResponseTransportAt calculation) :
    context.RouteApplicableAt calculation := by
  rcases established with
    ⟨selected, setup, response, kernel, transport,
      causalResponse, equilibriumKernel, transportReadout⟩
  exact
    ⟨selected, setup, response, kernel, transport,
      fun _supplied => causalResponse,
      fun _supplied => equilibriumKernel,
      fun _supplied => transportReadout⟩

/-- An established endpoint reconstructs the route and hence the reduction. -/
theorem established_transport_realizes_equilibrium_transport_derivational_reduction
    {calculation :
      LinearResponseTransportCalculationModel
        System Regime Temperature Protocol Force Flux
          KernelArgument KernelValue TransportValue}
    (established :
      context.EstablishedLinearResponseTransportAt calculation) :
    calculation.DirectEquilibriumTransportDerivationalReductionAt :=
  context
    |>.applicable_route_realizes_equilibrium_transport_derivational_reduction
      (context.established_transport_exposes_complete_route established)

namespace Countermodels

def setupWithoutResponseCalculation :
    LinearResponseTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  validity := { validAt := fun _ _ => True }
  selectedSystem := ()
  selectedRegime := ()
  selectedTemperature := ()
  selectedProtocol := ()
  selectedForce := ()
  selectedFlux := ()
  selectedKernelSector := fun _ => True
  responseKernelAt := fun _ _ _ _ => ()
  transportValueAt := fun _ _ _ => ()
  equilibriumAt := fun _ _ _ => True
  linearResponseRegimeAt := fun _ _ => True
  protocolAdmissibleAt := fun _ _ _ _ => True
  fluxReadoutSelectedAt := fun _ _ _ => True
  causalLinearResponseAt := fun _ _ _ _ _ => True
  equilibriumCorrelationRepresentsKernelAt :=
    fun _ _ _ _ _ _ => True
  transportFromKernelFamilyAt := fun _ _ _ _ _ _ => True
  transportValueRepresentsAt := fun _ _ _ _ _ => True
  responseCalculation := fun _ => False
  equilibriumKernelCalculation := fun _ => True
  transportCalculation := fun _ => True

def setupWithoutResponseCalculationModel :=
  setupWithoutResponseCalculation.calculationModel

theorem equilibrium_linear_setup_does_not_supply_response_calculation :
    setupWithoutResponseCalculationModel.Setup ∧
      ¬setupWithoutResponseCalculationModel.responseCalculation
        setupWithoutResponseCalculationModel.system :=
  ⟨⟨trivial, trivial, trivial, trivial, trivial, ⟨(), trivial⟩⟩, id⟩

def responseWithoutEquilibriumKernel :
    LinearResponseTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  validity := { validAt := fun _ _ => True }
  selectedSystem := ()
  selectedRegime := ()
  selectedTemperature := ()
  selectedProtocol := ()
  selectedForce := ()
  selectedFlux := ()
  selectedKernelSector := fun _ => True
  responseKernelAt := fun _ _ _ _ => ()
  transportValueAt := fun _ _ _ => ()
  equilibriumAt := fun _ _ _ => True
  linearResponseRegimeAt := fun _ _ => True
  protocolAdmissibleAt := fun _ _ _ _ => True
  fluxReadoutSelectedAt := fun _ _ _ => True
  causalLinearResponseAt := fun _ _ _ _ _ => True
  equilibriumCorrelationRepresentsKernelAt :=
    fun _ _ _ _ _ _ => False
  transportFromKernelFamilyAt := fun _ _ _ _ _ _ => True
  transportValueRepresentsAt := fun _ _ _ _ _ => True
  responseCalculation := fun _ => True
  equilibriumKernelCalculation := fun _ => False
  transportCalculation := fun _ => True

def responseWithoutEquilibriumKernelModel :=
  responseWithoutEquilibriumKernel.calculationModel

theorem causal_response_does_not_supply_equilibrium_kernel :
    responseWithoutEquilibriumKernelModel.causalLinearResponseAt
        () () () () () ∧
      ¬responseWithoutEquilibriumKernelModel.equilibriumKernelCalculation () :=
  ⟨trivial, id⟩

/--
A represented transport value can obtain while the equilibrium-correlation
calculation is absent, so the macroscopic readout does not reconstruct its
derivational reduction.
-/
theorem transport_readout_without_equilibrium_kernel_does_not_realize_derivational_reduction :
    responseWithoutEquilibriumKernelModel.TransportReadout ∧
      ¬responseWithoutEquilibriumKernelModel.EquilibriumKernelRepresentation ∧
        ¬(responseWithoutEquilibriumKernelModel
          |>.DirectEquilibriumTransportDerivationalReductionAt) := by
  refine ⟨⟨trivial, trivial⟩, ?_, ?_⟩
  · intro kernelRepresentation
    exact kernelRepresentation () trivial
  · intro reduction
    rcases reduction with ⟨_bridge, _realizes, supports, _macroExhibits⟩
    exact supports.2.2.2.1

def kernelWithoutTransportExtraction :
    LinearResponseTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  validity := { validAt := fun _ _ => True }
  selectedSystem := ()
  selectedRegime := ()
  selectedTemperature := ()
  selectedProtocol := ()
  selectedForce := ()
  selectedFlux := ()
  selectedKernelSector := fun _ => True
  responseKernelAt := fun _ _ _ _ => ()
  transportValueAt := fun _ _ _ => ()
  equilibriumAt := fun _ _ _ => True
  linearResponseRegimeAt := fun _ _ => True
  protocolAdmissibleAt := fun _ _ _ _ => True
  fluxReadoutSelectedAt := fun _ _ _ => True
  causalLinearResponseAt := fun _ _ _ _ _ => True
  equilibriumCorrelationRepresentsKernelAt :=
    fun _ _ _ _ _ _ => True
  transportFromKernelFamilyAt := fun _ _ _ _ _ _ => False
  transportValueRepresentsAt := fun _ _ _ _ _ => True
  responseCalculation := fun _ => True
  equilibriumKernelCalculation := fun _ => True
  transportCalculation := fun _ => False

def kernelWithoutTransportExtractionModel :=
  kernelWithoutTransportExtraction.calculationModel

theorem equilibrium_kernel_does_not_supply_transport_extraction :
    (∀ argument,
      kernelWithoutTransportExtractionModel.selectedKernelSector argument →
        kernelWithoutTransportExtractionModel.equilibriumCorrelationRepresentsKernelAt
          (kernelWithoutTransportExtractionModel.responseKernelAt
            () () () argument) () () () argument ()) ∧
      ¬kernelWithoutTransportExtractionModel.transportCalculation () := by
  constructor
  · intro argument selected
    trivial
  · exact id

/--
An inhabited equilibrium response and correlation kernel do not realize the
reduction when the transport extraction calculation is absent.
-/
theorem equilibrium_kernel_without_transport_extraction_does_not_realize_derivational_reduction :
    kernelWithoutTransportExtractionModel.Setup ∧
      kernelWithoutTransportExtractionModel.CausalResponse ∧
        kernelWithoutTransportExtractionModel.EquilibriumKernelRepresentation ∧
          ¬kernelWithoutTransportExtractionModel.TransportReadout ∧
            ¬(kernelWithoutTransportExtractionModel
              |>.DirectEquilibriumTransportDerivationalReductionAt) := by
  refine
    ⟨⟨trivial, trivial, trivial, trivial, trivial, ⟨(), trivial⟩⟩,
      trivial, ?_, ?_, ?_⟩
  · intro argument _selected
    trivial
  · intro transportReadout
    exact transportReadout.1
  · intro reduction
    exact
      (equilibrium_transport_derivational_reduction_exposes_transport_readout
        reduction).1

def oneTimeOnly :
    LinearResponseTransportContext
      Unit Unit Unit Unit Unit Unit Bool Bool Unit where
  validity := { validAt := fun _ _ => True }
  selectedSystem := ()
  selectedRegime := ()
  selectedTemperature := ()
  selectedProtocol := ()
  selectedForce := ()
  selectedFlux := ()
  selectedKernelSector := fun _ => True
  responseKernelAt := fun _ _ _ time => time
  transportValueAt := fun _ _ _ => ()
  equilibriumAt := fun _ _ _ => True
  linearResponseRegimeAt := fun _ _ => True
  protocolAdmissibleAt := fun _ _ _ _ => True
  fluxReadoutSelectedAt := fun _ _ _ => True
  causalLinearResponseAt := fun _ _ _ _ _ => True
  equilibriumCorrelationRepresentsKernelAt :=
    fun value _ _ _ time _ => value = true ∧ time = true
  transportFromKernelFamilyAt := fun _ _ _ _ _ _ => True
  transportValueRepresentsAt := fun _ _ _ _ _ => True
  responseCalculation := fun _ => True
  equilibriumKernelCalculation := fun _ => True
  transportCalculation := fun _ => True

def oneTimeOnlyModel :=
  oneTimeOnly.calculationModel

theorem one_time_kernel_identification_does_not_cover_the_sector :
    oneTimeOnlyModel.equilibriumCorrelationRepresentsKernelAt
        (oneTimeOnlyModel.responseKernelAt () () () true) () () () true () ∧
      ¬(∀ argument,
        oneTimeOnlyModel.selectedKernelSector argument →
          oneTimeOnlyModel.equilibriumCorrelationRepresentsKernelAt
            (oneTimeOnlyModel.responseKernelAt () () () argument)
              () () () argument ()) := by
  constructor
  · simp [oneTimeOnlyModel, oneTimeOnly, calculationModel]
  · intro allTimes
    have falseTime := allTimes false trivial
    simp [oneTimeOnlyModel, oneTimeOnly, calculationModel] at falseTime

def vacuousBridgesWithoutSetupOrCalculations :
    LinearResponseTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  validity := { validAt := fun _ _ => False }
  selectedSystem := ()
  selectedRegime := ()
  selectedTemperature := ()
  selectedProtocol := ()
  selectedForce := ()
  selectedFlux := ()
  selectedKernelSector := fun _ => True
  responseKernelAt := fun _ _ _ _ => ()
  transportValueAt := fun _ _ _ => ()
  equilibriumAt := fun _ _ _ => False
  linearResponseRegimeAt := fun _ _ => False
  protocolAdmissibleAt := fun _ _ _ _ => False
  fluxReadoutSelectedAt := fun _ _ _ => False
  causalLinearResponseAt := fun _ _ _ _ _ => False
  equilibriumCorrelationRepresentsKernelAt :=
    fun _ _ _ _ _ _ => False
  transportFromKernelFamilyAt := fun _ _ _ _ _ _ => False
  transportValueRepresentsAt := fun _ _ _ _ _ => False
  responseCalculation := fun _ => False
  equilibriumKernelCalculation := fun _ => False
  transportCalculation := fun _ => False

def vacuousBridgesWithoutSetupOrCalculationsModel :=
  vacuousBridgesWithoutSetupOrCalculations.calculationModel

theorem implication_valued_bridges_without_setup_or_calculations_are_not_applicable :
    vacuousBridgesWithoutSetupOrCalculationsModel.ResponseBridge ∧
      vacuousBridgesWithoutSetupOrCalculationsModel.EquilibriumKernelBridge ∧
        vacuousBridgesWithoutSetupOrCalculationsModel.TransportBridge ∧
          ¬vacuousBridgesWithoutSetupOrCalculationsModel.Setup ∧
            ¬vacuousBridgesWithoutSetupOrCalculationsModel.responseCalculation
              vacuousBridgesWithoutSetupOrCalculationsModel.system ∧
              ¬(vacuousBridgesWithoutSetupOrCalculationsModel
                |>.equilibriumKernelCalculation
                  vacuousBridgesWithoutSetupOrCalculationsModel.system) ∧
                ¬vacuousBridgesWithoutSetupOrCalculationsModel.transportCalculation
                  vacuousBridgesWithoutSetupOrCalculationsModel.system ∧
                  ¬vacuousBridgesWithoutSetupOrCalculations.RouteApplicableAt
                    vacuousBridgesWithoutSetupOrCalculationsModel ∧
                    ¬(vacuousBridgesWithoutSetupOrCalculations
                      |>.EstablishedLinearResponseTransportAt
                        vacuousBridgesWithoutSetupOrCalculationsModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro calculation
    exact False.elim calculation
  · intro calculation
    exact False.elim calculation
  · intro calculation
    exact False.elim calculation
  · intro setup
    exact setup.1
  · exact id
  · exact id
  · exact id
  · intro applicable
    exact applicable.2.1.1
  · intro established
    exact established.2.1.1

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def completedTechnicalContext :
    LinearResponseTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  validity := { validAt := fun _ _ => True }
  selectedSystem := ()
  selectedRegime := ()
  selectedTemperature := ()
  selectedProtocol := ()
  selectedForce := ()
  selectedFlux := ()
  selectedKernelSector := fun _ => True
  responseKernelAt := fun _ _ _ _ => ()
  transportValueAt := fun _ _ _ => ()
  equilibriumAt := fun _ _ _ => True
  linearResponseRegimeAt := fun _ _ => True
  protocolAdmissibleAt := fun _ _ _ _ => True
  fluxReadoutSelectedAt := fun _ _ _ => True
  causalLinearResponseAt := fun _ _ _ _ _ => True
  equilibriumCorrelationRepresentsKernelAt :=
    fun _ _ _ _ _ _ => True
  transportFromKernelFamilyAt := fun _ _ _ _ _ _ => True
  transportValueRepresentsAt := fun _ _ _ _ _ => True
  responseCalculation := fun _ => True
  equilibriumKernelCalculation := fun _ => True
  transportCalculation := fun _ => True

def completedTechnicalModel :=
  completedTechnicalContext.calculationModel

def completedTechnicalResult :
    completedTechnicalContext.EstablishedLinearResponseTransportAt
      completedTechnicalModel :=
  completedTechnicalContext
    |>.applicable_route_establishes_linear_response_transport
      (completedTechnicalContext
        |>.setup_calculations_and_bridges_make_route_applicable
          rfl
          ⟨trivial, trivial, trivial, trivial, trivial, ⟨(), trivial⟩⟩
          trivial
          trivial
          trivial
          (fun _ => trivial)
          (fun _ _ _ => trivial)
          (fun _ => ⟨trivial, trivial⟩))

/-!
A completed transport result and its reconstructed route realize the ordinary
reduction but do not determine which paper-local derivation produced it.
-/
theorem
    completed_transport_and_route_without_source_derivation_have_no_source_sensitive_reduction :
    completedTechnicalContext.EstablishedLinearResponseTransportAt
        completedTechnicalModel ∧
      completedTechnicalContext.RouteApplicableAt completedTechnicalModel ∧
        completedTechnicalModel.DirectEquilibriumTransportDerivationalReductionAt ∧
          ¬completedTechnicalModel.DirectSourceEquilibriumTransportDerivationalReductionAt
            () (fun _ : Unit => False) := by
  have route :=
    completedTechnicalContext.established_transport_exposes_complete_route
      completedTechnicalResult
  have ordinary :=
    completedTechnicalContext
      |>.applicable_route_realizes_equilibrium_transport_derivational_reduction
        route
  refine ⟨completedTechnicalResult, route, ordinary, ?_⟩
  intro sourced
  exact sourced.2.2.1.2.2.1

/--
A completed transport endpoint and ordinary explanation do not determine
which typed paper derivation supplied the route.
-/
theorem
    completed_transport_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedTechnicalContext.EstablishedLinearResponseTransportAt
        completedTechnicalModel ∧
      completedTechnicalContext.DirectStructuralLinearResponseTransportExplanationAt
        completedTechnicalModel ∧
        ¬completedTechnicalContext.DirectSourceStructuralLinearResponseTransportExplanationAt
          completedTechnicalModel () (fun _ : Unit => False) := by
  have route :=
    completedTechnicalContext.established_transport_exposes_complete_route
      completedTechnicalResult
  have ordinary :=
    completedTechnicalContext
      |>.applicable_route_realizes_structural_linear_response_transport_explanation
        route
  refine ⟨completedTechnicalResult, ordinary, ?_⟩
  intro sourced
  exact
    completedTechnicalContext
      |>.source_structural_linear_response_transport_explanation_exposes_derivation
        sourced

/--
An independently supplied response context contains an actual stimulus and
response, but the only dependence runs from a later source time to an earlier
response time. A completed technical transport route therefore cannot turn
its paper-neutral causal-response field into retarded temporal support.
-/
def futureOnlyResponseCausality :
    PhysicsLogic.Paradigm.ResponseCausality.ResponseCausalityContext
      Unit Unit Unit Unit Bool Unit where
  notLaterThan := fun sourceTime responseTime =>
    sourceTime = false ∧ responseTime = true
  stimulusPresentAt := fun _protocol _stimulus _system sourceTime _regime =>
    sourceTime = true
  responsePresentAt := fun _response _system responseTime _regime =>
    responseTime = false
  responseDependsOnAt :=
    fun _response _protocol _stimulus _system sourceTime responseTime _regime =>
      sourceTime = true ∧ responseTime = false
  responseKernelSupportsAt :=
    fun _system sourceTime responseTime _regime =>
      sourceTime = true ∧ responseTime = false

theorem completed_transport_and_future_dependence_do_not_supply_retarded_response :
    completedTechnicalContext.EstablishedLinearResponseTransportAt
        completedTechnicalModel ∧
      futureOnlyResponseCausality.ResponseDependenceWitnessAt
          () () () () () ∧
        futureOnlyResponseCausality.FutureDependenceAt
            () () () () () ∧
          ¬futureOnlyResponseCausality.RetardedResponseAt
            () () () () () := by
  refine ⟨completedTechnicalResult, ?_, ?_, ?_⟩
  · refine ⟨true, false, rfl, rfl, ?_⟩
    exact ⟨rfl, rfl⟩
  · refine ⟨true, false, rfl, rfl, ?_, ?_⟩
    · exact ⟨rfl, rfl⟩
    · simp [futureOnlyResponseCausality]
  · intro retarded
    have ordered := retarded.1 true false (by
      simp [futureOnlyResponseCausality])
    simp [futureOnlyResponseCausality] at ordered

def theoryRejectsTransportReadout :
    LinearResponseTransportInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesLinearResponseModel := fun _ _ => True
  linearResponseModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim => claim ≠ .transportReadout
  physicalClaim := fun _ _ _ => True

theorem completed_transport_does_not_supply_theory_model_grounding :
    completedTechnicalContext.EstablishedLinearResponseTransportAt
        completedTechnicalModel ∧
      ¬completedTechnicalContext.TheoryModelGroundingAt
        theoryRejectsTransportReadout .selected .selected
          completedTechnicalModel := by
  refine ⟨completedTechnicalResult, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      LinearResponseTransportClaim.transportReadout
      ⟨rfl,
        completedTechnicalContext
          |>.established_transport_realizes_every_shared_claim
            completedTechnicalResult .transportReadout⟩
  exact transferred.2 rfl

def allLinearResponseClaimsDeclaredTrue :
    LinearResponseTransportInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesLinearResponseModel := fun _ _ => True
  linearResponseModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem absent_equilibrium_linear_response_setup_cannot_supply_theory_model_grounding :
    ¬vacuousBridgesWithoutSetupOrCalculations.TheoryModelGroundingAt
      allLinearResponseClaimsDeclaredTrue
      .selected .selected
      vacuousBridgesWithoutSetupOrCalculationsModel := by
  intro grounding
  exact
    implication_valued_bridges_without_setup_or_calculations_are_not_applicable.2.2.2.1
      (vacuousBridgesWithoutSetupOrCalculations
        |>.theory_model_grounding_exposes_selected_setup grounding)

def declaredClaimsGroundingWithoutTechnicalRoute :
    setupWithoutResponseCalculation.TheoryModelGroundingAt
      allLinearResponseClaimsDeclaredTrue
      .selected .selected
      setupWithoutResponseCalculationModel := by
  apply
    setupWithoutResponseCalculation.theory_model_inputs_establish_grounding
      allLinearResponseClaimsDeclaredTrue
        .selected .selected setupWithoutResponseCalculationModel
  · rfl
  · exact equilibrium_linear_setup_does_not_supply_response_calculation.1
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_technical_route :
    setupWithoutResponseCalculation.TheoryModelGroundingAt
        allLinearResponseClaimsDeclaredTrue
        .selected .selected setupWithoutResponseCalculationModel ∧
      ¬setupWithoutResponseCalculation.RouteApplicableAt
        setupWithoutResponseCalculationModel := by
  refine ⟨declaredClaimsGroundingWithoutTechnicalRoute, ?_⟩
  intro applicable
  exact applicable.2.2.1

theorem theory_and_world_transport_claims_do_not_reconstruct_the_technical_route :
    let calculation :=
      vacuousBridgesWithoutSetupOrCalculationsModel
    let semantic :=
      vacuousBridgesWithoutSetupOrCalculations.toTheoryModelContext
        allLinearResponseClaimsDeclaredTrue
    let theory :=
      linearResponseTransportTheoryAt
        TestTheory.selected calculation
    let world :=
      linearResponseTransportWorldAt
        TestWorld.selected calculation
    (∀ claim, semantic.theoryEntails theory claim ()) ∧
      (∀ claim, semantic.trueIn world claim ()) ∧
        ¬(vacuousBridgesWithoutSetupOrCalculations
          |>.EstablishedLinearResponseTransportAt calculation) := by
  dsimp
  constructor
  · intro claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro claim
      exact ⟨trivial, trivial⟩
    · exact
        implication_valued_bridges_without_setup_or_calculations_are_not_applicable.2.2.2.2.2.2.2.2

def selectedSemanticsContext :
    LinearResponseTransportContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  validity :=
    { validAt := fun system regime =>
        system = true ∧ regime = true }
  selectedSystem := true
  selectedRegime := true
  selectedTemperature := true
  selectedProtocol := true
  selectedForce := true
  selectedFlux := true
  selectedKernelSector := fun argument => argument = true
  responseKernelAt := fun system flux force argument =>
    system && flux && force && argument
  transportValueAt := fun system flux force =>
    system && flux && force
  equilibriumAt := fun system temperature regime =>
    system = true ∧ temperature = true ∧ regime = true
  linearResponseRegimeAt := fun system regime =>
    system = true ∧ regime = true
  protocolAdmissibleAt := fun protocol force system regime =>
    protocol = true ∧ force = true ∧ system = true ∧ regime = true
  fluxReadoutSelectedAt := fun flux system regime =>
    flux = true ∧ system = true ∧ regime = true
  causalLinearResponseAt := fun system protocol force flux regime =>
    system = true ∧ protocol = true ∧ force = true ∧
      flux = true ∧ regime = true
  equilibriumCorrelationRepresentsKernelAt :=
    fun value system flux force argument regime =>
      value = true ∧ system = true ∧ flux = true ∧ force = true ∧
        argument = true ∧ regime = true
  transportFromKernelFamilyAt :=
    fun value kernel system flux force regime =>
      value = true ∧ kernel true = true ∧ system = true ∧
        flux = true ∧ force = true ∧ regime = true
  transportValueRepresentsAt := fun value system flux force regime =>
    value = true ∧ system = true ∧ flux = true ∧ force = true ∧
      regime = true
  responseCalculation := fun system => system = true
  equilibriumKernelCalculation := fun system => system = true
  transportCalculation := fun system => system = true

def selectedSemanticsModel :=
  selectedSemanticsContext.calculationModel

def changedSystemModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with system := false }

def changedRegimeModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with regime := false }

def changedTemperatureModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with temperature := false }

def changedProtocolModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with protocol := false }

def changedForceModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with force := false }

def changedFluxModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with flux := false }

def changedKernelSectorModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with selectedKernelSector := fun _ => False }

def changedResponseKernelModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      responseKernelAt := fun _ _ _ _ => false }

def changedTransportValueModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with transportValueAt := fun _ _ _ => false }

def changedValidityModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with validAt := fun _ _ => False }

def changedEquilibriumModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with equilibriumAt := fun _ _ _ => False }

def changedLinearResponseRegimeModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      linearResponseRegimeAt := fun _ _ => False }

def changedProtocolAdmissibilityModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      protocolAdmissibleAt := fun _ _ _ _ => False }

def changedFluxReadoutModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      fluxReadoutSelectedAt := fun _ _ _ => False }

def changedCausalResponseModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      causalLinearResponseAt := fun _ _ _ _ _ => False }

def changedKernelRepresentationModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      equilibriumCorrelationRepresentsKernelAt :=
        fun _ _ _ _ _ _ => False }

def changedTransportExtractionModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      transportFromKernelFamilyAt := fun _ _ _ _ _ _ => False }

def changedTransportReadoutModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      transportValueRepresentsAt := fun _ _ _ _ _ => False }

def changedResponseCalculationModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with responseCalculation := fun _ => False }

def changedKernelCalculationModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      equilibriumKernelCalculation := fun _ => False }

def changedTransportCalculationModel :
    LinearResponseTransportCalculationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with transportCalculation := fun _ => False }

theorem selected_linear_response_transport_model_realizes_nonvacuous_route :
    selectedSemanticsContext.EstablishedLinearResponseTransportAt
        selectedSemanticsModel ∧
      selectedSemanticsModel.NonvacuousLinearResponseTransportAt := by
  have established :
      selectedSemanticsContext.EstablishedLinearResponseTransportAt
        selectedSemanticsModel := by
    simp [EstablishedLinearResponseTransportAt,
      LinearResponseTransportCalculationModel.NonvacuousLinearResponseTransportAt,
      LinearResponseTransportCalculationModel.Setup,
      LinearResponseTransportCalculationModel.ActiveKernelSector,
      LinearResponseTransportCalculationModel.CausalResponse,
      LinearResponseTransportCalculationModel.EquilibriumKernelRepresentation,
      LinearResponseTransportCalculationModel.TransportReadout,
      SelectedLinearResponseTransportSemanticsAt,
      selectedSemanticsModel, selectedSemanticsContext, calculationModel]
  exact
    ⟨established,
      selectedSemanticsContext
        |>.established_transport_exhibits_nonvacuous_kernel_route
          established⟩

theorem selected_linear_response_transport_indices_are_distinct :
    selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedSystemModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedRegimeModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedTemperatureModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedProtocolModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedForceModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedFluxModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.system) selected
    simp [changedSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed := congrArg (fun model => model.temperature) selected
    simp [changedTemperatureModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed := congrArg (fun model => model.protocol) selected
    simp [changedProtocolModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed := congrArg (fun model => model.force) selected
    simp [changedForceModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed := congrArg (fun model => model.flux) selected
    simp [changedFluxModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed

theorem selected_linear_response_transport_semantics_are_not_inert :
    ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedKernelSectorModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedResponseKernelModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedTransportValueModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedValidityModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedEquilibriumModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedLinearResponseRegimeModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedProtocolAdmissibilityModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedFluxReadoutModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedCausalResponseModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedKernelRepresentationModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedTransportExtractionModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedTransportReadoutModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedResponseCalculationModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedKernelCalculationModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedTransportCalculationModel := by
  refine
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg (fun model => model.selectedKernelSector true) selected
    simp [changedKernelSectorModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.responseKernelAt true true true true)
        selected
    simp [changedResponseKernelModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.transportValueAt true true true)
        selected
    simp [changedTransportValueModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.validAt true true) selected
    simp [changedValidityModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.equilibriumAt true true true)
        selected
    simp [changedEquilibriumModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.linearResponseRegimeAt true true)
        selected
    simp [changedLinearResponseRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.protocolAdmissibleAt true true true true)
        selected
    simp [changedProtocolAdmissibilityModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.fluxReadoutSelectedAt true true true)
        selected
    simp [changedFluxReadoutModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.causalLinearResponseAt true true true true true)
        selected
    simp [changedCausalResponseModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.equilibriumCorrelationRepresentsKernelAt
            true true true true true true)
        selected
    simp [changedKernelRepresentationModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.transportFromKernelFamilyAt
            true (fun _ => true) true true true true)
        selected
    simp [changedTransportExtractionModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.transportValueRepresentsAt
            true true true true true)
        selected
    simp [changedTransportReadoutModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.responseCalculation true) selected
    simp [changedResponseCalculationModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.equilibriumKernelCalculation true)
        selected
    simp [changedKernelCalculationModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.transportCalculation true) selected
    simp [changedTransportCalculationModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed

theorem selected_linear_response_transport_model_retains_every_component :
    (selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedSystemModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedRegimeModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedTemperatureModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedProtocolModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedForceModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedFluxModel) ∧
    (¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedKernelSectorModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedResponseKernelModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedTransportValueModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedValidityModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedEquilibriumModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedLinearResponseRegimeModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedProtocolAdmissibilityModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedFluxReadoutModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedCausalResponseModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedKernelRepresentationModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedTransportExtractionModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedTransportReadoutModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedResponseCalculationModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedKernelCalculationModel ∧
      ¬selectedSemanticsContext.SelectedLinearResponseTransportSemanticsAt
        changedTransportCalculationModel) :=
  ⟨selected_linear_response_transport_indices_are_distinct,
    selected_linear_response_transport_semantics_are_not_inert⟩

theorem all_six_selected_transport_indices_change_route_used_semantics :
    selectedSemanticsModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedSystemModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedRegimeModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedTemperatureModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedProtocolModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedForceModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedFluxModel.NonvacuousLinearResponseTransportAt := by
  refine
    ⟨selected_linear_response_transport_model_realizes_nonvacuous_route.2,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [LinearResponseTransportCalculationModel.NonvacuousLinearResponseTransportAt,
      LinearResponseTransportCalculationModel.Setup,
      LinearResponseTransportCalculationModel.ActiveKernelSector,
      LinearResponseTransportCalculationModel.CausalResponse,
      LinearResponseTransportCalculationModel.EquilibriumKernelRepresentation,
      LinearResponseTransportCalculationModel.TransportReadout,
      changedSystemModel, changedRegimeModel, changedTemperatureModel,
      changedProtocolModel, changedForceModel, changedFluxModel,
      selectedSemanticsModel, selectedSemanticsContext, calculationModel]

theorem kernel_sector_and_value_maps_change_route_used_semantics :
    selectedSemanticsModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedKernelSectorModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedResponseKernelModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedTransportValueModel.NonvacuousLinearResponseTransportAt := by
  refine
    ⟨selected_linear_response_transport_model_realizes_nonvacuous_route.2,
      ?_, ?_, ?_⟩ <;>
    simp [LinearResponseTransportCalculationModel.NonvacuousLinearResponseTransportAt,
      LinearResponseTransportCalculationModel.Setup,
      LinearResponseTransportCalculationModel.ActiveKernelSector,
      LinearResponseTransportCalculationModel.CausalResponse,
      LinearResponseTransportCalculationModel.EquilibriumKernelRepresentation,
      LinearResponseTransportCalculationModel.TransportReadout,
      changedKernelSectorModel, changedResponseKernelModel,
      changedTransportValueModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel]

theorem all_twelve_transport_relations_and_calculations_change_route_used_semantics :
    selectedSemanticsModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedValidityModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedEquilibriumModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedLinearResponseRegimeModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedProtocolAdmissibilityModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedFluxReadoutModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedCausalResponseModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedKernelRepresentationModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedTransportExtractionModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedTransportReadoutModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedResponseCalculationModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedKernelCalculationModel.NonvacuousLinearResponseTransportAt ∧
      ¬changedTransportCalculationModel.NonvacuousLinearResponseTransportAt := by
  refine
    ⟨selected_linear_response_transport_model_realizes_nonvacuous_route.2,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [LinearResponseTransportCalculationModel.NonvacuousLinearResponseTransportAt,
      LinearResponseTransportCalculationModel.Setup,
      LinearResponseTransportCalculationModel.ActiveKernelSector,
      LinearResponseTransportCalculationModel.CausalResponse,
      LinearResponseTransportCalculationModel.EquilibriumKernelRepresentation,
      LinearResponseTransportCalculationModel.TransportReadout,
      changedValidityModel, changedEquilibriumModel,
      changedLinearResponseRegimeModel, changedProtocolAdmissibilityModel,
      changedFluxReadoutModel, changedCausalResponseModel,
      changedKernelRepresentationModel, changedTransportExtractionModel,
      changedTransportReadoutModel, changedResponseCalculationModel,
      changedKernelCalculationModel, changedTransportCalculationModel,
      selectedSemanticsModel, selectedSemanticsContext, calculationModel]

inductive PhysicalTransportSystem where
  | chargeConductor
  | heatConductor
deriving DecidableEq, Repr

inductive PhysicalTransportRegime where
  | weakElectricDrive
  | weakThermalDrive
deriving DecidableEq, Repr

inductive PhysicalTransportTemperature where
  | electricalBath
  | thermalBath
deriving DecidableEq, Repr

inductive PhysicalTransportProtocol where
  | electricPulse
  | temperatureGradient
deriving DecidableEq, Repr

inductive PhysicalTransportForce where
  | electricField
  | thermalForce
deriving DecidableEq, Repr

inductive PhysicalTransportFlux where
  | electricCurrent
  | heatCurrent
deriving DecidableEq, Repr

inductive PhysicalTransportKernelTime where
  | earlyTime
  | lateTime
deriving DecidableEq, Repr

inductive PhysicalTransportKernelValue where
  | electricEarly
  | electricLate
  | thermalEarly
  | thermalLate
deriving DecidableEq, Repr

inductive PhysicalTransportValue where
  | conductivity
  | thermalConductivity
deriving DecidableEq, Repr

def physicalElectricTransportContext :
    LinearResponseTransportContext
      PhysicalTransportSystem PhysicalTransportRegime
        PhysicalTransportTemperature PhysicalTransportProtocol
          PhysicalTransportForce PhysicalTransportFlux
            PhysicalTransportKernelTime PhysicalTransportKernelValue
              PhysicalTransportValue where
  validity.validAt
    | .chargeConductor, .weakElectricDrive => True
    | .heatConductor, .weakThermalDrive => True
    | _, _ => False
  selectedSystem := .chargeConductor
  selectedRegime := .weakElectricDrive
  selectedTemperature := .electricalBath
  selectedProtocol := .electricPulse
  selectedForce := .electricField
  selectedFlux := .electricCurrent
  selectedKernelSector := fun _ => True
  responseKernelAt
    | .chargeConductor, .electricCurrent, .electricField,
        .earlyTime => .electricEarly
    | .chargeConductor, .electricCurrent, .electricField,
        .lateTime => .electricLate
    | .heatConductor, .heatCurrent, .thermalForce,
        .earlyTime => .thermalEarly
    | .heatConductor, .heatCurrent, .thermalForce,
        .lateTime => .thermalLate
    | _, _, _, _ => .electricEarly
  transportValueAt
    | .chargeConductor, .electricCurrent, .electricField => .conductivity
    | .heatConductor, .heatCurrent, .thermalForce => .thermalConductivity
    | _, _, _ => .conductivity
  equilibriumAt
    | .chargeConductor, .electricalBath, .weakElectricDrive => True
    | .heatConductor, .thermalBath, .weakThermalDrive => True
    | _, _, _ => False
  linearResponseRegimeAt
    | .chargeConductor, .weakElectricDrive => True
    | .heatConductor, .weakThermalDrive => True
    | _, _ => False
  protocolAdmissibleAt
    | .electricPulse, .electricField, .chargeConductor,
        .weakElectricDrive => True
    | .temperatureGradient, .thermalForce, .heatConductor,
        .weakThermalDrive => True
    | _, _, _, _ => False
  fluxReadoutSelectedAt
    | .electricCurrent, .chargeConductor, .weakElectricDrive => True
    | .heatCurrent, .heatConductor, .weakThermalDrive => True
    | _, _, _ => False
  causalLinearResponseAt
    | .chargeConductor, .electricPulse, .electricField,
        .electricCurrent, .weakElectricDrive => True
    | .heatConductor, .temperatureGradient, .thermalForce,
        .heatCurrent, .weakThermalDrive => True
    | _, _, _, _, _ => False
  equilibriumCorrelationRepresentsKernelAt
    | .electricEarly, .chargeConductor, .electricCurrent,
        .electricField, .earlyTime, .weakElectricDrive => True
    | .electricLate, .chargeConductor, .electricCurrent,
        .electricField, .lateTime, .weakElectricDrive => True
    | .thermalEarly, .heatConductor, .heatCurrent,
        .thermalForce, .earlyTime, .weakThermalDrive => True
    | .thermalLate, .heatConductor, .heatCurrent,
        .thermalForce, .lateTime, .weakThermalDrive => True
    | _, _, _, _, _, _ => False
  transportFromKernelFamilyAt
    | .conductivity, family, .chargeConductor, .electricCurrent,
        .electricField, .weakElectricDrive =>
      family .earlyTime = .electricEarly ∧ family .lateTime = .electricLate
    | .thermalConductivity, family, .heatConductor, .heatCurrent,
        .thermalForce, .weakThermalDrive =>
      family .earlyTime = .thermalEarly ∧ family .lateTime = .thermalLate
    | _, _, _, _, _, _ => False
  transportValueRepresentsAt
    | .conductivity, .chargeConductor, .electricCurrent,
        .electricField, .weakElectricDrive => True
    | .thermalConductivity, .heatConductor, .heatCurrent,
        .thermalForce, .weakThermalDrive => True
    | _, _, _, _, _ => False
  responseCalculation := fun _ => True
  equilibriumKernelCalculation := fun _ => True
  transportCalculation := fun _ => True

def physicalElectricTransportModel :=
  physicalElectricTransportContext.calculationModel

def physicalTransportWithoutLateKernelContext :
    LinearResponseTransportContext
      PhysicalTransportSystem PhysicalTransportRegime
        PhysicalTransportTemperature PhysicalTransportProtocol
          PhysicalTransportForce PhysicalTransportFlux
            PhysicalTransportKernelTime PhysicalTransportKernelValue
              PhysicalTransportValue :=
  { physicalElectricTransportContext with
      equilibriumCorrelationRepresentsKernelAt
        | .electricEarly, .chargeConductor, .electricCurrent,
            .electricField, .earlyTime, .weakElectricDrive => True
        | .thermalEarly, .heatConductor, .heatCurrent,
            .thermalForce, .earlyTime, .weakThermalDrive => True
        | .thermalLate, .heatConductor, .heatCurrent,
            .thermalForce, .lateTime, .weakThermalDrive => True
        | _, _, _, _, _, _ => False }

def physicalTransportWithoutLateKernelModel :=
  physicalTransportWithoutLateKernelContext.calculationModel

def physicalResponseWithoutTransportContext :
    LinearResponseTransportContext
      PhysicalTransportSystem PhysicalTransportRegime
        PhysicalTransportTemperature PhysicalTransportProtocol
          PhysicalTransportForce PhysicalTransportFlux
            PhysicalTransportKernelTime PhysicalTransportKernelValue
              PhysicalTransportValue :=
  { physicalElectricTransportContext with
      transportFromKernelFamilyAt
        | .thermalConductivity, family, .heatConductor, .heatCurrent,
            .thermalForce, .weakThermalDrive =>
          family .earlyTime = .thermalEarly ∧ family .lateTime = .thermalLate
        | _, _, _, _, _, _ => False
      transportCalculation
        | .heatConductor => True
        | _ => False }

def physicalResponseWithoutTransportModel :=
  physicalResponseWithoutTransportContext.calculationModel

def thermalTransportControlContext :
    LinearResponseTransportContext
      PhysicalTransportSystem PhysicalTransportRegime
        PhysicalTransportTemperature PhysicalTransportProtocol
          PhysicalTransportForce PhysicalTransportFlux
            PhysicalTransportKernelTime PhysicalTransportKernelValue
              PhysicalTransportValue :=
  { physicalElectricTransportContext with
      selectedSystem := .heatConductor
      selectedRegime := .weakThermalDrive
      selectedTemperature := .thermalBath
      selectedProtocol := .temperatureGradient
      selectedForce := .thermalForce
      selectedFlux := .heatCurrent }

def thermalTransportControlModel := thermalTransportControlContext.calculationModel

theorem
    linear_transport_distinguishes_forces_fluxes_kernel_times_values_and_controls :
    physicalElectricTransportModel.force ≠
        thermalTransportControlModel.force ∧
      physicalElectricTransportModel.flux ≠
          thermalTransportControlModel.flux ∧
        physicalElectricTransportModel.responseKernelAt
            .chargeConductor .electricCurrent .electricField .earlyTime ≠
          physicalElectricTransportModel.responseKernelAt
            .chargeConductor .electricCurrent .electricField .lateTime ∧
          physicalTransportWithoutLateKernelModel.equilibriumCorrelationRepresentsKernelAt
              .electricEarly .chargeConductor .electricCurrent
                .electricField .earlyTime .weakElectricDrive ∧
            ¬physicalTransportWithoutLateKernelModel.equilibriumCorrelationRepresentsKernelAt
                .electricLate .chargeConductor .electricCurrent
                  .electricField .lateTime .weakElectricDrive ∧
              ¬physicalTransportWithoutLateKernelModel.EquilibriumKernelRepresentation ∧
                physicalResponseWithoutTransportModel.CausalResponse ∧
                  physicalResponseWithoutTransportModel.EquilibriumKernelRepresentation ∧
                    ¬physicalResponseWithoutTransportModel.TransportReadout ∧
                      physicalElectricTransportContext.EstablishedLinearResponseTransportAt
                          physicalElectricTransportModel ∧
                        thermalTransportControlContext.EstablishedLinearResponseTransportAt
                            thermalTransportControlModel := by
  have electricKernel :
      physicalElectricTransportModel.EquilibriumKernelRepresentation := by
    intro argument _selected
    cases argument <;>
      simp [physicalElectricTransportModel, physicalElectricTransportContext,
        calculationModel]
  have thermalKernel :
      thermalTransportControlModel.EquilibriumKernelRepresentation := by
    intro argument _selected
    cases argument <;>
      simp [thermalTransportControlModel, thermalTransportControlContext,
        physicalElectricTransportContext, calculationModel]
  have responseOnlyKernel :
      physicalResponseWithoutTransportModel.EquilibriumKernelRepresentation := by
    intro argument _selected
    cases argument <;>
      simp [physicalResponseWithoutTransportModel,
        physicalResponseWithoutTransportContext,
        physicalElectricTransportContext, calculationModel]
  have incompleteKernel :
      ¬physicalTransportWithoutLateKernelModel.EquilibriumKernelRepresentation := by
    intro representation
    have late := representation .lateTime trivial
    simp [physicalTransportWithoutLateKernelModel,
      physicalTransportWithoutLateKernelContext,
      physicalElectricTransportContext, calculationModel] at late
  have noTransportReadout :
      ¬physicalResponseWithoutTransportModel.TransportReadout := by
    intro readout
    simpa [LinearResponseTransportCalculationModel.TransportReadout,
      physicalResponseWithoutTransportModel,
      physicalResponseWithoutTransportContext,
      physicalElectricTransportContext, calculationModel] using readout.1
  have electricEstablished :
      physicalElectricTransportContext.EstablishedLinearResponseTransportAt
        physicalElectricTransportModel := by
    refine ⟨rfl, ?_⟩
    refine ⟨?_, trivial, trivial, trivial, trivial, electricKernel, ?_⟩
    · refine ⟨trivial, trivial, trivial, trivial, trivial,
        .earlyTime, trivial⟩
    · exact ⟨⟨rfl, rfl⟩, trivial⟩
  have thermalEstablished :
      thermalTransportControlContext.EstablishedLinearResponseTransportAt
        thermalTransportControlModel := by
    refine ⟨rfl, ?_⟩
    refine ⟨?_, trivial, trivial, trivial, trivial, thermalKernel, ?_⟩
    · refine ⟨trivial, trivial, trivial, trivial, trivial,
        .earlyTime, trivial⟩
    · exact ⟨⟨rfl, rfl⟩, trivial⟩
  refine ⟨by decide, by decide, by decide, trivial, id,
    incompleteKernel, trivial, responseOnlyKernel, noTransportReadout,
    electricEstablished, thermalEstablished⟩

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalLinearResponseSource where
  | nakano1956
  | kubo1957
deriving DecidableEq, Repr

inductive PhysicalLinearResponseDerivation where
  | pulseThermalCurrentKernelAndStaticSpectralSum
  | classicalPoissonAfterEffectAndQuantumConductivityTensor
deriving DecidableEq, Repr

inductive PhysicalLinearResponseBranch where
  | nakanoCausalPulseConvolution
  | nakanoNormalizedThermalKernel
  | nakanoStaticSpectralConductivity
  | nakanoSingleRelaxationApproximation
  | kuboClassicalPoissonAfterEffect
  | kuboQuantumConductivityTensor
  | kuboFrequencyReflectionParity
  | kuboMarkovianQualification
deriving DecidableEq, Repr

inductive PhysicalLinearResponseScopeClaim where
  | nakanoExactCausalKernelRepresentation
  | nakanoConditionalRelaxationApproximation
  | kuboExactLinearConductivityTensor
  | kuboFrequencyReflectionParity
  | nonMarkovianPhysicalModelCanBeAnalyzed
  | exactFormulaIsAutomaticallyEvaluable
  | singleRelaxationTimeFollowsWithoutAssumption
  | everyTransportProcessIsMarkovian
  | namedKernelAutomaticallyHasRetardedSupport
  | oneSelectedFrequencyDeterminesEntireSpectrum
  | weakDriveFormulaEstablishesStrongFieldTransport
deriving DecidableEq, Repr

/-- Source-valued response data; no field stores an established proof. -/
structure PhysicalLinearResponseSourceReadout where
  source : PhysicalLinearResponseSource
  derivation : PhysicalLinearResponseDerivation
  branch : PhysicalLinearResponseBranch
  model :
    LinearResponseTransportCalculationModel
      PhysicalTransportSystem PhysicalTransportRegime
        PhysicalTransportTemperature PhysicalTransportProtocol
          PhysicalTransportForce PhysicalTransportFlux
            PhysicalTransportKernelTime PhysicalTransportKernelValue
              PhysicalTransportValue
  sourceTimeValue : Real
  responseTimeValue : Real
  futureSourceTimeValue : Real
  elapsedTimeValue : Real
  electricFieldValue : Real
  responseKernelValue : Real
  inducedCurrentValue : Real
  boltzmannConstantValue : Real
  temperatureValue : Real
  inverseTemperatureValue : Real
  reducedPlanckConstantValue : Real
  partitionTraceValue : Real
  weightedTraceNumeratorValue : Real
  thermalAverageValue : Real
  thermalCurrentProductValue : Real
  imaginaryTimeKernelValue : Real
  upperEnergyLevelValue : Real
  lowerEnergyLevelValue : Real
  boltzmannWeightDifferenceValue : Real
  energyDifferenceQuotientValue : Real
  spectralCurrentWeightValue : Real
  staticKernelIntegralValue : Real
  staticConductivityValue : Real
  phaseSpaceBracketIntegralValue : Real
  classicalAfterEffectKernelValue : Real
  classicalResponseVariationValue : Real
  selectedAngularFrequencyValue : Real
  oscillatorEnergyValue : Real
  symmetricRealConductivityValue : Real
  symmetricCurrentSpectrumValue : Real
  antisymmetricImaginaryConductivityValue : Real
  antisymmetricCurrentSpectrumDividedByIValue : Real
  positiveFrequencyValue : Real
  negativeFrequencyValue : Real
  realConductivityAtPositiveFrequencyValue : Real
  realConductivityAtNegativeFrequencyValue : Real
  imaginaryConductivityAtPositiveFrequencyValue : Real
  imaginaryConductivityAtNegativeFrequencyValue : Real
  singleRelaxationTimeValue : Real
  futureSourceExcludedBySupport : Bool
  normalizedThermalTraceRetained : Bool
  degenerateEnergyDivisionHandledSeparately : Bool
  singleRelaxationTimeAssumed : Bool
  approximateRelaxationFormulaDeclaredExact : Bool
  exactFormulaDirectlyEvaluatedForAllModels : Bool
  removableStaticOscillatorLimitRetained : Bool
  markovianValidityEstablishedForAllSystems : Bool
  strongFieldTransportEstablished : Bool

def PhysicalNakanoCausalPulseConvolutionAt
    (readout : PhysicalLinearResponseSourceReadout) : Prop :=
  readout.source = .nakano1956 ∧
    readout.derivation = .pulseThermalCurrentKernelAndStaticSpectralSum ∧
      readout.branch = .nakanoCausalPulseConvolution ∧
        readout.model = physicalElectricTransportModel ∧
          readout.sourceTimeValue < readout.responseTimeValue ∧
            readout.responseTimeValue < readout.futureSourceTimeValue ∧
              readout.elapsedTimeValue =
                  readout.responseTimeValue - readout.sourceTimeValue ∧
                readout.inducedCurrentValue =
                    readout.electricFieldValue * readout.responseKernelValue ∧
                  readout.futureSourceExcludedBySupport = true

def PhysicalNakanoNormalizedThermalKernelAt
    (readout : PhysicalLinearResponseSourceReadout) : Prop :=
  readout.source = .nakano1956 ∧
    readout.derivation = .pulseThermalCurrentKernelAndStaticSpectralSum ∧
      readout.branch = .nakanoNormalizedThermalKernel ∧
        readout.model = physicalElectricTransportModel ∧
          0 < readout.boltzmannConstantValue ∧
            0 < readout.temperatureValue ∧
              readout.inverseTemperatureValue =
                  1 / (readout.boltzmannConstantValue *
                    readout.temperatureValue) ∧
                0 < readout.partitionTraceValue ∧
                  readout.thermalAverageValue =
                      readout.weightedTraceNumeratorValue /
                        readout.partitionTraceValue ∧
                    readout.imaginaryTimeKernelValue =
                        readout.inverseTemperatureValue *
                          readout.thermalCurrentProductValue ∧
                      readout.normalizedThermalTraceRetained = true

def PhysicalNakanoStaticSpectralConductivityAt
    (readout : PhysicalLinearResponseSourceReadout) : Prop :=
  readout.source = .nakano1956 ∧
    readout.derivation = .pulseThermalCurrentKernelAndStaticSpectralSum ∧
      readout.branch = .nakanoStaticSpectralConductivity ∧
        readout.model = physicalElectricTransportModel ∧
          readout.lowerEnergyLevelValue < readout.upperEnergyLevelValue ∧
            readout.energyDifferenceQuotientValue =
                readout.boltzmannWeightDifferenceValue /
                  (readout.upperEnergyLevelValue -
                    readout.lowerEnergyLevelValue) ∧
              readout.staticConductivityValue =
                  (Real.pi * readout.reducedPlanckConstantValue /
                    (readout.boltzmannConstantValue *
                      readout.temperatureValue)) *
                    readout.spectralCurrentWeightValue /
                      readout.partitionTraceValue ∧
                readout.staticConductivityValue =
                    readout.staticKernelIntegralValue ∧
                  readout.degenerateEnergyDivisionHandledSeparately = true

def PhysicalNakanoSingleRelaxationApproximationAt
    (readout : PhysicalLinearResponseSourceReadout) : Prop :=
  readout.source = .nakano1956 ∧
    readout.derivation = .pulseThermalCurrentKernelAndStaticSpectralSum ∧
      readout.branch = .nakanoSingleRelaxationApproximation ∧
        readout.model = physicalElectricTransportModel ∧
          0 < readout.singleRelaxationTimeValue ∧
            readout.singleRelaxationTimeAssumed = true ∧
              readout.approximateRelaxationFormulaDeclaredExact = false ∧
                readout.exactFormulaDirectlyEvaluatedForAllModels = false

def PhysicalKuboClassicalPoissonAfterEffectAt
    (readout : PhysicalLinearResponseSourceReadout) : Prop :=
  readout.source = .kubo1957 ∧
    readout.derivation =
        .classicalPoissonAfterEffectAndQuantumConductivityTensor ∧
      readout.branch = .kuboClassicalPoissonAfterEffect ∧
        readout.model = physicalElectricTransportModel ∧
          readout.sourceTimeValue < readout.responseTimeValue ∧
            readout.elapsedTimeValue =
                readout.responseTimeValue - readout.sourceTimeValue ∧
              readout.classicalAfterEffectKernelValue =
                  -readout.phaseSpaceBracketIntegralValue ∧
                readout.classicalResponseVariationValue =
                    readout.classicalAfterEffectKernelValue *
                      readout.electricFieldValue ∧
                  readout.futureSourceExcludedBySupport = true

def PhysicalKuboQuantumConductivityTensorAt
    (readout : PhysicalLinearResponseSourceReadout) : Prop :=
  readout.source = .kubo1957 ∧
    readout.derivation =
        .classicalPoissonAfterEffectAndQuantumConductivityTensor ∧
      readout.branch = .kuboQuantumConductivityTensor ∧
        readout.model = physicalElectricTransportModel ∧
          readout.selectedAngularFrequencyValue = 0 ∧
            0 < readout.inverseTemperatureValue ∧
              readout.oscillatorEnergyValue =
                  1 / readout.inverseTemperatureValue ∧
                readout.oscillatorEnergyValue *
                    readout.symmetricRealConductivityValue =
                  Real.pi * readout.symmetricCurrentSpectrumValue ∧
                  readout.oscillatorEnergyValue *
                      readout.antisymmetricImaginaryConductivityValue =
                    Real.pi *
                      readout.antisymmetricCurrentSpectrumDividedByIValue ∧
                    readout.removableStaticOscillatorLimitRetained = true

def PhysicalKuboFrequencyReflectionParityAt
    (readout : PhysicalLinearResponseSourceReadout) : Prop :=
  readout.source = .kubo1957 ∧
    readout.derivation =
        .classicalPoissonAfterEffectAndQuantumConductivityTensor ∧
      readout.branch = .kuboFrequencyReflectionParity ∧
        readout.model = physicalElectricTransportModel ∧
          0 < readout.positiveFrequencyValue ∧
            readout.negativeFrequencyValue =
                -readout.positiveFrequencyValue ∧
              readout.realConductivityAtNegativeFrequencyValue =
                  readout.realConductivityAtPositiveFrequencyValue ∧
                readout.imaginaryConductivityAtNegativeFrequencyValue =
                    -readout.imaginaryConductivityAtPositiveFrequencyValue ∧
                  readout.imaginaryConductivityAtPositiveFrequencyValue ≠ 0

def PhysicalKuboMarkovianQualificationAt
    (readout : PhysicalLinearResponseSourceReadout) : Prop :=
  readout.source = .kubo1957 ∧
    readout.derivation =
        .classicalPoissonAfterEffectAndQuantumConductivityTensor ∧
      readout.branch = .kuboMarkovianQualification ∧
        readout.model = physicalElectricTransportModel ∧
          readout.exactFormulaDirectlyEvaluatedForAllModels = false ∧
            readout.markovianValidityEstablishedForAllSystems = false ∧
              readout.strongFieldTransportEstablished = false

noncomputable def physicalNakanoCausalPulseReadout :
    PhysicalLinearResponseSourceReadout where
  source := .nakano1956
  derivation := .pulseThermalCurrentKernelAndStaticSpectralSum
  branch := .nakanoCausalPulseConvolution
  model := physicalElectricTransportModel
  sourceTimeValue := 1
  responseTimeValue := 2
  futureSourceTimeValue := 3
  elapsedTimeValue := 1
  electricFieldValue := 2
  responseKernelValue := 3
  inducedCurrentValue := 6
  boltzmannConstantValue := 1
  temperatureValue := 2
  inverseTemperatureValue := 1 / 2
  reducedPlanckConstantValue := 1
  partitionTraceValue := 4
  weightedTraceNumeratorValue := 6
  thermalAverageValue := 3 / 2
  thermalCurrentProductValue := 3
  imaginaryTimeKernelValue := 3 / 2
  upperEnergyLevelValue := 3
  lowerEnergyLevelValue := 1
  boltzmannWeightDifferenceValue := 1
  energyDifferenceQuotientValue := 1 / 2
  spectralCurrentWeightValue := 4
  staticKernelIntegralValue := Real.pi / 2
  staticConductivityValue := Real.pi / 2
  phaseSpaceBracketIntegralValue := -3
  classicalAfterEffectKernelValue := 3
  classicalResponseVariationValue := 6
  selectedAngularFrequencyValue := 0
  oscillatorEnergyValue := 2
  symmetricRealConductivityValue := Real.pi
  symmetricCurrentSpectrumValue := 2
  antisymmetricImaginaryConductivityValue := Real.pi / 2
  antisymmetricCurrentSpectrumDividedByIValue := 1
  positiveFrequencyValue := 1
  negativeFrequencyValue := -1
  realConductivityAtPositiveFrequencyValue := 5
  realConductivityAtNegativeFrequencyValue := 5
  imaginaryConductivityAtPositiveFrequencyValue := 2
  imaginaryConductivityAtNegativeFrequencyValue := -2
  singleRelaxationTimeValue := 4
  futureSourceExcludedBySupport := true
  normalizedThermalTraceRetained := true
  degenerateEnergyDivisionHandledSeparately := true
  singleRelaxationTimeAssumed := true
  approximateRelaxationFormulaDeclaredExact := false
  exactFormulaDirectlyEvaluatedForAllModels := false
  removableStaticOscillatorLimitRetained := true
  markovianValidityEstablishedForAllSystems := false
  strongFieldTransportEstablished := false

noncomputable def physicalNakanoThermalKernelReadout :=
  { physicalNakanoCausalPulseReadout with
    branch := .nakanoNormalizedThermalKernel }

noncomputable def physicalNakanoStaticSpectralReadout :=
  { physicalNakanoCausalPulseReadout with
    branch := .nakanoStaticSpectralConductivity }

noncomputable def physicalNakanoRelaxationApproximationReadout :=
  { physicalNakanoCausalPulseReadout with
    branch := .nakanoSingleRelaxationApproximation }

noncomputable def physicalKuboClassicalAfterEffectReadout :=
  { physicalNakanoCausalPulseReadout with
    source := .kubo1957
    derivation := .classicalPoissonAfterEffectAndQuantumConductivityTensor
    branch := .kuboClassicalPoissonAfterEffect }

noncomputable def physicalKuboQuantumTensorReadout :=
  { physicalKuboClassicalAfterEffectReadout with
    branch := .kuboQuantumConductivityTensor }

noncomputable def physicalKuboFrequencyParityReadout :=
  { physicalKuboClassicalAfterEffectReadout with
    branch := .kuboFrequencyReflectionParity }

noncomputable def physicalKuboMarkovianScopeReadout :=
  { physicalKuboClassicalAfterEffectReadout with
    branch := .kuboMarkovianQualification }

noncomputable def physicalNakanoFutureSourceIncludedControl :=
  { physicalNakanoCausalPulseReadout with
    futureSourceExcludedBySupport := false }

noncomputable def physicalNakanoConvolutionProductChangedControl :=
  { physicalNakanoCausalPulseReadout with inducedCurrentValue := 5 }

noncomputable def physicalNakanoInverseTemperatureChangedControl :=
  { physicalNakanoThermalKernelReadout with inverseTemperatureValue := 1 }

noncomputable def physicalNakanoThermalTraceDenominatorErasedControl :=
  { physicalNakanoThermalKernelReadout with partitionTraceValue := 0 }

noncomputable def physicalNakanoImaginaryTimeIntegralChangedControl :=
  { physicalNakanoThermalKernelReadout with imaginaryTimeKernelValue := 3 }

noncomputable def physicalNakanoEnergyGapQuotientChangedControl :=
  { physicalNakanoStaticSpectralReadout with
    energyDifferenceQuotientValue := 1 }

noncomputable def physicalNakanoSpectralPrefactorErasedControl :=
  { physicalNakanoStaticSpectralReadout with
    spectralCurrentWeightValue := 2 }

noncomputable def physicalNakanoRelaxationAssumptionErasedControl :=
  { physicalNakanoRelaxationApproximationReadout with
    singleRelaxationTimeAssumed := false }

noncomputable def physicalNakanoApproximationDeclaredExactControl :=
  { physicalNakanoRelaxationApproximationReadout with
    approximateRelaxationFormulaDeclaredExact := true }

noncomputable def physicalKuboPoissonBracketSignReversedControl :=
  { physicalKuboClassicalAfterEffectReadout with
    phaseSpaceBracketIntegralValue := 3 }

noncomputable def physicalKuboFuturePulseIncludedControl :=
  { physicalKuboClassicalAfterEffectReadout with
    futureSourceExcludedBySupport := false }

noncomputable def physicalKuboStaticContinuationErasedControl :=
  { physicalKuboQuantumTensorReadout with
    removableStaticOscillatorLimitRetained := false }

noncomputable def physicalKuboSymmetricSpectrumFactorErasedControl :=
  { physicalKuboQuantumTensorReadout with symmetricCurrentSpectrumValue := 1 }

noncomputable def physicalKuboAntisymmetricSpectrumErasedControl :=
  { physicalKuboQuantumTensorReadout with
    antisymmetricCurrentSpectrumDividedByIValue := 0 }

noncomputable def physicalKuboImaginaryFrequencyParityReversedControl :=
  { physicalKuboFrequencyParityReadout with
    imaginaryConductivityAtNegativeFrequencyValue := 2 }

noncomputable def physicalKuboUniversalMarkovianityClaimedControl :=
  { physicalKuboMarkovianScopeReadout with
    markovianValidityEstablishedForAllSystems := true }

noncomputable def physicalKuboStrongFieldTransportClaimedControl :=
  { physicalKuboMarkovianScopeReadout with
    strongFieldTransportEstablished := true }

def physicalLinearResponsePossibility :
    PossibilityStatusContext
      PhysicalLinearResponseScopeClaim PhysicalLinearResponseSource where
  consideredPossibleAt
    | .nonMarkovianPhysicalModelCanBeAnalyzed, .kubo1957 => True
    | _, _ => False

def physicalLinearResponseEstablishment :
    EstablishmentStatusContext
      PhysicalLinearResponseScopeClaim PhysicalLinearResponseSource where
  establishedAt
    | .nakanoExactCausalKernelRepresentation, .nakano1956 => True
    | .nakanoConditionalRelaxationApproximation, .nakano1956 => True
    | .kuboExactLinearConductivityTensor, .kubo1957 => True
    | .kuboFrequencyReflectionParity, .kubo1957 => True
    | _, _ => False

theorem physical_nakano_pulse_convolution_retains_actual_retarded_support :
    PhysicalNakanoCausalPulseConvolutionAt physicalNakanoCausalPulseReadout ∧
      physicalNakanoCausalPulseReadout.inducedCurrentValue = 6 := by
  norm_num [PhysicalNakanoCausalPulseConvolutionAt,
    physicalNakanoCausalPulseReadout]
  rfl

theorem physical_nakano_thermal_kernel_requires_normalized_positive_trace :
    PhysicalNakanoNormalizedThermalKernelAt physicalNakanoThermalKernelReadout ∧
      physicalNakanoThermalKernelReadout.thermalAverageValue = 3 / 2 := by
  norm_num [PhysicalNakanoNormalizedThermalKernelAt,
    physicalNakanoThermalKernelReadout, physicalNakanoCausalPulseReadout]

theorem physical_nakano_static_conductivity_retains_energy_gap_and_pi_prefactor :
    PhysicalNakanoStaticSpectralConductivityAt physicalNakanoStaticSpectralReadout ∧
      physicalNakanoStaticSpectralReadout.staticConductivityValue =
        Real.pi / 2 := by
  norm_num [PhysicalNakanoStaticSpectralConductivityAt,
    physicalNakanoStaticSpectralReadout, physicalNakanoCausalPulseReadout]
  simp
  rfl

theorem physical_nakano_single_relaxation_time_is_assumed_not_exactly_derived :
    PhysicalNakanoSingleRelaxationApproximationAt
        physicalNakanoRelaxationApproximationReadout ∧
      physicalNakanoRelaxationApproximationReadout.approximateRelaxationFormulaDeclaredExact =
        false := by
  norm_num [PhysicalNakanoSingleRelaxationApproximationAt,
    physicalNakanoRelaxationApproximationReadout,
    physicalNakanoCausalPulseReadout]

theorem physical_kubo_after_effect_retains_poisson_sign_and_past_pulse :
    PhysicalKuboClassicalPoissonAfterEffectAt
        physicalKuboClassicalAfterEffectReadout ∧
      physicalKuboClassicalAfterEffectReadout.classicalResponseVariationValue =
        6 := by
  norm_num [PhysicalKuboClassicalPoissonAfterEffectAt,
    physicalKuboClassicalAfterEffectReadout, physicalNakanoCausalPulseReadout]
  rfl

theorem physical_kubo_theorem_five_keeps_both_tensor_channels_and_static_limit :
    PhysicalKuboQuantumConductivityTensorAt physicalKuboQuantumTensorReadout ∧
      physicalKuboQuantumTensorReadout.oscillatorEnergyValue = 2 := by
  norm_num [PhysicalKuboQuantumConductivityTensorAt,
    physicalKuboQuantumTensorReadout,
    physicalKuboClassicalAfterEffectReadout, physicalNakanoCausalPulseReadout]
  constructor
  · ring
  · ring

theorem physical_kubo_frequency_reflection_distinguishes_even_and_odd_parts :
    PhysicalKuboFrequencyReflectionParityAt physicalKuboFrequencyParityReadout ∧
      physicalKuboFrequencyParityReadout.imaginaryConductivityAtPositiveFrequencyValue ≠
        physicalKuboFrequencyParityReadout.imaginaryConductivityAtNegativeFrequencyValue := by
  norm_num [PhysicalKuboFrequencyReflectionParityAt,
    physicalKuboFrequencyParityReadout,
    physicalKuboClassicalAfterEffectReadout, physicalNakanoCausalPulseReadout]

theorem nakano_retarded_support_and_pulse_convolution_are_independent :
    PhysicalNakanoCausalPulseConvolutionAt physicalNakanoCausalPulseReadout ∧
      ¬PhysicalNakanoCausalPulseConvolutionAt
          physicalNakanoFutureSourceIncludedControl ∧
        ¬PhysicalNakanoCausalPulseConvolutionAt
            physicalNakanoConvolutionProductChangedControl := by
  norm_num [PhysicalNakanoCausalPulseConvolutionAt,
    physicalNakanoFutureSourceIncludedControl,
    physicalNakanoConvolutionProductChangedControl,
    physicalNakanoCausalPulseReadout]
  rfl

theorem nakano_inverse_temperature_trace_and_imaginary_time_kernel_are_independent :
    PhysicalNakanoNormalizedThermalKernelAt physicalNakanoThermalKernelReadout ∧
      ¬PhysicalNakanoNormalizedThermalKernelAt
          physicalNakanoInverseTemperatureChangedControl ∧
        ¬PhysicalNakanoNormalizedThermalKernelAt
            physicalNakanoThermalTraceDenominatorErasedControl ∧
          ¬PhysicalNakanoNormalizedThermalKernelAt
              physicalNakanoImaginaryTimeIntegralChangedControl := by
  norm_num [PhysicalNakanoNormalizedThermalKernelAt,
    physicalNakanoInverseTemperatureChangedControl,
    physicalNakanoThermalTraceDenominatorErasedControl,
    physicalNakanoImaginaryTimeIntegralChangedControl,
    physicalNakanoThermalKernelReadout, physicalNakanoCausalPulseReadout]

theorem nakano_gap_quotient_spectral_prefactor_and_approximation_scope_are_independent :
    PhysicalNakanoStaticSpectralConductivityAt physicalNakanoStaticSpectralReadout ∧
      ¬PhysicalNakanoStaticSpectralConductivityAt
          physicalNakanoEnergyGapQuotientChangedControl ∧
        ¬PhysicalNakanoStaticSpectralConductivityAt
            physicalNakanoSpectralPrefactorErasedControl ∧
          PhysicalNakanoSingleRelaxationApproximationAt
              physicalNakanoRelaxationApproximationReadout ∧
            ¬PhysicalNakanoSingleRelaxationApproximationAt
                physicalNakanoRelaxationAssumptionErasedControl ∧
              ¬PhysicalNakanoSingleRelaxationApproximationAt
                  physicalNakanoApproximationDeclaredExactControl := by
  have piNonzero : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  norm_num [PhysicalNakanoStaticSpectralConductivityAt,
    PhysicalNakanoSingleRelaxationApproximationAt,
    physicalNakanoEnergyGapQuotientChangedControl,
    physicalNakanoSpectralPrefactorErasedControl,
    physicalNakanoRelaxationAssumptionErasedControl,
    physicalNakanoApproximationDeclaredExactControl,
    physicalNakanoStaticSpectralReadout,
    physicalNakanoRelaxationApproximationReadout,
    physicalNakanoCausalPulseReadout, piNonzero]
  refine ⟨?_, ?_, ?_⟩
  · simp
    rfl
  · intro equal
    have twice := congrArg (fun value : Real => 2 * value) equal
    norm_num at twice
    linarith
  intro _ equal
  apply piNonzero
  linarith

theorem kubo_poisson_sign_past_support_and_two_noise_channels_are_independent :
    PhysicalKuboClassicalPoissonAfterEffectAt
        physicalKuboClassicalAfterEffectReadout ∧
      ¬PhysicalKuboClassicalPoissonAfterEffectAt
          physicalKuboPoissonBracketSignReversedControl ∧
        ¬PhysicalKuboClassicalPoissonAfterEffectAt
            physicalKuboFuturePulseIncludedControl ∧
          PhysicalKuboQuantumConductivityTensorAt
              physicalKuboQuantumTensorReadout ∧
            ¬PhysicalKuboQuantumConductivityTensorAt
                physicalKuboStaticContinuationErasedControl ∧
              ¬PhysicalKuboQuantumConductivityTensorAt
                  physicalKuboSymmetricSpectrumFactorErasedControl ∧
                ¬PhysicalKuboQuantumConductivityTensorAt
                    physicalKuboAntisymmetricSpectrumErasedControl := by
  have piNonzero : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  norm_num [PhysicalKuboClassicalPoissonAfterEffectAt,
    PhysicalKuboQuantumConductivityTensorAt,
    physicalKuboPoissonBracketSignReversedControl,
    physicalKuboFuturePulseIncludedControl,
    physicalKuboStaticContinuationErasedControl,
    physicalKuboSymmetricSpectrumFactorErasedControl,
    physicalKuboAntisymmetricSpectrumErasedControl,
    physicalKuboQuantumTensorReadout,
    physicalKuboClassicalAfterEffectReadout,
    physicalNakanoCausalPulseReadout, piNonzero]
  refine ⟨rfl, ?_, ?_⟩
  · ring
  · ring

theorem kubo_frequency_parity_markovian_scope_and_weak_drive_are_independent :
    PhysicalKuboFrequencyReflectionParityAt physicalKuboFrequencyParityReadout ∧
      ¬PhysicalKuboFrequencyReflectionParityAt
          physicalKuboImaginaryFrequencyParityReversedControl ∧
        PhysicalKuboMarkovianQualificationAt physicalKuboMarkovianScopeReadout ∧
          ¬PhysicalKuboMarkovianQualificationAt
              physicalKuboUniversalMarkovianityClaimedControl ∧
            ¬PhysicalKuboMarkovianQualificationAt
                physicalKuboStrongFieldTransportClaimedControl := by
  norm_num [PhysicalKuboFrequencyReflectionParityAt,
    PhysicalKuboMarkovianQualificationAt,
    physicalKuboImaginaryFrequencyParityReversedControl,
    physicalKuboUniversalMarkovianityClaimedControl,
    physicalKuboStrongFieldTransportClaimedControl,
    physicalKuboFrequencyParityReadout,
    physicalKuboMarkovianScopeReadout,
    physicalKuboClassicalAfterEffectReadout, physicalNakanoCausalPulseReadout]

theorem linear_response_source_overclaims_remain_epistemically_unestablished :
    ¬physicalLinearResponseEstablishment.establishedAt
        .exactFormulaIsAutomaticallyEvaluable .nakano1956 ∧
      ¬physicalLinearResponseEstablishment.establishedAt
          .singleRelaxationTimeFollowsWithoutAssumption .nakano1956 ∧
        ¬physicalLinearResponseEstablishment.establishedAt
            .everyTransportProcessIsMarkovian .kubo1957 ∧
          ¬physicalLinearResponseEstablishment.establishedAt
              .namedKernelAutomaticallyHasRetardedSupport .kubo1957 ∧
            ¬physicalLinearResponseEstablishment.establishedAt
                .weakDriveFormulaEstablishesStrongFieldTransport .kubo1957 ∧
              physicalLinearResponsePossibility.TentativeAt
                physicalLinearResponseEstablishment
                  .nonMarkovianPhysicalModelCanBeAnalyzed .kubo1957 := by
  simp [physicalLinearResponsePossibility,
    physicalLinearResponseEstablishment, PossibilityStatusContext.TentativeAt]

theorem
    linear_response_sources_distinguish_retarded_convolution_thermal_traces_spectral_tensors_and_scope :
    PhysicalNakanoCausalPulseConvolutionAt physicalNakanoCausalPulseReadout ∧
      PhysicalNakanoNormalizedThermalKernelAt physicalNakanoThermalKernelReadout ∧
        PhysicalNakanoStaticSpectralConductivityAt
            physicalNakanoStaticSpectralReadout ∧
          PhysicalNakanoSingleRelaxationApproximationAt
              physicalNakanoRelaxationApproximationReadout ∧
            PhysicalKuboClassicalPoissonAfterEffectAt
                physicalKuboClassicalAfterEffectReadout ∧
              PhysicalKuboQuantumConductivityTensorAt
                  physicalKuboQuantumTensorReadout ∧
                PhysicalKuboFrequencyReflectionParityAt
                    physicalKuboFrequencyParityReadout ∧
                  PhysicalKuboMarkovianQualificationAt
                      physicalKuboMarkovianScopeReadout ∧
                    physicalNakanoCausalPulseReadout.source ≠
                        physicalKuboQuantumTensorReadout.source ∧
                      ¬physicalLinearResponseEstablishment.establishedAt
                          .everyTransportProcessIsMarkovian .kubo1957 := by
  refine ⟨physical_nakano_pulse_convolution_retains_actual_retarded_support.1,
    physical_nakano_thermal_kernel_requires_normalized_positive_trace.1,
    physical_nakano_static_conductivity_retains_energy_gap_and_pi_prefactor.1,
    physical_nakano_single_relaxation_time_is_assumed_not_exactly_derived.1,
    physical_kubo_after_effect_retains_poisson_sign_and_past_pulse.1,
    physical_kubo_theorem_five_keeps_both_tensor_channels_and_static_limit.1,
    physical_kubo_frequency_reflection_distinguishes_even_and_odd_parts.1,
    kubo_frequency_parity_markovian_scope_and_weak_drive_are_independent.2.2.1,
    ?_, linear_response_source_overclaims_remain_epistemically_unestablished.2.2.1⟩
  decide

end Countermodels

end LinearResponseTransportContext

namespace RetardedLinearResponse

open Filter MeasureTheory
open PhysicsLogic.Paradigm.ResponseCausality

noncomputable section

/-- A regular scalar response channel, with past-time Lebesgue integration. -/
def convolution (kernel forcing : Real -> Complex) (time : Real) : Complex :=
  ∫ sourceTime in Set.Iic time, forcing sourceTime * kernel (time - sourceTime)

def IntegrableConvolutionAt (kernel forcing : Real -> Complex) (time : Real) : Prop :=
  IntegrableOn (fun sourceTime => forcing sourceTime * kernel (time - sourceTime)) (Set.Iic time)

def NonvacuousConvolutionAt (kernel forcing : Real -> Complex) (time : Real) : Prop :=
  IntegrableConvolutionAt kernel forcing time ∧ convolution kernel forcing time ≠ 0

def PastAgreementAt (first second : Real -> Complex) (time : Real) : Prop :=
  first =ᵐ[volume.restrict (Set.Iic time)] second

set_option backward.isDefEq.respectTransparency false in
theorem convolution_respects_probe_amplitude
    (kernel forcing : Real -> Complex) (amplitude time : Real) :
    convolution kernel (fun sourceTime => amplitude • forcing sourceTime) time =
      amplitude • convolution kernel forcing time := by
  simp only [convolution, smul_mul_assoc, integral_smul]

theorem the_convolution_coefficient_is_an_actual_probe_derivative
    (kernel forcing : Real -> Complex) (time : Real) :
    HasDerivAt
      (fun amplitude : Real => convolution kernel (fun sourceTime => amplitude • forcing sourceTime) time)
      (convolution kernel forcing time) 0 := by
  simp only [convolution_respects_probe_amplitude]
  simpa only [one_smul] using (hasDerivAt_id (0 : Real)).smul_const
    (convolution kernel forcing time)

theorem almost_everywhere_past_agreement_preserves_the_causal_readout
    (kernel first second : Real -> Complex) (time : Real)
    (agreement : PastAgreementAt first second time) :
    convolution kernel first time = convolution kernel second time := by
  apply integral_congr_ae
  filter_upwards [agreement] with sourceTime equal
  rw [equal]

theorem integrable_force_histories_superpose_their_responses
    (kernel first second : Real -> Complex) (time : Real)
    (firstIntegrable : IntegrableConvolutionAt kernel first time)
    (secondIntegrable : IntegrableConvolutionAt kernel second time) :
    convolution kernel (fun sourceTime => first sourceTime + second sourceTime) time =
      convolution kernel first time + convolution kernel second time := by
  unfold convolution
  simp only [add_mul]
  exact integral_add firstIntegrable secondIntegrable

theorem past_equivalence_preserves_integrability_and_nonvacuous_response
    (kernel first second : Real -> Complex) (time : Real)
    (agreement : PastAgreementAt first second time)
    (active : NonvacuousConvolutionAt kernel first time) :
    NonvacuousConvolutionAt kernel second time := by
  have integrands :
      (fun sourceTime => first sourceTime * kernel (time - sourceTime)) =ᵐ[volume.restrict (Set.Iic time)]
        (fun sourceTime => second sourceTime * kernel (time - sourceTime)) := by
    filter_upwards [agreement] with sourceTime equal
    rw [equal]
  refine ⟨active.1.congr integrands, ?_⟩
  rw [← almost_everywhere_past_agreement_preserves_the_causal_readout kernel first second time agreement]
  exact active.2

theorem forcing_supported_strictly_in_the_future_has_zero_present_response
    (kernel forcing : Real -> Complex) (time : Real)
    (noPast : ∀ sourceTime ≤ time, forcing sourceTime = 0) :
    convolution kernel forcing time = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro sourceTime past
  rw [noPast sourceTime past, zero_mul]

theorem a_nonvacuous_readout_uses_more_than_a_null_set_of_forcing_times
    (kernel forcing : Real -> Complex) (time : Real)
    (active : NonvacuousConvolutionAt kernel forcing time) :
    ¬ (∀ᵐ sourceTime ∂volume.restrict (Set.Iic time),
      forcing sourceTime * kernel (time - sourceTime) = 0) := by
  intro nullResponse
  exact active.2 (integral_eq_zero_of_ae nullResponse)

/-- This is a measure-valued impulse, not a function nonzero at one point.
The closed-endpoint convention is mathematical data; physical witnesses below
exclude coincident source and response times. -/
def impulseKernelValue (kernel : Real -> Complex) (sourceTime responseTime : Real) : Complex :=
  ∫ time in Set.Iic responseTime, kernel (responseTime - time) ∂Measure.dirac sourceTime

/-- Linearized induced response; this is not a finite-drive nonlinear solution. -/
def impulseResponse (kernel : Real -> Complex) (amplitude sourceTime responseTime : Real) : Complex :=
  amplitude • impulseKernelValue kernel sourceTime responseTime

def NonvacuousImpulseResponseAt (kernel : Real -> Complex)
    (amplitude sourceTime responseTime : Real) : Prop :=
  sourceTime ≠ responseTime ∧ impulseResponse kernel amplitude sourceTime responseTime ≠ 0

theorem the_dirac_probe_evaluates_the_past_response_kernel
    (kernel : Real -> Complex) (sourceTime responseTime : Real) :
    impulseKernelValue kernel sourceTime responseTime =
      if sourceTime ≤ responseTime then kernel (responseTime - sourceTime) else 0 := by
  unfold impulseKernelValue
  rw [setIntegral_dirac]
  rfl

theorem a_nonzero_impulse_kernel_is_past_supported
    (kernel : Real -> Complex) (sourceTime responseTime : Real)
    (nonzero : impulseKernelValue kernel sourceTime responseTime ≠ 0) :
    sourceTime ≤ responseTime := by
  by_contra future
  rw [the_dirac_probe_evaluates_the_past_response_kernel, if_neg future] at nonzero
  exact nonzero rfl

theorem an_active_impulse_has_amplitude_kernel_and_strict_time_order
    (kernel : Real -> Complex) (amplitude sourceTime responseTime : Real)
    (active : NonvacuousImpulseResponseAt kernel amplitude sourceTime responseTime) :
    amplitude ≠ 0 ∧ impulseKernelValue kernel sourceTime responseTime ≠ 0 ∧
      sourceTime < responseTime := by
  have amplitudeNonzero : amplitude ≠ 0 := by
    intro zero
    simp [NonvacuousImpulseResponseAt, impulseResponse, zero] at active
  have kernelNonzero : impulseKernelValue kernel sourceTime responseTime ≠ 0 := by
    intro zero
    simp [NonvacuousImpulseResponseAt, impulseResponse, zero] at active
  exact ⟨amplitudeNonzero, kernelNonzero,
    lt_of_le_of_ne (a_nonzero_impulse_kernel_is_past_supported kernel sourceTime responseTime kernelNonzero)
      active.1⟩

def impulseCausalityContext (kernel : Real -> Complex) (amplitude source : Real) :
    ResponseCausalityContext Unit Unit Unit Unit Real Unit where
  notLaterThan := (· ≤ ·)
  stimulusPresentAt := fun _ _ _ sourceTime _ => sourceTime = source ∧ amplitude ≠ 0
  responsePresentAt := fun _ _ responseTime _ =>
    NonvacuousImpulseResponseAt kernel amplitude source responseTime
  responseDependsOnAt := fun _ _ _ _ sourceTime responseTime _ =>
    sourceTime = source ∧ NonvacuousImpulseResponseAt kernel amplitude sourceTime responseTime
  responseKernelSupportsAt := fun _ sourceTime responseTime _ =>
    impulseKernelValue kernel sourceTime responseTime ≠ 0

theorem the_dirac_kernel_represents_actual_impulse_response
    (kernel : Real -> Complex) (amplitude source : Real) :
    (impulseCausalityContext kernel amplitude source).KernelRepresentsResponseAt () () () () () := by
  intro sourceTime responseTime
  constructor
  · rintro ⟨selected, active⟩
    have content := an_active_impulse_has_amplitude_kernel_and_strict_time_order
      kernel amplitude sourceTime responseTime active
    exact ⟨⟨selected, content.1⟩, by simpa only [← selected] using active, content.2.1⟩
  · rintro ⟨⟨selected, _amplitude⟩, active, _kernel⟩
    exact ⟨selected, by simpa only [selected] using active⟩

theorem a_nonvacuous_impulse_readout_realizes_retarded_response
    (kernel : Real -> Complex) (amplitude sourceTime responseTime : Real)
    (active : NonvacuousImpulseResponseAt kernel amplitude sourceTime responseTime) :
    (impulseCausalityContext kernel amplitude sourceTime).RetardedResponseAt () () () () () := by
  have content := an_active_impulse_has_amplitude_kernel_and_strict_time_order
    kernel amplitude sourceTime responseTime active
  apply ResponseCausalityContext.retarded_kernel_representation_with_witness_realizes_retarded_response
    (impulseCausalityContext kernel amplitude sourceTime) () () () () ()
  · exact fun source response nonzero =>
      a_nonzero_impulse_kernel_is_past_supported kernel source response nonzero
  · exact the_dirac_kernel_represents_actual_impulse_response kernel amplitude sourceTime
  · exact ⟨sourceTime, responseTime, ⟨rfl, content.1⟩, active, content.2.1⟩

theorem the_impulse_response_coefficient_is_an_actual_amplitude_derivative
    (kernel : Real -> Complex) (sourceTime responseTime : Real) :
    HasDerivAt (fun amplitude : Real => impulseResponse kernel amplitude sourceTime responseTime)
      (impulseKernelValue kernel sourceTime responseTime) 0 := by
  simpa only [one_smul] using (hasDerivAt_id (0 : Real)).smul_const
    (impulseKernelValue kernel sourceTime responseTime)

set_option backward.isDefEq.respectTransparency false in
theorem an_active_impulse_is_detectable_against_the_absent_probe
    (kernel : Real -> Complex) (amplitude sourceTime responseTime : Real)
    (active : NonvacuousImpulseResponseAt kernel amplitude sourceTime responseTime) :
    impulseResponse kernel amplitude sourceTime responseTime ≠
      impulseResponse kernel 0 sourceTime responseTime ∧
      impulseKernelValue kernel sourceTime responseTime ≠ 0 := by
  refine ⟨?_, (an_active_impulse_has_amplitude_kernel_and_strict_time_order
    kernel amplitude sourceTime responseTime active).2.1⟩
  simpa only [impulseResponse, zero_smul] using active.2

/-- The positive-time Fourier convention gives the retarded denominator
`damping - i*frequency`. A regular kernel has no Dirac contact term here. -/
def frequencyResponse (kernel : Real -> Complex) (frequency : Real) : Complex :=
  ∫ delay in Set.Ioi (0 : Real),
    Complex.exp (Complex.I * (frequency : Complex) * delay) * kernel delay

def IntegrableFrequencyResponseAt (kernel : Real -> Complex) (frequency : Real) : Prop :=
  IntegrableOn (fun delay : Real =>
    Complex.exp (Complex.I * (frequency : Complex) * delay) * kernel delay) (Set.Ioi 0)

def NonvacuousFrequencyResponseAt (kernel : Real -> Complex) (frequency : Real) : Prop :=
  IntegrableFrequencyResponseAt kernel frequency ∧ frequencyResponse kernel frequency ≠ 0

theorem the_zero_frequency_response_is_the_positive_time_kernel_integral
    (kernel : Real -> Complex) :
    frequencyResponse kernel 0 = ∫ delay in Set.Ioi (0 : Real), kernel delay := by
  simp [frequencyResponse]

theorem a_nonzero_integrable_kernel_integral_realizes_the_static_response
    (kernel : Real -> Complex)
    (integrable : IntegrableOn kernel (Set.Ioi (0 : Real)))
    (nonzero : (∫ delay in Set.Ioi (0 : Real), kernel delay) ≠ 0) :
    NonvacuousFrequencyResponseAt kernel 0 := by
  constructor
  · simpa only [IntegrableFrequencyResponseAt, Complex.ofReal_zero, mul_zero,
      zero_mul, Complex.exp_zero, one_mul] using integrable
  · simpa only [the_zero_frequency_response_is_the_positive_time_kernel_integral] using nonzero

namespace Countermodels

def pointHeightForcing (time : Real) : Complex := if time = 0 then 1 else 0

theorem a_point_height_is_not_a_dirac_impulse :
    pointHeightForcing 0 = 1 ∧ convolution (fun _ => 1) pointHeightForcing 1 = 0 ∧
      NonvacuousImpulseResponseAt (fun _ => 1) 1 0 1 ∧
      impulseResponse (fun _ => 1) 1 0 1 = 1 := by
  refine ⟨by simp [pointHeightForcing], ?_, ?_, ?_⟩
  · apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae ((volume : Measure Real).ae_ne 0)] with time nonzero
    simp [pointHeightForcing, nonzero]
  · norm_num [NonvacuousImpulseResponseAt, impulseResponse,
      the_dirac_probe_evaluates_the_past_response_kernel]
  · norm_num [impulseResponse, the_dirac_probe_evaluates_the_past_response_kernel]

theorem a_nonzero_kernel_with_zero_probe_has_no_response_witness :
    impulseKernelValue (fun _ => 1) 0 1 = 1 ∧
      ¬NonvacuousImpulseResponseAt (fun _ => 1) 0 0 1 := by
  norm_num [NonvacuousImpulseResponseAt, impulseResponse,
    the_dirac_probe_evaluates_the_past_response_kernel]

end Countermodels

end
end RetardedLinearResponse


end PhysicsLogic.Framework
