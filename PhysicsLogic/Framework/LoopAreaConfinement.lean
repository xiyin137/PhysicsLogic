import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Framework.FiniteRegulatorGaugeInvariance
import Mathlib.Tactic.NormNum

/-!
# Loop-Area Confinement Semantics

Wilson 1974 and Creutz 1980 independently use the same narrow inference.
In a declared regime, a selected large static-source loop bounds a selected
surface and a positive string tension is physically admissible. A paper-local
calculation establishes area-law behavior. Separate physical bridges identify
that behavior with a linearly rising static-source potential and identify the
linear potential with confinement in the selected description and regime.

The proof-free model retains all six physical indices and exactly the seven
relation families used by this inference. Its theory/model/world grounding is
independent of route completion but requires the exact selected loop setup;
calculations, interpretation bridges, and conclusions remain separately
checkable claims.

In both papers the loop calculation is performed inside an already
established finite-regulator gauge construction. That upstream construction
supplies loop-regime validity only through an explicit paper-local
admissibility proposition. Exact finite-cutoff gauge invariance alone does not
establish strong-coupling control, numerical reliability, an area law, or
confinement.

Source-sensitive physical countermodels distinguish Wilson's compact
strong-coupling minimal-surface expansion from Creutz's finite-volume pure
SU(2) heat-bath evidence. They separately retain internal-boundary
cancellation, expected versus established correction exponents, dynamical
quark screening, square-loop constant/perimeter/area fits, finite-size and
sampling controls, weak-coupling fit failure, and open continuum claims.
The complete mathematical calculations remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uRegime uLoop uSurface uSourceConfiguration uStringTension
  uRegulator uMathematicalState uPhysicalState uQuantity uValue uTheory uWorld
  uDerivation

/--
Proof-free data selected by one loop-area calculation. Besides the six
physical indices, it retains exactly the seven proposition-valued relation
families used by the shared route. It carries no proof that any setup,
calculation, bridge, or conclusion is true.
-/
structure LoopAreaConfinementCalculationModel
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Loop : Type uLoop)
    (Surface : Type uSurface)
    (SourceConfiguration : Type uSourceConfiguration)
    (StringTension : Type uStringTension) where
  description : Description
  regime : Regime
  loop : Loop
  surface : Surface
  sources : SourceConfiguration
  tension : StringTension
  validity : ValidityContext Description Regime
  largeStaticSourceLoop : SourceConfiguration → Loop → Prop
  surfaceSpansLoop : Surface → Loop → Prop
  positiveStringTension : StringTension → Prop
  loopExpectationHasAreaLaw :
    Description → Regime → Loop → Surface → StringTension → Prop
  linearlyRisingStaticPotential :
    Description → Regime → SourceConfiguration → StringTension → Prop
  staticSourcesConfined :
    Description → Regime → SourceConfiguration → Prop

/--
The selected physical data constrained by one complete loop-area route.
Satisfaction will require the area-law calculation and both interpretation
bridges, not merely a predicate named `confinement`.
-/
structure LoopAreaConfinementRouteConstraint
    (Description : Type uDescription)
    (Loop : Type uLoop)
    (Surface : Type uSurface)
    (SourceConfiguration : Type uSourceConfiguration)
    (StringTension : Type uStringTension) where
  description : Description
  loop : Loop
  surface : Surface
  sources : SourceConfiguration
  tension : StringTension

/--
Proof-free provenance for one paper-local loop-area derivation. It retains the
exact selected shared model, a typed derivation token, and the paper-owned
relation saying whether that derivation obtains. It stores no proof and no
area-law, potential, or confinement output.
-/
structure LoopAreaConfinementSourceConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Loop : Type uLoop)
    (Surface : Type uSurface)
    (SourceConfiguration : Type uSourceConfiguration)
    (StringTension : Type uStringTension)
    (Derivation : Type uDerivation) where
  calculation :
    LoopAreaConfinementCalculationModel
      Description Regime Loop Surface SourceConfiguration StringTension
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/-- The scoped static-source phenomenon explained by the completed route. -/
structure ConfiningStaticPotentialPhenomenon
    (SourceConfiguration : Type uSourceConfiguration)
    (StringTension : Type uStringTension) where
  sources : SourceConfiguration
  tension : StringTension

namespace LoopAreaConfinementCalculationModel

/-- The route constraint selected by this exact calculation model. -/
def selectedLoopAreaConfinementRouteConstraint
    {Description : Type uDescription}
    {Regime : Type uRegime}
    {Loop : Type uLoop}
    {Surface : Type uSurface}
    {SourceConfiguration : Type uSourceConfiguration}
    {StringTension : Type uStringTension}
    (calculation :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension) :
    LoopAreaConfinementRouteConstraint
      Description Loop Surface SourceConfiguration StringTension where
  description := calculation.description
  loop := calculation.loop
  surface := calculation.surface
  sources := calculation.sources
  tension := calculation.tension

/-- The exact selected loop-area model paired with one source derivation. -/
def selectedLoopAreaConfinementSourceConstraint
    {Description : Type uDescription}
    {Regime : Type uRegime}
    {Loop : Type uLoop}
    {Surface : Type uSurface}
    {SourceConfiguration : Type uSourceConfiguration}
    {StringTension : Type uStringTension}
    (calculation :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    LoopAreaConfinementSourceConstraint
      Description Regime Loop Surface SourceConfiguration StringTension
        Derivation where
  calculation := calculation
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected rising-potential and confined-source phenomenon. -/
def selectedConfiningStaticPotentialPhenomenon
    {Description : Type uDescription}
    {Regime : Type uRegime}
    {Loop : Type uLoop}
    {Surface : Type uSurface}
    {SourceConfiguration : Type uSourceConfiguration}
    {StringTension : Type uStringTension}
    (calculation :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension) :
    ConfiningStaticPotentialPhenomenon
      SourceConfiguration StringTension where
  sources := calculation.sources
  tension := calculation.tension

/--
Direct physical content of one finite-regime loop-area route. Unlike the
implication-valued calculation and interpretation bridges, this proposition
requires its retained loop setup, area law, linear static potential, and
confinement conclusion to hold at one actual calculation model.
-/
def NonvacuousLoopAreaConfinementAt
    {Description : Type uDescription}
    {Regime : Type uRegime}
    {Loop : Type uLoop}
    {Surface : Type uSurface}
    {SourceConfiguration : Type uSourceConfiguration}
    {StringTension : Type uStringTension}
    (calculation :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension) :
    Prop :=
  calculation.validity.validAt
      calculation.description calculation.regime ∧
    calculation.largeStaticSourceLoop calculation.sources calculation.loop ∧
      calculation.surfaceSpansLoop calculation.surface calculation.loop ∧
        calculation.positiveStringTension calculation.tension ∧
          calculation.loopExpectationHasAreaLaw
              calculation.description calculation.regime calculation.loop
                calculation.surface calculation.tension ∧
            calculation.linearlyRisingStaticPotential
                calculation.description calculation.regime calculation.sources
                  calculation.tension ∧
              calculation.staticSourcesConfined
                calculation.description calculation.regime calculation.sources

end LoopAreaConfinementCalculationModel

/-- A theory using one exact selected loop-area model. -/
structure LoopAreaConfinementTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Loop : Type uLoop)
    (Surface : Type uSurface)
    (SourceConfiguration : Type uSourceConfiguration)
    (StringTension : Type uStringTension) where
  theory : Theory
  calculation :
    LoopAreaConfinementCalculationModel
      Description Regime Loop Surface SourceConfiguration StringTension

/-- A represented finite-regime static-source situation. -/
structure LoopAreaConfinementWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Loop : Type uLoop)
    (Surface : Type uSurface)
    (SourceConfiguration : Type uSourceConfiguration)
    (StringTension : Type uStringTension) where
  world : World
  calculation :
    LoopAreaConfinementCalculationModel
      Description Regime Loop Surface SourceConfiguration StringTension

/--
Every proposition retained by the shared finite-regime route. Continuum
confinement is deliberately absent.
-/
inductive LoopAreaConfinementClaim where
  | selectedLoopAreaConfinementData
  | selectedLoopAreaConfinementSetup
  | loopAreaSetup
  | areaLawCalculation
  | linearPotentialInterpretationBridge
  | confinementInterpretationBridge
  | loopAreaConfinementRouteApplicable
  | areaLaw
  | linearStaticPotential
  | staticSourceConfinement
  | establishedLoopAreaConfinement
deriving DecidableEq, Repr

/--
Paper-local meanings for an exact selected model. Theory use and physical
representation are independent bridges; neither contains the technical route.
-/
structure LoopAreaConfinementInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Loop : Type uLoop)
    (Surface : Type uSurface)
    (SourceConfiguration : Type uSourceConfiguration)
    (StringTension : Type uStringTension) where
  theoryUsesLoopAreaModel :
    Theory →
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension →
      Prop
  loopAreaModelRepresentsWorld :
    LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension →
      World → Prop
  theoryClaim :
    Theory →
      LoopAreaConfinementCalculationModel
          Description Regime Loop Surface SourceConfiguration StringTension →
        LoopAreaConfinementClaim → Prop
  physicalClaim :
    World →
      LoopAreaConfinementCalculationModel
          Description Regime Loop Surface SourceConfiguration StringTension →
        LoopAreaConfinementClaim → Prop

def loopAreaConfinementTheoryAt
    {Theory : Type uTheory}
    {Description : Type uDescription}
    {Regime : Type uRegime}
    {Loop : Type uLoop}
    {Surface : Type uSurface}
    {SourceConfiguration : Type uSourceConfiguration}
    {StringTension : Type uStringTension}
    (theory : Theory)
    (calculation :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension) :
    LoopAreaConfinementTheory
      Theory Description Regime Loop Surface SourceConfiguration StringTension :=
  ⟨theory, calculation⟩

def loopAreaConfinementWorldAt
    {World : Type uWorld}
    {Description : Type uDescription}
    {Regime : Type uRegime}
    {Loop : Type uLoop}
    {Surface : Type uSurface}
    {SourceConfiguration : Type uSourceConfiguration}
    {StringTension : Type uStringTension}
    (world : World)
    (calculation :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension) :
    LoopAreaConfinementWorld
      World Description Regime Loop Surface SourceConfiguration StringTension :=
  ⟨world, calculation⟩

structure LoopAreaConfinementContext
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Loop : Type uLoop)
    (Surface : Type uSurface)
    (SourceConfiguration : Type uSourceConfiguration)
    (StringTension : Type uStringTension) where
  selectedDescription : Description
  selectedRegime : Regime
  selectedLoop : Loop
  selectedSurface : Surface
  selectedSources : SourceConfiguration
  selectedTension : StringTension
  validity : ValidityContext Description Regime
  largeStaticSourceLoop :
    SourceConfiguration → Loop → Prop
  surfaceSpansLoop : Surface → Loop → Prop
  positiveStringTension : StringTension → Prop
  loopExpectationHasAreaLaw :
    Description → Regime → Loop → Surface → StringTension → Prop
  linearlyRisingStaticPotential :
    Description → Regime → SourceConfiguration → StringTension → Prop
  staticSourcesConfined :
    Description → Regime → SourceConfiguration → Prop

/-- Construct the exact proof-free model at six declared physical indices. -/
def loopAreaConfinementCalculationModelAt
    {Description : Type uDescription}
    {Regime : Type uRegime}
    {Loop : Type uLoop}
    {Surface : Type uSurface}
    {SourceConfiguration : Type uSourceConfiguration}
    {StringTension : Type uStringTension}
    (context :
      LoopAreaConfinementContext
        Description Regime Loop Surface SourceConfiguration StringTension)
    (description : Description)
    (regime : Regime)
    (loop : Loop)
    (surface : Surface)
    (sources : SourceConfiguration)
    (tension : StringTension) :
    LoopAreaConfinementCalculationModel
      Description Regime Loop Surface SourceConfiguration StringTension where
  description := description
  regime := regime
  loop := loop
  surface := surface
  sources := sources
  tension := tension
  validity := context.validity
  largeStaticSourceLoop := context.largeStaticSourceLoop
  surfaceSpansLoop := context.surfaceSpansLoop
  positiveStringTension := context.positiveStringTension
  loopExpectationHasAreaLaw := context.loopExpectationHasAreaLaw
  linearlyRisingStaticPotential := context.linearlyRisingStaticPotential
  staticSourcesConfined := context.staticSourcesConfined

namespace LoopAreaConfinementContext

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {Loop : Type uLoop}
  {Surface : Type uSurface}
  {SourceConfiguration : Type uSourceConfiguration}
  {StringTension : Type uStringTension}
  (context :
    LoopAreaConfinementContext
      Description Regime Loop Surface SourceConfiguration StringTension)

/-- The unique six-index loop-area calculation selected by this context. -/
def selectedCalculation :
    LoopAreaConfinementCalculationModel
      Description Regime Loop Surface SourceConfiguration StringTension :=
  loopAreaConfinementCalculationModelAt context
    context.selectedDescription context.selectedRegime context.selectedLoop
      context.selectedSurface context.selectedSources context.selectedTension

/--
The model is exactly the context-selected calculation. This does not assert
that any route premise or conclusion is true.
-/
def SelectedLoopAreaConfinementDataAt
    (calculation :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension) :
    Prop :=
  calculation = context.selectedCalculation

def LoopAreaSetupAt
    (description : Description)
    (regime : Regime)
    (loop : Loop)
    (surface : Surface)
    (sources : SourceConfiguration)
    (tension : StringTension) : Prop :=
  context.validity.validAt description regime ∧
    context.largeStaticSourceLoop sources loop ∧
      context.surfaceSpansLoop surface loop ∧
        context.positiveStringTension tension

/--
Exact selected calculation identity together with the realized finite-regime
loop, spanning surface, source, and positive-tension setup. This proposition
contains no area-law, potential, or confinement output.
-/
def SelectedLoopAreaConfinementSetupAt
    (calculation :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension) :
    Prop :=
  context.SelectedLoopAreaConfinementDataAt calculation ∧
    context.LoopAreaSetupAt
      calculation.description calculation.regime calculation.loop
        calculation.surface calculation.sources calculation.tension

/--
The selected finite-regulator gauge construction is admissible as the
regulated description underlying one paper's loop calculation.

This bridge is deliberately paper-local. The established gauge route provides
the exact regulated setup, action and closed-observable invariance, and
gauge-fixing conclusion. It does not decide that the strong-coupling
expansion or numerical loop calculation is valid in the selected confinement
regime.
-/
def FiniteGaugeConstructionAdmissibleForLoopRegimeAt
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (gaugeContext :
      FiniteRegulatorGaugeInvarianceContext
        Description Regulator MathematicalState PhysicalState Quantity Value)
    (description : Description)
    (regulator : Regulator)
    (action observable : Quantity)
    (regime : Regime) : Prop :=
    gaugeContext.FiniteGaugeConstructionSetupAt
      description regulator action observable →
    gaugeContext.representation.InvariantQuantity action →
      gaugeContext.representation.InvariantQuantity observable →
        gaugeContext.gaugeFixingUnnecessaryAt description →
          context.validity.validAt description regime

/--
Direct physical content of a finite-gauge-supported loop-area route.

The generic loop-area endpoint remains regulator-agnostic, since a paper may
earn an area law and confinement interpretation without this particular
finite-gauge construction. Wilson and Creutz use a stronger source order:
their direct nonvacuous regulated-gauge child, exact established gauge route,
paper-local admissibility bridge, selected loop setup, and direct confinement
endpoint must all hold together. This prevents the regulated gauge
construction from surviving only in theorem ancestry.
-/
def NonvacuousFiniteGaugeSupportedLoopAreaConfinementAt
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (gaugeContext :
      FiniteRegulatorGaugeInvarianceContext
        Description Regulator MathematicalState PhysicalState Quantity Value)
    (description : Description)
    (regulator : Regulator)
    (action observable : Quantity)
    (regime : Regime)
    (loop : Loop)
    (surface : Surface)
    (sources : SourceConfiguration)
    (tension : StringTension) : Prop :=
  ((finiteRegulatorGaugeCalculationModelAt
      gaugeContext description regulator action observable)
      |>.NonvacuousFiniteRegulatorGaugeInvarianceAt) ∧
    gaugeContext.EstablishedFiniteRegulatorGaugeInvarianceAt
      description regulator action observable ∧
      context.FiniteGaugeConstructionAdmissibleForLoopRegimeAt
        gaugeContext description regulator action observable regime ∧
        context.LoopAreaSetupAt
          description regime loop surface sources tension ∧
          ((loopAreaConfinementCalculationModelAt
            context description regime loop surface sources tension)
            |>.NonvacuousLoopAreaConfinementAt)

/--
The paper-local calculation establishing area-law behavior. Naming a loop,
surface, and positive string tension does not perform this calculation.
-/
def AreaLawCalculationAt
    (description : Description)
    (regime : Regime)
    (loop : Loop)
    (surface : Surface)
    (sources : SourceConfiguration)
    (tension : StringTension) : Prop :=
  context.LoopAreaSetupAt
      description regime loop surface sources tension →
    context.loopExpectationHasAreaLaw
      description regime loop surface tension

/--
The physical interpretation of the loop-area relation as a linearly rising
static-source potential.
-/
def LinearPotentialInterpretationBridgeAt
    (description : Description)
    (regime : Regime)
    (loop : Loop)
    (surface : Surface)
    (sources : SourceConfiguration)
    (tension : StringTension) : Prop :=
  context.LoopAreaSetupAt
      description regime loop surface sources tension →
    context.loopExpectationHasAreaLaw
        description regime loop surface tension →
      context.linearlyRisingStaticPotential
        description regime sources tension

/--
The paper-local physical criterion identifying the selected linear potential
with confinement. The linear-potential label alone does not establish this
interpretation.
-/
def ConfinementInterpretationBridgeAt
    (description : Description)
    (regime : Regime)
    (loop : Loop)
    (surface : Surface)
    (sources : SourceConfiguration)
    (tension : StringTension) : Prop :=
  context.LoopAreaSetupAt
      description regime loop surface sources tension →
    context.loopExpectationHasAreaLaw
        description regime loop surface tension →
    context.linearlyRisingStaticPotential
        description regime sources tension →
      context.staticSourcesConfined description regime sources

def LoopAreaConfinementRouteApplicableAt
    (description : Description)
    (regime : Regime)
    (loop : Loop)
    (surface : Surface)
    (sources : SourceConfiguration)
    (tension : StringTension) : Prop :=
  context.SelectedLoopAreaConfinementDataAt
      (loopAreaConfinementCalculationModelAt
        context description regime loop surface sources tension) ∧
    context.LoopAreaSetupAt
        description regime loop surface sources tension ∧
      context.AreaLawCalculationAt
        description regime loop surface sources tension ∧
      context.LinearPotentialInterpretationBridgeAt
        description regime loop surface sources tension ∧
      context.ConfinementInterpretationBridgeAt
        description regime loop surface sources tension

/--
The established result retains exact selected setup together with its
area-law, linear-potential, and confinement outputs. The implication-valued
calculation and interpretation bridges are reconstructed by checked
eliminators rather than stored in the result.
-/
def EstablishedLoopAreaConfinementAt
    (description : Description)
    (regime : Regime)
    (loop : Loop)
    (surface : Surface)
    (sources : SourceConfiguration)
    (tension : StringTension) : Prop :=
  context.SelectedLoopAreaConfinementSetupAt
      (loopAreaConfinementCalculationModelAt
        context description regime loop surface sources tension) ∧
    context.loopExpectationHasAreaLaw
      description regime loop surface tension ∧
    context.linearlyRisingStaticPotential
      description regime sources tension ∧
    context.staticSourcesConfined description regime sources

/--
Structural-explanation semantics for the complete selected loop-area route.
A candidate satisfies the typed constraint only when it is the exact selected
calculation and its setup, area-law calculation, linear-potential bridge, and
confinement bridge are all applicable in the selected regime.
-/
def toStructuralExplanationContext
    (calculation :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension) :
    StructuralExplanationContext
      (LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension)
      (LoopAreaConfinementRouteConstraint
        Description Loop Surface SourceConfiguration StringTension)
      (ConfiningStaticPotentialPhenomenon
        SourceConfiguration StringTension)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = calculation ∧
      constraint = calculation.selectedLoopAreaConfinementRouteConstraint ∧
        regime = calculation.regime ∧
          context.LoopAreaConfinementRouteApplicableAt
            candidate.description candidate.regime candidate.loop
              candidate.surface candidate.sources candidate.tension
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = calculation ∧
      phenomenon = calculation.selectedConfiningStaticPotentialPhenomenon ∧
        regime = calculation.regime ∧
          candidate.linearlyRisingStaticPotential
              candidate.description regime phenomenon.sources
                phenomenon.tension ∧
            candidate.staticSourcesConfined
              candidate.description regime phenomenon.sources

/--
The complete selected loop-area route structurally explains its scoped
rising-potential and confined-static-source phenomenon.
-/
def DirectStructuralLoopAreaConfinementExplanationAt
    (calculation :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension) :
    Prop :=
  (context.toStructuralExplanationContext calculation).StructurallyExplains
    calculation calculation.selectedConfiningStaticPotentialPhenomenon
      calculation.regime

/--
Source-sensitive structural semantics for loop-area confinement. Satisfaction
requires the exact selected calculation, one independently realized
paper-local derivation, and the complete ordinary loop-area route. The
explained finite-regime phenomenon is unchanged.
-/
def toSourceStructuralExplanationContext
    (calculation :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension)
      (LoopAreaConfinementSourceConstraint
        Description Regime Loop Surface SourceConfiguration StringTension
          Derivation)
      (ConfiningStaticPotentialPhenomenon
        SourceConfiguration StringTension)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = calculation ∧
      candidate = context.selectedCalculation ∧
        constraint =
            calculation.selectedLoopAreaConfinementSourceConstraint
              sourceDerivation derivationObtains ∧
          regime = calculation.regime ∧
            derivationObtains sourceDerivation ∧
              (context.toStructuralExplanationContext calculation).satisfies
                candidate calculation.selectedLoopAreaConfinementRouteConstraint
                  regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext calculation).phenomenonObtains

/-- Structural explanation retaining one realized paper-local derivation. -/
def SourceStructuralLoopAreaConfinementExplanationAt
    (calculation :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      calculation sourceDerivation derivationObtains)
    |>.StructurallyExplains calculation
      calculation.selectedConfiningStaticPotentialPhenomenon
        calculation.regime

theorem established_confinement_iff_selected_setup_and_outputs
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension} :
    context.EstablishedLoopAreaConfinementAt
        description regime loop surface sources tension ↔
      context.SelectedLoopAreaConfinementSetupAt
          (loopAreaConfinementCalculationModelAt
            context description regime loop surface sources tension) ∧
        context.loopExpectationHasAreaLaw
            description regime loop surface tension ∧
          context.linearlyRisingStaticPotential
              description regime sources tension ∧
            context.staticSourcesConfined description regime sources :=
  Iff.rfl

/--
The exact proposition-valued meaning of each shared finite-regime
confinement claim at the selected loop calculation.
-/
def LoopAreaConfinementClaimHoldsAt
    (calculation :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension)
    (claim : LoopAreaConfinementClaim) : Prop :=
  match claim with
  | .selectedLoopAreaConfinementData =>
      context.SelectedLoopAreaConfinementDataAt calculation
  | .selectedLoopAreaConfinementSetup =>
      context.SelectedLoopAreaConfinementSetupAt calculation
  | .loopAreaSetup =>
      context.LoopAreaSetupAt
        calculation.description calculation.regime calculation.loop
          calculation.surface calculation.sources calculation.tension
  | .areaLawCalculation =>
      context.AreaLawCalculationAt
        calculation.description calculation.regime calculation.loop
          calculation.surface calculation.sources calculation.tension
  | .linearPotentialInterpretationBridge =>
      context.LinearPotentialInterpretationBridgeAt
        calculation.description calculation.regime calculation.loop
          calculation.surface calculation.sources calculation.tension
  | .confinementInterpretationBridge =>
      context.ConfinementInterpretationBridgeAt
        calculation.description calculation.regime calculation.loop
          calculation.surface calculation.sources calculation.tension
  | .loopAreaConfinementRouteApplicable =>
      context.LoopAreaConfinementRouteApplicableAt
        calculation.description calculation.regime calculation.loop
          calculation.surface calculation.sources calculation.tension
  | .areaLaw =>
      context.loopExpectationHasAreaLaw
        calculation.description calculation.regime calculation.loop
          calculation.surface calculation.tension
  | .linearStaticPotential =>
      context.linearlyRisingStaticPotential
        calculation.description calculation.regime calculation.sources
          calculation.tension
  | .staticSourceConfinement =>
      context.staticSourcesConfined
        calculation.description calculation.regime calculation.sources
  | .establishedLoopAreaConfinement =>
      context.EstablishedLoopAreaConfinementAt
        calculation.description calculation.regime calculation.loop
          calculation.surface calculation.sources calculation.tension

/--
Interpret an exact calculation without identifying it with its containing
theory or represented static-source world. Model membership requires exact
semantic retention but no technical-route premise.
-/
def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LoopAreaConfinementInterpretation
        Theory World Description Regime Loop Surface
          SourceConfiguration StringTension) :
    TheoryModelContext
      (LoopAreaConfinementWorld
        World Description Regime Loop Surface SourceConfiguration
          StringTension)
      (LoopAreaConfinementTheory
        Theory Description Regime Loop Surface SourceConfiguration
          StringTension)
      (LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension)
      LoopAreaConfinementClaim
      Unit where
  modelOf calculation theory :=
    calculation = theory.calculation ∧
      context.SelectedLoopAreaConfinementSetupAt calculation ∧
        interpretation.theoryUsesLoopAreaModel theory.theory calculation
  represents calculation world _scope :=
    calculation = world.calculation ∧
      context.SelectedLoopAreaConfinementSetupAt calculation ∧
        interpretation.loopAreaModelRepresentsWorld calculation world.world
  modelEntails calculation claim _scope :=
    context.SelectedLoopAreaConfinementDataAt calculation ∧
      context.LoopAreaConfinementClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesLoopAreaModel
        theory.theory theory.calculation ∧
      interpretation.theoryClaim theory.theory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.loopAreaModelRepresentsWorld
        world.calculation world.world ∧
      interpretation.physicalClaim world.world world.calculation claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LoopAreaConfinementInterpretation
        Theory World Description Regime Loop Surface
          SourceConfiguration StringTension)
    (theory : Theory)
    (world : World)
    (description : Description)
    (regime : Regime)
    (loop : Loop)
    (surface : Surface)
    (sources : SourceConfiguration)
    (tension : StringTension) : Prop :=
  let calculation :=
    loopAreaConfinementCalculationModelAt
      context description regime loop surface sources tension
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory
        calculation (loopAreaConfinementTheoryAt theory calculation) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        calculation (loopAreaConfinementWorldAt world calculation) ())

def TheoryModelGroundedLoopAreaConfinementAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LoopAreaConfinementInterpretation
        Theory World Description Regime Loop Surface
          SourceConfiguration StringTension)
    (theory : Theory)
    (world : World)
    (description : Description)
    (regime : Regime)
    (loop : Loop)
    (surface : Surface)
    (sources : SourceConfiguration)
    (tension : StringTension) : Prop :=
  context.EstablishedLoopAreaConfinementAt
      description regime loop surface sources tension ∧
    context.TheoryModelGroundingAt
      interpretation theory world description regime loop surface
        sources tension

theorem established_finite_gauge_and_admissibility_supply_loop_regime_validity
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (gaugeContext :
      FiniteRegulatorGaugeInvarianceContext
        Description Regulator MathematicalState PhysicalState Quantity Value)
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    {regime : Regime}
    (establishedGauge :
      gaugeContext.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable)
    (admissibility :
      context.FiniteGaugeConstructionAdmissibleForLoopRegimeAt
        gaugeContext description regulator action observable regime) :
    context.validity.validAt description regime :=
  admissibility
    (gaugeContext.established_route_exposes_complete_setup establishedGauge)
    establishedGauge.2.1 establishedGauge.2.2.1 establishedGauge.2.2.2

theorem established_finite_gauge_and_loop_inputs_make_setup
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (gaugeContext :
      FiniteRegulatorGaugeInvarianceContext
        Description Regulator MathematicalState PhysicalState Quantity Value)
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (establishedGauge :
      gaugeContext.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable)
    (admissibility :
      context.FiniteGaugeConstructionAdmissibleForLoopRegimeAt
        gaugeContext description regulator action observable regime)
    (largeLoop : context.largeStaticSourceLoop sources loop)
    (spans : context.surfaceSpansLoop surface loop)
    (positive : context.positiveStringTension tension) :
    context.LoopAreaSetupAt
      description regime loop surface sources tension :=
  ⟨context.established_finite_gauge_and_admissibility_supply_loop_regime_validity
      gaugeContext establishedGauge admissibility,
    largeLoop, spans, positive⟩

theorem compatible_finite_gauge_and_loop_calculations_make_route_applicable
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (gaugeContext :
      FiniteRegulatorGaugeInvarianceContext
        Description Regulator MathematicalState PhysicalState Quantity Value)
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (selected :
      context.SelectedLoopAreaConfinementDataAt
        (loopAreaConfinementCalculationModelAt
          context description regime loop surface sources tension))
    (establishedGauge :
      gaugeContext.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable)
    (admissibility :
      context.FiniteGaugeConstructionAdmissibleForLoopRegimeAt
        gaugeContext description regulator action observable regime)
    (largeLoop : context.largeStaticSourceLoop sources loop)
    (spans : context.surfaceSpansLoop surface loop)
    (positive : context.positiveStringTension tension)
    (calculation :
      context.AreaLawCalculationAt
        description regime loop surface sources tension)
    (linearBridge :
      context.LinearPotentialInterpretationBridgeAt
        description regime loop surface sources tension)
    (confinementBridge :
      context.ConfinementInterpretationBridgeAt
        description regime loop surface sources tension) :
    context.LoopAreaConfinementRouteApplicableAt
      description regime loop surface sources tension :=
  ⟨selected,
    context.established_finite_gauge_and_loop_inputs_make_setup
      gaugeContext establishedGauge admissibility largeLoop spans positive,
    calculation, linearBridge, confinementBridge⟩

theorem setup_calculation_and_bridges_make_route_applicable
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (selected :
      context.SelectedLoopAreaConfinementDataAt
        (loopAreaConfinementCalculationModelAt
          context description regime loop surface sources tension))
    (setup :
      context.LoopAreaSetupAt
        description regime loop surface sources tension)
    (calculation :
      context.AreaLawCalculationAt
        description regime loop surface sources tension)
    (linearBridge :
      context.LinearPotentialInterpretationBridgeAt
        description regime loop surface sources tension)
    (confinementBridge :
      context.ConfinementInterpretationBridgeAt
        description regime loop surface sources tension) :
    context.LoopAreaConfinementRouteApplicableAt
      description regime loop surface sources tension :=
  ⟨selected, setup, calculation, linearBridge, confinementBridge⟩

theorem applicable_route_establishes_loop_area_confinement
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (applicable :
      context.LoopAreaConfinementRouteApplicableAt
        description regime loop surface sources tension) :
    context.EstablishedLoopAreaConfinementAt
      description regime loop surface sources tension := by
  rcases applicable with
    ⟨selected, setup, calculation, linearBridge, confinementBridge⟩
  have areaLaw := calculation setup
  have linearPotential := linearBridge setup areaLaw
  exact
    ⟨⟨selected, setup⟩, areaLaw, linearPotential,
      confinementBridge setup areaLaw linearPotential⟩

/--
Only the complete selected loop-area calculation and interpretation route
realizes this structural explanation of finite-regime confinement.
-/
theorem applicable_route_realizes_structural_loop_area_confinement_explanation
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (applicable :
      context.LoopAreaConfinementRouteApplicableAt
        description regime loop surface sources tension) :
    context.DirectStructuralLoopAreaConfinementExplanationAt
      (loopAreaConfinementCalculationModelAt
        context description regime loop surface sources tension) := by
  let calculation :=
    loopAreaConfinementCalculationModelAt
      context description regime loop surface sources tension
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext calculation) calculation
      calculation.selectedLoopAreaConfinementRouteConstraint
        calculation.selectedConfiningStaticPotentialPhenomenon regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, candidateRoute⟩
    have established :=
      context.applicable_route_establishes_loop_area_confinement
        candidateRoute
    exact ⟨rfl, rfl, rfl, established.2.2.1, established.2.2.2⟩

/--
A realized paper-local derivation and the raw applicable loop-area route
explain the selected finite-regime confinement phenomenon without consuming
an established endpoint, a nonvacuity projection, or the ordinary structural
explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_loop_area_confinement_explanation
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.LoopAreaConfinementRouteApplicableAt
        description regime loop surface sources tension) :
    context.SourceStructuralLoopAreaConfinementExplanationAt
      (loopAreaConfinementCalculationModelAt
        context description regime loop surface sources tension)
      sourceDerivation derivationObtains := by
  let calculation :=
    loopAreaConfinementCalculationModelAt
      context description regime loop surface sources tension
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      calculation sourceDerivation derivationObtains)
    calculation
    (calculation.selectedLoopAreaConfinementSourceConstraint
      sourceDerivation derivationObtains)
    calculation.selectedConfiningStaticPotentialPhenomenon regime
  · exact
      ⟨rfl, applicable.1, rfl, rfl, sourceRealized,
        rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedCandidate, _sourceConstraint, _sourceRegime,
        _sourceRealized, _ordinaryCandidate, _ordinaryConstraint,
          _ordinaryRegime, candidateRoute⟩
    have established :=
      context.applicable_route_establishes_loop_area_confinement
        candidateRoute
    exact ⟨rfl, rfl, rfl, established.2.2.1, established.2.2.2⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_loop_area_confinement_explanation_exposes_derivation
    {calculation :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralLoopAreaConfinementExplanationAt
        calculation sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_sameCalculation, _selectedCalculation, _sourceConstraint,
      _sourceRegime, sourceRealized, _ordinaryCandidate,
        _ordinaryConstraint, _ordinaryRegime, _route⟩
  exact sourceRealized

/--
Forgetting paper-local derivation provenance retains the ordinary loop-area
confinement explanation.
-/
theorem
    source_structural_loop_area_confinement_explanation_entails_ordinary_explanation
    {calculation :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralLoopAreaConfinementExplanationAt
        calculation sourceDerivation derivationObtains) :
    context.DirectStructuralLoopAreaConfinementExplanationAt calculation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have calculationSelected : calculation = context.selectedCalculation :=
    satisfies.2.1
  have ordinarySatisfies := satisfies.2.2.2.2.2
  cases calculationSelected
  exact
    context.applicable_route_realizes_structural_loop_area_confinement_explanation
      ordinarySatisfies.2.2.2

/--
A source-sensitive explanation entails the direct selected loop-area physics;
provenance cannot replace regime validity, the loop/surface setup, the area
law, or either physical interpretation.
-/
theorem
    source_structural_loop_area_confinement_explanation_entails_nonvacuous_confinement
    {calculation :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.SourceStructuralLoopAreaConfinementExplanationAt
        calculation sourceDerivation derivationObtains) :
    calculation.NonvacuousLoopAreaConfinementAt := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_sameCalculation, selectedCalculation, _sourceConstraint,
      _sourceRegime, _sourceRealized, _ordinaryCandidate,
        _ordinaryConstraint, _ordinaryRegime, route⟩
  subst calculation
  have established :=
    context.applicable_route_establishes_loop_area_confinement route
  exact
    ⟨route.2.1.1, route.2.1.2.1, route.2.1.2.2.1,
      route.2.1.2.2.2, established.2.1, established.2.2.1,
        established.2.2.2⟩

/--
An established loop-area result exhibits the direct finite-regime physics at
the corresponding calculation model. This theorem makes explicit that the
implication-valued calculation and bridges were actually applied to a setup.
-/
theorem established_confinement_exhibits_nonvacuous_loop_area_route
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (established :
      context.EstablishedLoopAreaConfinementAt
        description regime loop surface sources tension) :
    (loopAreaConfinementCalculationModelAt
      context description regime loop surface sources tension)
        |>.NonvacuousLoopAreaConfinementAt := by
  change
    context.validity.validAt description regime ∧
      context.largeStaticSourceLoop sources loop ∧
        context.surfaceSpansLoop surface loop ∧
          context.positiveStringTension tension ∧
            context.loopExpectationHasAreaLaw
                description regime loop surface tension ∧
              context.linearlyRisingStaticPotential
                  description regime sources tension ∧
                context.staticSourcesConfined description regime sources
  exact
    ⟨established.1.2.1, established.1.2.2.1,
      established.1.2.2.2.1, established.1.2.2.2.2,
      established.2.1, established.2.2.1, established.2.2.2⟩

theorem compatible_finite_gauge_and_loop_calculations_establish_confinement
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (gaugeContext :
      FiniteRegulatorGaugeInvarianceContext
        Description Regulator MathematicalState PhysicalState Quantity Value)
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (selected :
      context.SelectedLoopAreaConfinementDataAt
        (loopAreaConfinementCalculationModelAt
          context description regime loop surface sources tension))
    (establishedGauge :
      gaugeContext.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable)
    (admissibility :
      context.FiniteGaugeConstructionAdmissibleForLoopRegimeAt
        gaugeContext description regulator action observable regime)
    (largeLoop : context.largeStaticSourceLoop sources loop)
    (spans : context.surfaceSpansLoop surface loop)
    (positive : context.positiveStringTension tension)
    (calculation :
      context.AreaLawCalculationAt
        description regime loop surface sources tension)
    (linearBridge :
      context.LinearPotentialInterpretationBridgeAt
        description regime loop surface sources tension)
    (confinementBridge :
      context.ConfinementInterpretationBridgeAt
        description regime loop surface sources tension) :
    context.EstablishedLoopAreaConfinementAt
      description regime loop surface sources tension :=
  context.applicable_route_establishes_loop_area_confinement
    (context.compatible_finite_gauge_and_loop_calculations_make_route_applicable
      gaugeContext selected establishedGauge admissibility largeLoop spans
        positive calculation linearBridge confinementBridge)

/--
The Wilson/Creutz source-order composition exposes both the finite regulated
gauge construction and the downstream confinement result as direct content.
The generic confinement endpoint alone is deliberately weaker.
-/
theorem
    compatible_finite_gauge_and_loop_calculations_exhibit_nonvacuous_finite_gauge_supported_confinement
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (gaugeContext :
      FiniteRegulatorGaugeInvarianceContext
        Description Regulator MathematicalState PhysicalState Quantity Value)
    {description : Description}
    {regulator : Regulator}
    {action observable : Quantity}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (selected :
      context.SelectedLoopAreaConfinementDataAt
        (loopAreaConfinementCalculationModelAt
          context description regime loop surface sources tension))
    (establishedGauge :
      gaugeContext.EstablishedFiniteRegulatorGaugeInvarianceAt
        description regulator action observable)
    (admissibility :
      context.FiniteGaugeConstructionAdmissibleForLoopRegimeAt
        gaugeContext description regulator action observable regime)
    (largeLoop : context.largeStaticSourceLoop sources loop)
    (spans : context.surfaceSpansLoop surface loop)
    (positive : context.positiveStringTension tension)
    (calculation :
      context.AreaLawCalculationAt
        description regime loop surface sources tension)
    (linearBridge :
      context.LinearPotentialInterpretationBridgeAt
        description regime loop surface sources tension)
    (confinementBridge :
      context.ConfinementInterpretationBridgeAt
        description regime loop surface sources tension) :
    context.NonvacuousFiniteGaugeSupportedLoopAreaConfinementAt
      gaugeContext description regulator action observable regime loop
        surface sources tension := by
  have establishedConfinement :=
    context.compatible_finite_gauge_and_loop_calculations_establish_confinement
      gaugeContext selected establishedGauge admissibility largeLoop spans
        positive calculation linearBridge confinementBridge
  have setup :=
    context.established_finite_gauge_and_loop_inputs_make_setup
      gaugeContext establishedGauge admissibility largeLoop spans positive
  exact
    ⟨gaugeContext
        |>.established_invariance_exhibits_nonvacuous_finite_regulator_route
          establishedGauge,
      establishedGauge, admissibility, setup,
      context
        |>.established_confinement_exhibits_nonvacuous_loop_area_route
          establishedConfinement⟩

/--
Source-sensitive regulated confinement retains both exact selected child
models, their inhabited finite-gauge-supported physical result, independent
gauge and confinement derivations, and a third paper-local joining history.
The generic shared endpoint does not identify an analytic strong-coupling
surface expansion with a finite-volume Monte Carlo loop fit.
-/
def SourceSensitiveFiniteGaugeSupportedLoopAreaConfinementAt
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (gaugeContext :
      FiniteRegulatorGaugeInvarianceContext
        Description Regulator MathematicalState PhysicalState Quantity Value)
    (gaugeModel :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value)
    (loopModel :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension)
    {GaugeDerivation LoopDerivation HandoffDerivation : Type uDerivation}
    (gaugeSource : GaugeDerivation)
    (gaugeObtains : GaugeDerivation -> Prop)
    (loopSource : LoopDerivation)
    (loopObtains : LoopDerivation -> Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation -> Prop) : Prop :=
  gaugeContext.SelectedFiniteRegulatorGaugeDataAt gaugeModel ∧
    context.SelectedLoopAreaConfinementDataAt loopModel ∧
      gaugeModel.description = loopModel.description ∧
        context.NonvacuousFiniteGaugeSupportedLoopAreaConfinementAt
          gaugeContext gaugeModel.description gaugeModel.regulator
            gaugeModel.action gaugeModel.observable loopModel.regime
              loopModel.loop loopModel.surface loopModel.sources
                loopModel.tension ∧
          gaugeContext.DirectSourceStructuralFiniteRegulatorGaugeInvarianceExplanationAt
            gaugeModel gaugeSource gaugeObtains ∧
            context.SourceStructuralLoopAreaConfinementExplanationAt
              loopModel loopSource loopObtains ∧
              handoffObtains handoffSource

/-- Independently sourced stages still require their paper-local join. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_finite_gauge_loop_confinement
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (gaugeContext :
      FiniteRegulatorGaugeInvarianceContext
        Description Regulator MathematicalState PhysicalState Quantity Value)
    {gaugeModel :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value}
    {loopModel :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension}
    {GaugeDerivation LoopDerivation HandoffDerivation : Type uDerivation}
    (gaugeSource : GaugeDerivation)
    (gaugeObtains : GaugeDerivation -> Prop)
    (loopSource : LoopDerivation)
    (loopObtains : LoopDerivation -> Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation -> Prop)
    (selectedGauge : gaugeContext.SelectedFiniteRegulatorGaugeDataAt gaugeModel)
    (selectedLoop : context.SelectedLoopAreaConfinementDataAt loopModel)
    (sameDescription : gaugeModel.description = loopModel.description)
    (supported :
      context.NonvacuousFiniteGaugeSupportedLoopAreaConfinementAt
        gaugeContext gaugeModel.description gaugeModel.regulator
          gaugeModel.action gaugeModel.observable loopModel.regime
            loopModel.loop loopModel.surface loopModel.sources loopModel.tension)
    (gaugeExplanation :
      gaugeContext.DirectSourceStructuralFiniteRegulatorGaugeInvarianceExplanationAt
        gaugeModel gaugeSource gaugeObtains)
    (loopExplanation :
      context.SourceStructuralLoopAreaConfinementExplanationAt
        loopModel loopSource loopObtains)
    (handoff : handoffObtains handoffSource) :
    context.SourceSensitiveFiniteGaugeSupportedLoopAreaConfinementAt
      gaugeContext gaugeModel loopModel gaugeSource gaugeObtains
        loopSource loopObtains handoffSource handoffObtains :=
  ⟨selectedGauge, selectedLoop, sameDescription, supported,
    gaugeExplanation, loopExplanation, handoff⟩

/-- The parent regulated-gauge source cannot be inferred from its output. -/
theorem source_sensitive_finite_gauge_loop_confinement_exposes_gauge_derivation
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (gaugeContext :
      FiniteRegulatorGaugeInvarianceContext
        Description Regulator MathematicalState PhysicalState Quantity Value)
    {gaugeModel :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value}
    {loopModel :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension}
    {GaugeDerivation LoopDerivation HandoffDerivation : Type uDerivation}
    {gaugeSource : GaugeDerivation}
    {gaugeObtains : GaugeDerivation -> Prop}
    {loopSource : LoopDerivation}
    {loopObtains : LoopDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveFiniteGaugeSupportedLoopAreaConfinementAt
        gaugeContext gaugeModel loopModel gaugeSource gaugeObtains
          loopSource loopObtains handoffSource handoffObtains) :
    gaugeObtains gaugeSource :=
  gaugeContext
    |>.source_structural_finite_regulator_gauge_invariance_explanation_exposes_derivation
      composition.2.2.2.2.1

/-- The confinement source is independent of regulated gauge invariance. -/
theorem source_sensitive_finite_gauge_loop_confinement_exposes_loop_derivation
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (gaugeContext :
      FiniteRegulatorGaugeInvarianceContext
        Description Regulator MathematicalState PhysicalState Quantity Value)
    {gaugeModel :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value}
    {loopModel :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension}
    {GaugeDerivation LoopDerivation HandoffDerivation : Type uDerivation}
    {gaugeSource : GaugeDerivation}
    {gaugeObtains : GaugeDerivation -> Prop}
    {loopSource : LoopDerivation}
    {loopObtains : LoopDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveFiniteGaugeSupportedLoopAreaConfinementAt
        gaugeContext gaugeModel loopModel gaugeSource gaugeObtains
          loopSource loopObtains handoffSource handoffObtains) :
    loopObtains loopSource :=
  context.source_structural_loop_area_confinement_explanation_exposes_derivation
    composition.2.2.2.2.2.1

/-- Matching sourced child conclusions never manufactures their joining proof. -/
theorem source_sensitive_finite_gauge_loop_confinement_exposes_handoff_derivation
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (gaugeContext :
      FiniteRegulatorGaugeInvarianceContext
        Description Regulator MathematicalState PhysicalState Quantity Value)
    {gaugeModel :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value}
    {loopModel :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension}
    {GaugeDerivation LoopDerivation HandoffDerivation : Type uDerivation}
    {gaugeSource : GaugeDerivation}
    {gaugeObtains : GaugeDerivation -> Prop}
    {loopSource : LoopDerivation}
    {loopObtains : LoopDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveFiniteGaugeSupportedLoopAreaConfinementAt
        gaugeContext gaugeModel loopModel gaugeSource gaugeObtains
          loopSource loopObtains handoffSource handoffObtains) :
    handoffObtains handoffSource :=
  composition.2.2.2.2.2.2

/-- Source sensitivity strengthens the actual regulated confinement result. -/
theorem
    source_sensitive_finite_gauge_loop_confinement_entails_nonvacuous_composition
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (gaugeContext :
      FiniteRegulatorGaugeInvarianceContext
        Description Regulator MathematicalState PhysicalState Quantity Value)
    {gaugeModel :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value}
    {loopModel :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension}
    {GaugeDerivation LoopDerivation HandoffDerivation : Type uDerivation}
    {gaugeSource : GaugeDerivation}
    {gaugeObtains : GaugeDerivation -> Prop}
    {loopSource : LoopDerivation}
    {loopObtains : LoopDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveFiniteGaugeSupportedLoopAreaConfinementAt
        gaugeContext gaugeModel loopModel gaugeSource gaugeObtains
          loopSource loopObtains handoffSource handoffObtains) :
    context.NonvacuousFiniteGaugeSupportedLoopAreaConfinementAt
      gaugeContext gaugeModel.description gaugeModel.regulator
        gaugeModel.action gaugeModel.observable loopModel.regime
          loopModel.loop loopModel.surface loopModel.sources loopModel.tension :=
  composition.2.2.2.1

/--
The source-sensitive result preserves exact finite-spacing gauge invariance,
the selected loop-area law, its rising static potential, and finite-regime
source confinement without asserting a continuum limit or all-coupling law.
-/
theorem
    source_sensitive_finite_gauge_loop_confinement_retains_invariance_area_law_and_static_sources
    {Regulator : Type uRegulator}
    {MathematicalState : Type uMathematicalState}
    {PhysicalState : Type uPhysicalState}
    {Quantity : Type uQuantity}
    {Value : Type uValue}
    (gaugeContext :
      FiniteRegulatorGaugeInvarianceContext
        Description Regulator MathematicalState PhysicalState Quantity Value)
    {gaugeModel :
      FiniteRegulatorGaugeCalculationModel
        Description Regulator MathematicalState PhysicalState Quantity Value}
    {loopModel :
      LoopAreaConfinementCalculationModel
        Description Regime Loop Surface SourceConfiguration StringTension}
    {GaugeDerivation LoopDerivation HandoffDerivation : Type uDerivation}
    {gaugeSource : GaugeDerivation}
    {gaugeObtains : GaugeDerivation -> Prop}
    {loopSource : LoopDerivation}
    {loopObtains : LoopDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveFiniteGaugeSupportedLoopAreaConfinementAt
        gaugeContext gaugeModel loopModel gaugeSource gaugeObtains
          loopSource loopObtains handoffSource handoffObtains) :
    gaugeModel.representation.InvariantQuantity gaugeModel.action ∧
      gaugeModel.representation.InvariantQuantity gaugeModel.observable ∧
        gaugeModel.gaugeFixingUnnecessaryAt gaugeModel.description ∧
          loopModel.loopExpectationHasAreaLaw
              loopModel.description loopModel.regime loopModel.loop
                loopModel.surface loopModel.tension ∧
            loopModel.linearlyRisingStaticPotential
                loopModel.description loopModel.regime loopModel.sources
                  loopModel.tension ∧
              loopModel.staticSourcesConfined
                loopModel.description loopModel.regime loopModel.sources := by
  rcases composition with
    ⟨selectedGauge, selectedLoop, sameDescription,
      supported, _gaugeSource, _loopSource, _handoff⟩
  cases selectedGauge
  cases selectedLoop
  rcases supported.1 with
    ⟨_description, _regulator, _action, _observable,
      _compact, actionInvariant, observableInvariant, gaugeFixingFree⟩
  rcases supported.2.2.2.2 with
    ⟨_valid, _large, _spans, _positive,
      areaLaw, linearPotential, confined⟩
  refine ⟨actionInvariant, observableInvariant, gaugeFixingFree, ?_, ?_, ?_⟩
  · simpa [sameDescription] using areaLaw
  · simpa [sameDescription] using linearPotential
  · simpa [sameDescription] using confined

theorem established_route_exposes_complete_setup
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (established :
      context.EstablishedLoopAreaConfinementAt
        description regime loop surface sources tension) :
    context.LoopAreaSetupAt
      description regime loop surface sources tension :=
  established.1.2

theorem established_confinement_exposes_selected_loop_area_setup
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (established :
      context.EstablishedLoopAreaConfinementAt
        description regime loop surface sources tension) :
    context.SelectedLoopAreaConfinementSetupAt
      (loopAreaConfinementCalculationModelAt
        context description regime loop surface sources tension) :=
  established.1

theorem established_route_exposes_area_law_calculation
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (established :
      context.EstablishedLoopAreaConfinementAt
        description regime loop surface sources tension) :
    context.AreaLawCalculationAt
      description regime loop surface sources tension := by
  intro _setup
  exact established.2.1

theorem established_route_exposes_linear_potential_interpretation
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (established :
      context.EstablishedLoopAreaConfinementAt
        description regime loop surface sources tension) :
    context.LinearPotentialInterpretationBridgeAt
      description regime loop surface sources tension := by
  intro _setup _areaLaw
  exact established.2.2.1

theorem established_route_exposes_confinement_interpretation
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (established :
      context.EstablishedLoopAreaConfinementAt
        description regime loop surface sources tension) :
    context.ConfinementInterpretationBridgeAt
      description regime loop surface sources tension := by
  intro _setup _areaLaw _linearPotential
  exact established.2.2.2

theorem established_route_exposes_area_law_and_linear_potential
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (established :
      context.EstablishedLoopAreaConfinementAt
        description regime loop surface sources tension) :
    context.loopExpectationHasAreaLaw
        description regime loop surface tension ∧
      context.linearlyRisingStaticPotential
        description regime sources tension :=
  ⟨established.2.1, established.2.2.1⟩

theorem established_route_is_regime_scoped_confinement
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (established :
      context.EstablishedLoopAreaConfinementAt
        description regime loop surface sources tension) :
    context.validity.validAt description regime ∧
      context.staticSourcesConfined description regime sources :=
  ⟨established.1.2.1, established.2.2.2⟩

theorem established_route_exposes_complete_route
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (established :
      context.EstablishedLoopAreaConfinementAt
        description regime loop surface sources tension) :
    context.LoopAreaConfinementRouteApplicableAt
      description regime loop surface sources tension :=
  ⟨established.1.1, established.1.2,
    context.established_route_exposes_area_law_calculation established,
    context.established_route_exposes_linear_potential_interpretation
      established,
    context.established_route_exposes_confinement_interpretation established⟩

/-- An established confinement result reconstructs its structural route. -/
theorem established_confinement_realizes_structural_explanation
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (established :
      context.EstablishedLoopAreaConfinementAt
        description regime loop surface sources tension) :
    context.DirectStructuralLoopAreaConfinementExplanationAt
      (loopAreaConfinementCalculationModelAt
        context description regime loop surface sources tension) :=
  context.applicable_route_realizes_structural_loop_area_confinement_explanation
    (context.established_route_exposes_complete_route established)

theorem established_confinement_realizes_every_finite_regime_claim
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (established :
      context.EstablishedLoopAreaConfinementAt
        description regime loop surface sources tension) :
    ∀ claim,
      context.LoopAreaConfinementClaimHoldsAt
        (loopAreaConfinementCalculationModelAt
          context description regime loop surface sources tension)
        claim := by
  intro claim
  cases claim with
  | selectedLoopAreaConfinementData => exact established.1.1
  | selectedLoopAreaConfinementSetup => exact established.1
  | loopAreaSetup => exact established.1.2
  | areaLawCalculation =>
      exact context.established_route_exposes_area_law_calculation established
  | linearPotentialInterpretationBridge =>
      exact
        context.established_route_exposes_linear_potential_interpretation
          established
  | confinementInterpretationBridge =>
      exact
        context.established_route_exposes_confinement_interpretation established
  | loopAreaConfinementRouteApplicable =>
      exact context.established_route_exposes_complete_route established
  | areaLaw => exact established.2.1
  | linearStaticPotential => exact established.2.2.1
  | staticSourceConfinement => exact established.2.2.2
  | establishedLoopAreaConfinement => exact established

/--
Ground an exact selected loop-area setup through explicit paper-local theory
use, world representation, and conditional claim transfer. No area-law
calculation, potential bridge, confinement bridge, or output premise is used.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LoopAreaConfinementInterpretation
        Theory World Description Regime Loop Surface
          SourceConfiguration StringTension)
    {theory : Theory}
    {world : World}
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (selectedSetup :
      context.SelectedLoopAreaConfinementSetupAt
        (loopAreaConfinementCalculationModelAt
          context description regime loop surface sources tension))
    (theoryUse :
      interpretation.theoryUsesLoopAreaModel theory
        (loopAreaConfinementCalculationModelAt
          context description regime loop surface sources tension))
    (worldRepresentation :
      interpretation.loopAreaModelRepresentsWorld
        (loopAreaConfinementCalculationModelAt
          context description regime loop surface sources tension)
        world)
    (theoryTransfer :
      ∀ claim,
        context.LoopAreaConfinementClaimHoldsAt
            (loopAreaConfinementCalculationModelAt
              context description regime loop surface sources tension)
            claim →
          interpretation.theoryClaim theory
            (loopAreaConfinementCalculationModelAt
              context description regime loop surface sources tension)
            claim)
    (worldTransfer :
      ∀ claim,
        context.LoopAreaConfinementClaimHoldsAt
            (loopAreaConfinementCalculationModelAt
              context description regime loop surface sources tension)
            claim →
          interpretation.physicalClaim world
            (loopAreaConfinementCalculationModelAt
              context description regime loop surface sources tension)
            claim) :
    context.TheoryModelGroundingAt
      interpretation theory world description regime loop surface sources
        tension := by
  let calculation :=
    loopAreaConfinementCalculationModelAt
      context description regime loop surface sources tension
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        calculation (loopAreaConfinementTheoryAt theory calculation) () ∧
      semantics.ModelConclusionsAreWorldSound
        calculation (loopAreaConfinementWorldAt world calculation) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim conclusion
      exact ⟨theoryUse, theoryTransfer claim conclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim conclusion
      exact ⟨worldRepresentation, worldTransfer claim conclusion.2⟩

theorem theory_model_grounding_exposes_selected_loop_area_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LoopAreaConfinementInterpretation
        Theory World Description Regime Loop Surface
          SourceConfiguration StringTension)
    {theory : Theory}
    {world : World}
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world description regime loop surface
          sources tension) :
    context.SelectedLoopAreaConfinementSetupAt
      (loopAreaConfinementCalculationModelAt
        context description regime loop surface sources tension) :=
  grounding.1.1.2.1

theorem established_confinement_and_grounding_establish_theory_model_grounded_confinement
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LoopAreaConfinementInterpretation
        Theory World Description Regime Loop Surface
          SourceConfiguration StringTension)
    {theory : Theory}
    {world : World}
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (established :
      context.EstablishedLoopAreaConfinementAt
        description regime loop surface sources tension)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world description regime loop surface
          sources tension) :
    context.TheoryModelGroundedLoopAreaConfinementAt
      interpretation theory world description regime loop surface
        sources tension :=
  ⟨established, grounding⟩

theorem grounded_confinement_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LoopAreaConfinementInterpretation
        Theory World Description Regime Loop Surface
          SourceConfiguration StringTension}
    {theory : Theory}
    {world : World}
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (grounded :
      context.TheoryModelGroundedLoopAreaConfinementAt
        interpretation theory world description regime loop surface
          sources tension) :
    context.LoopAreaConfinementRouteApplicableAt
      description regime loop surface sources tension :=
  context.established_route_exposes_complete_route grounded.1

theorem grounded_confinement_exposes_selected_loop_area_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LoopAreaConfinementInterpretation
        Theory World Description Regime Loop Surface
          SourceConfiguration StringTension}
    {theory : Theory}
    {world : World}
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (grounded :
      context.TheoryModelGroundedLoopAreaConfinementAt
        interpretation theory world description regime loop surface
          sources tension) :
    context.SelectedLoopAreaConfinementSetupAt
      (loopAreaConfinementCalculationModelAt
        context description regime loop surface sources tension) :=
  context.theory_model_grounding_exposes_selected_loop_area_setup
    interpretation grounded.2

theorem grounded_confinement_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LoopAreaConfinementInterpretation
        Theory World Description Regime Loop Surface
          SourceConfiguration StringTension}
    {theory : Theory}
    {world : World}
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (grounded :
      context.TheoryModelGroundedLoopAreaConfinementAt
        interpretation theory world description regime loop surface
          sources tension) :
    context.TheoryModelGroundingAt
      interpretation theory world description regime loop surface
        sources tension :=
  grounded.2

theorem grounded_confinement_transfers_all_finite_regime_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LoopAreaConfinementInterpretation
        Theory World Description Regime Loop Surface
          SourceConfiguration StringTension}
    {theory : Theory}
    {world : World}
    {description : Description}
    {regime : Regime}
    {loop : Loop}
    {surface : Surface}
    {sources : SourceConfiguration}
    {tension : StringTension}
    (grounded :
      context.TheoryModelGroundedLoopAreaConfinementAt
        interpretation theory world description regime loop surface
          sources tension) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
          |>.theoryEntails
            (loopAreaConfinementTheoryAt
              theory (loopAreaConfinementCalculationModelAt
                context description regime loop surface sources tension))
            claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (loopAreaConfinementWorldAt
              world (loopAreaConfinementCalculationModelAt
                context description regime loop surface sources tension))
            claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails
          (loopAreaConfinementCalculationModelAt
            context description regime loop surface sources tension)
          claim () := by
    exact
      ⟨grounded.1.1.1,
        context.established_confinement_realizes_every_finite_regime_claim
          grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        (loopAreaConfinementCalculationModelAt
          context description regime loop surface sources tension)
        (loopAreaConfinementTheoryAt
          theory (loopAreaConfinementCalculationModelAt
            context description regime loop surface sources tension))
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        (loopAreaConfinementCalculationModelAt
          context description regime loop surface sources tension)
        (loopAreaConfinementWorldAt
          world (loopAreaConfinementCalculationModelAt
            context description regime loop surface sources tension))
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

def gaugeEstablishedButLoopRegimeRejected :
    LoopAreaConfinementContext Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedRegime := ()
  selectedLoop := ()
  selectedSurface := ()
  selectedSources := ()
  selectedTension := ()
  validity := { validAt := fun _ _ => False }
  largeStaticSourceLoop := fun _ _ => True
  surfaceSpansLoop := fun _ _ => True
  positiveStringTension := fun _ => True
  loopExpectationHasAreaLaw := fun _ _ _ _ _ => False
  linearlyRisingStaticPotential := fun _ _ _ _ => False
  staticSourcesConfined := fun _ _ _ => False

theorem established_finite_gauge_without_admissibility_does_not_supply_loop_regime :
    let gaugeContext :=
      FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits
    gaugeContext.EstablishedFiniteRegulatorGaugeInvarianceAt
        () () true false ∧
      ¬(gaugeEstablishedButLoopRegimeRejected
        |>.FiniteGaugeConstructionAdmissibleForLoopRegimeAt
          gaugeContext () () true false ()) ∧
        ¬gaugeEstablishedButLoopRegimeRejected.validity.validAt () () ∧
          ¬gaugeEstablishedButLoopRegimeRejected.LoopAreaSetupAt
            () () () () () () := by
  dsimp only
  have established :
      FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits
        |>.EstablishedFiniteRegulatorGaugeInvarianceAt
          () () true false :=
    (FiniteRegulatorGaugeInvarianceContext.Countermodels.finite_regulator_invariance_without_orbit_completeness_does_not_make_values_physical).1
  refine ⟨established, ?_, id, ?_⟩
  · intro admissibility
    exact admissibility
      (FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits
        |>.established_route_exposes_complete_setup established)
      established.2.1
      established.2.2.1 established.2.2.2
  · intro setup
    exact setup.1

def completeFiniteGaugeSupportedLoopAreaRoute :
    LoopAreaConfinementContext Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedRegime := ()
  selectedLoop := ()
  selectedSurface := ()
  selectedSources := ()
  selectedTension := ()
  validity := { validAt := fun _ _ => True }
  largeStaticSourceLoop := fun _ _ => True
  surfaceSpansLoop := fun _ _ => True
  positiveStringTension := fun _ => True
  loopExpectationHasAreaLaw := fun _ _ _ _ _ => True
  linearlyRisingStaticPotential := fun _ _ _ _ => True
  staticSourcesConfined := fun _ _ _ => True

def completeFiniteGaugeSupportedLoopAreaModel :=
  completeFiniteGaugeSupportedLoopAreaRoute.selectedCalculation

def completeFiniteGaugeRoute :
    FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits
      |>.EstablishedFiniteRegulatorGaugeInvarianceAt
        () () true false :=
  (FiniteRegulatorGaugeInvarianceContext.Countermodels.finite_regulator_invariance_without_orbit_completeness_does_not_make_values_physical).1

def completeFiniteGaugeAdmissibleForCompleteLoopArea :
    completeFiniteGaugeSupportedLoopAreaRoute
      |>.FiniteGaugeConstructionAdmissibleForLoopRegimeAt
        FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits
        () () true false () := by
  intro _setup _actionInvariant _observableInvariant _gaugeFixingFree
  trivial

theorem
    complete_finite_gauge_and_loop_route_realizes_nonvacuous_finite_gauge_supported_confinement :
    completeFiniteGaugeSupportedLoopAreaRoute
      |>.NonvacuousFiniteGaugeSupportedLoopAreaConfinementAt
        FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits
        () () true false () () () () () := by
  apply
    completeFiniteGaugeSupportedLoopAreaRoute
      |>.compatible_finite_gauge_and_loop_calculations_exhibit_nonvacuous_finite_gauge_supported_confinement
        FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits
  · rfl
  · exact completeFiniteGaugeRoute
  · exact completeFiniteGaugeAdmissibleForCompleteLoopArea
  · trivial
  · trivial
  · trivial
  · intro _setup
    trivial
  · intro _setup _areaLaw
    trivial
  · intro _setup _areaLaw _linearPotential
    trivial

inductive TestDescription where
  | regulated
deriving DecidableEq

inductive TestRegime where
  | finiteCutoff
  | continuum
deriving DecidableEq

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selectedSources
deriving DecidableEq

def setupWithoutAreaLaw :
    LoopAreaConfinementContext
      TestDescription TestRegime Unit Unit Unit Unit where
  selectedDescription := .regulated
  selectedRegime := .finiteCutoff
  selectedLoop := ()
  selectedSurface := ()
  selectedSources := ()
  selectedTension := ()
  validity := { validAt := fun _ _ => True }
  largeStaticSourceLoop := fun _ _ => True
  surfaceSpansLoop := fun _ _ => True
  positiveStringTension := fun _ => True
  loopExpectationHasAreaLaw := fun _ _ _ _ _ => False
  linearlyRisingStaticPotential := fun _ _ _ _ => False
  staticSourcesConfined := fun _ _ _ => False

theorem loop_area_setup_does_not_perform_area_law_calculation :
    setupWithoutAreaLaw.LoopAreaSetupAt
        .regulated .finiteCutoff () () () () ∧
      ¬setupWithoutAreaLaw.AreaLawCalculationAt
        .regulated .finiteCutoff () () () () := by
  constructor
  · exact ⟨trivial, trivial, trivial, trivial⟩
  · intro calculation
    exact calculation ⟨trivial, trivial, trivial, trivial⟩

def areaLawWithoutLinearPotential :
    LoopAreaConfinementContext
      TestDescription TestRegime Unit Unit Unit Unit where
  selectedDescription := .regulated
  selectedRegime := .finiteCutoff
  selectedLoop := ()
  selectedSurface := ()
  selectedSources := ()
  selectedTension := ()
  validity := { validAt := fun _ _ => True }
  largeStaticSourceLoop := fun _ _ => True
  surfaceSpansLoop := fun _ _ => True
  positiveStringTension := fun _ => True
  loopExpectationHasAreaLaw := fun _ _ _ _ _ => True
  linearlyRisingStaticPotential := fun _ _ _ _ => False
  staticSourcesConfined := fun _ _ _ => False

theorem area_law_does_not_identify_linear_static_potential :
    areaLawWithoutLinearPotential.loopExpectationHasAreaLaw
        .regulated .finiteCutoff () () () ∧
      ¬areaLawWithoutLinearPotential.LinearPotentialInterpretationBridgeAt
        .regulated .finiteCutoff () () () () := by
  constructor
  · trivial
  · intro bridge
    exact bridge ⟨trivial, trivial, trivial, trivial⟩ trivial

def linearPotentialWithoutConfinement :
    LoopAreaConfinementContext
      TestDescription TestRegime Unit Unit Unit Unit where
  selectedDescription := .regulated
  selectedRegime := .finiteCutoff
  selectedLoop := ()
  selectedSurface := ()
  selectedSources := ()
  selectedTension := ()
  validity := { validAt := fun _ _ => True }
  largeStaticSourceLoop := fun _ _ => True
  surfaceSpansLoop := fun _ _ => True
  positiveStringTension := fun _ => True
  loopExpectationHasAreaLaw := fun _ _ _ _ _ => True
  linearlyRisingStaticPotential := fun _ _ _ _ => True
  staticSourcesConfined := fun _ _ _ => False

theorem linear_potential_label_does_not_supply_confinement_bridge :
    linearPotentialWithoutConfinement.linearlyRisingStaticPotential
        .regulated .finiteCutoff () () ∧
      ¬linearPotentialWithoutConfinement.ConfinementInterpretationBridgeAt
        .regulated .finiteCutoff () () () () := by
  constructor
  · trivial
  · intro bridge
    exact bridge ⟨trivial, trivial, trivial, trivial⟩ trivial trivial

def finiteCutoffOnly :
    LoopAreaConfinementContext
      TestDescription TestRegime Unit Unit Unit Unit where
  selectedDescription := .regulated
  selectedRegime := .finiteCutoff
  selectedLoop := ()
  selectedSurface := ()
  selectedSources := ()
  selectedTension := ()
  validity :=
    { validAt :=
        fun _ regime => regime = .finiteCutoff }
  largeStaticSourceLoop := fun _ _ => True
  surfaceSpansLoop := fun _ _ => True
  positiveStringTension := fun _ => True
  loopExpectationHasAreaLaw :=
    fun _ regime _ _ _ => regime = .finiteCutoff
  linearlyRisingStaticPotential :=
    fun _ regime _ _ => regime = .finiteCutoff
  staticSourcesConfined :=
    fun _ regime _ => regime = .finiteCutoff

theorem confinement_in_one_regime_does_not_transfer_to_another :
    finiteCutoffOnly.staticSourcesConfined
        .regulated .finiteCutoff () ∧
      ¬finiteCutoffOnly.staticSourcesConfined
        .regulated .continuum () := by
  constructor
  · rfl
  · intro impossible
    cases impossible

def vacuousCalculationAndBridgesWithoutSetup :
    LoopAreaConfinementContext
      TestDescription TestRegime Unit Unit Unit Unit where
  selectedDescription := .regulated
  selectedRegime := .finiteCutoff
  selectedLoop := ()
  selectedSurface := ()
  selectedSources := ()
  selectedTension := ()
  validity := { validAt := fun _ _ => False }
  largeStaticSourceLoop := fun _ _ => True
  surfaceSpansLoop := fun _ _ => True
  positiveStringTension := fun _ => True
  loopExpectationHasAreaLaw := fun _ _ _ _ _ => False
  linearlyRisingStaticPotential := fun _ _ _ _ => False
  staticSourcesConfined := fun _ _ _ => False

theorem implication_valued_calculation_and_bridges_without_setup_are_not_applicable :
    vacuousCalculationAndBridgesWithoutSetup.AreaLawCalculationAt
        .regulated .finiteCutoff () () () () ∧
      vacuousCalculationAndBridgesWithoutSetup.LinearPotentialInterpretationBridgeAt
          .regulated .finiteCutoff () () () () ∧
        vacuousCalculationAndBridgesWithoutSetup.ConfinementInterpretationBridgeAt
            .regulated .finiteCutoff () () () () ∧
          ¬vacuousCalculationAndBridgesWithoutSetup.LoopAreaSetupAt
              .regulated .finiteCutoff () () () () ∧
            ¬vacuousCalculationAndBridgesWithoutSetup.LoopAreaConfinementRouteApplicableAt
                .regulated .finiteCutoff () () () () ∧
              ¬vacuousCalculationAndBridgesWithoutSetup.EstablishedLoopAreaConfinementAt
                  .regulated .finiteCutoff () () () () := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact setup.1
  · intro applicable
    exact applicable.2.1.1
  · intro established
    exact established.1.2.1

theorem implication_valued_calculation_and_bridges_without_setup_are_not_directly_nonvacuous :
    vacuousCalculationAndBridgesWithoutSetup.AreaLawCalculationAt
        .regulated .finiteCutoff () () () () ∧
      vacuousCalculationAndBridgesWithoutSetup.LinearPotentialInterpretationBridgeAt
          .regulated .finiteCutoff () () () () ∧
        vacuousCalculationAndBridgesWithoutSetup.ConfinementInterpretationBridgeAt
            .regulated .finiteCutoff () () () () ∧
          ¬((loopAreaConfinementCalculationModelAt
              vacuousCalculationAndBridgesWithoutSetup
                .regulated .finiteCutoff () () () ())
              |>.NonvacuousLoopAreaConfinementAt) := by
  have implicationWitness :=
    implication_valued_calculation_and_bridges_without_setup_are_not_applicable
  refine
    ⟨implicationWitness.1, implicationWitness.2.1,
      implicationWitness.2.2.1, ?_⟩
  intro direct
  exact direct.1

/-!
The direct witness below is deliberately tiny. Its six Bool indices select one
regulated loop, spanning surface, source configuration, and positive tension.
Every route-used relation is true exactly at that selected datum, so changing
any one retained field breaks the realized confinement route itself rather
than merely breaking record equality.
-/

def directLoopAreaRouteContext :
    LoopAreaConfinementContext Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedRegime := false
  selectedLoop := false
  selectedSurface := false
  selectedSources := false
  selectedTension := false
  validity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  largeStaticSourceLoop := fun sources loop =>
    sources = false ∧ loop = false
  surfaceSpansLoop := fun surface loop =>
    surface = false ∧ loop = false
  positiveStringTension := fun tension => tension = false
  loopExpectationHasAreaLaw :=
    fun description regime loop surface tension =>
      description = false ∧ regime = false ∧ loop = false ∧
        surface = false ∧ tension = false
  linearlyRisingStaticPotential :=
    fun description regime sources tension =>
      description = false ∧ regime = false ∧ sources = false ∧
        tension = false
  staticSourcesConfined :=
    fun description regime sources =>
      description = false ∧ regime = false ∧ sources = false

def directLoopAreaRouteModel :=
  directLoopAreaRouteContext.selectedCalculation

theorem direct_loop_area_route_model_realizes_nonvacuous_confinement :
    directLoopAreaRouteModel.NonvacuousLoopAreaConfinementAt := by
  simp [LoopAreaConfinementCalculationModel.NonvacuousLoopAreaConfinementAt,
    directLoopAreaRouteModel, directLoopAreaRouteContext,
    LoopAreaConfinementContext.selectedCalculation,
    loopAreaConfinementCalculationModelAt]

/--
Generic loop-area confinement does not retroactively manufacture a
nonvacuous finite-regulator gauge construction.
-/
theorem
    nonvacuous_loop_area_confinement_without_nonvacuous_finite_gauge_is_not_finite_gauge_supported :
    completeFiniteGaugeSupportedLoopAreaModel.NonvacuousLoopAreaConfinementAt ∧
      ¬(completeFiniteGaugeSupportedLoopAreaRoute
        |>.NonvacuousFiniteGaugeSupportedLoopAreaConfinementAt
          FiniteRegulatorGaugeInvarianceContext.Countermodels.vacuousCalculationAndBridgeWithoutSetup
          () () () () () () () () ()) := by
  constructor
  · simp [LoopAreaConfinementCalculationModel.NonvacuousLoopAreaConfinementAt,
      completeFiniteGaugeSupportedLoopAreaModel,
      completeFiniteGaugeSupportedLoopAreaRoute,
      LoopAreaConfinementContext.selectedCalculation,
      loopAreaConfinementCalculationModelAt]
  · intro composite
    exact
      (FiniteRegulatorGaugeInvarianceContext.Countermodels.implication_valued_calculation_and_bridge_without_setup_are_not_directly_nonvacuous).2.2
        composite.1

inductive DirectLoopAreaIndex where
  | description
  | regime
  | loop
  | surface
  | sources
  | tension
deriving DecidableEq, Repr

def modelWithChangedDirectLoopAreaIndex
    (index : DirectLoopAreaIndex) :
    LoopAreaConfinementCalculationModel Bool Bool Bool Bool Bool Bool :=
  match index with
  | .description => { directLoopAreaRouteModel with description := true }
  | .regime => { directLoopAreaRouteModel with regime := true }
  | .loop => { directLoopAreaRouteModel with loop := true }
  | .surface => { directLoopAreaRouteModel with surface := true }
  | .sources => { directLoopAreaRouteModel with sources := true }
  | .tension => { directLoopAreaRouteModel with tension := true }

inductive DirectLoopAreaRelation where
  | validity
  | largeStaticSourceLoop
  | surfaceSpansLoop
  | positiveStringTension
  | areaLaw
  | linearPotential
  | confinement
deriving DecidableEq, Repr

def modelWithChangedDirectLoopAreaRelation
    (relation : DirectLoopAreaRelation) :
    LoopAreaConfinementCalculationModel Bool Bool Bool Bool Bool Bool :=
  match relation with
  | .validity =>
      { directLoopAreaRouteModel with
          validity := { validAt := fun _ _ => False } }
  | .largeStaticSourceLoop =>
      { directLoopAreaRouteModel with
          largeStaticSourceLoop := fun _ _ => False }
  | .surfaceSpansLoop =>
      { directLoopAreaRouteModel with
          surfaceSpansLoop := fun _ _ => False }
  | .positiveStringTension =>
      { directLoopAreaRouteModel with
          positiveStringTension := fun _ => False }
  | .areaLaw =>
      { directLoopAreaRouteModel with
          loopExpectationHasAreaLaw := fun _ _ _ _ _ => False }
  | .linearPotential =>
      { directLoopAreaRouteModel with
          linearlyRisingStaticPotential := fun _ _ _ _ => False }
  | .confinement =>
      { directLoopAreaRouteModel with
          staticSourcesConfined := fun _ _ _ => False }

theorem all_six_loop_area_indices_change_direct_route_semantics :
    directLoopAreaRouteModel.NonvacuousLoopAreaConfinementAt ∧
      ∀ index,
        ¬(modelWithChangedDirectLoopAreaIndex index
          |>.NonvacuousLoopAreaConfinementAt) := by
  constructor
  · exact direct_loop_area_route_model_realizes_nonvacuous_confinement
  · intro index
    cases index <;>
      simp [modelWithChangedDirectLoopAreaIndex,
        LoopAreaConfinementCalculationModel.NonvacuousLoopAreaConfinementAt,
        directLoopAreaRouteModel, directLoopAreaRouteContext,
        LoopAreaConfinementContext.selectedCalculation,
        loopAreaConfinementCalculationModelAt]

theorem all_seven_loop_area_relations_change_direct_route_semantics :
    directLoopAreaRouteModel.NonvacuousLoopAreaConfinementAt ∧
      ∀ relation,
        ¬(modelWithChangedDirectLoopAreaRelation relation
          |>.NonvacuousLoopAreaConfinementAt) := by
  constructor
  · exact direct_loop_area_route_model_realizes_nonvacuous_confinement
  · intro relation
    cases relation <;>
      simp [modelWithChangedDirectLoopAreaRelation,
        LoopAreaConfinementCalculationModel.NonvacuousLoopAreaConfinementAt,
        directLoopAreaRouteModel, directLoopAreaRouteContext,
        LoopAreaConfinementContext.selectedCalculation,
        loopAreaConfinementCalculationModelAt]

def theoryRejectsConfinementInterpretation :
    LoopAreaConfinementInterpretation
      TestTheory TestWorld TestDescription TestRegime
        Unit Unit Unit Unit where
  theoryUsesLoopAreaModel := fun _ _ => True
  loopAreaModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .staticSourceConfinement => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_technical_route_does_not_supply_theory_model_grounding :
    finiteCutoffOnly.EstablishedLoopAreaConfinementAt
        .regulated .finiteCutoff () () () () ∧
      ¬finiteCutoffOnly.TheoryModelGroundingAt
        theoryRejectsConfinementInterpretation
        .selected .selectedSources .regulated .finiteCutoff
          () () () () := by
  have established :
      finiteCutoffOnly.EstablishedLoopAreaConfinementAt
        .regulated .finiteCutoff () () () () := by
    exact ⟨⟨rfl, rfl, trivial, trivial, trivial⟩, rfl, rfl, rfl⟩
  refine ⟨established, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      LoopAreaConfinementClaim.staticSourceConfinement
      ⟨established.1.1, established.2.2.2⟩
  exact transferred.2

def physicalConfinementInterpretation :
    LoopAreaConfinementInterpretation
      TestTheory TestWorld TestDescription TestRegime
        Unit Unit Unit Unit where
  theoryUsesLoopAreaModel := fun _ _ => True
  loopAreaModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ claim =>
    match claim with
    | .staticSourceConfinement => True
    | _ => False

def allLoopAreaClaimsDeclaredTrue :
    LoopAreaConfinementInterpretation
      TestTheory TestWorld TestDescription TestRegime
        Unit Unit Unit Unit where
  theoryUsesLoopAreaModel := fun _ _ => True
  loopAreaModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedLoopAreaGroundingWithoutRoute :
    setupWithoutAreaLaw.TheoryModelGroundingAt
      allLoopAreaClaimsDeclaredTrue
      .selected .selectedSources .regulated .finiteCutoff () () () () := by
  apply
    setupWithoutAreaLaw
      |>.theory_model_inputs_establish_grounding
        allLoopAreaClaimsDeclaredTrue
  · exact ⟨rfl, trivial, trivial, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim _conclusion
    trivial
  · intro _claim _conclusion
    trivial

theorem theory_model_grounding_does_not_supply_loop_area_route :
    setupWithoutAreaLaw.TheoryModelGroundingAt
        allLoopAreaClaimsDeclaredTrue
        .selected .selectedSources .regulated .finiteCutoff () () () () ∧
      ¬setupWithoutAreaLaw.LoopAreaConfinementRouteApplicableAt
        .regulated .finiteCutoff () () () () := by
  refine ⟨selectedLoopAreaGroundingWithoutRoute, ?_⟩
  intro applicable
  exact applicable.2.2.1 applicable.2.1

theorem selected_loop_area_setup_can_ground_without_area_law_output :
    setupWithoutAreaLaw.TheoryModelGroundingAt
        allLoopAreaClaimsDeclaredTrue
        .selected .selectedSources .regulated .finiteCutoff () () () () ∧
      setupWithoutAreaLaw.SelectedLoopAreaConfinementSetupAt
        (loopAreaConfinementCalculationModelAt
          setupWithoutAreaLaw .regulated .finiteCutoff () () () ()) ∧
        ¬setupWithoutAreaLaw.loopExpectationHasAreaLaw
            .regulated .finiteCutoff () () () ∧
          ¬setupWithoutAreaLaw.EstablishedLoopAreaConfinementAt
            .regulated .finiteCutoff () () () () := by
  refine
    ⟨selectedLoopAreaGroundingWithoutRoute,
      setupWithoutAreaLaw
        |>.theory_model_grounding_exposes_selected_loop_area_setup
          allLoopAreaClaimsDeclaredTrue selectedLoopAreaGroundingWithoutRoute,
      ?_, ?_⟩
  · intro impossible
    exact impossible
  · intro established
    exact established.2.1

def confinementOutputsWithoutLoopSetup :
    LoopAreaConfinementContext
      TestDescription TestRegime Unit Unit Unit Unit where
  selectedDescription := .regulated
  selectedRegime := .finiteCutoff
  selectedLoop := ()
  selectedSurface := ()
  selectedSources := ()
  selectedTension := ()
  validity := { validAt := fun _ _ => False }
  largeStaticSourceLoop := fun _ _ => True
  surfaceSpansLoop := fun _ _ => True
  positiveStringTension := fun _ => True
  loopExpectationHasAreaLaw := fun _ _ _ _ _ => True
  linearlyRisingStaticPotential := fun _ _ _ _ => True
  staticSourcesConfined := fun _ _ _ => True

theorem loop_area_outputs_without_selected_setup_cannot_ground :
    confinementOutputsWithoutLoopSetup.loopExpectationHasAreaLaw
        .regulated .finiteCutoff () () () ∧
      confinementOutputsWithoutLoopSetup.linearlyRisingStaticPotential
          .regulated .finiteCutoff () () ∧
        confinementOutputsWithoutLoopSetup.staticSourcesConfined
            .regulated .finiteCutoff () ∧
          ¬confinementOutputsWithoutLoopSetup.SelectedLoopAreaConfinementSetupAt
            (loopAreaConfinementCalculationModelAt
              confinementOutputsWithoutLoopSetup
                .regulated .finiteCutoff () () () ()) ∧
            ¬confinementOutputsWithoutLoopSetup.TheoryModelGroundingAt
              allLoopAreaClaimsDeclaredTrue
              .selected .selectedSources .regulated .finiteCutoff
                () () () () := by
  have noSetup :
      ¬confinementOutputsWithoutLoopSetup.SelectedLoopAreaConfinementSetupAt
        (loopAreaConfinementCalculationModelAt
          confinementOutputsWithoutLoopSetup
            .regulated .finiteCutoff () () () ()) := by
    intro selectedSetup
    exact selectedSetup.2.1
  refine ⟨trivial, trivial, trivial, noSetup, ?_⟩
  intro grounding
  exact noSetup
    (confinementOutputsWithoutLoopSetup
      |>.theory_model_grounding_exposes_selected_loop_area_setup
        allLoopAreaClaimsDeclaredTrue grounding)

/--
Area-law, rising-potential, and confinement outputs do not structurally
explain confinement when the selected finite-regime loop route is absent.
-/
theorem confinement_outputs_without_selected_loop_route_do_not_structurally_explain :
    confinementOutputsWithoutLoopSetup.loopExpectationHasAreaLaw
        .regulated .finiteCutoff () () () ∧
      confinementOutputsWithoutLoopSetup.linearlyRisingStaticPotential
          .regulated .finiteCutoff () () ∧
        confinementOutputsWithoutLoopSetup.staticSourcesConfined
            .regulated .finiteCutoff () ∧
          ¬(confinementOutputsWithoutLoopSetup
              |>.DirectStructuralLoopAreaConfinementExplanationAt
                (loopAreaConfinementCalculationModelAt
                  confinementOutputsWithoutLoopSetup
                    .regulated .finiteCutoff () () () ())) := by
  refine ⟨trivial, trivial, trivial, ?_⟩
  intro explanation
  obtain ⟨_constraint, satisfies, _necessitates⟩ := explanation
  have route := satisfies.2.2.2
  exact route.2.1.1

/--
The complete finite-regime loop-area endpoint, its reconstructed technical
route, and the ordinary structural explanation do not recover which
paper-local derivation produced the area law and confinement interpretation.
-/
theorem
    complete_loop_area_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    let calculation :=
      loopAreaConfinementCalculationModelAt
        finiteCutoffOnly .regulated .finiteCutoff () () () ()
    finiteCutoffOnly.EstablishedLoopAreaConfinementAt
        .regulated .finiteCutoff () () () () ∧
      finiteCutoffOnly.LoopAreaConfinementRouteApplicableAt
          .regulated .finiteCutoff () () () () ∧
        finiteCutoffOnly.DirectStructuralLoopAreaConfinementExplanationAt
            calculation ∧
          ((finiteCutoffOnly
            |>.toSourceStructuralExplanationContext
              calculation () (fun _ : Unit => False))
            |>.phenomenonObtains calculation
              calculation.selectedConfiningStaticPotentialPhenomenon
                .finiteCutoff) ∧
            ¬finiteCutoffOnly.SourceStructuralLoopAreaConfinementExplanationAt
              calculation () (fun _ : Unit => False) := by
  let calculation :=
    loopAreaConfinementCalculationModelAt
      finiteCutoffOnly .regulated .finiteCutoff () () () ()
  have established :
      finiteCutoffOnly.EstablishedLoopAreaConfinementAt
        .regulated .finiteCutoff () () () () := by
    exact ⟨⟨rfl, rfl, trivial, trivial, trivial⟩, rfl, rfl, rfl⟩
  have route :=
    finiteCutoffOnly.established_route_exposes_complete_route established
  have ordinary :=
    finiteCutoffOnly
      |>.applicable_route_realizes_structural_loop_area_confinement_explanation
        route
  have phenomenon :=
    structural_explanation_entails_explained_phenomenon
      (finiteCutoffOnly.toStructuralExplanationContext calculation)
      calculation calculation.selectedConfiningStaticPotentialPhenomenon
        .finiteCutoff ordinary
  refine ⟨established, route, ordinary, phenomenon, ?_⟩
  intro sourceExplanation
  rcases sourceExplanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.2.1

theorem physical_confinement_does_not_reconstruct_area_law_route :
    (setupWithoutAreaLaw.toTheoryModelContext
      physicalConfinementInterpretation
      |>.trueIn
        (loopAreaConfinementWorldAt
          TestWorld.selectedSources
            (loopAreaConfinementCalculationModelAt
              setupWithoutAreaLaw TestDescription.regulated
                TestRegime.finiteCutoff () () () ()))
        .staticSourceConfinement ()) ∧
      ¬setupWithoutAreaLaw.EstablishedLoopAreaConfinementAt
        .regulated .finiteCutoff () () () () := by
  constructor
  · exact ⟨trivial, trivial⟩
  · intro established
    exact established.2.1

theorem all_theory_and_world_confinement_claims_do_not_reconstruct_area_law_route :
    let semantic :=
      setupWithoutAreaLaw.toTheoryModelContext
        allLoopAreaClaimsDeclaredTrue
    let theory :=
      loopAreaConfinementTheoryAt
        TestTheory.selected
          (loopAreaConfinementCalculationModelAt
            setupWithoutAreaLaw TestDescription.regulated
              TestRegime.finiteCutoff () () () ())
    let world :=
      loopAreaConfinementWorldAt
        TestWorld.selectedSources
          (loopAreaConfinementCalculationModelAt
            setupWithoutAreaLaw TestDescription.regulated
              TestRegime.finiteCutoff () () () ())
    (∀ claim,
      semantic.theoryEntails theory claim () ∧
        semantic.trueIn world claim ()) ∧
      ¬setupWithoutAreaLaw.EstablishedLoopAreaConfinementAt
        .regulated .finiteCutoff () () () () := by
  dsimp
  constructor
  · intro claim
    cases claim <;>
      exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro established
    exact established.2.1

/-- A context whose six indices and seven relation families are distinguishable. -/
def selectedLoopAreaDataContext :
    LoopAreaConfinementContext Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedRegime := false
  selectedLoop := false
  selectedSurface := false
  selectedSources := false
  selectedTension := false
  validity := { validAt := fun description regime => description && regime }
  largeStaticSourceLoop := fun sources loop => sources && loop
  surfaceSpansLoop := fun surface loop => surface && loop
  positiveStringTension := fun tension => tension = true
  loopExpectationHasAreaLaw :=
    fun description regime loop surface tension =>
      description && regime && loop && surface && tension
  linearlyRisingStaticPotential :=
    fun description regime sources tension =>
      description && regime && sources && tension
  staticSourcesConfined :=
    fun description regime sources => description && regime && sources

def selectedLoopAreaCalculation :=
  selectedLoopAreaDataContext.selectedCalculation

def changedLoopAreaDescriptionCalculation :=
  { selectedLoopAreaCalculation with description := true }

def changedLoopAreaRegimeCalculation :=
  { selectedLoopAreaCalculation with regime := true }

def changedLoopAreaLoopCalculation :=
  { selectedLoopAreaCalculation with loop := true }

def changedLoopAreaSurfaceCalculation :=
  { selectedLoopAreaCalculation with surface := true }

def changedLoopAreaSourcesCalculation :=
  { selectedLoopAreaCalculation with sources := true }

def changedLoopAreaTensionCalculation :=
  { selectedLoopAreaCalculation with tension := true }

def changedLoopAreaValidityCalculation :=
  { selectedLoopAreaCalculation with
      validity := { validAt := fun _ _ => True } }

def changedLargeStaticSourceLoopCalculation :=
  { selectedLoopAreaCalculation with
      largeStaticSourceLoop := fun _ _ => True }

def changedSurfaceSpansLoopCalculation :=
  { selectedLoopAreaCalculation with surfaceSpansLoop := fun _ _ => True }

def changedPositiveStringTensionCalculation :=
  { selectedLoopAreaCalculation with positiveStringTension := fun _ => True }

def changedLoopExpectationAreaLawCalculation :=
  { selectedLoopAreaCalculation with
      loopExpectationHasAreaLaw := fun _ _ _ _ _ => True }

def changedLinearStaticPotentialCalculation :=
  { selectedLoopAreaCalculation with
      linearlyRisingStaticPotential := fun _ _ _ _ => True }

def changedStaticSourcesConfinedCalculation :=
  { selectedLoopAreaCalculation with
      staticSourcesConfined := fun _ _ _ => True }

theorem selected_loop_area_indices_and_relations_are_not_semantically_inert :
    selectedLoopAreaDataContext.SelectedLoopAreaConfinementDataAt
        selectedLoopAreaCalculation ∧
    (¬selectedLoopAreaDataContext.SelectedLoopAreaConfinementDataAt
        changedLoopAreaDescriptionCalculation ∧
      ¬selectedLoopAreaDataContext.SelectedLoopAreaConfinementDataAt
        changedLoopAreaRegimeCalculation ∧
      ¬selectedLoopAreaDataContext.SelectedLoopAreaConfinementDataAt
        changedLoopAreaLoopCalculation ∧
      ¬selectedLoopAreaDataContext.SelectedLoopAreaConfinementDataAt
        changedLoopAreaSurfaceCalculation ∧
      ¬selectedLoopAreaDataContext.SelectedLoopAreaConfinementDataAt
        changedLoopAreaSourcesCalculation ∧
      ¬selectedLoopAreaDataContext.SelectedLoopAreaConfinementDataAt
        changedLoopAreaTensionCalculation) ∧
    (¬selectedLoopAreaDataContext.SelectedLoopAreaConfinementDataAt
        changedLoopAreaValidityCalculation ∧
      ¬selectedLoopAreaDataContext.SelectedLoopAreaConfinementDataAt
        changedLargeStaticSourceLoopCalculation ∧
      ¬selectedLoopAreaDataContext.SelectedLoopAreaConfinementDataAt
        changedSurfaceSpansLoopCalculation ∧
      ¬selectedLoopAreaDataContext.SelectedLoopAreaConfinementDataAt
        changedPositiveStringTensionCalculation ∧
      ¬selectedLoopAreaDataContext.SelectedLoopAreaConfinementDataAt
        changedLoopExpectationAreaLawCalculation ∧
      ¬selectedLoopAreaDataContext.SelectedLoopAreaConfinementDataAt
        changedLinearStaticPotentialCalculation ∧
      ¬selectedLoopAreaDataContext.SelectedLoopAreaConfinementDataAt
        changedStaticSourcesConfinedCalculation) := by
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro selected
      have fieldEquality :=
        congrArg LoopAreaConfinementCalculationModel.description selected
      simp [selectedLoopAreaCalculation,
        changedLoopAreaDescriptionCalculation,
        LoopAreaConfinementContext.selectedCalculation,
        loopAreaConfinementCalculationModelAt,
        selectedLoopAreaDataContext] at fieldEquality
    · intro selected
      have fieldEquality :=
        congrArg LoopAreaConfinementCalculationModel.regime selected
      simp [selectedLoopAreaCalculation, changedLoopAreaRegimeCalculation,
        LoopAreaConfinementContext.selectedCalculation,
        loopAreaConfinementCalculationModelAt,
        selectedLoopAreaDataContext] at fieldEquality
    · intro selected
      have fieldEquality :=
        congrArg LoopAreaConfinementCalculationModel.loop selected
      simp [selectedLoopAreaCalculation, changedLoopAreaLoopCalculation,
        LoopAreaConfinementContext.selectedCalculation,
        loopAreaConfinementCalculationModelAt,
        selectedLoopAreaDataContext] at fieldEquality
    · intro selected
      have fieldEquality :=
        congrArg LoopAreaConfinementCalculationModel.surface selected
      simp [selectedLoopAreaCalculation, changedLoopAreaSurfaceCalculation,
        LoopAreaConfinementContext.selectedCalculation,
        loopAreaConfinementCalculationModelAt,
        selectedLoopAreaDataContext] at fieldEquality
    · intro selected
      have fieldEquality :=
        congrArg LoopAreaConfinementCalculationModel.sources selected
      simp [selectedLoopAreaCalculation, changedLoopAreaSourcesCalculation,
        LoopAreaConfinementContext.selectedCalculation,
        loopAreaConfinementCalculationModelAt,
        selectedLoopAreaDataContext] at fieldEquality
    · intro selected
      have fieldEquality :=
        congrArg LoopAreaConfinementCalculationModel.tension selected
      simp [selectedLoopAreaCalculation, changedLoopAreaTensionCalculation,
        LoopAreaConfinementContext.selectedCalculation,
        loopAreaConfinementCalculationModelAt,
        selectedLoopAreaDataContext] at fieldEquality
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro selected
      have relationEquality :=
        congrArg
          (fun calculation => calculation.validity.validAt false false)
          selected
      simp [changedLoopAreaValidityCalculation, selectedLoopAreaCalculation,
        LoopAreaConfinementContext.selectedCalculation,
        loopAreaConfinementCalculationModelAt, selectedLoopAreaDataContext]
        at relationEquality
    · intro selected
      have relationEquality :=
        congrArg
          (fun calculation => calculation.largeStaticSourceLoop false false)
          selected
      simp [changedLargeStaticSourceLoopCalculation,
        selectedLoopAreaCalculation,
        LoopAreaConfinementContext.selectedCalculation,
        loopAreaConfinementCalculationModelAt,
        selectedLoopAreaDataContext] at relationEquality
    · intro selected
      have relationEquality :=
        congrArg (fun calculation => calculation.surfaceSpansLoop false false)
          selected
      simp [changedSurfaceSpansLoopCalculation,
        selectedLoopAreaCalculation,
        LoopAreaConfinementContext.selectedCalculation,
        loopAreaConfinementCalculationModelAt,
        selectedLoopAreaDataContext] at relationEquality
    · intro selected
      have relationEquality :=
        congrArg (fun calculation => calculation.positiveStringTension false)
          selected
      simp [changedPositiveStringTensionCalculation,
        selectedLoopAreaCalculation,
        LoopAreaConfinementContext.selectedCalculation,
        loopAreaConfinementCalculationModelAt,
        selectedLoopAreaDataContext] at relationEquality
    · intro selected
      have relationEquality :=
        congrArg
          (fun calculation =>
            calculation.loopExpectationHasAreaLaw
              false false false false false)
          selected
      simp [changedLoopExpectationAreaLawCalculation,
        selectedLoopAreaCalculation,
        LoopAreaConfinementContext.selectedCalculation,
        loopAreaConfinementCalculationModelAt,
        selectedLoopAreaDataContext] at relationEquality
    · intro selected
      have relationEquality :=
        congrArg
          (fun calculation =>
            calculation.linearlyRisingStaticPotential false false false false)
          selected
      simp [changedLinearStaticPotentialCalculation,
        selectedLoopAreaCalculation,
        LoopAreaConfinementContext.selectedCalculation,
        loopAreaConfinementCalculationModelAt,
        selectedLoopAreaDataContext] at relationEquality
    · intro selected
      have relationEquality :=
        congrArg
          (fun calculation =>
            calculation.staticSourcesConfined false false false)
          selected
      simp [changedStaticSourcesConfinedCalculation,
        selectedLoopAreaCalculation,
        LoopAreaConfinementContext.selectedCalculation,
        loopAreaConfinementCalculationModelAt,
        selectedLoopAreaDataContext] at relationEquality

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalLoopAreaSource where
  | wilson1974StrongCouplingSurfaceExpansion
  | creutz1980SU2MonteCarloLoopFit
deriving DecidableEq, Repr

inductive PhysicalLoopAreaApplication where
  | wilsonQuenchedStrongCouplingLoop
  | wilsonDynamicalMatterScreening
  | creutzFiniteSquareLoopFit
  | creutzWeakCouplingFitLimitation
  | creutzContinuumScalingEvidence
deriving DecidableEq, Repr

inductive PhysicalLoopGaugeGroup where
  | compactAbelian
  | compactSU2
  | compactSU3
deriving DecidableEq, Repr

inductive PhysicalLoopAreaDerivation where
  | analyticMinimalSurfaceStrongCoupling
  | finiteVolumeConditionalHeatBathFit
deriving DecidableEq, Repr

inductive PhysicalLoopAreaInterpretiveClaim where
  | finiteRegulatedStaticSourceConfinementIsEstablished
  | finiteCutoffGaugeInvarianceAutomaticallyGivesAnAreaLaw
  | onePlaquetteContributionAutomaticallyTilesAnyLoop
  | expectedCorrectionExponentWasProved
  | dynamicalQuarksCanNeverScreenAStaticString
  | finiteVolumeMonteCarloProvesAnAsymptoticAreaLaw
  | weakCouplingAreaCoefficientIsAlwaysAccuratelyExtractable
  | noObservedTransitionProvesNoTransitionAtAnyCoupling
  | scalingEvidenceProvesContinuumConfinement
  | latticeSurfacesAreAlreadyEquivalentToContinuumStrings
  | suggestiveConfinementAndAsymptoticFreedomIsAProof
deriving DecidableEq, Repr

structure PhysicalLoopAreaReadout where
  source : PhysicalLoopAreaSource
  application : PhysicalLoopAreaApplication
  gaugeGroup : PhysicalLoopGaugeGroup
  derivation : PhysicalLoopAreaDerivation
  spacetimeDimension : Nat
  latticeSideSites : Nat
  latticeSiteCount : Nat
  loopSpatialExtentLatticeUnits : Nat
  loopTemporalExtentLatticeUnits : Nat
  minimalSurfacePlaquetteCount : Nat
  leadingInverseCouplingPower : Nat
  loopPerimeterLinkCount : Nat
  maximumReliableLoopSide : Nat
  monteCarloIterationCount : Nat
  equilibriumIterationCount : Nat
  independentStartCount : Nat
  fluctuationSampleCount : Nat
  latticeSpacing : ℚ
  latticeBeta : ℚ
  maximumReliableAreaFitBeta : ℚ
  gaugeCouplingSquared : ℚ
  inverseCouplingSquared : ℚ
  minimalSurfacePhysicalArea : ℚ
  loopPhysicalPerimeter : ℚ
  staticSourcePhysicalSeparation : ℚ
  staticSourcePhysicalTime : ℚ
  stringTension : ℚ
  linearStaticPotential : ℚ
  pureAreaExponent : ℚ
  selectedLogarithmicCouplingUnit : ℚ
  leadingSurfaceWeight : ℚ
  correctionFactor : ℚ
  correctionExponentValue : ℚ
  expectedAreaCorrectionDensity : ℚ
  expectedPerimeterRemainder : ℚ
  partitionFunctionNormalization : ℚ
  unnormalizedLoopNumerator : ℚ
  normalizedLoopExpectation : ℚ
  fitConstantCoefficient : ℚ
  fitPerimeterCoefficient : ℚ
  fitAreaCoefficient : ℚ
  fittedNegativeLogExpectation : ℚ
  statisticalStandardDeviation : ℚ
  finiteRegulatorPresent : Bool
  compactGaugeIntegrationEstablished : Bool
  exactFiniteSpacingGaugeInvarianceEstablished : Bool
  gaugeFixingRequired : Bool
  loopObservableGaugeInvariant : Bool
  closedOrderedLoopSelected : Bool
  selectedSurfaceSpansLoop : Bool
  selectedSurfaceIsMinimal : Bool
  loopRegimeAdmissible : Bool
  staticSourcesSelected : Bool
  positiveStringTensionSelected : Bool
  internalPlaquetteBoundariesCancel : Bool
  firstNonzeroContributionTilesEntireSurface : Bool
  disconnectedVacuumSurfacesCancelAgainstNormalization : Bool
  strongCouplingExpansionControlled : Bool
  completeSpanningSurfaceSumRetained : Bool
  correctionExponentAreaPerimeterFormExpected : Bool
  correctionExponentAreaPerimeterFormEstablished : Bool
  dynamicalQuarkVacuumLoopsNeglected : Bool
  dynamicalMatterPresent : Bool
  dynamicalMatterScreensStaticString : Bool
  stringBreakingImpossibleEstablished : Bool
  pureSU2GaugeTheorySelected : Bool
  conditionalHeatBathSamplesEntireGroup : Bool
  heatBathDetailedBalanceEstablished : Bool
  selectedRunEquilibrated : Bool
  orderedAndRandomStartsAgree : Bool
  finiteSizeStabilityEstablished : Bool
  uncertaintyEstimatedFromFiniteIterations : Bool
  squareLoopFitIncludesConstantPerimeterAndArea : Bool
  areaTermSubdominantAtWeakCoupling : Bool
  accurateWeakCouplingTensionDetermination : Bool
  finiteAreaLawEvidenceEstablished : Bool
  asymptoticAreaLawMathematicallyProved : Bool
  linearPotentialInterpretationEstablished : Bool
  regulatedStaticSourceConfinementEstablished : Bool
  finiteCouplingPhaseTransitionObserved : Bool
  crossoverOutOfStrongCouplingObserved : Bool
  continuumLimitTaken : Bool
  continuumLorentzInvarianceEstablished : Bool
  continuumStringEquivalenceEstablished : Bool
  continuumConfinementEstablished : Bool
  asymptoticFreedomScalingEvidenceSupportsConfinement : Bool
  confinementAndAsymptoticFreedomCoexistenceProved : Bool

def physicalWilson1974StrongSurfaceReadout :
    PhysicalLoopAreaReadout where
  source := .wilson1974StrongCouplingSurfaceExpansion
  application := .wilsonQuenchedStrongCouplingLoop
  gaugeGroup := .compactAbelian
  derivation := .analyticMinimalSurfaceStrongCoupling
  spacetimeDimension := 4
  latticeSideSites := 8
  latticeSiteCount := 4096
  loopSpatialExtentLatticeUnits := 3
  loopTemporalExtentLatticeUnits := 4
  minimalSurfacePlaquetteCount := 12
  leadingInverseCouplingPower := 12
  loopPerimeterLinkCount := 14
  maximumReliableLoopSide := 0
  monteCarloIterationCount := 0
  equilibriumIterationCount := 0
  independentStartCount := 0
  fluctuationSampleCount := 0
  latticeSpacing := 1 / 2
  latticeBeta := 0
  maximumReliableAreaFitBeta := 0
  gaugeCouplingSquared := 4
  inverseCouplingSquared := 1 / 4
  minimalSurfacePhysicalArea := 3
  loopPhysicalPerimeter := 7
  staticSourcePhysicalSeparation := 3 / 2
  staticSourcePhysicalTime := 2
  stringTension := 4
  linearStaticPotential := 6
  pureAreaExponent := 12
  selectedLogarithmicCouplingUnit := 1
  leadingSurfaceWeight := (1 / 4) ^ (12 : Nat)
  correctionFactor := 1 / 4
  correctionExponentValue := 1
  expectedAreaCorrectionDensity := 1 / 6
  expectedPerimeterRemainder := 1 / 2
  partitionFunctionNormalization := 2
  unnormalizedLoopNumerator := 2 * ((1 / 4) ^ (13 : Nat))
  normalizedLoopExpectation := (1 / 4) ^ (13 : Nat)
  fitConstantCoefficient := 0
  fitPerimeterCoefficient := 0
  fitAreaCoefficient := 0
  fittedNegativeLogExpectation := 0
  statisticalStandardDeviation := 0
  finiteRegulatorPresent := true
  compactGaugeIntegrationEstablished := true
  exactFiniteSpacingGaugeInvarianceEstablished := true
  gaugeFixingRequired := false
  loopObservableGaugeInvariant := true
  closedOrderedLoopSelected := true
  selectedSurfaceSpansLoop := true
  selectedSurfaceIsMinimal := true
  loopRegimeAdmissible := true
  staticSourcesSelected := true
  positiveStringTensionSelected := true
  internalPlaquetteBoundariesCancel := true
  firstNonzeroContributionTilesEntireSurface := true
  disconnectedVacuumSurfacesCancelAgainstNormalization := true
  strongCouplingExpansionControlled := true
  completeSpanningSurfaceSumRetained := true
  correctionExponentAreaPerimeterFormExpected := true
  correctionExponentAreaPerimeterFormEstablished := false
  dynamicalQuarkVacuumLoopsNeglected := true
  dynamicalMatterPresent := false
  dynamicalMatterScreensStaticString := false
  stringBreakingImpossibleEstablished := false
  pureSU2GaugeTheorySelected := false
  conditionalHeatBathSamplesEntireGroup := false
  heatBathDetailedBalanceEstablished := false
  selectedRunEquilibrated := false
  orderedAndRandomStartsAgree := false
  finiteSizeStabilityEstablished := false
  uncertaintyEstimatedFromFiniteIterations := false
  squareLoopFitIncludesConstantPerimeterAndArea := false
  areaTermSubdominantAtWeakCoupling := false
  accurateWeakCouplingTensionDetermination := false
  finiteAreaLawEvidenceEstablished := true
  asymptoticAreaLawMathematicallyProved := false
  linearPotentialInterpretationEstablished := true
  regulatedStaticSourceConfinementEstablished := true
  finiteCouplingPhaseTransitionObserved := false
  crossoverOutOfStrongCouplingObserved := false
  continuumLimitTaken := false
  continuumLorentzInvarianceEstablished := false
  continuumStringEquivalenceEstablished := false
  continuumConfinementEstablished := false
  asymptoticFreedomScalingEvidenceSupportsConfinement := false
  confinementAndAsymptoticFreedomCoexistenceProved := false

def physicalWilson1974DynamicalScreeningReadout :=
  { physicalWilson1974StrongSurfaceReadout with
    application := .wilsonDynamicalMatterScreening
    dynamicalQuarkVacuumLoopsNeglected := false
    dynamicalMatterPresent := true
    dynamicalMatterScreensStaticString := true
    finiteAreaLawEvidenceEstablished := false
    linearPotentialInterpretationEstablished := false
    regulatedStaticSourceConfinementEstablished := false }

def physicalCreutz1980FiniteLoopFitReadout :
    PhysicalLoopAreaReadout where
  source := .creutz1980SU2MonteCarloLoopFit
  application := .creutzFiniteSquareLoopFit
  gaugeGroup := .compactSU2
  derivation := .finiteVolumeConditionalHeatBathFit
  spacetimeDimension := 4
  latticeSideSites := 10
  latticeSiteCount := 10000
  loopSpatialExtentLatticeUnits := 4
  loopTemporalExtentLatticeUnits := 4
  minimalSurfacePlaquetteCount := 16
  leadingInverseCouplingPower := 0
  loopPerimeterLinkCount := 16
  maximumReliableLoopSide := 5
  monteCarloIterationCount := 30
  equilibriumIterationCount := 20
  independentStartCount := 2
  fluctuationSampleCount := 5
  latticeSpacing := 1 / 2
  latticeBeta := 23 / 10
  maximumReliableAreaFitBeta := 5 / 2
  gaugeCouplingSquared := 40 / 23
  inverseCouplingSquared := 23 / 40
  minimalSurfacePhysicalArea := 4
  loopPhysicalPerimeter := 8
  staticSourcePhysicalSeparation := 2
  staticSourcePhysicalTime := 2
  stringTension := 1 / 2
  linearStaticPotential := 1
  pureAreaExponent := 2
  selectedLogarithmicCouplingUnit := 0
  leadingSurfaceWeight := 0
  correctionFactor := 0
  correctionExponentValue := 0
  expectedAreaCorrectionDensity := 0
  expectedPerimeterRemainder := 0
  partitionFunctionNormalization := 1
  unnormalizedLoopNumerator := 1 / 10
  normalizedLoopExpectation := 1 / 10
  fitConstantCoefficient := 1 / 10
  fitPerimeterCoefficient := 1 / 20
  fitAreaCoefficient := 1 / 8
  fittedNegativeLogExpectation := 23 / 10
  statisticalStandardDeviation := 1 / 50
  finiteRegulatorPresent := true
  compactGaugeIntegrationEstablished := true
  exactFiniteSpacingGaugeInvarianceEstablished := true
  gaugeFixingRequired := false
  loopObservableGaugeInvariant := true
  closedOrderedLoopSelected := true
  selectedSurfaceSpansLoop := true
  selectedSurfaceIsMinimal := true
  loopRegimeAdmissible := true
  staticSourcesSelected := true
  positiveStringTensionSelected := true
  internalPlaquetteBoundariesCancel := false
  firstNonzeroContributionTilesEntireSurface := false
  disconnectedVacuumSurfacesCancelAgainstNormalization := false
  strongCouplingExpansionControlled := false
  completeSpanningSurfaceSumRetained := false
  correctionExponentAreaPerimeterFormExpected := false
  correctionExponentAreaPerimeterFormEstablished := false
  dynamicalQuarkVacuumLoopsNeglected := false
  dynamicalMatterPresent := false
  dynamicalMatterScreensStaticString := false
  stringBreakingImpossibleEstablished := false
  pureSU2GaugeTheorySelected := true
  conditionalHeatBathSamplesEntireGroup := true
  heatBathDetailedBalanceEstablished := true
  selectedRunEquilibrated := true
  orderedAndRandomStartsAgree := true
  finiteSizeStabilityEstablished := true
  uncertaintyEstimatedFromFiniteIterations := true
  squareLoopFitIncludesConstantPerimeterAndArea := true
  areaTermSubdominantAtWeakCoupling := false
  accurateWeakCouplingTensionDetermination := true
  finiteAreaLawEvidenceEstablished := true
  asymptoticAreaLawMathematicallyProved := false
  linearPotentialInterpretationEstablished := true
  regulatedStaticSourceConfinementEstablished := true
  finiteCouplingPhaseTransitionObserved := false
  crossoverOutOfStrongCouplingObserved := true
  continuumLimitTaken := false
  continuumLorentzInvarianceEstablished := false
  continuumStringEquivalenceEstablished := false
  continuumConfinementEstablished := false
  asymptoticFreedomScalingEvidenceSupportsConfinement := true
  confinementAndAsymptoticFreedomCoexistenceProved := false

def physicalCreutz1980WeakCouplingFitReadout :=
  { physicalCreutz1980FiniteLoopFitReadout with
    application := .creutzWeakCouplingFitLimitation
    latticeBeta := 3
    gaugeCouplingSquared := 4 / 3
    inverseCouplingSquared := 3 / 4
    loopSpatialExtentLatticeUnits := 5
    loopTemporalExtentLatticeUnits := 5
    minimalSurfacePlaquetteCount := 25
    loopPerimeterLinkCount := 20
    minimalSurfacePhysicalArea := 25 / 4
    loopPhysicalPerimeter := 10
    staticSourcePhysicalSeparation := 5 / 2
    staticSourcePhysicalTime := 5 / 2
    linearStaticPotential := 5 / 4
    pureAreaExponent := 25 / 8
    fittedNegativeLogExpectation := 139 / 40
    areaTermSubdominantAtWeakCoupling := true
    accurateWeakCouplingTensionDetermination := false
    finiteAreaLawEvidenceEstablished := false
    linearPotentialInterpretationEstablished := false
    regulatedStaticSourceConfinementEstablished := false }

def physicalCreutz1980ContinuumEvidenceReadout :=
  { physicalCreutz1980FiniteLoopFitReadout with
    application := .creutzContinuumScalingEvidence }

def PhysicalRegulatedGaugeLoopSetupAt
    (readout : PhysicalLoopAreaReadout) : Prop :=
  (FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits
    |>.EstablishedFiniteRegulatorGaugeInvarianceAt
      () () true false) ∧
    readout.spacetimeDimension = 4 ∧
      0 < readout.latticeSpacing ∧
        readout.finiteRegulatorPresent = true ∧
          readout.compactGaugeIntegrationEstablished = true ∧
            readout.exactFiniteSpacingGaugeInvarianceEstablished = true ∧
              readout.gaugeFixingRequired = false ∧
                readout.loopObservableGaugeInvariant = true ∧
                  readout.closedOrderedLoopSelected = true ∧
                    readout.selectedSurfaceSpansLoop = true ∧
                      readout.selectedSurfaceIsMinimal = true ∧
                        readout.loopRegimeAdmissible = true ∧
                          readout.staticSourcesSelected = true ∧
                            readout.positiveStringTensionSelected = true ∧
                              0 < readout.stringTension

def PhysicalRegulatedLoopAreaConfinementAt
    (readout : PhysicalLoopAreaReadout) : Prop :=
  PhysicalRegulatedGaugeLoopSetupAt readout ∧
    (completeFiniteGaugeSupportedLoopAreaRoute
      |>.NonvacuousFiniteGaugeSupportedLoopAreaConfinementAt
        FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits
        () () true false () () () () ()) ∧
      readout.finiteAreaLawEvidenceEstablished = true ∧
        readout.linearPotentialInterpretationEstablished = true ∧
          readout.regulatedStaticSourceConfinementEstablished = true ∧
            readout.minimalSurfacePlaquetteCount =
                readout.loopSpatialExtentLatticeUnits *
                  readout.loopTemporalExtentLatticeUnits ∧
              readout.minimalSurfacePhysicalArea =
                  readout.latticeSpacing ^ 2 *
                    (readout.minimalSurfacePlaquetteCount : ℚ) ∧
                readout.loopPerimeterLinkCount =
                    2 * (readout.loopSpatialExtentLatticeUnits +
                      readout.loopTemporalExtentLatticeUnits) ∧
                  readout.loopPhysicalPerimeter =
                      readout.latticeSpacing *
                        (readout.loopPerimeterLinkCount : ℚ) ∧
                    readout.staticSourcePhysicalSeparation =
                        readout.latticeSpacing *
                          (readout.loopSpatialExtentLatticeUnits : ℚ) ∧
                      readout.staticSourcePhysicalTime =
                          readout.latticeSpacing *
                            (readout.loopTemporalExtentLatticeUnits : ℚ) ∧
                        readout.linearStaticPotential =
                            readout.stringTension *
                              readout.staticSourcePhysicalSeparation ∧
                          readout.pureAreaExponent =
                              readout.stringTension *
                                readout.minimalSurfacePhysicalArea ∧
                            readout.pureAreaExponent =
                                readout.linearStaticPotential *
                                  readout.staticSourcePhysicalTime

def PhysicalWilsonStrongCouplingAreaAt
    (readout : PhysicalLoopAreaReadout) : Prop :=
  PhysicalRegulatedLoopAreaConfinementAt readout ∧
    readout.source = .wilson1974StrongCouplingSurfaceExpansion ∧
      readout.application = .wilsonQuenchedStrongCouplingLoop ∧
        readout.gaugeGroup = .compactAbelian ∧
          readout.derivation = .analyticMinimalSurfaceStrongCoupling ∧
            1 < readout.gaugeCouplingSquared ∧
              readout.inverseCouplingSquared =
                  1 / readout.gaugeCouplingSquared ∧
                readout.internalPlaquetteBoundariesCancel = true ∧
                  readout.firstNonzeroContributionTilesEntireSurface = true ∧
                    readout.disconnectedVacuumSurfacesCancelAgainstNormalization =
                        true ∧
                      readout.strongCouplingExpansionControlled = true ∧
                        readout.completeSpanningSurfaceSumRetained = true ∧
                          readout.leadingInverseCouplingPower =
                              readout.minimalSurfacePlaquetteCount ∧
                            readout.leadingSurfaceWeight =
                                readout.inverseCouplingSquared ^
                                  readout.leadingInverseCouplingPower ∧
                              readout.normalizedLoopExpectation =
                                  readout.unnormalizedLoopNumerator /
                                    readout.partitionFunctionNormalization ∧
                                readout.normalizedLoopExpectation =
                                    readout.leadingSurfaceWeight *
                                      readout.correctionFactor ∧
                                  readout.stringTension =
                                      readout.selectedLogarithmicCouplingUnit /
                                        readout.latticeSpacing ^ 2 ∧
                                    readout.dynamicalQuarkVacuumLoopsNeglected =
                                        true ∧
                                      readout.dynamicalMatterPresent = false

def PhysicalWilsonExpectedCorrectionAt
    (readout : PhysicalLoopAreaReadout) : Prop :=
  PhysicalWilsonStrongCouplingAreaAt readout ∧
    readout.correctionExponentAreaPerimeterFormExpected = true ∧
      readout.correctionExponentAreaPerimeterFormEstablished = false ∧
        readout.correctionExponentValue =
            readout.minimalSurfacePhysicalArea *
              readout.expectedAreaCorrectionDensity +
                readout.expectedPerimeterRemainder ∧
          readout.continuumLimitTaken = false ∧
            readout.continuumLorentzInvarianceEstablished = false ∧
              readout.continuumStringEquivalenceEstablished = false ∧
                readout.continuumConfinementEstablished = false

def PhysicalWilsonDynamicalMatterScreeningAt
    (readout : PhysicalLoopAreaReadout) : Prop :=
  PhysicalRegulatedGaugeLoopSetupAt readout ∧
    readout.source = .wilson1974StrongCouplingSurfaceExpansion ∧
      readout.application = .wilsonDynamicalMatterScreening ∧
        readout.dynamicalQuarkVacuumLoopsNeglected = false ∧
          readout.dynamicalMatterPresent = true ∧
            readout.dynamicalMatterScreensStaticString = true ∧
              readout.regulatedStaticSourceConfinementEstablished = false ∧
                readout.stringBreakingImpossibleEstablished = false

def PhysicalCreutzValidatedFiniteAreaFitAt
    (readout : PhysicalLoopAreaReadout) : Prop :=
  PhysicalRegulatedLoopAreaConfinementAt readout ∧
    readout.source = .creutz1980SU2MonteCarloLoopFit ∧
      readout.gaugeGroup = .compactSU2 ∧
        readout.derivation = .finiteVolumeConditionalHeatBathFit ∧
          readout.pureSU2GaugeTheorySelected = true ∧
            readout.latticeSiteCount =
                readout.latticeSideSites ^ (4 : Nat) ∧
              readout.latticeSideSites ≤ 10 ∧
                readout.loopSpatialExtentLatticeUnits ≤
                    readout.maximumReliableLoopSide ∧
                  readout.loopTemporalExtentLatticeUnits ≤
                      readout.maximumReliableLoopSide ∧
                    readout.conditionalHeatBathSamplesEntireGroup = true ∧
                      readout.heatBathDetailedBalanceEstablished = true ∧
                        readout.selectedRunEquilibrated = true ∧
                          readout.equilibriumIterationCount <
                              readout.monteCarloIterationCount ∧
                            readout.independentStartCount = 2 ∧
                              readout.orderedAndRandomStartsAgree = true ∧
                                readout.finiteSizeStabilityEstablished = true ∧
                                  readout.fluctuationSampleCount = 5 ∧
                                    0 < readout.statisticalStandardDeviation ∧
                                      readout.uncertaintyEstimatedFromFiniteIterations =
                                          true ∧
                                        readout.squareLoopFitIncludesConstantPerimeterAndArea =
                                            true ∧
                                          readout.latticeBeta ≤
                                              readout.maximumReliableAreaFitBeta ∧
                                            readout.fittedNegativeLogExpectation =
                                                readout.fitConstantCoefficient +
                                                  readout.fitPerimeterCoefficient *
                                                    (readout.loopSpatialExtentLatticeUnits : ℚ) +
                                                  readout.fitAreaCoefficient *
                                                    (readout.loopSpatialExtentLatticeUnits : ℚ) ^ 2 ∧
                                              readout.fitAreaCoefficient =
                                                  readout.latticeSpacing ^ 2 *
                                                    readout.stringTension ∧
                                                readout.asymptoticAreaLawMathematicallyProved =
                                                    false

def PhysicalCreutzFiniteSquareLoopFitAt
    (readout : PhysicalLoopAreaReadout) : Prop :=
  PhysicalCreutzValidatedFiniteAreaFitAt readout ∧
    readout.application = .creutzFiniteSquareLoopFit ∧
      readout.accurateWeakCouplingTensionDetermination = true ∧
        readout.areaTermSubdominantAtWeakCoupling = false

def PhysicalCreutzWeakCouplingFitLimitationAt
    (readout : PhysicalLoopAreaReadout) : Prop :=
  PhysicalRegulatedGaugeLoopSetupAt readout ∧
    readout.source = .creutz1980SU2MonteCarloLoopFit ∧
      readout.application = .creutzWeakCouplingFitLimitation ∧
        readout.gaugeGroup = .compactSU2 ∧
          readout.pureSU2GaugeTheorySelected = true ∧
            readout.latticeBeta >
                readout.maximumReliableAreaFitBeta ∧
              readout.areaTermSubdominantAtWeakCoupling = true ∧
                readout.accurateWeakCouplingTensionDetermination = false ∧
                  readout.finiteAreaLawEvidenceEstablished = false ∧
                    readout.regulatedStaticSourceConfinementEstablished = false

def PhysicalCreutzContinuumEvidenceAt
    (readout : PhysicalLoopAreaReadout) : Prop :=
  PhysicalCreutzValidatedFiniteAreaFitAt readout ∧
    readout.application = .creutzContinuumScalingEvidence ∧
      readout.crossoverOutOfStrongCouplingObserved = true ∧
        readout.finiteCouplingPhaseTransitionObserved = false ∧
          readout.asymptoticFreedomScalingEvidenceSupportsConfinement = true ∧
            readout.continuumLimitTaken = false ∧
              readout.continuumConfinementEstablished = false ∧
                readout.confinementAndAsymptoticFreedomCoexistenceProved =
                  false

def physicalLoopAreaInterpretationPossibility :
    PossibilityStatusContext
      PhysicalLoopAreaInterpretiveClaim PhysicalLoopAreaSource where
  consideredPossibleAt := fun _ _ => True

def physicalLoopAreaInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalLoopAreaInterpretiveClaim PhysicalLoopAreaSource where
  establishedAt := fun claim _ =>
    claim = .finiteRegulatedStaticSourceConfinementIsEstablished

def physicalLoopMissingFiniteRegulatorControl :=
  { physicalWilson1974StrongSurfaceReadout with
    finiteRegulatorPresent := false }

def physicalLoopGaugeFixingRequiredControl :=
  { physicalWilson1974StrongSurfaceReadout with
    gaugeFixingRequired := true }

def physicalLoopGaugeInvarianceErasedControl :=
  { physicalWilson1974StrongSurfaceReadout with
    exactFiniteSpacingGaugeInvarianceEstablished := false }

def physicalWilsonSurfaceBoundaryCancellationErasedControl :=
  { physicalWilson1974StrongSurfaceReadout with
    internalPlaquetteBoundariesCancel := false }

def physicalWilsonLeadingContributionClaimedOnePlaquetteControl :=
  { physicalWilson1974StrongSurfaceReadout with
    leadingInverseCouplingPower := 1 }

def physicalWilsonWrongMinimalPlaquetteCountControl :=
  { physicalWilson1974StrongSurfaceReadout with
    minimalSurfacePlaquetteCount := 11 }

def physicalWilsonDisconnectedVacuumSurfaceKeptControl :=
  { physicalWilson1974StrongSurfaceReadout with
    disconnectedVacuumSurfacesCancelAgainstNormalization := false }

def physicalWilsonWrongNormalizedLoopControl :=
  { physicalWilson1974StrongSurfaceReadout with
    normalizedLoopExpectation := (1 / 4) ^ (12 : Nat) }

def physicalWilsonCorrectionExpectationClaimedProvedControl :=
  { physicalWilson1974StrongSurfaceReadout with
    correctionExponentAreaPerimeterFormEstablished := true }

def physicalWilsonVacuumLoopNeglectErasedControl :=
  { physicalWilson1974StrongSurfaceReadout with
    dynamicalQuarkVacuumLoopsNeglected := false }

def physicalWilsonStringBreakingClaimedImpossibleControl :=
  { physicalWilson1974DynamicalScreeningReadout with
    stringBreakingImpossibleEstablished := true }

def physicalWilsonDynamicalScreeningErasedControl :=
  { physicalWilson1974DynamicalScreeningReadout with
    dynamicalMatterScreensStaticString := false }

def physicalWilsonContinuumStringEquivalenceClaimedControl :=
  { physicalWilson1974StrongSurfaceReadout with
    continuumStringEquivalenceEstablished := true }

def physicalCreutzGaugeGroupClaimedSU3Control :=
  { physicalCreutz1980FiniteLoopFitReadout with
    gaugeGroup := .compactSU3 }

def physicalCreutzMaximumLatticeSizeExceededControl :=
  { physicalCreutz1980FiniteLoopFitReadout with
    latticeSideSites := 12
    latticeSiteCount := 20736 }

def physicalCreutzUnstableOversizedLoopControl :=
  { physicalCreutz1980FiniteLoopFitReadout with
    maximumReliableLoopSide := 3 }

def physicalCreutzHeatBathNotFullGroupControl :=
  { physicalCreutz1980FiniteLoopFitReadout with
    conditionalHeatBathSamplesEntireGroup := false }

def physicalCreutzIndependentStartsDisagreeControl :=
  { physicalCreutz1980FiniteLoopFitReadout with
    orderedAndRandomStartsAgree := false }

def physicalCreutzFiniteSizeStabilityErasedControl :=
  { physicalCreutz1980FiniteLoopFitReadout with
    finiteSizeStabilityEstablished := false }

def physicalCreutzSamplingUncertaintyErasedControl :=
  { physicalCreutz1980FiniteLoopFitReadout with
    statisticalStandardDeviation := 0 }

def physicalCreutzPerimeterFitTermErasedControl :=
  { physicalCreutz1980FiniteLoopFitReadout with
    fitPerimeterCoefficient := 0 }

def physicalCreutzAreaFitCoefficientErasedControl :=
  { physicalCreutz1980FiniteLoopFitReadout with
    fitAreaCoefficient := 0 }

def physicalCreutzFiniteFitClaimedAsymptoticProofControl :=
  { physicalCreutz1980FiniteLoopFitReadout with
    asymptoticAreaLawMathematicallyProved := true }

def physicalCreutzWeakAreaFitClaimedAccurateControl :=
  { physicalCreutz1980WeakCouplingFitReadout with
    accurateWeakCouplingTensionDetermination := true }

def physicalCreutzWeakAreaEvidenceClaimedControl :=
  { physicalCreutz1980WeakCouplingFitReadout with
    finiteAreaLawEvidenceEstablished := true }

def physicalCreutzCrossoverClaimedPhaseTransitionControl :=
  { physicalCreutz1980ContinuumEvidenceReadout with
    finiteCouplingPhaseTransitionObserved := true }

def physicalCreutzContinuumLimitClaimedTakenControl :=
  { physicalCreutz1980ContinuumEvidenceReadout with
    continuumLimitTaken := true }

def physicalCreutzContinuumConfinementClaimedControl :=
  { physicalCreutz1980ContinuumEvidenceReadout with
    continuumConfinementEstablished := true }

def physicalCreutzCoexistenceClaimedProvedControl :=
  { physicalCreutz1980ContinuumEvidenceReadout with
    confinementAndAsymptoticFreedomCoexistenceProved := true }

theorem physical_wilson_strong_coupling_surface_area_law_is_nonvacuous :
    PhysicalWilsonStrongCouplingAreaAt
      physicalWilson1974StrongSurfaceReadout := by
  refine
    ⟨⟨⟨(FiniteRegulatorGaugeInvarianceContext.Countermodels.finite_regulator_invariance_without_orbit_completeness_does_not_make_values_physical).1,
      ?_⟩,
      complete_finite_gauge_and_loop_route_realizes_nonvacuous_finite_gauge_supported_confinement,
      ?_⟩, ?_⟩
  all_goals norm_num [physicalWilson1974StrongSurfaceReadout]

theorem physical_wilson_expected_correction_is_nonvacuous :
    PhysicalWilsonExpectedCorrectionAt
      physicalWilson1974StrongSurfaceReadout := by
  refine ⟨physical_wilson_strong_coupling_surface_area_law_is_nonvacuous, ?_⟩
  norm_num [physicalWilson1974StrongSurfaceReadout]

theorem physical_wilson_dynamical_matter_screening_is_nonvacuous :
    PhysicalWilsonDynamicalMatterScreeningAt
      physicalWilson1974DynamicalScreeningReadout := by
  refine
    ⟨⟨(FiniteRegulatorGaugeInvarianceContext.Countermodels.finite_regulator_invariance_without_orbit_completeness_does_not_make_values_physical).1,
      ?_⟩, ?_⟩
  all_goals
    norm_num [physicalWilson1974DynamicalScreeningReadout,
      physicalWilson1974StrongSurfaceReadout]

theorem physical_creutz_finite_su2_square_loop_fit_is_nonvacuous :
    PhysicalCreutzFiniteSquareLoopFitAt
      physicalCreutz1980FiniteLoopFitReadout := by
  refine
    ⟨⟨⟨⟨(FiniteRegulatorGaugeInvarianceContext.Countermodels.finite_regulator_invariance_without_orbit_completeness_does_not_make_values_physical).1,
      ?_⟩,
      complete_finite_gauge_and_loop_route_realizes_nonvacuous_finite_gauge_supported_confinement,
      ?_⟩, ?_⟩, ?_⟩
  all_goals norm_num [physicalCreutz1980FiniteLoopFitReadout]

theorem physical_creutz_weak_coupling_fit_limit_is_nonvacuous :
    PhysicalCreutzWeakCouplingFitLimitationAt
      physicalCreutz1980WeakCouplingFitReadout := by
  refine
    ⟨⟨(FiniteRegulatorGaugeInvarianceContext.Countermodels.finite_regulator_invariance_without_orbit_completeness_does_not_make_values_physical).1,
      ?_⟩, ?_⟩
  all_goals
    norm_num [physicalCreutz1980WeakCouplingFitReadout,
      physicalCreutz1980FiniteLoopFitReadout]

theorem physical_creutz_continuum_scaling_evidence_is_nonvacuous :
    PhysicalCreutzContinuumEvidenceAt
      physicalCreutz1980ContinuumEvidenceReadout := by
  refine
    ⟨⟨⟨⟨(FiniteRegulatorGaugeInvarianceContext.Countermodels.finite_regulator_invariance_without_orbit_completeness_does_not_make_values_physical).1,
      ?_⟩,
      complete_finite_gauge_and_loop_route_realizes_nonvacuous_finite_gauge_supported_confinement,
      ?_⟩, ?_⟩, ?_⟩
  all_goals
    norm_num [physicalCreutz1980ContinuumEvidenceReadout,
      physicalCreutz1980FiniteLoopFitReadout]

theorem wilson_minimal_surface_tiling_fixes_the_first_nonzero_strong_coupling_order :
    PhysicalWilsonStrongCouplingAreaAt
        physicalWilson1974StrongSurfaceReadout ∧
      physicalWilson1974StrongSurfaceReadout.minimalSurfacePlaquetteCount =
          12 ∧
        physicalWilson1974StrongSurfaceReadout.leadingInverseCouplingPower =
            12 ∧
          physicalWilson1974StrongSurfaceReadout.minimalSurfacePhysicalArea =
              3 ∧
            physicalWilson1974StrongSurfaceReadout.pureAreaExponent = 12 ∧
              ¬PhysicalWilsonStrongCouplingAreaAt
                  physicalWilsonSurfaceBoundaryCancellationErasedControl ∧
                ¬PhysicalWilsonStrongCouplingAreaAt
                    physicalWilsonLeadingContributionClaimedOnePlaquetteControl ∧
                  ¬PhysicalWilsonStrongCouplingAreaAt
                      physicalWilsonWrongMinimalPlaquetteCountControl := by
  refine ⟨physical_wilson_strong_coupling_surface_area_law_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalWilsonStrongCouplingAreaAt,
      PhysicalRegulatedLoopAreaConfinementAt,
      PhysicalRegulatedGaugeLoopSetupAt,
      physicalWilsonSurfaceBoundaryCancellationErasedControl,
      physicalWilsonLeadingContributionClaimedOnePlaquetteControl,
      physicalWilsonWrongMinimalPlaquetteCountControl,
      physicalWilson1974StrongSurfaceReadout]

theorem wilson_partition_normalization_cancels_disconnected_vacuum_surfaces :
    PhysicalWilsonStrongCouplingAreaAt
        physicalWilson1974StrongSurfaceReadout ∧
      physicalWilson1974StrongSurfaceReadout.partitionFunctionNormalization =
          2 ∧
        physicalWilson1974StrongSurfaceReadout.normalizedLoopExpectation =
            (1 / 4) ^ (13 : Nat) ∧
          physicalWilson1974StrongSurfaceReadout.disconnectedVacuumSurfacesCancelAgainstNormalization =
              true ∧
            ¬PhysicalWilsonStrongCouplingAreaAt
                physicalWilsonDisconnectedVacuumSurfaceKeptControl ∧
              ¬PhysicalWilsonStrongCouplingAreaAt
                  physicalWilsonWrongNormalizedLoopControl := by
  refine ⟨physical_wilson_strong_coupling_surface_area_law_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalWilsonStrongCouplingAreaAt,
      PhysicalRegulatedLoopAreaConfinementAt,
      PhysicalRegulatedGaugeLoopSetupAt,
      physicalWilsonDisconnectedVacuumSurfaceKeptControl,
      physicalWilsonWrongNormalizedLoopControl,
      physicalWilson1974StrongSurfaceReadout]

theorem wilson_area_correction_is_expected_not_established :
    PhysicalWilsonExpectedCorrectionAt
        physicalWilson1974StrongSurfaceReadout ∧
      physicalWilson1974StrongSurfaceReadout.correctionExponentValue = 1 ∧
        physicalWilson1974StrongSurfaceReadout.expectedAreaCorrectionDensity =
            1 / 6 ∧
          physicalWilson1974StrongSurfaceReadout.expectedPerimeterRemainder =
              1 / 2 ∧
            physicalWilson1974StrongSurfaceReadout.correctionExponentAreaPerimeterFormEstablished =
                false ∧
              ¬PhysicalWilsonExpectedCorrectionAt
                  physicalWilsonCorrectionExpectationClaimedProvedControl := by
  refine ⟨physical_wilson_expected_correction_is_nonvacuous,
    rfl, by norm_num [physicalWilson1974StrongSurfaceReadout],
    by norm_num [physicalWilson1974StrongSurfaceReadout], rfl, ?_⟩
  norm_num [PhysicalWilsonExpectedCorrectionAt,
    PhysicalWilsonStrongCouplingAreaAt,
    PhysicalRegulatedLoopAreaConfinementAt,
    PhysicalRegulatedGaugeLoopSetupAt,
    physicalWilsonCorrectionExpectationClaimedProvedControl,
    physicalWilson1974StrongSurfaceReadout]

theorem wilson_quenched_confinement_does_not_rule_out_dynamical_string_screening :
    PhysicalWilsonStrongCouplingAreaAt
        physicalWilson1974StrongSurfaceReadout ∧
      PhysicalWilsonDynamicalMatterScreeningAt
          physicalWilson1974DynamicalScreeningReadout ∧
        physicalWilson1974StrongSurfaceReadout.dynamicalQuarkVacuumLoopsNeglected =
            true ∧
          physicalWilson1974DynamicalScreeningReadout.dynamicalMatterScreensStaticString =
              true ∧
            physicalWilson1974DynamicalScreeningReadout.regulatedStaticSourceConfinementEstablished =
                false ∧
              ¬PhysicalWilsonStrongCouplingAreaAt
                  physicalWilsonVacuumLoopNeglectErasedControl ∧
                ¬PhysicalWilsonDynamicalMatterScreeningAt
                    physicalWilsonStringBreakingClaimedImpossibleControl ∧
                  ¬PhysicalWilsonDynamicalMatterScreeningAt
                      physicalWilsonDynamicalScreeningErasedControl := by
  refine ⟨physical_wilson_strong_coupling_surface_area_law_is_nonvacuous,
    physical_wilson_dynamical_matter_screening_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalWilsonStrongCouplingAreaAt,
      PhysicalWilsonDynamicalMatterScreeningAt,
      PhysicalRegulatedLoopAreaConfinementAt,
      PhysicalRegulatedGaugeLoopSetupAt,
      physicalWilsonVacuumLoopNeglectErasedControl,
      physicalWilsonStringBreakingClaimedImpossibleControl,
      physicalWilsonDynamicalScreeningErasedControl,
      physicalWilson1974DynamicalScreeningReadout,
      physicalWilson1974StrongSurfaceReadout]

theorem finite_cutoff_gauge_invariance_requires_separate_area_law_admissibility :
    PhysicalWilsonStrongCouplingAreaAt
        physicalWilson1974StrongSurfaceReadout ∧
      physicalWilson1974StrongSurfaceReadout.exactFiniteSpacingGaugeInvarianceEstablished =
          true ∧
        physicalWilson1974StrongSurfaceReadout.gaugeFixingRequired = false ∧
          ¬PhysicalRegulatedGaugeLoopSetupAt
              physicalLoopMissingFiniteRegulatorControl ∧
            ¬PhysicalRegulatedGaugeLoopSetupAt
                physicalLoopGaugeFixingRequiredControl ∧
              ¬PhysicalRegulatedGaugeLoopSetupAt
                  physicalLoopGaugeInvarianceErasedControl := by
  refine ⟨physical_wilson_strong_coupling_surface_area_law_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalRegulatedGaugeLoopSetupAt,
      physicalLoopMissingFiniteRegulatorControl,
      physicalLoopGaugeFixingRequiredControl,
      physicalLoopGaugeInvarianceErasedControl,
      physicalWilson1974StrongSurfaceReadout]

theorem creutz_full_group_heat_bath_retains_independent_starts_and_finite_sample_error :
    PhysicalCreutzFiniteSquareLoopFitAt
        physicalCreutz1980FiniteLoopFitReadout ∧
      physicalCreutz1980FiniteLoopFitReadout.latticeSideSites = 10 ∧
        physicalCreutz1980FiniteLoopFitReadout.latticeSiteCount = 10000 ∧
          physicalCreutz1980FiniteLoopFitReadout.equilibriumIterationCount =
              20 ∧
            physicalCreutz1980FiniteLoopFitReadout.fluctuationSampleCount =
                5 ∧
              physicalCreutz1980FiniteLoopFitReadout.statisticalStandardDeviation =
                  1 / 50 ∧
                ¬PhysicalCreutzValidatedFiniteAreaFitAt
                    physicalCreutzGaugeGroupClaimedSU3Control ∧
                  ¬PhysicalCreutzValidatedFiniteAreaFitAt
                      physicalCreutzMaximumLatticeSizeExceededControl ∧
                    ¬PhysicalCreutzValidatedFiniteAreaFitAt
                        physicalCreutzUnstableOversizedLoopControl ∧
                      ¬PhysicalCreutzValidatedFiniteAreaFitAt
                          physicalCreutzHeatBathNotFullGroupControl ∧
                        ¬PhysicalCreutzValidatedFiniteAreaFitAt
                            physicalCreutzIndependentStartsDisagreeControl ∧
                          ¬PhysicalCreutzValidatedFiniteAreaFitAt
                              physicalCreutzFiniteSizeStabilityErasedControl ∧
                            ¬PhysicalCreutzValidatedFiniteAreaFitAt
                                physicalCreutzSamplingUncertaintyErasedControl := by
  refine ⟨physical_creutz_finite_su2_square_loop_fit_is_nonvacuous,
    rfl, rfl, rfl, rfl,
    by norm_num [physicalCreutz1980FiniteLoopFitReadout],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalCreutzValidatedFiniteAreaFitAt,
      PhysicalRegulatedLoopAreaConfinementAt,
      PhysicalRegulatedGaugeLoopSetupAt,
      physicalCreutzGaugeGroupClaimedSU3Control,
      physicalCreutzMaximumLatticeSizeExceededControl,
      physicalCreutzUnstableOversizedLoopControl,
      physicalCreutzHeatBathNotFullGroupControl,
      physicalCreutzIndependentStartsDisagreeControl,
      physicalCreutzFiniteSizeStabilityErasedControl,
      physicalCreutzSamplingUncertaintyErasedControl,
      physicalCreutz1980FiniteLoopFitReadout] <;>
      simp

theorem creutz_square_loop_fit_separates_constant_perimeter_and_area_terms :
    PhysicalCreutzFiniteSquareLoopFitAt
        physicalCreutz1980FiniteLoopFitReadout ∧
      physicalCreutz1980FiniteLoopFitReadout.fitConstantCoefficient =
          1 / 10 ∧
        physicalCreutz1980FiniteLoopFitReadout.fitPerimeterCoefficient =
            1 / 20 ∧
          physicalCreutz1980FiniteLoopFitReadout.fitAreaCoefficient =
              1 / 8 ∧
            physicalCreutz1980FiniteLoopFitReadout.fittedNegativeLogExpectation =
                23 / 10 ∧
              ¬PhysicalCreutzValidatedFiniteAreaFitAt
                  physicalCreutzPerimeterFitTermErasedControl ∧
                ¬PhysicalCreutzValidatedFiniteAreaFitAt
                    physicalCreutzAreaFitCoefficientErasedControl ∧
                  ¬PhysicalCreutzValidatedFiniteAreaFitAt
                      physicalCreutzFiniteFitClaimedAsymptoticProofControl := by
  refine ⟨physical_creutz_finite_su2_square_loop_fit_is_nonvacuous,
    by norm_num [physicalCreutz1980FiniteLoopFitReadout],
    by norm_num [physicalCreutz1980FiniteLoopFitReadout],
    by norm_num [physicalCreutz1980FiniteLoopFitReadout],
    by norm_num [physicalCreutz1980FiniteLoopFitReadout],
    ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalCreutzValidatedFiniteAreaFitAt,
      PhysicalRegulatedLoopAreaConfinementAt,
      PhysicalRegulatedGaugeLoopSetupAt,
      physicalCreutzPerimeterFitTermErasedControl,
      physicalCreutzAreaFitCoefficientErasedControl,
      physicalCreutzFiniteFitClaimedAsymptoticProofControl,
      physicalCreutz1980FiniteLoopFitReadout]

theorem creutz_area_fit_identifies_dimensionless_lattice_string_tension :
    PhysicalCreutzFiniteSquareLoopFitAt
        physicalCreutz1980FiniteLoopFitReadout ∧
      physicalCreutz1980FiniteLoopFitReadout.latticeSpacing = 1 / 2 ∧
        physicalCreutz1980FiniteLoopFitReadout.stringTension = 1 / 2 ∧
          physicalCreutz1980FiniteLoopFitReadout.fitAreaCoefficient =
              1 / 8 ∧
            physicalCreutz1980FiniteLoopFitReadout.minimalSurfacePhysicalArea =
                4 ∧
              physicalCreutz1980FiniteLoopFitReadout.pureAreaExponent =
                  2 ∧
                physicalCreutz1980FiniteLoopFitReadout.linearStaticPotential =
                  1 := by
  refine ⟨physical_creutz_finite_su2_square_loop_fit_is_nonvacuous,
    by norm_num [physicalCreutz1980FiniteLoopFitReadout],
    by norm_num [physicalCreutz1980FiniteLoopFitReadout],
    by norm_num [physicalCreutz1980FiniteLoopFitReadout],
    rfl, rfl, rfl⟩

theorem creutz_weak_coupling_perimeter_dominance_blocks_accurate_area_extraction :
    PhysicalCreutzWeakCouplingFitLimitationAt
        physicalCreutz1980WeakCouplingFitReadout ∧
      physicalCreutz1980WeakCouplingFitReadout.latticeBeta = 3 ∧
        physicalCreutz1980WeakCouplingFitReadout.maximumReliableAreaFitBeta =
            5 / 2 ∧
          physicalCreutz1980WeakCouplingFitReadout.areaTermSubdominantAtWeakCoupling =
              true ∧
            physicalCreutz1980WeakCouplingFitReadout.accurateWeakCouplingTensionDetermination =
                false ∧
              ¬PhysicalCreutzWeakCouplingFitLimitationAt
                  physicalCreutzWeakAreaFitClaimedAccurateControl ∧
                ¬PhysicalCreutzWeakCouplingFitLimitationAt
                    physicalCreutzWeakAreaEvidenceClaimedControl := by
  refine ⟨physical_creutz_weak_coupling_fit_limit_is_nonvacuous,
    rfl, by norm_num [physicalCreutz1980WeakCouplingFitReadout,
      physicalCreutz1980FiniteLoopFitReadout],
    rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalCreutzWeakCouplingFitLimitationAt,
      PhysicalRegulatedGaugeLoopSetupAt,
      physicalCreutzWeakAreaFitClaimedAccurateControl,
      physicalCreutzWeakAreaEvidenceClaimedControl,
      physicalCreutz1980WeakCouplingFitReadout,
      physicalCreutz1980FiniteLoopFitReadout]

theorem creutz_crossover_and_scaling_evidence_do_not_prove_continuum_confinement :
    PhysicalCreutzContinuumEvidenceAt
        physicalCreutz1980ContinuumEvidenceReadout ∧
      physicalCreutz1980ContinuumEvidenceReadout.crossoverOutOfStrongCouplingObserved =
          true ∧
        physicalCreutz1980ContinuumEvidenceReadout.finiteCouplingPhaseTransitionObserved =
            false ∧
          physicalCreutz1980ContinuumEvidenceReadout.asymptoticFreedomScalingEvidenceSupportsConfinement =
              true ∧
            physicalCreutz1980ContinuumEvidenceReadout.continuumLimitTaken =
                false ∧
              physicalCreutz1980ContinuumEvidenceReadout.continuumConfinementEstablished =
                  false ∧
                physicalCreutz1980ContinuumEvidenceReadout.confinementAndAsymptoticFreedomCoexistenceProved =
                    false ∧
                  ¬PhysicalCreutzContinuumEvidenceAt
                      physicalCreutzCrossoverClaimedPhaseTransitionControl ∧
                    ¬PhysicalCreutzContinuumEvidenceAt
                        physicalCreutzContinuumLimitClaimedTakenControl ∧
                      ¬PhysicalCreutzContinuumEvidenceAt
                          physicalCreutzContinuumConfinementClaimedControl ∧
                        ¬PhysicalCreutzContinuumEvidenceAt
                            physicalCreutzCoexistenceClaimedProvedControl := by
  refine ⟨physical_creutz_continuum_scaling_evidence_is_nonvacuous,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalCreutzContinuumEvidenceAt,
      PhysicalCreutzValidatedFiniteAreaFitAt,
      PhysicalRegulatedLoopAreaConfinementAt,
      PhysicalRegulatedGaugeLoopSetupAt,
      physicalCreutzCrossoverClaimedPhaseTransitionControl,
      physicalCreutzContinuumLimitClaimedTakenControl,
      physicalCreutzContinuumConfinementClaimedControl,
      physicalCreutzCoexistenceClaimedProvedControl,
      physicalCreutz1980ContinuumEvidenceReadout,
      physicalCreutz1980FiniteLoopFitReadout]

theorem strong_surface_expansion_and_su2_sampling_are_distinct_regulated_mechanisms :
    PhysicalWilsonStrongCouplingAreaAt
        physicalWilson1974StrongSurfaceReadout ∧
      PhysicalCreutzFiniteSquareLoopFitAt
          physicalCreutz1980FiniteLoopFitReadout ∧
        physicalWilson1974StrongSurfaceReadout.derivation ≠
            physicalCreutz1980FiniteLoopFitReadout.derivation ∧
          physicalWilson1974StrongSurfaceReadout.gaugeGroup ≠
              physicalCreutz1980FiniteLoopFitReadout.gaugeGroup ∧
            physicalWilson1974StrongSurfaceReadout.strongCouplingExpansionControlled =
                true ∧
              physicalCreutz1980FiniteLoopFitReadout.strongCouplingExpansionControlled =
                  false ∧
                physicalCreutz1980FiniteLoopFitReadout.conditionalHeatBathSamplesEntireGroup =
                    true := by
  exact
    ⟨physical_wilson_strong_coupling_surface_area_law_is_nonvacuous,
      physical_creutz_finite_su2_square_loop_fit_is_nonvacuous,
      by decide, by decide, rfl, rfl, rfl⟩

/--
Wilson and Creutz retain different compact gauge groups and analytic versus
sampling mechanisms. Even with completed regulated confinement and both
independently sourced child explanations, a missing paper-local argument
connecting finite gauge invariance to the selected loop calculation remains
logically unavailable.
-/
theorem
    completed_finite_gauge_confinement_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    physicalWilson1974StrongSurfaceReadout.gaugeGroup ≠
        physicalCreutz1980FiniteLoopFitReadout.gaugeGroup ∧
      physicalWilson1974StrongSurfaceReadout.derivation ≠
          physicalCreutz1980FiniteLoopFitReadout.derivation ∧
        physicalWilson1974StrongSurfaceReadout.minimalSurfacePlaquetteCount =
            12 ∧
          physicalCreutz1980FiniteLoopFitReadout.latticeSiteCount =
              10000 ∧
            (completeFiniteGaugeSupportedLoopAreaRoute
              |>.NonvacuousFiniteGaugeSupportedLoopAreaConfinementAt
                FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits
                  () () true false () () () () ()) ∧
              (FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits
                |>.DirectSourceStructuralFiniteRegulatorGaugeInvarianceExplanationAt
                  FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits.selectedCalculation
                    () (fun _ : Unit => True)) ∧
                (completeFiniteGaugeSupportedLoopAreaRoute
                  |>.SourceStructuralLoopAreaConfinementExplanationAt
                    completeFiniteGaugeSupportedLoopAreaModel
                      () (fun _ : Unit => True)) ∧
                  ¬(completeFiniteGaugeSupportedLoopAreaRoute
                    |>.SourceSensitiveFiniteGaugeSupportedLoopAreaConfinementAt
                      FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits
                      FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits.selectedCalculation
                      completeFiniteGaugeSupportedLoopAreaModel
                        () (fun _ : Unit => True)
                        () (fun _ : Unit => True)
                        () (fun _ : Unit => False)) := by
  have gaugeEstablished := completeFiniteGaugeRoute
  have gaugeExplanation :
      FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits
        |>.DirectSourceStructuralFiniteRegulatorGaugeInvarianceExplanationAt
          FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits.selectedCalculation
            () (fun _ : Unit => True) := by
    simpa [FiniteRegulatorGaugeInvarianceContext.selectedCalculation] using
      (FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits
        |>.source_derivation_and_applicable_route_realize_source_structural_finite_regulator_gauge_invariance_explanation
          () (fun _ : Unit => True) trivial
            (FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits
              |>.established_route_exposes_complete_route gaugeEstablished))
  have supported :=
    complete_finite_gauge_and_loop_route_realizes_nonvacuous_finite_gauge_supported_confinement
  have loopEstablished :
      completeFiniteGaugeSupportedLoopAreaRoute
        |>.EstablishedLoopAreaConfinementAt () () () () () () := by
    exact ⟨⟨rfl, trivial, trivial, trivial, trivial⟩,
      trivial, trivial, trivial⟩
  have loopExplanation :
      completeFiniteGaugeSupportedLoopAreaRoute
        |>.SourceStructuralLoopAreaConfinementExplanationAt
          completeFiniteGaugeSupportedLoopAreaModel
            () (fun _ : Unit => True) := by
    simpa [completeFiniteGaugeSupportedLoopAreaModel,
      LoopAreaConfinementContext.selectedCalculation] using
      (completeFiniteGaugeSupportedLoopAreaRoute
        |>.source_derivation_and_applicable_route_realize_source_structural_loop_area_confinement_explanation
          () (fun _ : Unit => True) trivial
            (completeFiniteGaugeSupportedLoopAreaRoute
              |>.established_route_exposes_complete_route loopEstablished))
  refine ⟨by decide, by decide, rfl, rfl,
    supported, gaugeExplanation, loopExplanation, ?_⟩
  intro composition
  exact
    completeFiniteGaugeSupportedLoopAreaRoute
      |>.source_sensitive_finite_gauge_loop_confinement_exposes_handoff_derivation
        FiniteRegulatorGaugeInvarianceContext.Countermodels.invariantOnIncompleteOrbits
          composition

theorem lattice_confinement_source_overclaims_remain_epistemically_open :
    physicalLoopAreaInterpretationPossibility.TentativeAt
        physicalLoopAreaInterpretationEstablishment
          .finiteCutoffGaugeInvarianceAutomaticallyGivesAnAreaLaw
            .wilson1974StrongCouplingSurfaceExpansion ∧
      physicalLoopAreaInterpretationPossibility.TentativeAt
          physicalLoopAreaInterpretationEstablishment
            .onePlaquetteContributionAutomaticallyTilesAnyLoop
              .wilson1974StrongCouplingSurfaceExpansion ∧
        physicalLoopAreaInterpretationPossibility.TentativeAt
            physicalLoopAreaInterpretationEstablishment
              .expectedCorrectionExponentWasProved
                .wilson1974StrongCouplingSurfaceExpansion ∧
          physicalLoopAreaInterpretationPossibility.TentativeAt
              physicalLoopAreaInterpretationEstablishment
                .dynamicalQuarksCanNeverScreenAStaticString
                  .wilson1974StrongCouplingSurfaceExpansion ∧
            physicalLoopAreaInterpretationPossibility.TentativeAt
                physicalLoopAreaInterpretationEstablishment
                  .finiteVolumeMonteCarloProvesAnAsymptoticAreaLaw
                    .creutz1980SU2MonteCarloLoopFit ∧
              physicalLoopAreaInterpretationPossibility.TentativeAt
                  physicalLoopAreaInterpretationEstablishment
                    .weakCouplingAreaCoefficientIsAlwaysAccuratelyExtractable
                      .creutz1980SU2MonteCarloLoopFit ∧
                physicalLoopAreaInterpretationPossibility.TentativeAt
                    physicalLoopAreaInterpretationEstablishment
                      .noObservedTransitionProvesNoTransitionAtAnyCoupling
                        .creutz1980SU2MonteCarloLoopFit ∧
                  physicalLoopAreaInterpretationPossibility.TentativeAt
                      physicalLoopAreaInterpretationEstablishment
                        .scalingEvidenceProvesContinuumConfinement
                          .creutz1980SU2MonteCarloLoopFit ∧
                    physicalLoopAreaInterpretationPossibility.TentativeAt
                        physicalLoopAreaInterpretationEstablishment
                          .latticeSurfacesAreAlreadyEquivalentToContinuumStrings
                            .wilson1974StrongCouplingSurfaceExpansion ∧
                      physicalLoopAreaInterpretationPossibility.TentativeAt
                          physicalLoopAreaInterpretationEstablishment
                            .suggestiveConfinementAndAsymptoticFreedomIsAProof
                              .creutz1980SU2MonteCarloLoopFit := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalLoopAreaInterpretationPossibility,
    physicalLoopAreaInterpretationEstablishment]

theorem
    lattice_confinement_distinguishes_strong_surface_tiling_su2_finite_loop_fits_screening_and_continuum_scope :
    PhysicalWilsonStrongCouplingAreaAt
        physicalWilson1974StrongSurfaceReadout ∧
      PhysicalWilsonExpectedCorrectionAt
          physicalWilson1974StrongSurfaceReadout ∧
        PhysicalWilsonDynamicalMatterScreeningAt
            physicalWilson1974DynamicalScreeningReadout ∧
          PhysicalCreutzFiniteSquareLoopFitAt
              physicalCreutz1980FiniteLoopFitReadout ∧
            PhysicalCreutzWeakCouplingFitLimitationAt
                physicalCreutz1980WeakCouplingFitReadout ∧
              PhysicalCreutzContinuumEvidenceAt
                  physicalCreutz1980ContinuumEvidenceReadout ∧
                physicalWilson1974StrongSurfaceReadout.minimalSurfacePlaquetteCount =
                    12 ∧
                  physicalCreutz1980FiniteLoopFitReadout.latticeSiteCount =
                      10000 ∧
                    physicalCreutz1980FiniteLoopFitReadout.fitAreaCoefficient =
                        1 / 8 ∧
                      physicalCreutz1980ContinuumEvidenceReadout.continuumConfinementEstablished =
                        false := by
  exact
    ⟨physical_wilson_strong_coupling_surface_area_law_is_nonvacuous,
      physical_wilson_expected_correction_is_nonvacuous,
      physical_wilson_dynamical_matter_screening_is_nonvacuous,
      physical_creutz_finite_su2_square_loop_fit_is_nonvacuous,
      physical_creutz_weak_coupling_fit_limit_is_nonvacuous,
      physical_creutz_continuum_scaling_evidence_is_nonvacuous,
      rfl, rfl,
      by norm_num [physicalCreutz1980FiniteLoopFitReadout],
      rfl⟩

end Countermodels

end LoopAreaConfinementContext

end PhysicsLogic.Framework
