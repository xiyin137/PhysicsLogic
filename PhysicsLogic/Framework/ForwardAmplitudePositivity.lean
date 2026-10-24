import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Forward-Amplitude Positivity

Adams et al. 2006 and Komargodski-Schwimmer 2011 independently use the
same narrow dispersive inference. A selected low-energy coefficient is
identified in a forward elastic amplitude. Analyticity, crossing, an
appropriate high-energy bound, and controlled infrared behavior justify a
dispersion relation. The optical theorem identifies its discontinuity with
a nonnegative total cross section, while a nonzero channel makes the
weighted integral strictly positive. The dispersion relation then makes the
selected low-energy coefficient strictly positive.

The framework does not identify the particles, the coefficient, the
infrared control, or the physical interpretation of a wrong sign. Superluminality,
anomaly matching, RG monotonicity, UV-completion claims, and model-specific
normalizations remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uChannel uAmplitude uCoefficient uSpectral uRegime uDerivation uTheory uWorld

/--
Proof-free data selected from one forward-amplitude argument. Besides the five
selected indices, the model retains exactly the fourteen proposition-valued
relation families used by the positivity route. It carries no proof that any
setup, calculation, bridge, or positivity conclusion is true.
-/
structure ForwardAmplitudePositivityModel
    (Channel : Type uChannel)
    (Amplitude : Type uAmplitude)
    (Coefficient : Type uCoefficient)
    (SpectralData : Type uSpectral)
    (Regime : Type uRegime) where
  channel : Channel
  amplitude : Amplitude
  coefficient : Coefficient
  spectralData : SpectralData
  regime : Regime
  validity : ValidityContext Channel Regime
  selectedForwardElasticChannelAt :
    Channel → Regime → Prop
  amplitudeDescribesChannelAt :
    Amplitude → Channel → Regime → Prop
  lowEnergyCoefficientOfAt :
    Coefficient → Amplitude → Channel → Regime → Prop
  infraredBehaviorControlledAt :
    Amplitude → Channel → Regime → Prop
  analyticContinuationOffPhysicalCutsAt :
    Amplitude → Channel → Regime → Prop
  crossingControlsOppositeCutsAt :
    Amplitude → Channel → Regime → Prop
  highEnergyBoundClosesContourAt :
    Amplitude → Channel → Regime → Prop
  dispersionRelationRelatesAt :
    Amplitude → Coefficient → SpectralData → Channel → Regime → Prop
  opticalTheoremRelatesAt :
    Amplitude → SpectralData → Channel → Regime → Prop
  spectralWeightNonnegativeAt :
    SpectralData → Channel → Regime → Prop
  spectralWeightNonzeroAt :
    SpectralData → Channel → Regime → Prop
  weightedDispersiveIntegralPositiveAt :
    SpectralData → Channel → Regime → Prop
  selectedCoefficientPositiveAt :
    Coefficient → Channel → Regime → Prop

/-- Typed analytic, dispersive, and unitarity data for one forward channel. -/
structure ForwardDispersiveConstraint
    (Channel : Type uChannel)
    (Amplitude : Type uAmplitude)
    (Coefficient : Type uCoefficient)
    (SpectralData : Type uSpectral)
    (Regime : Type uRegime) where
  channel : Channel
  amplitude : Amplitude
  coefficient : Coefficient
  spectralData : SpectralData
  regime : Regime

/--
Proof-free source constraint for one paper-local forward-positivity
derivation. It retains the exact shared model, a typed derivation token, and
the paper-owned realization relation, but no proof that the derivation obtains
and no positive-coefficient result.
-/
structure ForwardAmplitudePositivitySourceConstraint
    (Channel : Type uChannel)
    (Amplitude : Type uAmplitude)
    (Coefficient : Type uCoefficient)
    (SpectralData : Type uSpectral)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    ForwardAmplitudePositivityModel
      Channel Amplitude Coefficient SpectralData Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected low-energy coefficient, identified with one forward amplitude
and asserted positive in one channel and regime.
-/
structure PositiveForwardCoefficientPhenomenon
    (Channel : Type uChannel)
    (Amplitude : Type uAmplitude)
    (Coefficient : Type uCoefficient)
    (Regime : Type uRegime) where
  channel : Channel
  amplitude : Amplitude
  coefficient : Coefficient
  regime : Regime

namespace ForwardAmplitudePositivityModel

variable
  {Channel : Type uChannel}
  {Amplitude : Type uAmplitude}
  {Coefficient : Type uCoefficient}
  {SpectralData : Type uSpectral}
  {Regime : Type uRegime}

/--
The complete inhabited forward-amplitude positivity route, stated directly at
one model. Every setup relation, dispersive input, unitarity/spectral input,
strictly positive weighted integral, and positive selected coefficient holds
at the same selected channel, amplitude, coefficient, spectral data, and
regime.
-/
def NonvacuousForwardAmplitudePositivityAt
    (model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime) : Prop :=
  model.validity.validAt model.channel model.regime ∧
    model.selectedForwardElasticChannelAt
        model.channel model.regime ∧
      model.amplitudeDescribesChannelAt
          model.amplitude model.channel model.regime ∧
        model.lowEnergyCoefficientOfAt
            model.coefficient model.amplitude model.channel model.regime ∧
          model.infraredBehaviorControlledAt
              model.amplitude model.channel model.regime ∧
            model.analyticContinuationOffPhysicalCutsAt
                model.amplitude model.channel model.regime ∧
              model.crossingControlsOppositeCutsAt
                  model.amplitude model.channel model.regime ∧
                model.highEnergyBoundClosesContourAt
                    model.amplitude model.channel model.regime ∧
                  model.dispersionRelationRelatesAt
                      model.amplitude model.coefficient model.spectralData
                        model.channel model.regime ∧
                    model.opticalTheoremRelatesAt
                        model.amplitude model.spectralData
                          model.channel model.regime ∧
                      model.spectralWeightNonnegativeAt
                          model.spectralData model.channel model.regime ∧
                        model.spectralWeightNonzeroAt
                            model.spectralData model.channel model.regime ∧
                          model.weightedDispersiveIntegralPositiveAt
                              model.spectralData model.channel model.regime ∧
                            model.selectedCoefficientPositiveAt
                              model.coefficient model.channel model.regime

/-- The selected forward dispersive constraint as typed data. -/
def selectedForwardDispersiveConstraint
    (model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime) :
    ForwardDispersiveConstraint
      Channel Amplitude Coefficient SpectralData Regime where
  channel := model.channel
  amplitude := model.amplitude
  coefficient := model.coefficient
  spectralData := model.spectralData
  regime := model.regime

/-- The exact selected model paired with one paper-local derivation. -/
def selectedForwardAmplitudePositivitySourceConstraint
    (model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ForwardAmplitudePositivitySourceConstraint
      Channel Amplitude Coefficient SpectralData Regime Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected positive low-energy coefficient whose structure is explained. -/
def selectedPositiveForwardCoefficientPhenomenon
    (model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime) :
    PositiveForwardCoefficientPhenomenon
      Channel Amplitude Coefficient Regime where
  channel := model.channel
  amplitude := model.amplitude
  coefficient := model.coefficient
  regime := model.regime

end ForwardAmplitudePositivityModel

structure ForwardAmplitudePositivityTheory
    (Theory : Type uTheory)
    (Channel : Type uChannel)
    (Amplitude : Type uAmplitude)
    (Coefficient : Type uCoefficient)
    (SpectralData : Type uSpectral)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    ForwardAmplitudePositivityModel
      Channel Amplitude Coefficient SpectralData Regime

structure ForwardAmplitudePositivityWorld
    (World : Type uWorld)
    (Channel : Type uChannel)
    (Amplitude : Type uAmplitude)
    (Coefficient : Type uCoefficient)
    (SpectralData : Type uSpectral)
    (Regime : Type uRegime) where
  world : World
  model :
    ForwardAmplitudePositivityModel
      Channel Amplitude Coefficient SpectralData Regime

inductive ForwardAmplitudePositivityClaim where
  | selectedForwardAmplitudePositivitySemantics
  | selectedForwardChannelSetup
  | infraredBehaviorControlled
  | analyticContinuation
  | crossingControl
  | highEnergyBound
  | dispersionRelation
  | opticalTheorem
  | spectralWeightNonnegative
  | spectralWeightNonzero
  | weightedIntegralPositive
  | coefficientPositive
  | routeApplicable
  | establishedForwardAmplitudePositivity
  | nonvacuousForwardAmplitudePositivity
deriving DecidableEq, Repr

structure ForwardAmplitudePositivityInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Channel : Type uChannel)
    (Amplitude : Type uAmplitude)
    (Coefficient : Type uCoefficient)
    (SpectralData : Type uSpectral)
    (Regime : Type uRegime) where
  theoryUsesForwardAmplitudeModel :
    Theory →
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime →
      Prop
  forwardAmplitudeModelRepresentsWorld :
    ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime →
      World → Prop
  theoryClaim :
    Theory →
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime →
      ForwardAmplitudePositivityClaim → Prop
  physicalClaim :
    World →
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime →
      ForwardAmplitudePositivityClaim → Prop

/--
Shared relational semantics for the repeated dispersive positivity
inference. Exact integral formulas and coefficient normalizations belong in
paper-local adapters.
-/
structure ForwardAmplitudePositivityContext
    (Channel : Type uChannel)
    (Amplitude : Type uAmplitude)
    (Coefficient : Type uCoefficient)
    (SpectralData : Type uSpectral)
    (Regime : Type uRegime) where
  selectedChannel : Channel
  selectedAmplitude : Amplitude
  selectedCoefficient : Coefficient
  selectedSpectralData : SpectralData
  selectedRegime : Regime
  validity : ValidityContext Channel Regime
  selectedForwardElasticChannelAt :
    Channel → Regime → Prop
  amplitudeDescribesChannelAt :
    Amplitude → Channel → Regime → Prop
  lowEnergyCoefficientOfAt :
    Coefficient → Amplitude → Channel → Regime → Prop
  infraredBehaviorControlledAt :
    Amplitude → Channel → Regime → Prop
  analyticContinuationOffPhysicalCutsAt :
    Amplitude → Channel → Regime → Prop
  crossingControlsOppositeCutsAt :
    Amplitude → Channel → Regime → Prop
  highEnergyBoundClosesContourAt :
    Amplitude → Channel → Regime → Prop
  dispersionRelationRelatesAt :
    Amplitude → Coefficient → SpectralData → Channel → Regime → Prop
  opticalTheoremRelatesAt :
    Amplitude → SpectralData → Channel → Regime → Prop
  spectralWeightNonnegativeAt :
    SpectralData → Channel → Regime → Prop
  spectralWeightNonzeroAt :
    SpectralData → Channel → Regime → Prop
  weightedDispersiveIntegralPositiveAt :
    SpectralData → Channel → Regime → Prop
  selectedCoefficientPositiveAt :
    Coefficient → Channel → Regime → Prop

namespace ForwardAmplitudePositivityContext

variable
  {Channel : Type uChannel}
  {Amplitude : Type uAmplitude}
  {Coefficient : Type uCoefficient}
  {SpectralData : Type uSpectral}
  {Regime : Type uRegime}
  (context :
    ForwardAmplitudePositivityContext
      Channel Amplitude Coefficient SpectralData Regime)

def modelAt
    (channel : Channel)
    (amplitude : Amplitude)
    (coefficient : Coefficient)
    (spectralData : SpectralData)
    (regime : Regime) :
    ForwardAmplitudePositivityModel
      Channel Amplitude Coefficient SpectralData Regime where
  channel := channel
  amplitude := amplitude
  coefficient := coefficient
  spectralData := spectralData
  regime := regime
  validity := context.validity
  selectedForwardElasticChannelAt :=
    context.selectedForwardElasticChannelAt
  amplitudeDescribesChannelAt := context.amplitudeDescribesChannelAt
  lowEnergyCoefficientOfAt := context.lowEnergyCoefficientOfAt
  infraredBehaviorControlledAt := context.infraredBehaviorControlledAt
  analyticContinuationOffPhysicalCutsAt :=
    context.analyticContinuationOffPhysicalCutsAt
  crossingControlsOppositeCutsAt := context.crossingControlsOppositeCutsAt
  highEnergyBoundClosesContourAt := context.highEnergyBoundClosesContourAt
  dispersionRelationRelatesAt := context.dispersionRelationRelatesAt
  opticalTheoremRelatesAt := context.opticalTheoremRelatesAt
  spectralWeightNonnegativeAt := context.spectralWeightNonnegativeAt
  spectralWeightNonzeroAt := context.spectralWeightNonzeroAt
  weightedDispersiveIntegralPositiveAt :=
    context.weightedDispersiveIntegralPositiveAt
  selectedCoefficientPositiveAt := context.selectedCoefficientPositiveAt

/--
The unique forward-positivity model fixed by the context's five selected
physical values and fourteen route-used relation families.
-/
def selectedModel :
    ForwardAmplitudePositivityModel
      Channel Amplitude Coefficient SpectralData Regime :=
  context.modelAt context.selectedChannel context.selectedAmplitude
    context.selectedCoefficient context.selectedSpectralData
      context.selectedRegime

/--
Exact selected semantics is equality with the context-owned model, not a model
reconstructed from a candidate's own five indices. This does not assert any
route premise or positivity conclusion.
-/
def SelectedForwardAmplitudePositivitySemanticsAt
    (model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime) : Prop :=
  model = context.selectedModel

def SelectedForwardChannelSetupAt
    (channel : Channel)
    (amplitude : Amplitude)
    (coefficient : Coefficient)
    (regime : Regime) : Prop :=
  context.validity.validAt channel regime ∧
    context.selectedForwardElasticChannelAt channel regime ∧
      context.amplitudeDescribesChannelAt amplitude channel regime ∧
        context.lowEnergyCoefficientOfAt
          coefficient amplitude channel regime

/--
The exactly selected forward-scattering model together with the physical
channel, amplitude, and low-energy coefficient assignment needed before any
dispersion or unitarity calculation is used.
-/
def SelectedForwardAmplitudePositivitySetupAt
    (model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime) : Prop :=
  context.SelectedForwardAmplitudePositivitySemanticsAt model ∧
    context.SelectedForwardChannelSetupAt
      model.channel model.amplitude model.coefficient model.regime

def AnalyticDispersionCalculationAt
    (channel : Channel)
    (amplitude : Amplitude)
    (coefficient : Coefficient)
    (spectralData : SpectralData)
    (regime : Regime) : Prop :=
  context.SelectedForwardChannelSetupAt
      channel amplitude coefficient regime →
    context.infraredBehaviorControlledAt amplitude channel regime ∧
      context.analyticContinuationOffPhysicalCutsAt
          amplitude channel regime ∧
        context.crossingControlsOppositeCutsAt
            amplitude channel regime ∧
          context.highEnergyBoundClosesContourAt
              amplitude channel regime ∧
            context.dispersionRelationRelatesAt
              amplitude coefficient spectralData channel regime

def UnitaritySpectralCalculationAt
    (channel : Channel)
    (amplitude : Amplitude)
    (coefficient : Coefficient)
    (spectralData : SpectralData)
    (regime : Regime) : Prop :=
  context.SelectedForwardChannelSetupAt
      channel amplitude coefficient regime →
    context.opticalTheoremRelatesAt
        amplitude spectralData channel regime ∧
      context.spectralWeightNonnegativeAt
          spectralData channel regime ∧
        context.spectralWeightNonzeroAt
            spectralData channel regime ∧
          context.weightedDispersiveIntegralPositiveAt
            spectralData channel regime

/--
The exact paper-local sum rule and sign algebra are imported through this
bridge. It is intentionally not inferred from a bare citation or from
analyticity alone.
-/
def PositiveIntegralCoefficientBridgeAt
    (channel : Channel)
    (amplitude : Amplitude)
    (coefficient : Coefficient)
    (spectralData : SpectralData)
    (regime : Regime) : Prop :=
  context.dispersionRelationRelatesAt
      amplitude coefficient spectralData channel regime →
    context.weightedDispersiveIntegralPositiveAt
        spectralData channel regime →
      context.selectedCoefficientPositiveAt
        coefficient channel regime

def ForwardAmplitudePositivityRouteApplicableAt
    (channel : Channel)
    (amplitude : Amplitude)
    (coefficient : Coefficient)
    (spectralData : SpectralData)
    (regime : Regime) : Prop :=
  context.SelectedForwardAmplitudePositivitySemanticsAt
      (context.modelAt channel amplitude coefficient spectralData regime) ∧
    context.SelectedForwardChannelSetupAt
        channel amplitude coefficient regime ∧
      context.AnalyticDispersionCalculationAt
          channel amplitude coefficient spectralData regime ∧
        context.UnitaritySpectralCalculationAt
            channel amplitude coefficient spectralData regime ∧
          context.PositiveIntegralCoefficientBridgeAt
            channel amplitude coefficient spectralData regime

def EstablishedForwardAmplitudePositivityAt
    (channel : Channel)
    (amplitude : Amplitude)
    (coefficient : Coefficient)
    (spectralData : SpectralData)
    (regime : Regime) : Prop :=
  context.SelectedForwardAmplitudePositivitySemanticsAt
      (context.modelAt channel amplitude coefficient spectralData regime) ∧
    ((context.modelAt channel amplitude coefficient spectralData regime)
      |>.NonvacuousForwardAmplitudePositivityAt)

/--
Structural-explanation semantics for the complete forward dispersive route.
A candidate satisfies the typed constraint only when the exact selected
forward setup, analytic branch, unitarity/spectral branch, and sign bridge are
applicable. A positive coefficient label alone is therefore insufficient.
-/
def toStructuralExplanationContext
    (model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime) :
    StructuralExplanationContext
      (ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime)
      (ForwardDispersiveConstraint
        Channel Amplitude Coefficient SpectralData Regime)
      (PositiveForwardCoefficientPhenomenon
        Channel Amplitude Coefficient Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = candidate.selectedForwardDispersiveConstraint ∧
        regime = candidate.regime ∧
          context.SelectedForwardAmplitudePositivitySemanticsAt candidate ∧
            context.ForwardAmplitudePositivityRouteApplicableAt
              candidate.channel candidate.amplitude candidate.coefficient
                candidate.spectralData candidate.regime
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = candidate.selectedPositiveForwardCoefficientPhenomenon ∧
        regime = candidate.regime ∧
          context.lowEnergyCoefficientOfAt
              phenomenon.coefficient phenomenon.amplitude phenomenon.channel
                regime ∧
            context.selectedCoefficientPositiveAt
              phenomenon.coefficient phenomenon.channel regime

/--
Source-sensitive structural semantics. The exact ordinary dispersive route
must hold, and the selected paper-local derivation must independently obtain.
The positive-coefficient phenomenon remains the same shared physical output.
-/
def toSourceStructuralExplanationContext
    (model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime)
      (ForwardAmplitudePositivitySourceConstraint
        Channel Amplitude Coefficient SpectralData Regime Derivation)
      (PositiveForwardCoefficientPhenomenon
        Channel Amplitude Coefficient Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedForwardAmplitudePositivitySourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedForwardDispersiveConstraint regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- The complete selected route structurally explains coefficient positivity. -/
def DirectStructuralForwardCoefficientPositivityAt
    (model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedPositiveForwardCoefficientPhenomenon model.regime

/-- Structural explanation retaining one realized paper-local derivation. -/
def SourceStructuralForwardCoefficientPositivityAt
    (model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedPositiveForwardCoefficientPhenomenon model.regime

def claimHoldsAt
    (model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime) :
    ForwardAmplitudePositivityClaim → Prop
  | .selectedForwardAmplitudePositivitySemantics =>
      context.SelectedForwardAmplitudePositivitySemanticsAt model
  | .selectedForwardChannelSetup =>
      context.SelectedForwardChannelSetupAt
        model.channel model.amplitude model.coefficient model.regime
  | .infraredBehaviorControlled =>
      context.infraredBehaviorControlledAt
        model.amplitude model.channel model.regime
  | .analyticContinuation =>
      context.analyticContinuationOffPhysicalCutsAt
        model.amplitude model.channel model.regime
  | .crossingControl =>
      context.crossingControlsOppositeCutsAt
        model.amplitude model.channel model.regime
  | .highEnergyBound =>
      context.highEnergyBoundClosesContourAt
        model.amplitude model.channel model.regime
  | .dispersionRelation =>
      context.dispersionRelationRelatesAt
        model.amplitude model.coefficient model.spectralData
          model.channel model.regime
  | .opticalTheorem =>
      context.opticalTheoremRelatesAt
        model.amplitude model.spectralData model.channel model.regime
  | .spectralWeightNonnegative =>
      context.spectralWeightNonnegativeAt
        model.spectralData model.channel model.regime
  | .spectralWeightNonzero =>
      context.spectralWeightNonzeroAt
        model.spectralData model.channel model.regime
  | .weightedIntegralPositive =>
      context.weightedDispersiveIntegralPositiveAt
        model.spectralData model.channel model.regime
  | .coefficientPositive =>
      context.selectedCoefficientPositiveAt
        model.coefficient model.channel model.regime
  | .routeApplicable =>
      context.ForwardAmplitudePositivityRouteApplicableAt
        model.channel model.amplitude model.coefficient
          model.spectralData model.regime
  | .establishedForwardAmplitudePositivity =>
      context.EstablishedForwardAmplitudePositivityAt
        model.channel model.amplitude model.coefficient
          model.spectralData model.regime
  | .nonvacuousForwardAmplitudePositivity =>
      model.NonvacuousForwardAmplitudePositivityAt

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime) :
    ForwardAmplitudePositivityTheory
      Theory Channel Amplitude Coefficient SpectralData Regime :=
  ⟨theory, model⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime) :
    ForwardAmplitudePositivityWorld
      World Channel Amplitude Coefficient SpectralData Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ForwardAmplitudePositivityInterpretation
        Theory World Channel Amplitude Coefficient SpectralData Regime) :
    TheoryModelContext
      (ForwardAmplitudePositivityWorld
        World Channel Amplitude Coefficient SpectralData Regime)
      (ForwardAmplitudePositivityTheory
        Theory Channel Amplitude Coefficient SpectralData Regime)
      (ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime)
      ForwardAmplitudePositivityClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedForwardAmplitudePositivitySetupAt model ∧
        interpretation.theoryUsesForwardAmplitudeModel theory.theory model
  represents model world _scope :=
    model = world.model ∧
      context.SelectedForwardAmplitudePositivitySetupAt model ∧
        interpretation.forwardAmplitudeModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.claimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesForwardAmplitudeModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.forwardAmplitudeModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ForwardAmplitudePositivityInterpretation
        Theory World Channel Amplitude Coefficient SpectralData Regime)
    (theory : Theory)
    (world : World)
    (channel : Channel)
    (amplitude : Amplitude)
    (coefficient : Coefficient)
    (spectralData : SpectralData)
    (regime : Regime) : Prop :=
  let model :=
    context.modelAt channel amplitude coefficient spectralData regime
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (theoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (worldAt world model) ())

/--
Ground an exactly selected, physically instantiated forward channel through
paper-local theory use, world representation, and conditional claim transfer.
No analyticity, crossing, high-energy bound, dispersion relation, optical
theorem, spectral-weight premise, sign bridge, route, or positivity conclusion
is used.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ForwardAmplitudePositivityInterpretation
        Theory World Channel Amplitude Coefficient SpectralData Regime)
    {theory : Theory}
    {world : World}
    {channel : Channel}
    {amplitude : Amplitude}
    {coefficient : Coefficient}
    {spectralData : SpectralData}
    {regime : Regime}
    (selectedSetup :
      context.SelectedForwardAmplitudePositivitySetupAt
        (context.modelAt
          channel amplitude coefficient spectralData regime))
    (theoryUse :
      interpretation.theoryUsesForwardAmplitudeModel theory
        (context.modelAt
          channel amplitude coefficient spectralData regime))
    (worldRepresentation :
      interpretation.forwardAmplitudeModelRepresentsWorld
        (context.modelAt
          channel amplitude coefficient spectralData regime)
        world)
    (theoryTransfer :
      ∀ claim,
        context.claimHoldsAt
            (context.modelAt
              channel amplitude coefficient spectralData regime)
            claim →
          interpretation.theoryClaim theory
            (context.modelAt
              channel amplitude coefficient spectralData regime)
            claim)
    (worldTransfer :
      ∀ claim,
        context.claimHoldsAt
            (context.modelAt
              channel amplitude coefficient spectralData regime)
            claim →
          interpretation.physicalClaim world
            (context.modelAt
              channel amplitude coefficient spectralData regime)
            claim) :
    context.TheoryModelGroundingAt
      interpretation theory world channel amplitude coefficient spectralData
        regime := by
  let model :=
    context.modelAt channel amplitude coefficient spectralData regime
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (theoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (worldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim⟩

def TheoryModelGroundedForwardAmplitudePositivityAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ForwardAmplitudePositivityInterpretation
        Theory World Channel Amplitude Coefficient SpectralData Regime)
    (theory : Theory)
    (world : World)
    (channel : Channel)
    (amplitude : Amplitude)
    (coefficient : Coefficient)
    (spectralData : SpectralData)
    (regime : Regime) : Prop :=
  context.EstablishedForwardAmplitudePositivityAt
      channel amplitude coefficient spectralData regime ∧
    context.TheoryModelGroundingAt
      interpretation theory world channel amplitude coefficient
        spectralData regime

theorem applicable_route_establishes_forward_amplitude_positivity
    {channel : Channel}
    {amplitude : Amplitude}
    {coefficient : Coefficient}
    {spectralData : SpectralData}
    {regime : Regime}
    (applicable :
      context.ForwardAmplitudePositivityRouteApplicableAt
        channel amplitude coefficient spectralData regime) :
    context.EstablishedForwardAmplitudePositivityAt
      channel amplitude coefficient spectralData regime := by
  rcases applicable with
    ⟨selected, setup, analyticCalculation, unitarityCalculation, bridge⟩
  rcases analyticCalculation setup with
    ⟨regulated, analytic, crossing, bounded, dispersion⟩
  rcases unitarityCalculation setup with
    ⟨optical, nonnegative, nonzero, integralPositive⟩
  have coefficientPositive := bridge dispersion integralPositive
  rcases setup with ⟨validity, forwardChannel, describes, coefficientOf⟩
  exact
    ⟨selected, validity, forwardChannel, describes, coefficientOf,
      regulated, analytic, crossing, bounded, dispersion, optical,
      nonnegative, nonzero, integralPositive, coefficientPositive⟩

/--
The complete analytic, dispersive, and unitarity route is a satisfied
structural constraint necessitating positivity of the selected low-energy
coefficient. No paper-local interpretation of a wrong sign is included.
-/
theorem applicable_route_realizes_structural_forward_coefficient_positivity
    {model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime}
    (selected : context.SelectedForwardAmplitudePositivitySemanticsAt model)
    (applicable :
      context.ForwardAmplitudePositivityRouteApplicableAt
        model.channel model.amplitude model.coefficient model.spectralData
          model.regime) :
    context.DirectStructuralForwardCoefficientPositivityAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedForwardDispersiveConstraint
        model.selectedPositiveForwardCoefficientPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, selected, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _selectedModel, candidateRoute⟩
    rcases candidateRoute with
      ⟨_selected, setup, analyticCalculation, unitarityCalculation, bridge⟩
    rcases analyticCalculation setup with
      ⟨_regulated, _analytic, _crossing, _bounded, dispersion⟩
    rcases unitarityCalculation setup with
      ⟨_optical, _nonnegative, _nonzero, integralPositive⟩
    have coefficientPositive := bridge dispersion integralPositive
    rcases setup with
      ⟨_validity, _forwardChannel, _describes, coefficientOf⟩
    exact ⟨rfl, rfl, rfl, coefficientOf, coefficientPositive⟩

/--
A realized paper derivation and the raw applicable dispersive route explain
strict positivity without consuming an established or nonvacuous endpoint or
an ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_forward_coefficient_positivity
    {model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (selected : context.SelectedForwardAmplitudePositivitySemanticsAt model)
    (applicable :
      context.ForwardAmplitudePositivityRouteApplicableAt
        model.channel model.amplitude model.coefficient model.spectralData
          model.regime) :
    context.SourceStructuralForwardCoefficientPositivityAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedForwardAmplitudePositivitySourceConstraint
      sourceDerivation derivationObtains)
    model.selectedPositiveForwardCoefficientPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, selected, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryRegime, _selectedModel,
          candidateRoute⟩
    rcases candidateRoute with
      ⟨_selected, setup, analyticCalculation, unitarityCalculation, bridge⟩
    rcases analyticCalculation setup with
      ⟨_regulated, _analytic, _crossing, _bounded, dispersion⟩
    rcases unitarityCalculation setup with
      ⟨_optical, _nonnegative, _nonzero, integralPositive⟩
    have coefficientPositive := bridge dispersion integralPositive
    rcases setup with
      ⟨_validity, _forwardChannel, _describes, coefficientOf⟩
    exact ⟨rfl, rfl, rfl, coefficientOf, coefficientPositive⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_forward_coefficient_positivity_exposes_derivation
    {model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralForwardCoefficientPositivityAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary forward-
coefficient positivity explanation.
-/
theorem
    source_structural_forward_coefficient_positivity_entails_ordinary_explanation
    {model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralForwardCoefficientPositivityAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralForwardCoefficientPositivityAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  exact
    context.applicable_route_realizes_structural_forward_coefficient_positivity
      ordinarySatisfies.2.2.2.1 ordinarySatisfies.2.2.2.2

/-- Source-sensitive explanation entails the complete direct positivity route. -/
theorem
    source_structural_forward_coefficient_positivity_entails_nonvacuous_route
    {model :
      ForwardAmplitudePositivityModel
        Channel Amplitude Coefficient SpectralData Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralForwardCoefficientPositivityAt
        model sourceDerivation derivationObtains) :
    model.NonvacuousForwardAmplitudePositivityAt := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_sameModel, _sourceConstraint, _sourceRegime, _sourceRealized,
      _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
        selected, route⟩
  cases selected
  rcases route with
    ⟨_selected, setup, analyticCalculation, unitarityCalculation, bridge⟩
  rcases analyticCalculation setup with
    ⟨regulated, analytic, crossing, bounded, dispersion⟩
  rcases unitarityCalculation setup with
    ⟨optical, nonnegative, nonzero, integralPositive⟩
  have coefficientPositive := bridge dispersion integralPositive
  rcases setup with ⟨validity, forwardChannel, describes, coefficientOf⟩
  exact
    ⟨validity, forwardChannel, describes, coefficientOf,
      regulated, analytic, crossing, bounded, dispersion, optical,
      nonnegative, nonzero, integralPositive, coefficientPositive⟩

theorem established_positivity_iff_selected_nonvacuous
    {channel : Channel}
    {amplitude : Amplitude}
    {coefficient : Coefficient}
    {spectralData : SpectralData}
    {regime : Regime} :
    context.EstablishedForwardAmplitudePositivityAt
        channel amplitude coefficient spectralData regime ↔
      context.SelectedForwardAmplitudePositivitySemanticsAt
          (context.modelAt
            channel amplitude coefficient spectralData regime) ∧
        ((context.modelAt
          channel amplitude coefficient spectralData regime)
          |>.NonvacuousForwardAmplitudePositivityAt) :=
  Iff.rfl

/--
An established shared result exposes one direct inhabited dispersive
positivity model. Unlike the implication-valued calculation contracts, all
route premises and outputs hold together at the selected forward channel.
-/
theorem established_positivity_exhibits_nonvacuous_forward_amplitude_positivity
    {channel : Channel}
    {amplitude : Amplitude}
    {coefficient : Coefficient}
    {spectralData : SpectralData}
    {regime : Regime}
    (established :
      context.EstablishedForwardAmplitudePositivityAt
        channel amplitude coefficient spectralData regime) :
    (context.modelAt channel amplitude coefficient spectralData regime)
      |>.NonvacuousForwardAmplitudePositivityAt :=
  established.2

theorem established_positivity_exposes_complete_route
    {channel : Channel}
    {amplitude : Amplitude}
    {coefficient : Coefficient}
    {spectralData : SpectralData}
    {regime : Regime}
    (established :
      context.EstablishedForwardAmplitudePositivityAt
        channel amplitude coefficient spectralData regime) :
    context.ForwardAmplitudePositivityRouteApplicableAt
      channel amplitude coefficient spectralData regime := by
  rcases established with
    ⟨selected, validity, forwardChannel, describes, coefficientOf,
      regulated, analytic, crossing, bounded, dispersion, optical,
      nonnegative, nonzero, integralPositive, coefficientPositive⟩
  have setup :
      context.SelectedForwardChannelSetupAt
        channel amplitude coefficient regime :=
    ⟨validity, forwardChannel, describes, coefficientOf⟩
  exact
    ⟨selected, setup,
      fun _ => ⟨regulated, analytic, crossing, bounded, dispersion⟩,
      fun _ => ⟨optical, nonnegative, nonzero, integralPositive⟩,
      fun _ _ => coefficientPositive⟩

/-- An established positive coefficient reconstructs its explanation route. -/
theorem established_positivity_realizes_structural_forward_coefficient_positivity
    {channel : Channel}
    {amplitude : Amplitude}
    {coefficient : Coefficient}
    {spectralData : SpectralData}
    {regime : Regime}
    (established :
      context.EstablishedForwardAmplitudePositivityAt
        channel amplitude coefficient spectralData regime) :
    context.DirectStructuralForwardCoefficientPositivityAt
      (context.modelAt channel amplitude coefficient spectralData regime) :=
  context
    |>.applicable_route_realizes_structural_forward_coefficient_positivity
      established.1
      (context.established_positivity_exposes_complete_route established)

theorem established_positivity_exposes_dispersive_outputs
    {channel : Channel}
    {amplitude : Amplitude}
    {coefficient : Coefficient}
    {spectralData : SpectralData}
    {regime : Regime}
    (established :
      context.EstablishedForwardAmplitudePositivityAt
        channel amplitude coefficient spectralData regime) :
    context.dispersionRelationRelatesAt
        amplitude coefficient spectralData channel regime ∧
      context.weightedDispersiveIntegralPositiveAt
          spectralData channel regime ∧
        context.selectedCoefficientPositiveAt
          coefficient channel regime := by
  rcases established with
    ⟨_selected, _validity, _forwardChannel, _describes, _coefficientOf,
      _regulated, _analytic, _crossing, _bounded, dispersion, _optical,
      _nonnegative, _nonzero, integralPositive, coefficientPositive⟩
  exact ⟨dispersion, integralPositive, coefficientPositive⟩

theorem established_positivity_realizes_every_shared_claim
    {channel : Channel}
    {amplitude : Amplitude}
    {coefficient : Coefficient}
    {spectralData : SpectralData}
    {regime : Regime}
    (established :
      context.EstablishedForwardAmplitudePositivityAt
        channel amplitude coefficient spectralData regime) :
    ∀ claim,
      context.claimHoldsAt
        (context.modelAt channel amplitude coefficient spectralData regime)
          claim := by
  intro claim
  rcases established with
    ⟨selected, validity, forwardChannel, describes, coefficientOf,
      regulated, analytic, crossing, bounded, dispersion, optical,
      nonnegative, nonzero, integralPositive, coefficientPositive⟩
  have setup :
      context.SelectedForwardChannelSetupAt
        channel amplitude coefficient regime :=
    ⟨validity, forwardChannel, describes, coefficientOf⟩
  have analyticCalculation :
      context.AnalyticDispersionCalculationAt
        channel amplitude coefficient spectralData regime :=
    fun _ => ⟨regulated, analytic, crossing, bounded, dispersion⟩
  have unitarityCalculation :
      context.UnitaritySpectralCalculationAt
        channel amplitude coefficient spectralData regime :=
    fun _ => ⟨optical, nonnegative, nonzero, integralPositive⟩
  have bridge :
      context.PositiveIntegralCoefficientBridgeAt
        channel amplitude coefficient spectralData regime :=
    fun _ _ => coefficientPositive
  have route :
      context.ForwardAmplitudePositivityRouteApplicableAt
        channel amplitude coefficient spectralData regime :=
    ⟨selected, setup, analyticCalculation, unitarityCalculation, bridge⟩
  cases claim with
  | selectedForwardAmplitudePositivitySemantics => exact selected
  | selectedForwardChannelSetup => exact setup
  | infraredBehaviorControlled => exact regulated
  | analyticContinuation => exact analytic
  | crossingControl => exact crossing
  | highEnergyBound => exact bounded
  | dispersionRelation => exact dispersion
  | opticalTheorem => exact optical
  | spectralWeightNonnegative => exact nonnegative
  | spectralWeightNonzero => exact nonzero
  | weightedIntegralPositive => exact integralPositive
  | coefficientPositive => exact coefficientPositive
  | routeApplicable => exact route
  | establishedForwardAmplitudePositivity =>
      exact
        ⟨selected, validity, forwardChannel, describes, coefficientOf,
          regulated, analytic, crossing, bounded, dispersion, optical,
          nonnegative, nonzero, integralPositive, coefficientPositive⟩
  | nonvacuousForwardAmplitudePositivity =>
      exact
        ⟨validity, forwardChannel, describes, coefficientOf,
          regulated, analytic, crossing, bounded, dispersion, optical,
          nonnegative, nonzero, integralPositive, coefficientPositive⟩

theorem established_positivity_and_grounding_establish_grounded_positivity
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ForwardAmplitudePositivityInterpretation
        Theory World Channel Amplitude Coefficient SpectralData Regime)
    {theory : Theory}
    {world : World}
    {channel : Channel}
    {amplitude : Amplitude}
    {coefficient : Coefficient}
    {spectralData : SpectralData}
    {regime : Regime}
    (established :
      context.EstablishedForwardAmplitudePositivityAt
        channel amplitude coefficient spectralData regime)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world channel amplitude coefficient
          spectralData regime) :
    context.TheoryModelGroundedForwardAmplitudePositivityAt
      interpretation theory world channel amplitude coefficient
        spectralData regime :=
  ⟨established, grounding⟩

theorem grounded_positivity_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ForwardAmplitudePositivityInterpretation
        Theory World Channel Amplitude Coefficient SpectralData Regime)
    {theory : Theory}
    {world : World}
    {channel : Channel}
    {amplitude : Amplitude}
    {coefficient : Coefficient}
    {spectralData : SpectralData}
    {regime : Regime}
    (grounded :
      context.TheoryModelGroundedForwardAmplitudePositivityAt
        interpretation theory world channel amplitude coefficient
          spectralData regime) :
    context.EstablishedForwardAmplitudePositivityAt
      channel amplitude coefficient spectralData regime :=
  grounded.1

theorem grounded_positivity_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ForwardAmplitudePositivityInterpretation
        Theory World Channel Amplitude Coefficient SpectralData Regime)
    {theory : Theory}
    {world : World}
    {channel : Channel}
    {amplitude : Amplitude}
    {coefficient : Coefficient}
    {spectralData : SpectralData}
    {regime : Regime}
    (grounded :
      context.TheoryModelGroundedForwardAmplitudePositivityAt
        interpretation theory world channel amplitude coefficient
          spectralData regime) :
    context.TheoryModelGroundingAt
      interpretation theory world channel amplitude coefficient
        spectralData regime :=
  grounded.2

theorem grounded_positivity_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ForwardAmplitudePositivityInterpretation
        Theory World Channel Amplitude Coefficient SpectralData Regime)
    {theory : Theory}
    {world : World}
    {channel : Channel}
    {amplitude : Amplitude}
    {coefficient : Coefficient}
    {spectralData : SpectralData}
    {regime : Regime}
    (grounded :
      context.TheoryModelGroundedForwardAmplitudePositivityAt
        interpretation theory world channel amplitude coefficient
          spectralData regime) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (theoryAt theory
            (context.modelAt channel amplitude coefficient spectralData regime))
          claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (worldAt world
            (context.modelAt channel amplitude coefficient spectralData regime))
          claim () := by
  intro claim
  let model :=
    context.modelAt channel amplitude coefficient spectralData regime
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    context.established_positivity_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

/-- A reduced forward-channel readout keeps the infrared, analytic, contour,
unitarity, spectral, coefficient, interpretation, and grounding data
separate without identifying either paper's normalization. -/
structure ReducedForwardAmplitudeReadout where
  regulatorScaleSquaredValue : Real
  cutThresholdValue : Real
  infraredResidualValue : Real
  analyticContinuationResidualValue : Real
  crossingResidualValue : Real
  highEnergyBoundResidualValue : Real
  dispersionResidualValue : Real
  opticalTheoremResidualValue : Real
  crossSectionValue : Real
  spectralWeightValue : Real
  weightedIntegralValue : Real
  lowEnergyCoefficientValue : Real
  coefficientSignResidualValue : Real
  physicalInterpretationResidualValue : Real
  theoryUseResidualValue : Real
  modelWorldResidualValue : Real

def HasAnalyticForwardAmplitudeAt
    (readout : ReducedForwardAmplitudeReadout) : Prop :=
  0 <= readout.regulatorScaleSquaredValue /\
    0 < readout.cutThresholdValue /\
      readout.infraredResidualValue = 0 /\
        readout.analyticContinuationResidualValue = 0 /\
          readout.crossingResidualValue = 0

def HasClosedForwardDispersionAt
    (readout : ReducedForwardAmplitudeReadout) : Prop :=
  readout.highEnergyBoundResidualValue = 0 /\
    readout.dispersionResidualValue = 0

def HasUnitaritySpectralBranchAt
    (readout : ReducedForwardAmplitudeReadout) : Prop :=
  0 <= readout.crossSectionValue /\
    readout.spectralWeightValue = readout.crossSectionValue /\
      readout.opticalTheoremResidualValue = 0

def HasStrictForwardWeightAt
    (readout : ReducedForwardAmplitudeReadout) : Prop :=
  0 < readout.crossSectionValue /\
    0 < readout.spectralWeightValue /\
      0 < readout.weightedIntegralValue

def HasPositiveForwardCoefficientAt
    (readout : ReducedForwardAmplitudeReadout) : Prop :=
  0 < readout.lowEnergyCoefficientValue /\
    readout.coefficientSignResidualValue = 0

def HasCompleteForwardPositivityAt
    (readout : ReducedForwardAmplitudeReadout) : Prop :=
  HasAnalyticForwardAmplitudeAt readout /\
    HasClosedForwardDispersionAt readout /\
      HasUnitaritySpectralBranchAt readout /\
        HasStrictForwardWeightAt readout /\
          HasPositiveForwardCoefficientAt readout

def HasPhysicalForwardInterpretationAt
    (readout : ReducedForwardAmplitudeReadout) : Prop :=
  readout.physicalInterpretationResidualValue = 0

def HasForwardTheoryModelGroundingAt
    (readout : ReducedForwardAmplitudeReadout) : Prop :=
  readout.theoryUseResidualValue = 0 /\
    readout.modelWorldResidualValue = 0

def analyticForwardAmplitudeWithoutClosedContour :
    ReducedForwardAmplitudeReadout where
  regulatorScaleSquaredValue := 1
  cutThresholdValue := 4
  infraredResidualValue := 0
  analyticContinuationResidualValue := 0
  crossingResidualValue := 0
  highEnergyBoundResidualValue := 1
  dispersionResidualValue := 1
  opticalTheoremResidualValue := 1
  crossSectionValue := 0
  spectralWeightValue := 0
  weightedIntegralValue := 0
  lowEnergyCoefficientValue := 0
  coefficientSignResidualValue := 1
  physicalInterpretationResidualValue := 1
  theoryUseResidualValue := 1
  modelWorldResidualValue := 1

theorem analyticity_alone_does_not_supply_a_dispersion_relation :
    HasAnalyticForwardAmplitudeAt
        analyticForwardAmplitudeWithoutClosedContour /\
      ¬HasClosedForwardDispersionAt
        analyticForwardAmplitudeWithoutClosedContour := by
  norm_num [HasAnalyticForwardAmplitudeAt, HasClosedForwardDispersionAt,
    analyticForwardAmplitudeWithoutClosedContour]

def dispersiveForwardAmplitudeWithoutUnitarity :
    ReducedForwardAmplitudeReadout where
  regulatorScaleSquaredValue := 1
  cutThresholdValue := 4
  infraredResidualValue := 0
  analyticContinuationResidualValue := 0
  crossingResidualValue := 0
  highEnergyBoundResidualValue := 0
  dispersionResidualValue := 0
  opticalTheoremResidualValue := 1
  crossSectionValue := 1
  spectralWeightValue := 1
  weightedIntegralValue := 0
  lowEnergyCoefficientValue := 0
  coefficientSignResidualValue := 1
  physicalInterpretationResidualValue := 1
  theoryUseResidualValue := 1
  modelWorldResidualValue := 1

theorem a_dispersion_relation_without_unitarity_does_not_supply_positivity :
    HasAnalyticForwardAmplitudeAt
        dispersiveForwardAmplitudeWithoutUnitarity /\
      HasClosedForwardDispersionAt
          dispersiveForwardAmplitudeWithoutUnitarity /\
        ¬HasUnitaritySpectralBranchAt
            dispersiveForwardAmplitudeWithoutUnitarity /\
          ¬HasCompleteForwardPositivityAt
            dispersiveForwardAmplitudeWithoutUnitarity := by
  norm_num [HasAnalyticForwardAmplitudeAt, HasClosedForwardDispersionAt,
    HasUnitaritySpectralBranchAt, HasCompleteForwardPositivityAt,
    dispersiveForwardAmplitudeWithoutUnitarity]

def nonnegativeZeroForwardSpectralWeight :
    ReducedForwardAmplitudeReadout where
  regulatorScaleSquaredValue := 1
  cutThresholdValue := 4
  infraredResidualValue := 0
  analyticContinuationResidualValue := 0
  crossingResidualValue := 0
  highEnergyBoundResidualValue := 0
  dispersionResidualValue := 0
  opticalTheoremResidualValue := 0
  crossSectionValue := 0
  spectralWeightValue := 0
  weightedIntegralValue := 0
  lowEnergyCoefficientValue := 0
  coefficientSignResidualValue := 0
  physicalInterpretationResidualValue := 1
  theoryUseResidualValue := 1
  modelWorldResidualValue := 1

theorem nonnegative_spectral_weight_does_not_supply_strict_positivity :
    HasAnalyticForwardAmplitudeAt nonnegativeZeroForwardSpectralWeight /\
      HasClosedForwardDispersionAt nonnegativeZeroForwardSpectralWeight /\
        HasUnitaritySpectralBranchAt
            nonnegativeZeroForwardSpectralWeight /\
          ¬HasStrictForwardWeightAt
              nonnegativeZeroForwardSpectralWeight /\
            ¬HasPositiveForwardCoefficientAt
              nonnegativeZeroForwardSpectralWeight := by
  norm_num [HasAnalyticForwardAmplitudeAt, HasClosedForwardDispersionAt,
    HasUnitaritySpectralBranchAt, HasStrictForwardWeightAt,
    HasPositiveForwardCoefficientAt, nonnegativeZeroForwardSpectralWeight]

def positiveForwardCoefficientWithoutInterpretation :
    ReducedForwardAmplitudeReadout where
  regulatorScaleSquaredValue := 1
  cutThresholdValue := 4
  infraredResidualValue := 0
  analyticContinuationResidualValue := 0
  crossingResidualValue := 0
  highEnergyBoundResidualValue := 0
  dispersionResidualValue := 0
  opticalTheoremResidualValue := 0
  crossSectionValue := 1
  spectralWeightValue := 1
  weightedIntegralValue := 1
  lowEnergyCoefficientValue := 1
  coefficientSignResidualValue := 0
  physicalInterpretationResidualValue := 1
  theoryUseResidualValue := 1
  modelWorldResidualValue := 1

theorem a_positive_coefficient_does_not_identify_its_physical_interpretation :
    HasCompleteForwardPositivityAt
        positiveForwardCoefficientWithoutInterpretation /\
      ¬HasPhysicalForwardInterpretationAt
        positiveForwardCoefficientWithoutInterpretation := by
  norm_num [HasCompleteForwardPositivityAt, HasAnalyticForwardAmplitudeAt,
    HasClosedForwardDispersionAt, HasUnitaritySpectralBranchAt,
    HasStrictForwardWeightAt, HasPositiveForwardCoefficientAt,
    HasPhysicalForwardInterpretationAt,
    positiveForwardCoefficientWithoutInterpretation]

def completeForwardPositivityWithoutGrounding :
    ReducedForwardAmplitudeReadout where
  regulatorScaleSquaredValue := 1
  cutThresholdValue := 4
  infraredResidualValue := 0
  analyticContinuationResidualValue := 0
  crossingResidualValue := 0
  highEnergyBoundResidualValue := 0
  dispersionResidualValue := 0
  opticalTheoremResidualValue := 0
  crossSectionValue := 1
  spectralWeightValue := 1
  weightedIntegralValue := 1
  lowEnergyCoefficientValue := 1
  coefficientSignResidualValue := 0
  physicalInterpretationResidualValue := 0
  theoryUseResidualValue := 1
  modelWorldResidualValue := 1

theorem completed_positivity_route_does_not_supply_theory_model_grounding :
    HasCompleteForwardPositivityAt
        completeForwardPositivityWithoutGrounding /\
      HasPhysicalForwardInterpretationAt
          completeForwardPositivityWithoutGrounding /\
        ¬HasForwardTheoryModelGroundingAt
          completeForwardPositivityWithoutGrounding := by
  norm_num [HasCompleteForwardPositivityAt, HasAnalyticForwardAmplitudeAt,
    HasClosedForwardDispersionAt, HasUnitaritySpectralBranchAt,
    HasStrictForwardWeightAt, HasPositiveForwardCoefficientAt,
    HasPhysicalForwardInterpretationAt, HasForwardTheoryModelGroundingAt,
    completeForwardPositivityWithoutGrounding]

def noForwardAmplitudePositivityRoute :
    ForwardAmplitudePositivityContext Unit Unit Unit Unit Unit where
  selectedChannel := ()
  selectedAmplitude := ()
  selectedCoefficient := ()
  selectedSpectralData := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  selectedForwardElasticChannelAt := fun _ _ => True
  amplitudeDescribesChannelAt := fun _ _ _ => True
  lowEnergyCoefficientOfAt := fun _ _ _ _ => True
  infraredBehaviorControlledAt := fun _ _ _ => True
  analyticContinuationOffPhysicalCutsAt := fun _ _ _ => True
  crossingControlsOppositeCutsAt := fun _ _ _ => True
  highEnergyBoundClosesContourAt := fun _ _ _ => True
  dispersionRelationRelatesAt := fun _ _ _ _ _ => True
  opticalTheoremRelatesAt := fun _ _ _ _ => True
  spectralWeightNonnegativeAt := fun _ _ _ => True
  spectralWeightNonzeroAt := fun _ _ _ => True
  weightedDispersiveIntegralPositiveAt := fun _ _ _ => True
  selectedCoefficientPositiveAt := fun _ _ _ => True

def noForwardAmplitudePositivityRouteModel :=
  noForwardAmplitudePositivityRoute.modelAt () () () () ()

/--
The implication-valued analytic and unitarity calculations, together with the
sign bridge, can all hold under a false forward-channel setup. They do not
therefore exhibit a direct inhabited positivity route.
-/
theorem implication_valued_calculations_without_forward_setup_do_not_exhibit_nonvacuous_positivity :
    noForwardAmplitudePositivityRoute.AnalyticDispersionCalculationAt
        () () () () () ∧
      noForwardAmplitudePositivityRoute.UnitaritySpectralCalculationAt
        () () () () () ∧
      noForwardAmplitudePositivityRoute.PositiveIntegralCoefficientBridgeAt
        () () () () () ∧
      ¬(noForwardAmplitudePositivityRouteModel
        |>.NonvacuousForwardAmplitudePositivityAt) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro _dispersion _positiveIntegral
    trivial
  · intro nonvacuous
    exact nonvacuous.1

/--
A physically instantiated forward channel with no dispersive or unitarity
outputs. It can be grounded, but it cannot establish positivity.
-/
def groundingWithoutForwardPositivityRoute :
    ForwardAmplitudePositivityContext Unit Unit Unit Unit Unit :=
  { noForwardAmplitudePositivityRoute with
      validity := { validAt := fun _ _ => True }
      infraredBehaviorControlledAt := fun _ _ _ => False
      analyticContinuationOffPhysicalCutsAt := fun _ _ _ => False
      crossingControlsOppositeCutsAt := fun _ _ _ => False
      highEnergyBoundClosesContourAt := fun _ _ _ => False
      dispersionRelationRelatesAt := fun _ _ _ _ _ => False
      opticalTheoremRelatesAt := fun _ _ _ _ => False
      spectralWeightNonnegativeAt := fun _ _ _ => False
      spectralWeightNonzeroAt := fun _ _ _ => False
      weightedDispersiveIntegralPositiveAt := fun _ _ _ => False
      selectedCoefficientPositiveAt := fun _ _ _ => False }

def groundingWithoutForwardPositivityModel :=
  groundingWithoutForwardPositivityRoute.modelAt () () () () ()

def allForwardAmplitudeClaimsDeclaredTrue :
    ForwardAmplitudePositivityInterpretation
      Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesForwardAmplitudeModel := fun _ _ => True
  forwardAmplitudeModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedGroundingWithoutForwardPositivityRoute :
    groundingWithoutForwardPositivityRoute.TheoryModelGroundingAt
      allForwardAmplitudeClaimsDeclaredTrue () () () () () () () := by
  apply
    groundingWithoutForwardPositivityRoute
      |>.theory_model_inputs_establish_grounding
        allForwardAmplitudeClaimsDeclaredTrue
  · simp [SelectedForwardAmplitudePositivitySetupAt,
      SelectedForwardAmplitudePositivitySemanticsAt,
      SelectedForwardChannelSetupAt, groundingWithoutForwardPositivityRoute,
      noForwardAmplitudePositivityRoute, modelAt, selectedModel]
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_forward_positivity_route :
    groundingWithoutForwardPositivityRoute.TheoryModelGroundingAt
        allForwardAmplitudeClaimsDeclaredTrue () () () () () () () ∧
      ¬(groundingWithoutForwardPositivityRoute
        |>.ForwardAmplitudePositivityRouteApplicableAt () () () () ()) := by
  refine ⟨selectedGroundingWithoutForwardPositivityRoute, ?_⟩
  simp [ForwardAmplitudePositivityRouteApplicableAt,
    AnalyticDispersionCalculationAt, SelectedForwardChannelSetupAt,
    groundingWithoutForwardPositivityRoute,
    noForwardAmplitudePositivityRoute]

theorem theory_model_grounding_does_not_supply_direct_forward_positivity :
    groundingWithoutForwardPositivityRoute.TheoryModelGroundingAt
        allForwardAmplitudeClaimsDeclaredTrue () () () () () () () ∧
      ¬(groundingWithoutForwardPositivityRoute
        |>.EstablishedForwardAmplitudePositivityAt () () () () ()) := by
  refine ⟨selectedGroundingWithoutForwardPositivityRoute, ?_⟩
  simp [EstablishedForwardAmplitudePositivityAt,
    ForwardAmplitudePositivityModel.NonvacuousForwardAmplitudePositivityAt,
    groundingWithoutForwardPositivityRoute,
    noForwardAmplitudePositivityRoute, modelAt]

theorem theory_and_world_claims_do_not_reconstruct_positivity_route :
    let model :=
      groundingWithoutForwardPositivityRoute.modelAt () () () () ()
    let semantics :=
      groundingWithoutForwardPositivityRoute.toTheoryModelContext
        allForwardAmplitudeClaimsDeclaredTrue
    (∀ claim,
      semantics.theoryEntails
        (theoryAt () model) claim ()) ∧
      (∀ claim,
        semantics.trueIn
          (worldAt () model) claim ()) ∧
        ¬(groundingWithoutForwardPositivityRoute
          |>.ForwardAmplitudePositivityRouteApplicableAt () () () () ()) := by
  dsimp
  constructor
  · intro claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro claim
      exact ⟨trivial, trivial⟩
    · exact theory_model_grounding_does_not_supply_forward_positivity_route.2

/--
A finite inhabited forward-positivity context. Every relation recognizes the
selected false-valued tuple, so the selected model realizes the complete
direct dispersive route rather than merely differing as a record.
-/
def selectedForwardPositivitySemanticsContext :
    ForwardAmplitudePositivityContext Bool Bool Bool Bool Bool where
  selectedChannel := false
  selectedAmplitude := false
  selectedCoefficient := false
  selectedSpectralData := false
  selectedRegime := false
  validity :=
    { validAt := fun channel regime =>
        channel = false ∧ regime = false }
  selectedForwardElasticChannelAt :=
    fun channel regime => channel = false ∧ regime = false
  amplitudeDescribesChannelAt :=
    fun amplitude channel regime =>
      amplitude = false ∧ channel = false ∧ regime = false
  lowEnergyCoefficientOfAt :=
    fun coefficient amplitude channel regime =>
      coefficient = false ∧ amplitude = false ∧
        channel = false ∧ regime = false
  infraredBehaviorControlledAt :=
    fun amplitude channel regime =>
      amplitude = false ∧ channel = false ∧ regime = false
  analyticContinuationOffPhysicalCutsAt :=
    fun amplitude channel regime =>
      amplitude = false ∧ channel = false ∧ regime = false
  crossingControlsOppositeCutsAt :=
    fun amplitude channel regime =>
      amplitude = false ∧ channel = false ∧ regime = false
  highEnergyBoundClosesContourAt :=
    fun amplitude channel regime =>
      amplitude = false ∧ channel = false ∧ regime = false
  dispersionRelationRelatesAt :=
    fun amplitude coefficient spectralData channel regime =>
      amplitude = false ∧ coefficient = false ∧ spectralData = false ∧
        channel = false ∧ regime = false
  opticalTheoremRelatesAt :=
    fun amplitude spectralData channel regime =>
      amplitude = false ∧ spectralData = false ∧
        channel = false ∧ regime = false
  spectralWeightNonnegativeAt :=
    fun spectralData channel regime =>
      spectralData = false ∧ channel = false ∧ regime = false
  spectralWeightNonzeroAt :=
    fun spectralData channel regime =>
      spectralData = false ∧ channel = false ∧ regime = false
  weightedDispersiveIntegralPositiveAt :=
    fun spectralData channel regime =>
      spectralData = false ∧ channel = false ∧ regime = false
  selectedCoefficientPositiveAt :=
    fun coefficient channel regime =>
      coefficient = false ∧ channel = false ∧ regime = false

def selectedForwardPositivityModel :=
  selectedForwardPositivitySemanticsContext.selectedModel

/--
The context owns a valid analytic forward setup and still labels the selected
coefficient positive, but its optical-theorem relation is absent. It therefore
cannot realize the unitarity branch of the dispersive route.
-/
def positiveCoefficientWithoutUnitarityContext :
    ForwardAmplitudePositivityContext Bool Bool Bool Bool Bool :=
  { selectedForwardPositivitySemanticsContext with
      opticalTheoremRelatesAt := fun _ _ _ _ => False }

def positiveCoefficientWithoutUnitarityModel :=
  positiveCoefficientWithoutUnitarityContext.selectedModel

theorem positive_coefficient_without_unitarity_does_not_structurally_explain_positivity :
    positiveCoefficientWithoutUnitarityContext.SelectedForwardChannelSetupAt
        false false false false ∧
      positiveCoefficientWithoutUnitarityContext.AnalyticDispersionCalculationAt
          false false false false false ∧
        positiveCoefficientWithoutUnitarityModel.selectedCoefficientPositiveAt
            false false false ∧
          ¬positiveCoefficientWithoutUnitarityContext.UnitaritySpectralCalculationAt
              false false false false false ∧
            ¬positiveCoefficientWithoutUnitarityContext.DirectStructuralForwardCoefficientPositivityAt
              positiveCoefficientWithoutUnitarityModel := by
  have setup :
      positiveCoefficientWithoutUnitarityContext
        |>.SelectedForwardChannelSetupAt false false false false := by
    exact
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
        ⟨rfl, rfl, rfl, rfl⟩⟩
  have analytic :
      positiveCoefficientWithoutUnitarityContext
        |>.AnalyticDispersionCalculationAt false false false false false := by
    intro _setup
    exact
      ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
        ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  have coefficientPositive :
      positiveCoefficientWithoutUnitarityModel
        |>.selectedCoefficientPositiveAt false false false := by
    exact ⟨rfl, rfl, rfl⟩
  have noUnitarity :
      ¬positiveCoefficientWithoutUnitarityContext.UnitaritySpectralCalculationAt
        false false false false false := by
    intro calculation
    exact (calculation setup).1
  refine ⟨setup, analytic, coefficientPositive, noUnitarity, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have route := satisfies.2.2.2.2
  exact noUnitarity route.2.2.2.1

def changedForwardPositivityChannelModel :=
  { selectedForwardPositivityModel with channel := true }

def changedForwardPositivityAmplitudeModel :=
  { selectedForwardPositivityModel with amplitude := true }

def changedForwardPositivityCoefficientModel :=
  { selectedForwardPositivityModel with coefficient := true }

def changedForwardPositivitySpectralDataModel :=
  { selectedForwardPositivityModel with spectralData := true }

def changedForwardPositivityRegimeModel :=
  { selectedForwardPositivityModel with regime := true }

def changedForwardPositivityValidityModel :=
  { selectedForwardPositivityModel with
      validity := { validAt := fun _ _ => False } }

def changedForwardPositivitySelectedChannelModel :=
  { selectedForwardPositivityModel with
      selectedForwardElasticChannelAt := fun _ _ => False }

def changedForwardPositivityAmplitudeDescriptionModel :=
  { selectedForwardPositivityModel with
      amplitudeDescribesChannelAt := fun _ _ _ => False }

def changedForwardPositivityLowEnergyCoefficientModel :=
  { selectedForwardPositivityModel with
      lowEnergyCoefficientOfAt := fun _ _ _ _ => False }

def changedForwardPositivityInfraredControlModel :=
  { selectedForwardPositivityModel with
      infraredBehaviorControlledAt := fun _ _ _ => False }

def changedForwardPositivityAnalyticityModel :=
  { selectedForwardPositivityModel with
      analyticContinuationOffPhysicalCutsAt := fun _ _ _ => False }

def changedForwardPositivityCrossingModel :=
  { selectedForwardPositivityModel with
      crossingControlsOppositeCutsAt := fun _ _ _ => False }

def changedForwardPositivityHighEnergyBoundModel :=
  { selectedForwardPositivityModel with
      highEnergyBoundClosesContourAt := fun _ _ _ => False }

def changedForwardPositivityDispersionModel :=
  { selectedForwardPositivityModel with
      dispersionRelationRelatesAt := fun _ _ _ _ _ => False }

def changedForwardPositivityOpticalTheoremModel :=
  { selectedForwardPositivityModel with
      opticalTheoremRelatesAt := fun _ _ _ _ => False }

def changedForwardPositivityNonnegativeWeightModel :=
  { selectedForwardPositivityModel with
      spectralWeightNonnegativeAt := fun _ _ _ => False }

def changedForwardPositivityNonzeroWeightModel :=
  { selectedForwardPositivityModel with
      spectralWeightNonzeroAt := fun _ _ _ => False }

def changedForwardPositivityPositiveIntegralModel :=
  { selectedForwardPositivityModel with
      weightedDispersiveIntegralPositiveAt := fun _ _ _ => False }

def changedForwardPositivityPositiveCoefficientModel :=
  { selectedForwardPositivityModel with
      selectedCoefficientPositiveAt := fun _ _ _ => False }

inductive SelectedForwardAmplitudePositivityIndex where
  | channel
  | amplitude
  | coefficient
  | spectralData
  | regime
deriving DecidableEq, Repr

def mutateSelectedForwardAmplitudePositivityIndex :
    SelectedForwardAmplitudePositivityIndex →
      ForwardAmplitudePositivityModel Bool Bool Bool Bool Bool
  | .channel => changedForwardPositivityChannelModel
  | .amplitude => changedForwardPositivityAmplitudeModel
  | .coefficient => changedForwardPositivityCoefficientModel
  | .spectralData => changedForwardPositivitySpectralDataModel
  | .regime => changedForwardPositivityRegimeModel

inductive ForwardAmplitudePositivityRetainedFamily where
  | validity
  | selectedForwardElasticChannelAt
  | amplitudeDescribesChannelAt
  | lowEnergyCoefficientOfAt
  | infraredBehaviorControlledAt
  | analyticContinuationOffPhysicalCutsAt
  | crossingControlsOppositeCutsAt
  | highEnergyBoundClosesContourAt
  | dispersionRelationRelatesAt
  | opticalTheoremRelatesAt
  | spectralWeightNonnegativeAt
  | spectralWeightNonzeroAt
  | weightedDispersiveIntegralPositiveAt
  | selectedCoefficientPositiveAt
deriving DecidableEq, Repr

def mutateForwardAmplitudePositivityRetainedFamily :
    ForwardAmplitudePositivityRetainedFamily →
      ForwardAmplitudePositivityModel Bool Bool Bool Bool Bool
  | .validity => changedForwardPositivityValidityModel
  | .selectedForwardElasticChannelAt =>
      changedForwardPositivitySelectedChannelModel
  | .amplitudeDescribesChannelAt =>
      changedForwardPositivityAmplitudeDescriptionModel
  | .lowEnergyCoefficientOfAt =>
      changedForwardPositivityLowEnergyCoefficientModel
  | .infraredBehaviorControlledAt =>
      changedForwardPositivityInfraredControlModel
  | .analyticContinuationOffPhysicalCutsAt =>
      changedForwardPositivityAnalyticityModel
  | .crossingControlsOppositeCutsAt =>
      changedForwardPositivityCrossingModel
  | .highEnergyBoundClosesContourAt =>
      changedForwardPositivityHighEnergyBoundModel
  | .dispersionRelationRelatesAt =>
      changedForwardPositivityDispersionModel
  | .opticalTheoremRelatesAt =>
      changedForwardPositivityOpticalTheoremModel
  | .spectralWeightNonnegativeAt =>
      changedForwardPositivityNonnegativeWeightModel
  | .spectralWeightNonzeroAt =>
      changedForwardPositivityNonzeroWeightModel
  | .weightedDispersiveIntegralPositiveAt =>
      changedForwardPositivityPositiveIntegralModel
  | .selectedCoefficientPositiveAt =>
      changedForwardPositivityPositiveCoefficientModel

theorem direct_model_realizes_nonvacuous_forward_amplitude_positivity :
    selectedForwardPositivityModel
      |>.NonvacuousForwardAmplitudePositivityAt := by
  simp [
    ForwardAmplitudePositivityModel.NonvacuousForwardAmplitudePositivityAt,
    selectedForwardPositivityModel, selectedForwardPositivitySemanticsContext,
    selectedModel, modelAt]

/-- Complete route of the finite audit model. -/
def selectedForwardPositivityRoute :
    selectedForwardPositivitySemanticsContext
      |>.ForwardAmplitudePositivityRouteApplicableAt
        false false false false false :=
  selectedForwardPositivitySemanticsContext
    |>.established_positivity_exposes_complete_route
      ⟨rfl, direct_model_realizes_nonvacuous_forward_amplitude_positivity⟩

theorem selected_forward_positivity_route_realizes_structural_explanation :
    selectedForwardPositivitySemanticsContext
      |>.DirectStructuralForwardCoefficientPositivityAt
        selectedForwardPositivityModel :=
  selectedForwardPositivitySemanticsContext
    |>.applicable_route_realizes_structural_forward_coefficient_positivity
      rfl selectedForwardPositivityRoute

/--
Complete forward positivity and its ordinary structural explanation do not
reconstruct which paper-local dispersive derivation produced them.
-/
theorem
    complete_positivity_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    (selectedForwardPositivitySemanticsContext
        |>.EstablishedForwardAmplitudePositivityAt
          false false false false false) ∧
      (selectedForwardPositivitySemanticsContext
          |>.ForwardAmplitudePositivityRouteApplicableAt
            false false false false false) ∧
        (selectedForwardPositivitySemanticsContext
          |>.DirectStructuralForwardCoefficientPositivityAt
            selectedForwardPositivityModel) ∧
          ((selectedForwardPositivitySemanticsContext
            |>.toSourceStructuralExplanationContext
              selectedForwardPositivityModel () (fun _ : Unit => False))
            |>.phenomenonObtains selectedForwardPositivityModel
              (selectedForwardPositivityModel
                |>.selectedPositiveForwardCoefficientPhenomenon)
              selectedForwardPositivityModel.regime) ∧
            ¬(selectedForwardPositivitySemanticsContext
              |>.SourceStructuralForwardCoefficientPositivityAt
                selectedForwardPositivityModel () (fun _ : Unit => False)) := by
  have established :
      selectedForwardPositivitySemanticsContext
        |>.EstablishedForwardAmplitudePositivityAt
          false false false false false :=
    ⟨rfl, direct_model_realizes_nonvacuous_forward_amplitude_positivity⟩
  have phenomenon :
      (selectedForwardPositivitySemanticsContext
        |>.toSourceStructuralExplanationContext
          selectedForwardPositivityModel () (fun _ : Unit => False))
        |>.phenomenonObtains selectedForwardPositivityModel
          (selectedForwardPositivityModel
            |>.selectedPositiveForwardCoefficientPhenomenon)
          selectedForwardPositivityModel.regime :=
    structural_explanation_entails_explained_phenomenon
      (selectedForwardPositivitySemanticsContext
        |>.toStructuralExplanationContext selectedForwardPositivityModel)
      selectedForwardPositivityModel
        selectedForwardPositivityModel.selectedPositiveForwardCoefficientPhenomenon
          selectedForwardPositivityModel.regime
            selected_forward_positivity_route_realizes_structural_explanation
  refine
    ⟨established, selectedForwardPositivityRoute,
      selected_forward_positivity_route_realizes_structural_explanation,
      phenomenon, ?_⟩
  intro sourceExplanation
  rcases sourceExplanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

theorem all_five_forward_positivity_indices_change_direct_semantics
    (index : SelectedForwardAmplitudePositivityIndex) :
    (selectedForwardPositivityModel
        |>.NonvacuousForwardAmplitudePositivityAt) ∧
      ¬(mutateSelectedForwardAmplitudePositivityIndex index
        |>.NonvacuousForwardAmplitudePositivityAt) := by
  refine
    ⟨direct_model_realizes_nonvacuous_forward_amplitude_positivity, ?_⟩
  cases index <;>
    simp [
      mutateSelectedForwardAmplitudePositivityIndex,
      changedForwardPositivityChannelModel,
      changedForwardPositivityAmplitudeModel,
      changedForwardPositivityCoefficientModel,
      changedForwardPositivitySpectralDataModel,
      changedForwardPositivityRegimeModel,
      ForwardAmplitudePositivityModel.NonvacuousForwardAmplitudePositivityAt,
      selectedForwardPositivityModel,
      selectedForwardPositivitySemanticsContext, selectedModel, modelAt]

theorem all_fourteen_forward_positivity_relation_families_change_direct_semantics
    (family : ForwardAmplitudePositivityRetainedFamily) :
    (selectedForwardPositivityModel
        |>.NonvacuousForwardAmplitudePositivityAt) ∧
      ¬(mutateForwardAmplitudePositivityRetainedFamily family
        |>.NonvacuousForwardAmplitudePositivityAt) := by
  refine
    ⟨direct_model_realizes_nonvacuous_forward_amplitude_positivity, ?_⟩
  cases family <;>
    simp [
      mutateForwardAmplitudePositivityRetainedFamily,
      changedForwardPositivityValidityModel,
      changedForwardPositivitySelectedChannelModel,
      changedForwardPositivityAmplitudeDescriptionModel,
      changedForwardPositivityLowEnergyCoefficientModel,
      changedForwardPositivityInfraredControlModel,
      changedForwardPositivityAnalyticityModel,
      changedForwardPositivityCrossingModel,
      changedForwardPositivityHighEnergyBoundModel,
      changedForwardPositivityDispersionModel,
      changedForwardPositivityOpticalTheoremModel,
      changedForwardPositivityNonnegativeWeightModel,
      changedForwardPositivityNonzeroWeightModel,
      changedForwardPositivityPositiveIntegralModel,
      changedForwardPositivityPositiveCoefficientModel,
      ForwardAmplitudePositivityModel.NonvacuousForwardAmplitudePositivityAt,
      selectedForwardPositivityModel,
      selectedForwardPositivitySemanticsContext, selectedModel, modelAt]

theorem all_five_selected_forward_positivity_indices_are_observable :
    (selectedForwardPositivitySemanticsContext
      |>.SelectedForwardAmplitudePositivitySemanticsAt
        selectedForwardPositivityModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityChannelModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityAmplitudeModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityCoefficientModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivitySpectralDataModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityRegimeModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have fieldEquality :=
      congrArg ForwardAmplitudePositivityModel.channel selected
    simp [changedForwardPositivityChannelModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at fieldEquality
  · intro selected
    have fieldEquality :=
      congrArg ForwardAmplitudePositivityModel.amplitude selected
    simp [changedForwardPositivityAmplitudeModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at fieldEquality
  · intro selected
    have fieldEquality :=
      congrArg ForwardAmplitudePositivityModel.coefficient selected
    simp [changedForwardPositivityCoefficientModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at fieldEquality
  · intro selected
    have fieldEquality :=
      congrArg ForwardAmplitudePositivityModel.spectralData selected
    simp [changedForwardPositivitySpectralDataModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at fieldEquality
  · intro selected
    have fieldEquality :=
      congrArg ForwardAmplitudePositivityModel.regime selected
    simp [changedForwardPositivityRegimeModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at fieldEquality

theorem all_fourteen_forward_positivity_relation_families_are_observable :
    ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityValidityModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivitySelectedChannelModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityAmplitudeDescriptionModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityLowEnergyCoefficientModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityInfraredControlModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityAnalyticityModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityCrossingModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityHighEnergyBoundModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityDispersionModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityOpticalTheoremModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityNonnegativeWeightModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityNonzeroWeightModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityPositiveIntegralModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityPositiveCoefficientModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have relationEquality :=
      congrArg (fun model => model.validity.validAt false false) selected
    simp [changedForwardPositivityValidityModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at relationEquality
  · intro selected
    have relationEquality :=
      congrArg
        (fun model => model.selectedForwardElasticChannelAt false false)
        selected
    simp [changedForwardPositivitySelectedChannelModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at relationEquality
  · intro selected
    have relationEquality :=
      congrArg
        (fun model => model.amplitudeDescribesChannelAt false false false)
        selected
    simp [changedForwardPositivityAmplitudeDescriptionModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at relationEquality
  · intro selected
    have relationEquality :=
      congrArg
        (fun model => model.lowEnergyCoefficientOfAt false false false false)
        selected
    simp [changedForwardPositivityLowEnergyCoefficientModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at relationEquality
  · intro selected
    have relationEquality :=
      congrArg
        (fun model => model.infraredBehaviorControlledAt false false false)
        selected
    simp [changedForwardPositivityInfraredControlModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at relationEquality
  · intro selected
    have relationEquality :=
      congrArg
        (fun model =>
          model.analyticContinuationOffPhysicalCutsAt false false false)
        selected
    simp [changedForwardPositivityAnalyticityModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at relationEquality
  · intro selected
    have relationEquality :=
      congrArg
        (fun model => model.crossingControlsOppositeCutsAt false false false)
        selected
    simp [changedForwardPositivityCrossingModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at relationEquality
  · intro selected
    have relationEquality :=
      congrArg
        (fun model => model.highEnergyBoundClosesContourAt false false false)
        selected
    simp [changedForwardPositivityHighEnergyBoundModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at relationEquality
  · intro selected
    have relationEquality :=
      congrArg
        (fun model =>
          model.dispersionRelationRelatesAt false false false false false)
        selected
    simp [changedForwardPositivityDispersionModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at relationEquality
  · intro selected
    have relationEquality :=
      congrArg
        (fun model => model.opticalTheoremRelatesAt false false false false)
        selected
    simp [changedForwardPositivityOpticalTheoremModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at relationEquality
  · intro selected
    have relationEquality :=
      congrArg
        (fun model => model.spectralWeightNonnegativeAt false false false)
        selected
    simp [changedForwardPositivityNonnegativeWeightModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at relationEquality
  · intro selected
    have relationEquality :=
      congrArg (fun model => model.spectralWeightNonzeroAt false false false)
        selected
    simp [changedForwardPositivityNonzeroWeightModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at relationEquality
  · intro selected
    have relationEquality :=
      congrArg
        (fun model =>
          model.weightedDispersiveIntegralPositiveAt false false false)
        selected
    simp [changedForwardPositivityPositiveIntegralModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at relationEquality
  · intro selected
    have relationEquality :=
      congrArg
        (fun model => model.selectedCoefficientPositiveAt false false false)
        selected
    simp [changedForwardPositivityPositiveCoefficientModel,
      selectedForwardPositivityModel, selectedModel, modelAt,
      selectedForwardPositivitySemanticsContext] at relationEquality

theorem selected_forward_positivity_indices_and_relations_are_not_semantically_inert :
    ((selectedForwardPositivitySemanticsContext
      |>.SelectedForwardAmplitudePositivitySemanticsAt
        selectedForwardPositivityModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityChannelModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityAmplitudeModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityCoefficientModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivitySpectralDataModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityRegimeModel)) ∧
    (¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityValidityModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivitySelectedChannelModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityAmplitudeDescriptionModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityLowEnergyCoefficientModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityInfraredControlModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityAnalyticityModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityCrossingModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityHighEnergyBoundModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityDispersionModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityOpticalTheoremModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityNonnegativeWeightModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityNonzeroWeightModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityPositiveIntegralModel) ∧
      ¬(selectedForwardPositivitySemanticsContext
        |>.SelectedForwardAmplitudePositivitySemanticsAt
          changedForwardPositivityPositiveCoefficientModel)) :=
  ⟨all_five_selected_forward_positivity_indices_are_observable,
    all_fourteen_forward_positivity_relation_families_are_observable⟩

inductive PhysicalForwardAmplitudeSource where
  | adamsEtAl2006RegulatedScalar
  | komargodskiSchwimmer2011SpectatorDilaton
deriving DecidableEq, Repr

structure PhysicalForwardAmplitudeReadout where
  source : PhysicalForwardAmplitudeSource
  spacetimeDimension : Nat
  regulatorMassSquared : Real
  forwardCrossingCenter : Real
  twoParticleThreshold : Real
  forwardS2Coefficient : Real
  normalizedDispersionIntegral : Real
  ultravioletEulerAnomaly : Real
  infraredEulerAnomaly : Real
  dilatonDecayConstant : Real
  totalCrossSection : Real
  nonnegativeSpectralWeight : Bool
  strictlyPositiveScatteringChannel : Bool
  crossingRelationEstablished : Bool
  infraredRegulatorControlled : Bool
  contourHighEnergyBoundEstablished : Bool
  opticalTheoremBridgeEstablished : Bool
  derivativeInteractionWrongSign : Bool
  backgroundSuperluminalityEstablished : Bool
  endpointAnomalyMonotonicityEstablished : Bool
  universalGradientFlowEstablished : Bool
  oddDimensionalCTheoremEstablished : Bool

def physicalAdamsEtAl2006RegulatedForwardAmplitude :
    PhysicalForwardAmplitudeReadout where
  source := .adamsEtAl2006RegulatedScalar
  spacetimeDimension := 4
  regulatorMassSquared := 1
  forwardCrossingCenter := 2
  twoParticleThreshold := 4
  forwardS2Coefficient := 3
  normalizedDispersionIntegral := 3
  ultravioletEulerAnomaly := 0
  infraredEulerAnomaly := 0
  dilatonDecayConstant := 1
  totalCrossSection := 3
  nonnegativeSpectralWeight := true
  strictlyPositiveScatteringChannel := true
  crossingRelationEstablished := true
  infraredRegulatorControlled := true
  contourHighEnergyBoundEstablished := true
  opticalTheoremBridgeEstablished := true
  derivativeInteractionWrongSign := false
  backgroundSuperluminalityEstablished := false
  endpointAnomalyMonotonicityEstablished := false
  universalGradientFlowEstablished := false
  oddDimensionalCTheoremEstablished := false

def physicalAdamsEtAl2006WrongSignSuperluminalBackground :
    PhysicalForwardAmplitudeReadout :=
  { physicalAdamsEtAl2006RegulatedForwardAmplitude with
    forwardS2Coefficient := -3
    normalizedDispersionIntegral := 0
    nonnegativeSpectralWeight := false
    strictlyPositiveScatteringChannel := false
    opticalTheoremBridgeEstablished := false
    derivativeInteractionWrongSign := true
    backgroundSuperluminalityEstablished := true }

def physicalKomargodskiSchwimmer2011DilatonAmplitude :
    PhysicalForwardAmplitudeReadout where
  source := .komargodskiSchwimmer2011SpectatorDilaton
  spacetimeDimension := 4
  regulatorMassSquared := 0
  forwardCrossingCenter := 0
  twoParticleThreshold := 0
  forwardS2Coefficient := 4
  normalizedDispersionIntegral := 2
  ultravioletEulerAnomaly := 5
  infraredEulerAnomaly := 3
  dilatonDecayConstant := 1
  totalCrossSection := 2
  nonnegativeSpectralWeight := true
  strictlyPositiveScatteringChannel := true
  crossingRelationEstablished := true
  infraredRegulatorControlled := true
  contourHighEnergyBoundEstablished := true
  opticalTheoremBridgeEstablished := true
  derivativeInteractionWrongSign := false
  backgroundSuperluminalityEstablished := false
  endpointAnomalyMonotonicityEstablished := true
  universalGradientFlowEstablished := false
  oddDimensionalCTheoremEstablished := false

def PhysicalAdamsRegulatedForwardPositivityAt
    (readout : PhysicalForwardAmplitudeReadout) : Prop :=
  readout.source = .adamsEtAl2006RegulatedScalar ∧
    readout.spacetimeDimension = 4 ∧
      readout.regulatorMassSquared > 0 ∧
        readout.forwardCrossingCenter =
            2 * readout.regulatorMassSquared ∧
          readout.twoParticleThreshold =
              4 * readout.regulatorMassSquared ∧
            readout.crossingRelationEstablished = true ∧
              readout.infraredRegulatorControlled = true ∧
                readout.contourHighEnergyBoundEstablished = true ∧
                  readout.opticalTheoremBridgeEstablished = true ∧
                    readout.nonnegativeSpectralWeight = true ∧
                      readout.strictlyPositiveScatteringChannel = true ∧
                        readout.normalizedDispersionIntegral =
                            readout.forwardS2Coefficient ∧
                          readout.forwardS2Coefficient > 0 ∧
                            readout.derivativeInteractionWrongSign = false ∧
                              readout.backgroundSuperluminalityEstablished =
                                false

def PhysicalAdamsWrongSignSuperluminalityAt
    (readout : PhysicalForwardAmplitudeReadout) : Prop :=
  readout.source = .adamsEtAl2006RegulatedScalar ∧
    readout.forwardS2Coefficient < 0 ∧
      readout.derivativeInteractionWrongSign = true ∧
        readout.backgroundSuperluminalityEstablished = true ∧
          readout.opticalTheoremBridgeEstablished = false

def PhysicalKomargodskiSchwimmerDilatonPositivityAt
    (readout : PhysicalForwardAmplitudeReadout) : Prop :=
  readout.source = .komargodskiSchwimmer2011SpectatorDilaton ∧
    readout.spacetimeDimension = 4 ∧
      readout.dilatonDecayConstant > 0 ∧
        readout.ultravioletEulerAnomaly >
            readout.infraredEulerAnomaly ∧
          readout.normalizedDispersionIntegral =
              readout.ultravioletEulerAnomaly -
                readout.infraredEulerAnomaly ∧
            readout.dilatonDecayConstant ^ 4 *
                readout.forwardS2Coefficient =
              2 * readout.normalizedDispersionIntegral ∧
              readout.totalCrossSection > 0 ∧
                readout.strictlyPositiveScatteringChannel = true ∧
                  readout.opticalTheoremBridgeEstablished = true ∧
                    readout.endpointAnomalyMonotonicityEstablished = true ∧
                      readout.universalGradientFlowEstablished = false ∧
                        readout.oddDimensionalCTheoremEstablished = false

theorem physical_adams_regulated_forward_positivity_is_nonvacuous :
    PhysicalAdamsRegulatedForwardPositivityAt
      physicalAdamsEtAl2006RegulatedForwardAmplitude := by
  norm_num [PhysicalAdamsRegulatedForwardPositivityAt,
    physicalAdamsEtAl2006RegulatedForwardAmplitude]

theorem physical_adams_wrong_sign_superluminality_is_nonvacuous :
    PhysicalAdamsWrongSignSuperluminalityAt
      physicalAdamsEtAl2006WrongSignSuperluminalBackground := by
  norm_num [PhysicalAdamsWrongSignSuperluminalityAt,
    physicalAdamsEtAl2006WrongSignSuperluminalBackground,
    physicalAdamsEtAl2006RegulatedForwardAmplitude]

theorem physical_komargodski_schwimmer_dilaton_positivity_is_nonvacuous :
    PhysicalKomargodskiSchwimmerDilatonPositivityAt
      physicalKomargodskiSchwimmer2011DilatonAmplitude := by
  norm_num [PhysicalKomargodskiSchwimmerDilatonPositivityAt,
    physicalKomargodskiSchwimmer2011DilatonAmplitude]
  rfl

def physicalAdamsWrongCrossingCenter :
    PhysicalForwardAmplitudeReadout :=
  { physicalAdamsEtAl2006RegulatedForwardAmplitude with
    forwardCrossingCenter := 4 }

def physicalAdamsMissingStrictScatteringChannel :
    PhysicalForwardAmplitudeReadout :=
  { physicalAdamsEtAl2006RegulatedForwardAmplitude with
    strictlyPositiveScatteringChannel := false }

def physicalKomargodskiWrongDilatonNormalization :
    PhysicalForwardAmplitudeReadout :=
  { physicalKomargodskiSchwimmer2011DilatonAmplitude with
    forwardS2Coefficient := 2 }

def physicalKomargodskiUniversalGradientFlowOverclaim :
    PhysicalForwardAmplitudeReadout :=
  { physicalKomargodskiSchwimmer2011DilatonAmplitude with
    universalGradientFlowEstablished := true }

def physicalKomargodskiOddDimensionalTheoremOverclaim :
    PhysicalForwardAmplitudeReadout :=
  { physicalKomargodskiSchwimmer2011DilatonAmplitude with
    oddDimensionalCTheoremEstablished := true }

theorem physical_forward_amplitudes_reject_wrong_crossing_normalization_and_scope :
    ¬PhysicalAdamsRegulatedForwardPositivityAt
        physicalAdamsWrongCrossingCenter ∧
      ¬PhysicalAdamsRegulatedForwardPositivityAt
        physicalAdamsMissingStrictScatteringChannel ∧
        ¬PhysicalKomargodskiSchwimmerDilatonPositivityAt
          physicalKomargodskiWrongDilatonNormalization ∧
          ¬PhysicalKomargodskiSchwimmerDilatonPositivityAt
            physicalKomargodskiUniversalGradientFlowOverclaim ∧
            ¬PhysicalKomargodskiSchwimmerDilatonPositivityAt
              physicalKomargodskiOddDimensionalTheoremOverclaim := by
  norm_num [PhysicalAdamsRegulatedForwardPositivityAt,
    PhysicalKomargodskiSchwimmerDilatonPositivityAt,
    physicalAdamsWrongCrossingCenter,
    physicalAdamsMissingStrictScatteringChannel,
    physicalKomargodskiWrongDilatonNormalization,
    physicalKomargodskiUniversalGradientFlowOverclaim,
    physicalKomargodskiOddDimensionalTheoremOverclaim,
    physicalAdamsEtAl2006RegulatedForwardAmplitude,
    physicalKomargodskiSchwimmer2011DilatonAmplitude]

theorem
    forward_amplitudes_distinguish_regulated_crossing_wrong_sign_backgrounds_and_dilaton_anomalies :
    PhysicalAdamsRegulatedForwardPositivityAt
        physicalAdamsEtAl2006RegulatedForwardAmplitude ∧
      PhysicalAdamsWrongSignSuperluminalityAt
        physicalAdamsEtAl2006WrongSignSuperluminalBackground ∧
        PhysicalKomargodskiSchwimmerDilatonPositivityAt
          physicalKomargodskiSchwimmer2011DilatonAmplitude ∧
          physicalAdamsEtAl2006RegulatedForwardAmplitude.forwardCrossingCenter =
              2 ∧
            physicalAdamsEtAl2006RegulatedForwardAmplitude.twoParticleThreshold =
                4 ∧
              physicalKomargodskiSchwimmer2011DilatonAmplitude.ultravioletEulerAnomaly =
                  5 ∧
                physicalKomargodskiSchwimmer2011DilatonAmplitude.infraredEulerAnomaly =
                    3 ∧
                  ¬PhysicalAdamsRegulatedForwardPositivityAt
                    physicalAdamsWrongCrossingCenter ∧
                    ¬PhysicalKomargodskiSchwimmerDilatonPositivityAt
                      physicalKomargodskiUniversalGradientFlowOverclaim := by
  norm_num [PhysicalAdamsRegulatedForwardPositivityAt,
    PhysicalAdamsWrongSignSuperluminalityAt,
    PhysicalKomargodskiSchwimmerDilatonPositivityAt,
    physicalAdamsWrongCrossingCenter,
    physicalKomargodskiUniversalGradientFlowOverclaim,
    physicalAdamsEtAl2006RegulatedForwardAmplitude,
    physicalAdamsEtAl2006WrongSignSuperluminalBackground,
    physicalKomargodskiSchwimmer2011DilatonAmplitude]
  rfl

end Countermodels

end ForwardAmplitudePositivityContext

end PhysicsLogic.Framework
