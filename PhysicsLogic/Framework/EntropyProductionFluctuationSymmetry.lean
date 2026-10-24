import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.FluctuationsAndArrow
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Entropy-Production Fluctuation Symmetry

Evans-Cohen-Morriss 1993 and Gallavotti-Cohen 1995 independently realize a
narrow common inference.  A dissipative nonequilibrium steady state has a
reversing-symmetry pairing between selected positive- and negative-production
observation windows.  Paper-local probability constructions represent both
windows, a paper-local calculation gives a qualified leading-linear ratio,
and separate bridges interpret finite negative production while suppressing
its probability at long observation time.

The selected probability constructions remain distinct physical data. The
first paper uses a conjectured natural measure for finite trajectory segments
and numerical support; the second uses a chaotic-hypothesis SRB construction
and a bounded long-time correction. This component defines neither measure,
Lyapunov spectrum,
thermostat, Markov partition, SRB distribution, molecular-dynamics model,
nor exact finite-time fluctuation theorem. It records negative production
without classifying it as a second-law violation; that classification requires
a separately declared ensemble or pathwise law.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.FluctuationsAndArrow

universe
  uSystem uDynamics uWindow uProduction uProbability uConstruction uTime
  uRegime uTheory uWorld uEnsemble uDerivation

/--
The selected probability-weighted reversal data used before calculating the
leading positive/negative probability ratio. The structure carries no proof
that the data satisfy the fluctuation route and no calculated ratio.
-/
structure QualifiedFluctuationRatioConstraint
    (System : Type uSystem)
    (Dynamics : Type uDynamics)
    (Window : Type uWindow)
    (Production : Type uProduction)
    (Probability : Type uProbability)
    (ProbabilityConstruction : Type uConstruction)
    (Time : Type uTime)
    (Regime : Type uRegime) where
  system : System
  dynamics : Dynamics
  positiveWindow : Window
  negativeWindow : Window
  positiveProduction : Production
  negativeProduction : Production
  meanProduction : Production
  positiveProbability : Probability
  negativeProbability : Probability
  probabilityConstruction : ProbabilityConstruction
  observationTime : Time
  longTime : Time
  regime : Regime

/-- The selected leading positive/negative production probability ratio. -/
structure LeadingProbabilityRatioPhenomenon
    (System : Type uSystem)
    (Window : Type uWindow)
    (Production : Type uProduction)
    (Probability : Type uProbability)
    (Time : Type uTime)
    (Regime : Type uRegime) where
  system : System
  positiveWindow : Window
  negativeWindow : Window
  positiveProduction : Production
  positiveProbability : Probability
  negativeProbability : Probability
  observationTime : Time
  regime : Regime

structure EntropyProductionFluctuationModel
    (System : Type uSystem)
    (Dynamics : Type uDynamics)
    (Window : Type uWindow)
    (Production : Type uProduction)
    (Probability : Type uProbability)
    (ProbabilityConstruction : Type uConstruction)
    (Time : Type uTime)
    (Regime : Type uRegime) where
  system : System
  dynamics : Dynamics
  positiveWindow : Window
  negativeWindow : Window
  positiveProduction : Production
  negativeProduction : Production
  meanProduction : Production
  positiveProbability : Probability
  negativeProbability : Probability
  probabilityConstruction : ProbabilityConstruction
  observationTime : Time
  longTime : Time
  regime : Regime
  validAt : System -> Regime -> Prop
  systemSelectedAt : System -> Regime -> Prop
  probabilityConstructionQualifiedAt :
    ProbabilityConstruction -> System -> Regime -> Prop
  nonequilibriumStationaryAt : System -> Dynamics -> Regime -> Prop
  dissipativeAt : System -> Dynamics -> Regime -> Prop
  reversingSymmetryAt : Dynamics -> System -> Regime -> Prop
  windowSelectedAt : Window -> Time -> System -> Regime -> Prop
  windowsReversalPairedAt :
    Window -> Window -> Dynamics -> System -> Regime -> Prop
  productionsAssignedToWindowsAt :
    Production -> Production -> Window -> Window -> System -> Regime -> Prop
  productionValuesOppositeAt :
    Production -> Production -> System -> Regime -> Prop
  meanProductionPositiveAt : Production -> System -> Regime -> Prop
  probabilityConstructionRepresentsWindowAt :
    ProbabilityConstruction -> Probability -> Window -> System -> Regime ->
      Prop
  leadingLinearRatioCalculatedAt :
    Probability -> Probability -> Production -> Time -> System -> Regime ->
      Prop
  finiteNegativeProductionAdmissibleAt :
    Production -> Window -> System -> Regime -> Prop
  negativeWindowHasNegativeEntropyProductionAt :
    Production -> Window -> System -> Regime -> Prop
  negativeProbabilitySuppressedAtLongTimeAt :
    Probability -> Time -> System -> Regime -> Prop
  longTimePositiveProductionDominatesAt : System -> Regime -> Prop
  ratioScopeQualifiedAt : System -> Regime -> Prop

/--
Proof-free source constraint for one paper-local leading-ratio derivation. It
retains the exact selected model, a typed source token, and a proposition-
valued realization relation, but neither evidence that the derivation obtains
nor the calculated ratio.
-/
structure QualifiedFluctuationRatioSourceConstraint
    (System : Type uSystem)
    (Dynamics : Type uDynamics)
    (Window : Type uWindow)
    (Production : Type uProduction)
    (Probability : Type uProbability)
    (ProbabilityConstruction : Type uConstruction)
    (Time : Type uTime)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

namespace EntropyProductionFluctuationModel

variable
  {System : Type uSystem}
  {Dynamics : Type uDynamics}
  {Window : Type uWindow}
  {Production : Type uProduction}
  {Probability : Type uProbability}
  {ProbabilityConstruction : Type uConstruction}
  {Time : Type uTime}
  {Regime : Type uRegime}

/--
The complete inhabited fluctuation-symmetry route at one selected model.

This proposition states the shared physical setup and every retained output
directly at the same system, dynamics, windows, production values,
probabilities, probability construction, times, and regime. It is stronger
than the implication-valued paper-local calculation contracts: a false setup
cannot make it true. It deliberately retains only the common qualified
leading-ratio route, finite negative-production window, and long-time
suppression; it does not turn either primary paper into an exact finite-time
fluctuation theorem.
-/
def NonvacuousEntropyProductionFluctuationSymmetryAt
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime) : Prop :=
  model.validAt model.system model.regime ∧
    model.systemSelectedAt model.system model.regime ∧
      model.probabilityConstructionQualifiedAt
          model.probabilityConstruction model.system model.regime ∧
        model.nonequilibriumStationaryAt
            model.system model.dynamics model.regime ∧
          model.dissipativeAt model.system model.dynamics model.regime ∧
            model.reversingSymmetryAt
                model.dynamics model.system model.regime ∧
              model.windowSelectedAt
                  model.positiveWindow model.observationTime model.system
                    model.regime ∧
                model.windowSelectedAt
                    model.negativeWindow model.observationTime model.system
                      model.regime ∧
                  model.windowsReversalPairedAt
                      model.positiveWindow model.negativeWindow model.dynamics
                        model.system model.regime ∧
                    model.productionsAssignedToWindowsAt
                        model.positiveProduction model.negativeProduction
                          model.positiveWindow model.negativeWindow
                            model.system model.regime ∧
                      model.productionValuesOppositeAt
                          model.positiveProduction model.negativeProduction
                            model.system model.regime ∧
                        model.meanProductionPositiveAt
                            model.meanProduction model.system model.regime ∧
                          model.probabilityConstructionRepresentsWindowAt
                              model.probabilityConstruction
                                model.positiveProbability model.positiveWindow
                                  model.system model.regime ∧
                            model.probabilityConstructionRepresentsWindowAt
                                model.probabilityConstruction
                                  model.negativeProbability
                                    model.negativeWindow model.system
                                      model.regime ∧
                              model.leadingLinearRatioCalculatedAt
                                  model.positiveProbability
                                    model.negativeProbability
                                      model.positiveProduction
                                        model.observationTime model.system
                                          model.regime ∧
                                model.finiteNegativeProductionAdmissibleAt
                                    model.negativeProduction
                                      model.negativeWindow model.system
                                        model.regime ∧
                                  model.negativeWindowHasNegativeEntropyProductionAt
                                      model.negativeProduction
                                        model.negativeWindow model.system
                                          model.regime ∧
                                    model.negativeProbabilitySuppressedAtLongTimeAt
                                        model.negativeProbability
                                          model.longTime model.system
                                            model.regime ∧
                                      model.longTimePositiveProductionDominatesAt
                                          model.system model.regime ∧
                                        model.ratioScopeQualifiedAt
                                          model.system model.regime

/--
Project only the source-earned temporal-direction contract. The selected
probability construction, nonequilibrium preparation, represented reversal
pair, long-time negative suppression, positive-production dominance, and
qualified scope remain explicit. No exact finite-time law is introduced.
-/
def selectedTemporalAsymmetryContext
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime) :
    TemporalAsymmetryContext
      System Dynamics Window Probability ProbabilityConstruction Regime where
  reversingDynamicsAt := model.reversingSymmetryAt
  selectedPreparationAt := fun construction system regime =>
    construction = model.probabilityConstruction ∧
      model.validAt system regime ∧
        model.systemSelectedAt system regime ∧
          model.probabilityConstructionQualifiedAt
              construction system regime ∧
            model.nonequilibriumStationaryAt
                system model.dynamics regime ∧
              model.dissipativeAt system model.dynamics regime ∧
                model.meanProductionPositiveAt
                  model.meanProduction system regime
  observationsReversalPairedAt := model.windowsReversalPairedAt
  weightRepresentsObservationAt :=
    model.probabilityConstructionRepresentsWindowAt
  directionallyPreferredAt :=
    fun forward reverse construction system regime =>
      forward = model.positiveProbability ∧
        reverse = model.negativeProbability ∧
          construction = model.probabilityConstruction ∧
            model.negativeProbabilitySuppressedAtLongTimeAt
                reverse model.longTime system regime ∧
              model.longTimePositiveProductionDominatesAt system regime ∧
                model.ratioScopeQualifiedAt system regime

theorem nonvacuous_fluctuation_symmetry_establishes_temporal_asymmetry
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime)
    (symmetry : model.NonvacuousEntropyProductionFluctuationSymmetryAt) :
    model.selectedTemporalAsymmetryContext.DirectedTemporalAsymmetryAt
      model.system model.dynamics model.probabilityConstruction
        model.positiveWindow model.negativeWindow model.positiveProbability
          model.negativeProbability model.regime := by
  rcases symmetry with
    ⟨valid, selected, qualified, stationary, dissipative, reversing,
      _positiveWindow, _negativeWindow, paired, _assigned, _opposite,
      positiveMean, positiveProbability, negativeProbability, _ratio, _finite,
      _negativeIdentification, suppressed, dominance, scope⟩
  exact
    ⟨⟨reversing,
      ⟨rfl, valid, selected, qualified, stationary, dissipative, positiveMean⟩,
      paired, positiveProbability, negativeProbability⟩,
      rfl, rfl, rfl, suppressed, dominance, scope⟩

def selectedQualifiedFluctuationRatioConstraint
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime) :
    QualifiedFluctuationRatioConstraint
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime where
  system := model.system
  dynamics := model.dynamics
  positiveWindow := model.positiveWindow
  negativeWindow := model.negativeWindow
  positiveProduction := model.positiveProduction
  negativeProduction := model.negativeProduction
  meanProduction := model.meanProduction
  positiveProbability := model.positiveProbability
  negativeProbability := model.negativeProbability
  probabilityConstruction := model.probabilityConstruction
  observationTime := model.observationTime
  longTime := model.longTime
  regime := model.regime

/-- Exact source constraint selected by a model and typed derivation. -/
def selectedQualifiedFluctuationRatioSourceConstraint
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    QualifiedFluctuationRatioSourceConstraint
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedLeadingProbabilityRatioPhenomenon
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime) :
    LeadingProbabilityRatioPhenomenon
      System Window Production Probability Time Regime where
  system := model.system
  positiveWindow := model.positiveWindow
  negativeWindow := model.negativeWindow
  positiveProduction := model.positiveProduction
  positiveProbability := model.positiveProbability
  negativeProbability := model.negativeProbability
  observationTime := model.observationTime
  regime := model.regime

/-- The ratio output, separated from the structure and calculation deriving it. -/
def LeadingProbabilityRatioAt
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime) : Prop :=
  model.leadingLinearRatioCalculatedAt
    model.positiveProbability model.negativeProbability
      model.positiveProduction model.observationTime model.system model.regime

end EntropyProductionFluctuationModel

structure EntropyProductionFluctuationTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (Dynamics : Type uDynamics)
    (Window : Type uWindow)
    (Production : Type uProduction)
    (Probability : Type uProbability)
    (ProbabilityConstruction : Type uConstruction)
    (Time : Type uTime)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime

structure EntropyProductionFluctuationWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (Dynamics : Type uDynamics)
    (Window : Type uWindow)
    (Production : Type uProduction)
    (Probability : Type uProbability)
    (ProbabilityConstruction : Type uConstruction)
    (Time : Type uTime)
    (Regime : Type uRegime) where
  world : World
  model :
    EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime

inductive EntropyProductionFluctuationClaim where
  | selectedFluctuationSemantics
  | selectedFluctuationSetup
  | validRegime
  | selectedSystem
  | selectedProbabilityConstruction
  | stationaryState
  | dissipativeDynamics
  | reversingSymmetricDynamics
  | selectedObservationWindows
  | pairedObservationWindows
  | assignedProductionValues
  | oppositeProductionValues
  | positiveMeanProduction
  | representedProbabilities
  | leadingLinearProbabilityRatio
  | qualifiedRatioScope
  | finiteNegativeProduction
  | negativeEntropyProductionWindow
  | longTimeNegativeSuppression
  | longTimePositiveProductionDominance
  | routeApplicable
  | establishedFluctuationSymmetry
deriving DecidableEq, Repr

structure EntropyProductionFluctuationInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (Dynamics : Type uDynamics)
    (Window : Type uWindow)
    (Production : Type uProduction)
    (Probability : Type uProbability)
    (ProbabilityConstruction : Type uConstruction)
    (Time : Type uTime)
    (Regime : Type uRegime) where
  theoryUsesFluctuationModel :
    Theory ->
      EntropyProductionFluctuationModel
        System Dynamics Window Production Probability ProbabilityConstruction
          Time Regime -> Prop
  fluctuationModelRepresentsWorld :
      EntropyProductionFluctuationModel
        System Dynamics Window Production Probability ProbabilityConstruction
          Time Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      EntropyProductionFluctuationModel
          System Dynamics Window Production Probability
            ProbabilityConstruction Time Regime ->
        EntropyProductionFluctuationClaim -> Prop
  physicalClaim :
    World ->
      EntropyProductionFluctuationModel
          System Dynamics Window Production Probability
            ProbabilityConstruction Time Regime ->
        EntropyProductionFluctuationClaim -> Prop

structure EntropyProductionFluctuationContext
    (System : Type uSystem)
    (Dynamics : Type uDynamics)
    (Window : Type uWindow)
    (Production : Type uProduction)
    (Probability : Type uProbability)
    (ProbabilityConstruction : Type uConstruction)
    (Time : Type uTime)
    (Regime : Type uRegime) where
  selectedSystem : System
  selectedDynamics : Dynamics
  selectedPositiveWindow : Window
  selectedNegativeWindow : Window
  selectedPositiveProduction : Production
  selectedNegativeProduction : Production
  selectedMeanProduction : Production
  selectedPositiveProbability : Probability
  selectedNegativeProbability : Probability
  selectedProbabilityConstruction : ProbabilityConstruction
  selectedObservationTime : Time
  selectedLongTime : Time
  selectedRegime : Regime
  validAt : System -> Regime -> Prop
  systemSelectedAt : System -> Regime -> Prop
  probabilityConstructionQualifiedAt :
    ProbabilityConstruction -> System -> Regime -> Prop
  nonequilibriumStationaryAt : System -> Dynamics -> Regime -> Prop
  dissipativeAt : System -> Dynamics -> Regime -> Prop
  reversingSymmetryAt : Dynamics -> System -> Regime -> Prop
  windowSelectedAt : Window -> Time -> System -> Regime -> Prop
  windowsReversalPairedAt :
    Window -> Window -> Dynamics -> System -> Regime -> Prop
  productionsAssignedToWindowsAt :
    Production -> Production -> Window -> Window -> System -> Regime -> Prop
  productionValuesOppositeAt :
    Production -> Production -> System -> Regime -> Prop
  meanProductionPositiveAt : Production -> System -> Regime -> Prop
  probabilityConstructionRepresentsWindowAt :
    ProbabilityConstruction -> Probability -> Window -> System -> Regime ->
      Prop
  leadingLinearRatioCalculatedAt :
    Probability -> Probability -> Production -> Time -> System -> Regime ->
      Prop
  finiteNegativeProductionAdmissibleAt :
    Production -> Window -> System -> Regime -> Prop
  negativeWindowHasNegativeEntropyProductionAt :
    Production -> Window -> System -> Regime -> Prop
  negativeProbabilitySuppressedAtLongTimeAt :
    Probability -> Time -> System -> Regime -> Prop
  longTimePositiveProductionDominatesAt : System -> Regime -> Prop
  ratioScopeQualifiedAt : System -> Regime -> Prop

namespace EntropyProductionFluctuationContext

variable
  {System : Type uSystem}
  {Dynamics : Type uDynamics}
  {Window : Type uWindow}
  {Production : Type uProduction}
  {Probability : Type uProbability}
  {ProbabilityConstruction : Type uConstruction}
  {Time : Type uTime}
  {Regime : Type uRegime}
  (context : EntropyProductionFluctuationContext
    System Dynamics Window Production Probability ProbabilityConstruction Time Regime)

def modelAt
    (system : System)
    (dynamics : Dynamics)
    (positiveWindow negativeWindow : Window)
    (positiveProduction negativeProduction meanProduction : Production)
    (positiveProbability negativeProbability : Probability)
    (probabilityConstruction : ProbabilityConstruction)
    (observationTime longTime : Time)
    (regime : Regime) :
    EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime where
  system := system
  dynamics := dynamics
  positiveWindow := positiveWindow
  negativeWindow := negativeWindow
  positiveProduction := positiveProduction
  negativeProduction := negativeProduction
  meanProduction := meanProduction
  positiveProbability := positiveProbability
  negativeProbability := negativeProbability
  probabilityConstruction := probabilityConstruction
  observationTime := observationTime
  longTime := longTime
  regime := regime
  validAt := context.validAt
  systemSelectedAt := context.systemSelectedAt
  probabilityConstructionQualifiedAt :=
    context.probabilityConstructionQualifiedAt
  nonequilibriumStationaryAt := context.nonequilibriumStationaryAt
  dissipativeAt := context.dissipativeAt
  reversingSymmetryAt := context.reversingSymmetryAt
  windowSelectedAt := context.windowSelectedAt
  windowsReversalPairedAt := context.windowsReversalPairedAt
  productionsAssignedToWindowsAt := context.productionsAssignedToWindowsAt
  productionValuesOppositeAt := context.productionValuesOppositeAt
  meanProductionPositiveAt := context.meanProductionPositiveAt
  probabilityConstructionRepresentsWindowAt :=
    context.probabilityConstructionRepresentsWindowAt
  leadingLinearRatioCalculatedAt := context.leadingLinearRatioCalculatedAt
  finiteNegativeProductionAdmissibleAt :=
    context.finiteNegativeProductionAdmissibleAt
  negativeWindowHasNegativeEntropyProductionAt :=
    context.negativeWindowHasNegativeEntropyProductionAt
  negativeProbabilitySuppressedAtLongTimeAt :=
    context.negativeProbabilitySuppressedAtLongTimeAt
  longTimePositiveProductionDominatesAt :=
    context.longTimePositiveProductionDominatesAt
  ratioScopeQualifiedAt := context.ratioScopeQualifiedAt

/--
The unique fluctuation model fixed by the context's thirteen selected
physical values and eighteen route-defining relation families.
-/
def selectedModel :
    EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime :=
  context.modelAt context.selectedSystem context.selectedDynamics
    context.selectedPositiveWindow context.selectedNegativeWindow
      context.selectedPositiveProduction context.selectedNegativeProduction
        context.selectedMeanProduction context.selectedPositiveProbability
          context.selectedNegativeProbability
            context.selectedProbabilityConstruction
              context.selectedObservationTime context.selectedLongTime
                context.selectedRegime

/--
Exact fluctuation semantics is equality with the context-owned selected model,
not reconstruction from a candidate's own indices.
-/
def SelectedFluctuationSemanticsAt
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime) : Prop :=
  model = context.selectedModel

def FluctuationSymmetrySetupAt
    (_context : EntropyProductionFluctuationContext
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime)
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime) : Prop :=
  model.validAt model.system model.regime ∧
    model.systemSelectedAt model.system model.regime ∧
      model.probabilityConstructionQualifiedAt
          model.probabilityConstruction model.system model.regime ∧
        model.nonequilibriumStationaryAt
            model.system model.dynamics model.regime ∧
          model.dissipativeAt model.system model.dynamics model.regime ∧
            model.reversingSymmetryAt
                model.dynamics model.system model.regime ∧
              model.windowSelectedAt
                  model.positiveWindow model.observationTime model.system
                    model.regime ∧
                model.windowSelectedAt
                    model.negativeWindow model.observationTime model.system
                      model.regime ∧
                  model.windowsReversalPairedAt
                      model.positiveWindow model.negativeWindow model.dynamics
                        model.system model.regime ∧
                    model.productionsAssignedToWindowsAt
                        model.positiveProduction model.negativeProduction
                          model.positiveWindow model.negativeWindow
                            model.system model.regime ∧
                      model.productionValuesOppositeAt
                          model.positiveProduction model.negativeProduction
                            model.system model.regime ∧
                        model.meanProductionPositiveAt
                          model.meanProduction model.system model.regime

/--
The inhabited physical input boundary for grounding the selected fluctuation
model. It fixes the exact context-owned model together with the dissipative
stationary dynamics, reversing pair of selected windows, assigned opposite
production values, qualified probability construction, and positive mean.
Represented window probabilities, the ratio, finite negative production, and
long-time suppression remain outside this setup.
-/
def SelectedFluctuationSetupAt
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime) : Prop :=
  context.SelectedFluctuationSemanticsAt model ∧
    context.FluctuationSymmetrySetupAt model

def ProbabilityRepresentationCalculationAt
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime) : Prop :=
  context.FluctuationSymmetrySetupAt model ->
    model.probabilityConstructionRepresentsWindowAt
        model.probabilityConstruction model.positiveProbability
          model.positiveWindow model.system model.regime ∧
      model.probabilityConstructionRepresentsWindowAt
        model.probabilityConstruction model.negativeProbability
          model.negativeWindow model.system model.regime

/--
The paper-local probability-weight calculation stripped of its separate scope
assessment. Its conclusion is the ratio output, not a proof field stored in
the model.
-/
def LeadingProbabilityRatioCalculationAt
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime) : Prop :=
  context.FluctuationSymmetrySetupAt model ->
    model.probabilityConstructionRepresentsWindowAt
        model.probabilityConstruction model.positiveProbability
          model.positiveWindow model.system model.regime ->
      model.probabilityConstructionRepresentsWindowAt
          model.probabilityConstruction model.negativeProbability
            model.negativeWindow model.system model.regime ->
        model.leadingLinearRatioCalculatedAt
          model.positiveProbability model.negativeProbability
            model.positiveProduction model.observationTime model.system
              model.regime

def LeadingRatioCalculationAt
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime) : Prop :=
  context.FluctuationSymmetrySetupAt model ->
    model.probabilityConstructionRepresentsWindowAt
        model.probabilityConstruction model.positiveProbability
          model.positiveWindow model.system model.regime ->
      model.probabilityConstructionRepresentsWindowAt
          model.probabilityConstruction model.negativeProbability
            model.negativeWindow model.system model.regime ->
        model.leadingLinearRatioCalculatedAt
            model.positiveProbability model.negativeProbability
              model.positiveProduction model.observationTime model.system
                model.regime ∧
          model.ratioScopeQualifiedAt model.system model.regime

def FiniteNegativeProductionBridgeAt
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime) : Prop :=
  context.FluctuationSymmetrySetupAt model ->
    model.leadingLinearRatioCalculatedAt
        model.positiveProbability model.negativeProbability
          model.positiveProduction model.observationTime model.system
            model.regime ->
      model.finiteNegativeProductionAdmissibleAt
          model.negativeProduction model.negativeWindow model.system
            model.regime ∧
        model.negativeWindowHasNegativeEntropyProductionAt
          model.negativeProduction model.negativeWindow model.system
            model.regime

def AsymptoticSuppressionCalculationAt
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime) : Prop :=
  context.FluctuationSymmetrySetupAt model ->
    model.leadingLinearRatioCalculatedAt
        model.positiveProbability model.negativeProbability
          model.positiveProduction model.observationTime model.system
            model.regime ->
      model.negativeProbabilitySuppressedAtLongTimeAt
          model.negativeProbability model.longTime model.system model.regime ∧
        model.longTimePositiveProductionDominatesAt model.system model.regime

def FluctuationSymmetryRouteApplicableAt
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime) : Prop :=
  context.SelectedFluctuationSemanticsAt model ∧
    context.FluctuationSymmetrySetupAt model ∧
      context.ProbabilityRepresentationCalculationAt model ∧
        context.LeadingRatioCalculationAt model ∧
          context.FiniteNegativeProductionBridgeAt model ∧
            context.AsymptoticSuppressionCalculationAt model

/-- The exact route needed to explain the leading ratio and no later output. -/
def QualifiedFluctuationRatioRouteApplicableAt
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime) : Prop :=
  context.SelectedFluctuationSemanticsAt model ∧
    context.FluctuationSymmetrySetupAt model ∧
      context.ProbabilityRepresentationCalculationAt model ∧
        context.LeadingProbabilityRatioCalculationAt model ∧
          model.ratioScopeQualifiedAt model.system model.regime

/--
The nonvacuous probability-weighted reversal structure used by the structural
explanation. It contains the complete selected setup, actual represented
probabilities, a calculation contract, and the ratio's qualified scope. It
does not contain the calculated ratio output.
-/
def QualifiedFluctuationRatioConstraintAt
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime) : Prop :=
  context.SelectedFluctuationSemanticsAt model ∧
    context.FluctuationSymmetrySetupAt model ∧
      model.probabilityConstructionRepresentsWindowAt
          model.probabilityConstruction model.positiveProbability
            model.positiveWindow model.system model.regime ∧
        model.probabilityConstructionRepresentsWindowAt
            model.probabilityConstruction model.negativeProbability
              model.negativeWindow model.system model.regime ∧
          context.LeadingProbabilityRatioCalculationAt model ∧
            model.ratioScopeQualifiedAt model.system model.regime

/-!
This projection explains the common leading probability ratio. Reversing
symmetry alone is insufficient: the selected probability construction,
represented window probabilities, paper-local weight calculation, and scope
qualification are all required. No finite-negative or asymptotic consequence
enters the constraint. The projection also does not use the output-led
established endpoint, whose calculation contracts can be reconstructed from
stored outputs.
-/
def toStructuralExplanationContext
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime) :
    StructuralExplanationContext
      (EntropyProductionFluctuationModel
        System Dynamics Window Production Probability ProbabilityConstruction
          Time Regime)
      (QualifiedFluctuationRatioConstraint
        System Dynamics Window Production Probability ProbabilityConstruction
          Time Regime)
      (LeadingProbabilityRatioPhenomenon
        System Window Production Probability Time Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedQualifiedFluctuationRatioConstraint ∧
        regime = model.regime ∧
          constraint.system = candidate.system ∧
            constraint.dynamics = candidate.dynamics ∧
              constraint.positiveWindow = candidate.positiveWindow ∧
                constraint.negativeWindow = candidate.negativeWindow ∧
                  constraint.positiveProduction =
                      candidate.positiveProduction ∧
                    constraint.negativeProduction =
                        candidate.negativeProduction ∧
                      constraint.meanProduction = candidate.meanProduction ∧
                        constraint.positiveProbability =
                            candidate.positiveProbability ∧
                          constraint.negativeProbability =
                              candidate.negativeProbability ∧
                            constraint.probabilityConstruction =
                                candidate.probabilityConstruction ∧
                              constraint.observationTime =
                                  candidate.observationTime ∧
                                constraint.longTime = candidate.longTime ∧
                                  constraint.regime = regime ∧
                                    context.QualifiedFluctuationRatioConstraintAt
                                      candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedLeadingProbabilityRatioPhenomenon ∧
        regime = model.regime ∧
          phenomenon.system = candidate.system ∧
            phenomenon.positiveWindow = candidate.positiveWindow ∧
              phenomenon.negativeWindow = candidate.negativeWindow ∧
                phenomenon.positiveProduction = candidate.positiveProduction ∧
                  phenomenon.positiveProbability =
                      candidate.positiveProbability ∧
                    phenomenon.negativeProbability =
                        candidate.negativeProbability ∧
                      phenomenon.observationTime = candidate.observationTime ∧
                        phenomenon.regime = regime ∧
                          candidate.LeadingProbabilityRatioAt

/-!
The source-sensitive projection retains the same qualified reversal
constraint and leading-ratio phenomenon while additionally requiring one
realized typed paper derivation. ECM's finite-segment weight aggregation and
GC's SRB/Markov-partition calculation therefore remain distinct.
-/
def toSourceStructuralExplanationContext
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (EntropyProductionFluctuationModel
        System Dynamics Window Production Probability ProbabilityConstruction
          Time Regime)
      (QualifiedFluctuationRatioSourceConstraint
        System Dynamics Window Production Probability ProbabilityConstruction
          Time Regime Derivation)
      (LeadingProbabilityRatioPhenomenon
        System Window Production Probability Time Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedQualifiedFluctuationRatioSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedQualifiedFluctuationRatioConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- The probability-weighted reversal route structurally explains the ratio. -/
def RouteStructuralLeadingProbabilityRatioExplanationAt
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedLeadingProbabilityRatioPhenomenon model.regime

/-- Source-sensitive explanation by one typed paper-local ratio derivation. -/
def RouteSourceStructuralLeadingProbabilityRatioExplanationAt
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedLeadingProbabilityRatioPhenomenon model.regime

def EstablishedEntropyProductionFluctuationSymmetryAt
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime) : Prop :=
  context.SelectedFluctuationSemanticsAt model ∧
    model.NonvacuousEntropyProductionFluctuationSymmetryAt

theorem established_entropy_production_fluctuation_symmetry_iff_selected_and_nonvacuous
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime} :
    context.EstablishedEntropyProductionFluctuationSymmetryAt model ↔
      context.SelectedFluctuationSemanticsAt model ∧
        model.NonvacuousEntropyProductionFluctuationSymmetryAt := by
  rfl

def SharedClaimHoldsAt
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime) :
    EntropyProductionFluctuationClaim -> Prop
  | .selectedFluctuationSemantics =>
      context.SelectedFluctuationSemanticsAt model
  | .selectedFluctuationSetup => context.FluctuationSymmetrySetupAt model
  | .validRegime => model.validAt model.system model.regime
  | .selectedSystem => model.systemSelectedAt model.system model.regime
  | .selectedProbabilityConstruction =>
      model.probabilityConstructionQualifiedAt
        model.probabilityConstruction model.system model.regime
  | .stationaryState =>
      model.nonequilibriumStationaryAt model.system model.dynamics model.regime
  | .dissipativeDynamics =>
      model.dissipativeAt model.system model.dynamics model.regime
  | .reversingSymmetricDynamics =>
      model.reversingSymmetryAt model.dynamics model.system model.regime
  | .selectedObservationWindows =>
      model.windowSelectedAt
          model.positiveWindow model.observationTime model.system model.regime ∧
        model.windowSelectedAt
          model.negativeWindow model.observationTime model.system model.regime
  | .pairedObservationWindows =>
      model.windowsReversalPairedAt
        model.positiveWindow model.negativeWindow model.dynamics model.system
          model.regime
  | .assignedProductionValues =>
      model.productionsAssignedToWindowsAt
        model.positiveProduction model.negativeProduction model.positiveWindow
          model.negativeWindow model.system model.regime
  | .oppositeProductionValues =>
      model.productionValuesOppositeAt
        model.positiveProduction model.negativeProduction model.system
          model.regime
  | .positiveMeanProduction =>
      model.meanProductionPositiveAt
        model.meanProduction model.system model.regime
  | .representedProbabilities =>
      model.probabilityConstructionRepresentsWindowAt
          model.probabilityConstruction model.positiveProbability
            model.positiveWindow model.system model.regime ∧
        model.probabilityConstructionRepresentsWindowAt
          model.probabilityConstruction model.negativeProbability
            model.negativeWindow model.system model.regime
  | .leadingLinearProbabilityRatio =>
      model.leadingLinearRatioCalculatedAt
        model.positiveProbability model.negativeProbability
          model.positiveProduction model.observationTime model.system
            model.regime
  | .qualifiedRatioScope =>
      model.ratioScopeQualifiedAt model.system model.regime
  | .finiteNegativeProduction =>
      model.finiteNegativeProductionAdmissibleAt
        model.negativeProduction model.negativeWindow model.system model.regime
  | .negativeEntropyProductionWindow =>
      model.negativeWindowHasNegativeEntropyProductionAt
        model.negativeProduction model.negativeWindow model.system model.regime
  | .longTimeNegativeSuppression =>
      model.negativeProbabilitySuppressedAtLongTimeAt
        model.negativeProbability model.longTime model.system model.regime
  | .longTimePositiveProductionDominance =>
      model.longTimePositiveProductionDominatesAt model.system model.regime
  | .routeApplicable =>
      context.FluctuationSymmetryRouteApplicableAt model
  | .establishedFluctuationSymmetry =>
      context.EstablishedEntropyProductionFluctuationSymmetryAt model

def fluctuationTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime) :
    EntropyProductionFluctuationTheory
      Theory System Dynamics Window Production Probability ProbabilityConstruction Time Regime :=
  ⟨theory, model⟩

def fluctuationWorldAt
    {World : Type uWorld}
    (world : World)
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime) :
    EntropyProductionFluctuationWorld
      World System Dynamics Window Production Probability ProbabilityConstruction Time Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : EntropyProductionFluctuationInterpretation
      Theory World System Dynamics Window Production Probability ProbabilityConstruction Time Regime) :
    TheoryModelContext
      (EntropyProductionFluctuationWorld
        World System Dynamics Window Production Probability ProbabilityConstruction Time Regime)
      (EntropyProductionFluctuationTheory
        Theory System Dynamics Window Production Probability ProbabilityConstruction Time Regime)
      (EntropyProductionFluctuationModel
        System Dynamics Window Production Probability ProbabilityConstruction Time Regime)
      EntropyProductionFluctuationClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedFluctuationSemanticsAt model ∧
        context.SelectedFluctuationSetupAt model ∧
          interpretation.theoryUsesFluctuationModel theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedFluctuationSemanticsAt model ∧
        context.SelectedFluctuationSetupAt model ∧
          interpretation.fluctuationModelRepresentsWorld
            model representedWorld.world
  modelEntails model claim _ :=
    context.SelectedFluctuationSemanticsAt model ∧
      context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesFluctuationModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.fluctuationModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : EntropyProductionFluctuationInterpretation
      Theory World System Dynamics Window Production Probability ProbabilityConstruction Time Regime)
    (theory : Theory) (world : World)
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime) : Prop :=
  let theoryUse := fluctuationTheoryAt theory model
  let representedWorld := fluctuationWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedEntropyProductionFluctuationSymmetryAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : EntropyProductionFluctuationInterpretation
      Theory World System Dynamics Window Production Probability ProbabilityConstruction Time Regime)
    (theory : Theory) (world : World)
    (model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime) : Prop :=
  context.EstablishedEntropyProductionFluctuationSymmetryAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculations_make_fluctuation_route_applicable
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime}
    (selected : context.SelectedFluctuationSemanticsAt model)
    (setup : context.FluctuationSymmetrySetupAt model)
    (probabilities : context.ProbabilityRepresentationCalculationAt model)
    (ratio : context.LeadingRatioCalculationAt model)
    (finite : context.FiniteNegativeProductionBridgeAt model)
    (asymptotic : context.AsymptoticSuppressionCalculationAt model) :
    context.FluctuationSymmetryRouteApplicableAt model :=
  ⟨selected, setup, probabilities, ratio, finite, asymptotic⟩

/-- The qualified source constraint directly calculates the selected ratio. -/
theorem qualified_fluctuation_ratio_constraint_establishes_leading_ratio
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime}
    (constraintAt : context.QualifiedFluctuationRatioConstraintAt model) :
    model.LeadingProbabilityRatioAt := by
  rcases constraintAt with
    ⟨_selected, setup, positiveProbability, negativeProbability,
      ratioCalculation, _scope⟩
  exact ratioCalculation setup positiveProbability negativeProbability

theorem
    qualified_fluctuation_ratio_route_realizes_structural_probability_ratio_explanation
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime}
    (route : context.QualifiedFluctuationRatioRouteApplicableAt model) :
    context.RouteStructuralLeadingProbabilityRatioExplanationAt
      model := by
  rcases route with
    ⟨selected, setup, probabilityCalculation, ratioCalculation, scope⟩
  rcases probabilityCalculation setup with
    ⟨positiveProbability, negativeProbability⟩
  have constraintAt :
      context.QualifiedFluctuationRatioConstraintAt model :=
    ⟨selected, setup, positiveProbability, negativeProbability,
      ratioCalculation, scope⟩
  apply satisfied_necessitating_constraint_yields_structural_explanation
  · exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, constraintAt⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨candidateEq, _constraintEq, _regimeEq, _systemEq, _dynamicsEq,
        _positiveWindowEq, _negativeWindowEq, _positiveProductionEq,
        _negativeProductionEq, _meanProductionEq, _positiveProbabilityEq,
        _negativeProbabilityEq, _constructionEq, _observationTimeEq,
        _longTimeEq, _constraintRegimeEq, candidateConstraint⟩
    subst candidate
    have candidateRatio :=
      context
        |>.qualified_fluctuation_ratio_constraint_establishes_leading_ratio
          candidateConstraint
    exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        candidateRatio⟩

/--
A realized typed source and the raw qualified route structurally explain the
selected leading ratio without consuming an established, nonvacuous, or
ordinary explanation endpoint.
-/
theorem
    source_derivation_and_qualified_route_realize_source_structural_probability_ratio_explanation
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.QualifiedFluctuationRatioRouteApplicableAt model) :
    context.RouteSourceStructuralLeadingProbabilityRatioExplanationAt
      model sourceDerivation derivationObtains := by
  change
    (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      |>.StructurallyExplains model
        model.selectedLeadingProbabilityRatioPhenomenon model.regime
  rcases route with
    ⟨selected, setup, probabilityCalculation, ratioCalculation, scope⟩
  rcases probabilityCalculation setup with
    ⟨positiveProbability, negativeProbability⟩
  have constraintAt :
      context.QualifiedFluctuationRatioConstraintAt model :=
    ⟨selected, setup, positiveProbability, negativeProbability,
      ratioCalculation, scope⟩
  apply satisfied_necessitating_constraint_yields_structural_explanation
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, constraintAt⟩⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨candidateEq, _sourceConstraintEq, _sourceRegimeEq, _sourceRealized,
        ordinarySatisfaction⟩
    subst candidate
    rcases ordinarySatisfaction with
      ⟨_candidateEq, _constraintEq, _regimeEq, _systemEq, _dynamicsEq,
        _positiveWindowEq, _negativeWindowEq, _positiveProductionEq,
        _negativeProductionEq, _meanProductionEq, _positiveProbabilityEq,
        _negativeProbabilityEq, _constructionEq, _observationTimeEq,
        _longTimeEq, _constraintRegimeEq, candidateConstraint⟩
    have candidateRatio :=
      context
        |>.qualified_fluctuation_ratio_constraint_establishes_leading_ratio
          candidateConstraint
    exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        candidateRatio⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_probability_ratio_explanation_exposes_derivation
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.RouteSourceStructuralLeadingProbabilityRatioExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary qualified
leading-ratio explanation. The source necessitation proof is reused without
reconstructing a stronger probability-calculation route.
-/
theorem
    source_structural_probability_ratio_explanation_entails_ordinary_explanation
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.RouteSourceStructuralLeadingProbabilityRatioExplanationAt
        model sourceDerivation derivationObtains) :
    context.RouteStructuralLeadingProbabilityRatioExplanationAt model := by
  rcases explanation with
    ⟨sourceConstraint, sourceSatisfied, sourceNecessitates⟩
  have sourceConstraintSelected :
      sourceConstraint =
        model.selectedQualifiedFluctuationRatioSourceConstraint
          sourceDerivation derivationObtains :=
    sourceSatisfied.2.1
  have sourceRealized : derivationObtains sourceDerivation :=
    sourceSatisfied.2.2.2.1
  have ordinarySatisfies :=
    sourceSatisfied.2.2.2.2
  refine
    ⟨model.selectedQualifiedFluctuationRatioConstraint,
      ordinarySatisfies, ?_⟩
  intro candidate candidateSatisfies
  apply sourceNecessitates candidate
  rw [sourceConstraintSelected]
  exact
    ⟨candidateSatisfies.1, rfl, candidateSatisfies.2.2.1,
      sourceRealized, candidateSatisfies⟩

/-- Source-sensitive explanation entails the selected leading ratio. -/
theorem source_structural_probability_ratio_explanation_entails_ratio
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction
        Time Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.RouteSourceStructuralLeadingProbabilityRatioExplanationAt
        model sourceDerivation derivationObtains) :
    model.LeadingProbabilityRatioAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedLeadingProbabilityRatioPhenomenon model.regime
        explanation
  exact obtains.2.2.2.2.2.2.2.2.2.2.2

theorem applicable_route_establishes_entropy_production_fluctuation_symmetry
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime}
    (applicable : context.FluctuationSymmetryRouteApplicableAt model) :
    context.EstablishedEntropyProductionFluctuationSymmetryAt model := by
  rcases applicable with
    ⟨selected, setup, probabilityCalculation, ratioCalculation,
      finiteBridge, asymptoticCalculation⟩
  rcases probabilityCalculation setup with
    ⟨positiveProbability, negativeProbability⟩
  rcases ratioCalculation setup positiveProbability negativeProbability with
    ⟨ratio, scope⟩
  rcases finiteBridge setup ratio with ⟨finite, negativeIdentification⟩
  rcases asymptoticCalculation setup ratio with ⟨suppressed, dominance⟩
  rcases setup with
    ⟨valid, systemSelected, construction, stationary, dissipative, reversing,
      positiveWindow, negativeWindow, paired, assigned, opposite,
      positiveMean⟩
  exact
    ⟨selected,
      ⟨valid, systemSelected, construction, stationary, dissipative, reversing,
        positiveWindow, negativeWindow, paired, assigned, opposite,
        positiveMean,
        positiveProbability, negativeProbability, ratio, finite,
        negativeIdentification, suppressed, dominance, scope⟩⟩

theorem established_fluctuation_symmetry_exposes_complete_route
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime}
    (established :
      context.EstablishedEntropyProductionFluctuationSymmetryAt model) :
    context.FluctuationSymmetryRouteApplicableAt model := by
  rcases established with
    ⟨selected,
      ⟨valid, systemSelected, construction, stationary, dissipative,
        reversing, positiveWindow, negativeWindow, paired, assigned, opposite,
        positiveMean, positiveProbability, negativeProbability, ratio, finite,
        negativeIdentification, suppressed, dominance, scope⟩⟩
  have setup : context.FluctuationSymmetrySetupAt model :=
    ⟨valid, systemSelected, construction, stationary, dissipative, reversing,
      positiveWindow, negativeWindow, paired, assigned, opposite, positiveMean⟩
  have probabilityCalculation :
      context.ProbabilityRepresentationCalculationAt model :=
    fun _setup => ⟨positiveProbability, negativeProbability⟩
  have ratioCalculation : context.LeadingRatioCalculationAt model :=
    fun _setup _positiveProbability _negativeProbability => ⟨ratio, scope⟩
  have finiteBridge : context.FiniteNegativeProductionBridgeAt model :=
    fun _setup _ratio => ⟨finite, negativeIdentification⟩
  have asymptoticCalculation :
      context.AsymptoticSuppressionCalculationAt model :=
    fun _setup _ratio => ⟨suppressed, dominance⟩
  exact
    ⟨selected, setup, probabilityCalculation, ratioCalculation, finiteBridge,
      asymptoticCalculation⟩

theorem established_fluctuation_symmetry_exposes_ratio_and_limits
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime}
    (established :
      context.EstablishedEntropyProductionFluctuationSymmetryAt model) :
    model.leadingLinearRatioCalculatedAt
          model.positiveProbability model.negativeProbability
            model.positiveProduction model.observationTime model.system
              model.regime ∧
      model.finiteNegativeProductionAdmissibleAt
          model.negativeProduction model.negativeWindow model.system
            model.regime ∧
        model.negativeProbabilitySuppressedAtLongTimeAt
          model.negativeProbability model.longTime model.system model.regime := by
  rcases established.2 with
    ⟨_valid, _systemSelected, _construction, _stationary, _dissipative,
      _reversing, _positiveWindow, _negativeWindow, _paired, _assigned,
      _opposite, _positiveMean, _positiveProbability, _negativeProbability,
      ratio, finite, _negativeIdentification, suppressed, _dominance,
      _scope⟩
  exact ⟨ratio, finite, suppressed⟩

theorem
    established_fluctuation_exhibits_nonvacuous_entropy_production_fluctuation_symmetry
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime}
    (established :
      context.EstablishedEntropyProductionFluctuationSymmetryAt model) :
    model.NonvacuousEntropyProductionFluctuationSymmetryAt :=
  established.2

/--
The source-qualified directional preference is compatible with reversible
dynamics because both are retained in the same inhabited selected model.
-/
theorem established_fluctuation_symmetry_establishes_temporal_asymmetry
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime}
    (established :
      context.EstablishedEntropyProductionFluctuationSymmetryAt model) :
    model.selectedTemporalAsymmetryContext.DirectedTemporalAsymmetryAt
      model.system model.dynamics model.probabilityConstruction
        model.positiveWindow model.negativeWindow model.positiveProbability
          model.negativeProbability model.regime :=
  model.nonvacuous_fluctuation_symmetry_establishes_temporal_asymmetry
    established.2

theorem established_fluctuation_symmetry_realizes_every_shared_claim
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime}
    (established :
      context.EstablishedEntropyProductionFluctuationSymmetryAt model) :
    forall claim, context.SharedClaimHoldsAt model claim := by
  rcases established with
    ⟨selected,
    ⟨valid, systemSelected, construction, stationary, dissipative, reversing,
      positiveWindow, negativeWindow, paired, assigned, opposite, positiveMean,
      positiveProbability, negativeProbability, ratio, finite,
      negativeIdentification, suppressed, dominance, scope⟩⟩
  have setup : context.FluctuationSymmetrySetupAt model :=
    ⟨valid, systemSelected, construction, stationary, dissipative, reversing,
      positiveWindow, negativeWindow, paired, assigned, opposite, positiveMean⟩
  have probabilityCalculation :
      context.ProbabilityRepresentationCalculationAt model :=
    fun _setup => ⟨positiveProbability, negativeProbability⟩
  have ratioCalculation : context.LeadingRatioCalculationAt model :=
    fun _setup _positiveProbability _negativeProbability => ⟨ratio, scope⟩
  have finiteBridge : context.FiniteNegativeProductionBridgeAt model :=
    fun _setup _ratio => ⟨finite, negativeIdentification⟩
  have asymptoticCalculation :
      context.AsymptoticSuppressionCalculationAt model :=
    fun _setup _ratio => ⟨suppressed, dominance⟩
  have route : context.FluctuationSymmetryRouteApplicableAt model :=
    ⟨selected, setup, probabilityCalculation, ratioCalculation, finiteBridge,
      asymptoticCalculation⟩
  intro claim
  cases claim with
  | selectedFluctuationSemantics => exact selected
  | selectedFluctuationSetup =>
      exact
        ⟨valid, systemSelected, construction, stationary, dissipative,
          reversing,
          positiveWindow, negativeWindow, paired, assigned, opposite,
          positiveMean⟩
  | validRegime => exact valid
  | selectedSystem => exact systemSelected
  | selectedProbabilityConstruction => exact construction
  | stationaryState => exact stationary
  | dissipativeDynamics => exact dissipative
  | reversingSymmetricDynamics => exact reversing
  | selectedObservationWindows => exact ⟨positiveWindow, negativeWindow⟩
  | pairedObservationWindows => exact paired
  | assignedProductionValues => exact assigned
  | oppositeProductionValues => exact opposite
  | positiveMeanProduction => exact positiveMean
  | representedProbabilities => exact ⟨positiveProbability, negativeProbability⟩
  | leadingLinearProbabilityRatio => exact ratio
  | qualifiedRatioScope => exact scope
  | finiteNegativeProduction => exact finite
  | negativeEntropyProductionWindow => exact negativeIdentification
  | longTimeNegativeSuppression => exact suppressed
  | longTimePositiveProductionDominance => exact dominance
  | routeApplicable => exact route
  | establishedFluctuationSymmetry =>
      exact
        ⟨selected,
          ⟨valid, systemSelected, construction, stationary, dissipative,
            reversing, positiveWindow, negativeWindow, paired, assigned,
            opposite, positiveMean, positiveProbability, negativeProbability,
            ratio, finite, negativeIdentification, suppressed, dominance,
            scope⟩⟩

theorem established_symmetry_realizes_ensemble_law_with_finite_fluctuation
    {Ensemble : Type uEnsemble}
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime}
    (established :
      context.EstablishedEntropyProductionFluctuationSymmetryAt model)
    (paradigm :
      ProductionFluctuationContext Window Production System Ensemble)
    (reverseMatches :
      paradigm.reverseTrajectory model.positiveWindow = model.negativeWindow)
    (positiveAdmissible :
      paradigm.forwardAdmissible model.system model.positiveWindow)
    (negativeMember :
      paradigm.member model.negativeWindow
        (paradigm.forwardEnsemble model.system))
    (negativeProduction :
      paradigm.negativeProduction
        (paradigm.production model.negativeWindow))
    (ensembleLaw : paradigm.EnsembleSecondLaw model.system)
    (pairing : paradigm.ForwardReverseProductionPairing model.system) :
    context.SharedClaimHoldsAt model .finiteNegativeProduction ∧
      paradigm.EnsembleSecondLaw model.system ∧
        paradigm.ContainsNegativeFluctuation model.system ∧
          (paradigm.reverseAdmissible model.system model.negativeWindow ∧
            paradigm.forwardReverseRelated model.system model.positiveWindow
              model.negativeWindow ∧
            paradigm.oppositeProduction
              (paradigm.production model.positiveWindow)
              (paradigm.production model.negativeWindow)) := by
  have sharedFinite :=
    context.established_fluctuation_symmetry_realizes_every_shared_claim
      established .finiteNegativeProduction
  have partner :=
    forward_trajectory_has_admissible_reverse_partner
      paradigm model.system model.positiveWindow pairing positiveAdmissible
  have partnerAtSelected :
      paradigm.reverseAdmissible model.system model.negativeWindow ∧
        paradigm.forwardReverseRelated model.system model.positiveWindow
            model.negativeWindow ∧
          paradigm.oppositeProduction
            (paradigm.production model.positiveWindow)
            (paradigm.production model.negativeWindow) := by
    simpa [reverseMatches] using partner
  exact
    ⟨sharedFinite, ensembleLaw,
      ⟨model.negativeWindow, negativeMember, negativeProduction⟩,
      partnerAtSelected⟩

theorem established_symmetry_separates_ensemble_from_pathwise_second_law
    {Ensemble : Type uEnsemble}
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime}
    (established :
      context.EstablishedEntropyProductionFluctuationSymmetryAt model)
    (paradigm :
      ProductionFluctuationContext Window Production System Ensemble)
    (negativeMember :
      paradigm.member model.negativeWindow
        (paradigm.forwardEnsemble model.system))
    (negativeProduction :
      paradigm.negativeProduction
        (paradigm.production model.negativeWindow))
    (separated : paradigm.ProductionSignsSeparated)
    (ensembleLaw : paradigm.EnsembleSecondLaw model.system) :
    context.SharedClaimHoldsAt model .negativeEntropyProductionWindow ∧
      paradigm.EnsembleSecondLaw model.system ∧
        paradigm.ContainsNegativeFluctuation model.system ∧
          ¬paradigm.PathwiseSecondLaw model.system := by
  have sharedNegative :=
    context.established_fluctuation_symmetry_realizes_every_shared_claim
      established .negativeEntropyProductionWindow
  have fluctuation : paradigm.ContainsNegativeFluctuation model.system :=
    ⟨model.negativeWindow, negativeMember, negativeProduction⟩
  have lawSeparation :=
    paradigm.ensemble_second_law_with_negative_fluctuation_is_not_pathwise
      model.system separated ensembleLaw fluctuation
  exact
    ⟨sharedNegative, lawSeparation.1, lawSeparation.2.1,
      lawSeparation.2.2⟩

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : EntropyProductionFluctuationInterpretation
      Theory World System Dynamics Window Production Probability ProbabilityConstruction Time Regime)
    {theory : Theory} {world : World}
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime}
    (selected : context.SelectedFluctuationSemanticsAt model)
    (setup : context.SelectedFluctuationSetupAt model)
    (theoryUse : interpretation.theoryUsesFluctuationModel theory model)
    (worldRepresentation :
      interpretation.fluctuationModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      forall claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (fluctuationTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (fluctuationWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim.2⟩

theorem established_symmetry_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : EntropyProductionFluctuationInterpretation
      Theory World System Dynamics Window Production Probability ProbabilityConstruction Time Regime)
    {theory : Theory} {world : World}
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime}
    (established :
      context.EstablishedEntropyProductionFluctuationSymmetryAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedEntropyProductionFluctuationSymmetryAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_fluctuation_symmetry_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : EntropyProductionFluctuationInterpretation
      Theory World System Dynamics Window Production Probability ProbabilityConstruction Time Regime)
    {theory : Theory} {world : World}
    {model : EntropyProductionFluctuationModel
      System Dynamics Window Production Probability ProbabilityConstruction Time Regime}
    (grounded :
      context.TheoryModelGroundedEntropyProductionFluctuationSymmetryAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (fluctuationTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (fluctuationWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_fluctuation_symmetry_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim ⟨grounded.1.1, modelClaim⟩,
      grounded.2.2.2 claim ⟨grounded.1.1, modelClaim⟩⟩

namespace Countermodels

def stationaryWithoutReversalContext :
    EntropyProductionFluctuationContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedDynamics := ()
  selectedPositiveWindow := ()
  selectedNegativeWindow := ()
  selectedPositiveProduction := ()
  selectedNegativeProduction := ()
  selectedMeanProduction := ()
  selectedPositiveProbability := ()
  selectedNegativeProbability := ()
  selectedObservationTime := ()
  selectedLongTime := ()
  selectedRegime := ()
  selectedProbabilityConstruction := ()
  validAt := fun _ _ => True
  systemSelectedAt := fun _ _ => True
  probabilityConstructionQualifiedAt := fun _ _ _ => True
  nonequilibriumStationaryAt := fun _ _ _ => True
  dissipativeAt := fun _ _ _ => True
  reversingSymmetryAt := fun _ _ _ => True
  windowSelectedAt := fun _ _ _ _ => True
  windowsReversalPairedAt := fun _ _ _ _ _ => False
  productionsAssignedToWindowsAt := fun _ _ _ _ _ _ => True
  productionValuesOppositeAt := fun _ _ _ _ => True
  meanProductionPositiveAt := fun _ _ _ => True
  probabilityConstructionRepresentsWindowAt := fun _ _ _ _ _ => False
  leadingLinearRatioCalculatedAt := fun _ _ _ _ _ _ => False
  finiteNegativeProductionAdmissibleAt := fun _ _ _ _ => False
  negativeWindowHasNegativeEntropyProductionAt := fun _ _ _ _ => False
  negativeProbabilitySuppressedAtLongTimeAt := fun _ _ _ _ => False
  longTimePositiveProductionDominatesAt := fun _ _ => False
  ratioScopeQualifiedAt := fun _ _ => False

def stationaryWithoutReversalModel :=
  stationaryWithoutReversalContext.selectedModel

theorem stationary_dissipative_state_does_not_supply_reversal_pair :
    stationaryWithoutReversalModel.nonequilibriumStationaryAt
        stationaryWithoutReversalModel.system
          stationaryWithoutReversalModel.dynamics
            stationaryWithoutReversalModel.regime ∧
      stationaryWithoutReversalModel.dissipativeAt
          stationaryWithoutReversalModel.system
            stationaryWithoutReversalModel.dynamics
              stationaryWithoutReversalModel.regime ∧
        ¬stationaryWithoutReversalModel.windowsReversalPairedAt
          stationaryWithoutReversalModel.positiveWindow
            stationaryWithoutReversalModel.negativeWindow
              stationaryWithoutReversalModel.dynamics
                stationaryWithoutReversalModel.system
                  stationaryWithoutReversalModel.regime :=
  ⟨trivial, trivial, id⟩

def pairWithoutRatioContext :
    EntropyProductionFluctuationContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedDynamics := ()
  selectedPositiveWindow := ()
  selectedNegativeWindow := ()
  selectedPositiveProduction := ()
  selectedNegativeProduction := ()
  selectedMeanProduction := ()
  selectedPositiveProbability := ()
  selectedNegativeProbability := ()
  selectedObservationTime := ()
  selectedLongTime := ()
  selectedRegime := ()
  selectedProbabilityConstruction := ()
  validAt := fun _ _ => True
  systemSelectedAt := fun _ _ => True
  probabilityConstructionQualifiedAt := fun _ _ _ => True
  nonequilibriumStationaryAt := fun _ _ _ => True
  dissipativeAt := fun _ _ _ => True
  reversingSymmetryAt := fun _ _ _ => True
  windowSelectedAt := fun _ _ _ _ => True
  windowsReversalPairedAt := fun _ _ _ _ _ => True
  productionsAssignedToWindowsAt := fun _ _ _ _ _ _ => True
  productionValuesOppositeAt := fun _ _ _ _ => True
  meanProductionPositiveAt := fun _ _ _ => True
  probabilityConstructionRepresentsWindowAt := fun _ _ _ _ _ => True
  leadingLinearRatioCalculatedAt := fun _ _ _ _ _ _ => False
  finiteNegativeProductionAdmissibleAt := fun _ _ _ _ => False
  negativeWindowHasNegativeEntropyProductionAt := fun _ _ _ _ => False
  negativeProbabilitySuppressedAtLongTimeAt := fun _ _ _ _ => False
  longTimePositiveProductionDominatesAt := fun _ _ => False
  ratioScopeQualifiedAt := fun _ _ => False

def pairWithoutRatioModel := pairWithoutRatioContext.selectedModel

theorem reversal_pair_and_probabilities_do_not_calculate_ratio :
    pairWithoutRatioModel.windowsReversalPairedAt
        pairWithoutRatioModel.positiveWindow pairWithoutRatioModel.negativeWindow
          pairWithoutRatioModel.dynamics pairWithoutRatioModel.system
            pairWithoutRatioModel.regime ∧
      pairWithoutRatioModel.probabilityConstructionRepresentsWindowAt
          pairWithoutRatioModel.probabilityConstruction
            pairWithoutRatioModel.positiveProbability
              pairWithoutRatioModel.positiveWindow pairWithoutRatioModel.system
                pairWithoutRatioModel.regime ∧
        ¬pairWithoutRatioModel.leadingLinearRatioCalculatedAt
          pairWithoutRatioModel.positiveProbability
            pairWithoutRatioModel.negativeProbability
              pairWithoutRatioModel.positiveProduction
                pairWithoutRatioModel.observationTime pairWithoutRatioModel.system
                  pairWithoutRatioModel.regime :=
  ⟨trivial, trivial, id⟩

/-- A declared ratio output does not reconstruct an invalid physical setup. -/
def ratioWithoutStructureContext :=
  { pairWithoutRatioContext with
    validAt := fun _ _ => False
    leadingLinearRatioCalculatedAt := fun _ _ _ _ _ _ => True
    ratioScopeQualifiedAt := fun _ _ => True }

def ratioWithoutStructureModel := ratioWithoutStructureContext.selectedModel

theorem
    leading_ratio_output_without_valid_weighted_reversal_structure_does_not_realize_structural_explanation :
    (ratioWithoutStructureContext.toStructuralExplanationContext
        ratioWithoutStructureModel).phenomenonObtains
          ratioWithoutStructureModel
            ratioWithoutStructureModel.selectedLeadingProbabilityRatioPhenomenon
              ratioWithoutStructureModel.regime ∧
      ¬(ratioWithoutStructureContext
        |>.QualifiedFluctuationRatioConstraintAt
          ratioWithoutStructureModel) ∧
        ¬(ratioWithoutStructureContext
          |>.RouteStructuralLeadingProbabilityRatioExplanationAt
            ratioWithoutStructureModel) := by
  have phenomenon :
      (ratioWithoutStructureContext.toStructuralExplanationContext
          ratioWithoutStructureModel).phenomenonObtains
            ratioWithoutStructureModel
              ratioWithoutStructureModel.selectedLeadingProbabilityRatioPhenomenon
                ratioWithoutStructureModel.regime := by
    exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        trivial⟩
  have noConstraint :
      ¬(ratioWithoutStructureContext
        |>.QualifiedFluctuationRatioConstraintAt
          ratioWithoutStructureModel) := by
    intro constraintAt
    have valid := constraintAt.2.1.1
    change False at valid
    exact valid
  have noExplanation :
      ¬(ratioWithoutStructureContext
        |>.RouteStructuralLeadingProbabilityRatioExplanationAt
          ratioWithoutStructureModel) := by
    intro explanation
    rcases explanation with ⟨constraint, satisfied, _necessitates⟩
    rcases satisfied with
      ⟨_candidateEq, _constraintEq, _regimeEq, _systemEq, _dynamicsEq,
        _positiveWindowEq, _negativeWindowEq, _positiveProductionEq,
        _negativeProductionEq, _meanProductionEq, _positiveProbabilityEq,
        _negativeProbabilityEq, _constructionEq, _observationTimeEq,
        _longTimeEq, _constraintRegimeEq, constraintAt⟩
    exact noConstraint constraintAt
  exact ⟨phenomenon, noConstraint, noExplanation⟩

def completedContext :
    EntropyProductionFluctuationContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedDynamics := ()
  selectedPositiveWindow := ()
  selectedNegativeWindow := ()
  selectedPositiveProduction := ()
  selectedNegativeProduction := ()
  selectedMeanProduction := ()
  selectedPositiveProbability := ()
  selectedNegativeProbability := ()
  selectedObservationTime := ()
  selectedLongTime := ()
  selectedRegime := ()
  selectedProbabilityConstruction := ()
  validAt := fun _ _ => True
  systemSelectedAt := fun _ _ => True
  probabilityConstructionQualifiedAt := fun _ _ _ => True
  nonequilibriumStationaryAt := fun _ _ _ => True
  dissipativeAt := fun _ _ _ => True
  reversingSymmetryAt := fun _ _ _ => True
  windowSelectedAt := fun _ _ _ _ => True
  windowsReversalPairedAt := fun _ _ _ _ _ => True
  productionsAssignedToWindowsAt := fun _ _ _ _ _ _ => True
  productionValuesOppositeAt := fun _ _ _ _ => True
  meanProductionPositiveAt := fun _ _ _ => True
  probabilityConstructionRepresentsWindowAt := fun _ _ _ _ _ => True
  leadingLinearRatioCalculatedAt := fun _ _ _ _ _ _ => True
  finiteNegativeProductionAdmissibleAt := fun _ _ _ _ => True
  negativeWindowHasNegativeEntropyProductionAt := fun _ _ _ _ => True
  negativeProbabilitySuppressedAtLongTimeAt := fun _ _ _ _ => True
  longTimePositiveProductionDominatesAt := fun _ _ => True
  ratioScopeQualifiedAt := fun _ _ => True

def completedModel := completedContext.selectedModel

def completedResult :
    completedContext.EstablishedEntropyProductionFluctuationSymmetryAt
      completedModel := by
  apply
    completedContext
      |>.applicable_route_establishes_entropy_production_fluctuation_symmetry
  exact
    ⟨rfl,
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial⟩,
      fun _ => ⟨trivial, trivial⟩,
      fun _ _ _ => ⟨trivial, trivial⟩,
      fun _ _ => ⟨trivial, trivial⟩,
      fun _ _ => ⟨trivial, trivial⟩⟩

/-- The completed finite model's exact route for the leading ratio alone. -/
def completedQualifiedRatioRoute :
    completedContext.QualifiedFluctuationRatioRouteApplicableAt
      completedModel := by
  have fullRoute :=
    completedContext
      |>.established_fluctuation_symmetry_exposes_complete_route
        completedResult
  have probabilities := fullRoute.2.2.1 fullRoute.2.1
  have ratioAndScope :=
    fullRoute.2.2.2.1 fullRoute.2.1 probabilities.1 probabilities.2
  exact
    ⟨fullRoute.1, fullRoute.2.1, fullRoute.2.2.1,
      (fun setup positiveProbability negativeProbability =>
        (fullRoute.2.2.2.1 setup positiveProbability
          negativeProbability).1),
      ratioAndScope.2⟩

/--
A complete qualified ratio route, established fluctuation result, ordinary
structural explanation, and the full ratio phenomenon do not manufacture a
paper-local derivation.
-/
theorem
    complete_qualified_ratio_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedContext.EstablishedEntropyProductionFluctuationSymmetryAt
        completedModel ∧
      completedContext.QualifiedFluctuationRatioRouteApplicableAt
          completedModel ∧
        completedContext.RouteStructuralLeadingProbabilityRatioExplanationAt
            completedModel ∧
          ((completedContext.toSourceStructuralExplanationContext
              completedModel () (fun _ : Unit => False))
            |>.phenomenonObtains completedModel
              completedModel.selectedLeadingProbabilityRatioPhenomenon
                completedModel.regime) ∧
            ¬(completedContext
              |>.RouteSourceStructuralLeadingProbabilityRatioExplanationAt
                completedModel () (fun _ : Unit => False)) := by
  have ordinary :=
    completedContext
      |>.qualified_fluctuation_ratio_route_realizes_structural_probability_ratio_explanation
        completedQualifiedRatioRoute
  have phenomenon :
      (completedContext.toSourceStructuralExplanationContext
          completedModel () (fun _ : Unit => False))
        |>.phenomenonObtains completedModel
          completedModel.selectedLeadingProbabilityRatioPhenomenon
            completedModel.regime := by
    exact
      structural_explanation_entails_explained_phenomenon
        (completedContext.toStructuralExplanationContext completedModel)
        completedModel completedModel.selectedLeadingProbabilityRatioPhenomenon
          completedModel.regime ordinary
  refine
    ⟨completedResult, completedQualifiedRatioRoute, ordinary, phenomenon,
      ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

def allClaimsDeclaredTrue :
    EntropyProductionFluctuationInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesFluctuationModel := fun _ _ => True
  fluctuationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def groundingWithoutRouteContext :
    EntropyProductionFluctuationContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedDynamics := ()
  selectedPositiveWindow := ()
  selectedNegativeWindow := ()
  selectedPositiveProduction := ()
  selectedNegativeProduction := ()
  selectedMeanProduction := ()
  selectedPositiveProbability := ()
  selectedNegativeProbability := ()
  selectedObservationTime := ()
  selectedLongTime := ()
  selectedRegime := ()
  selectedProbabilityConstruction := ()
  validAt := fun _ _ => True
  systemSelectedAt := fun _ _ => True
  probabilityConstructionQualifiedAt := fun _ _ _ => True
  nonequilibriumStationaryAt := fun _ _ _ => True
  dissipativeAt := fun _ _ _ => True
  reversingSymmetryAt := fun _ _ _ => True
  windowSelectedAt := fun _ _ _ _ => True
  windowsReversalPairedAt := fun _ _ _ _ _ => True
  productionsAssignedToWindowsAt := fun _ _ _ _ _ _ => True
  productionValuesOppositeAt := fun _ _ _ _ => True
  meanProductionPositiveAt := fun _ _ _ => True
  probabilityConstructionRepresentsWindowAt := fun _ _ _ _ _ => False
  leadingLinearRatioCalculatedAt := fun _ _ _ _ _ _ => False
  finiteNegativeProductionAdmissibleAt := fun _ _ _ _ => False
  negativeWindowHasNegativeEntropyProductionAt := fun _ _ _ _ => False
  negativeProbabilitySuppressedAtLongTimeAt := fun _ _ _ _ => False
  longTimePositiveProductionDominatesAt := fun _ _ => False
  ratioScopeQualifiedAt := fun _ _ => False

def groundingWithoutRouteModel := groundingWithoutRouteContext.selectedModel

def groundingWithoutTechnicalRoute :
    groundingWithoutRouteContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () groundingWithoutRouteModel := by
  apply groundingWithoutRouteContext.theory_model_inputs_establish_grounding
    allClaimsDeclaredTrue (model := groundingWithoutRouteModel)
  · rfl
  · exact
      ⟨rfl,
        ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          trivial, trivial, trivial, trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _ _
    trivial
  · intro _ _
    trivial

theorem theory_model_grounding_does_not_supply_fluctuation_route :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () groundingWithoutRouteModel ∧
      ¬groundingWithoutRouteContext.FluctuationSymmetryRouteApplicableAt
        groundingWithoutRouteModel := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact (route.2.2.1 route.2.1).1

/--
Implication-shaped calculation contracts can all hold when their physical
setup is false. The direct established endpoint blocks that vacuity.
-/
theorem
    implication_valued_calculations_without_setup_do_not_exhibit_nonvacuous_entropy_production_fluctuation_symmetry :
    stationaryWithoutReversalContext.ProbabilityRepresentationCalculationAt
        stationaryWithoutReversalModel ∧
      stationaryWithoutReversalContext.LeadingRatioCalculationAt
          stationaryWithoutReversalModel ∧
        stationaryWithoutReversalContext.FiniteNegativeProductionBridgeAt
            stationaryWithoutReversalModel ∧
          stationaryWithoutReversalContext.AsymptoticSuppressionCalculationAt
              stationaryWithoutReversalModel ∧
            ¬(stationaryWithoutReversalModel
              |>.NonvacuousEntropyProductionFluctuationSymmetryAt) ∧
              ¬(stationaryWithoutReversalContext
                |>.EstablishedEntropyProductionFluctuationSymmetryAt
                  stationaryWithoutReversalModel) := by
  have noPair :=
    stationary_dissipative_state_does_not_supply_reversal_pair.2.2
  have noSetup :
      ¬stationaryWithoutReversalContext.FluctuationSymmetrySetupAt
        stationaryWithoutReversalModel := by
    intro setup
    rcases setup with
      ⟨_valid, _selected, _construction, _stationary, _dissipative,
        _reversing, _positiveWindow, _negativeWindow, paired, _assigned,
        _opposite, _positiveMean⟩
    exact noPair paired
  have noDirect :
      ¬(stationaryWithoutReversalModel
        |>.NonvacuousEntropyProductionFluctuationSymmetryAt) := by
    intro direct
    rcases direct with
      ⟨_valid, _selected, _construction, _stationary, _dissipative,
        _reversing, _positiveWindow, _negativeWindow, paired, _assigned,
        _opposite, _positiveMean, _positiveProbability, _negativeProbability,
        _ratio, _finite, _negativeIdentification, _suppressed, _dominance,
        _scope⟩
    exact noPair paired
  exact
    ⟨(fun setup => False.elim (noSetup setup)),
      (fun setup => False.elim (noSetup setup)),
      (fun setup => False.elim (noSetup setup)),
      (fun setup => False.elim (noSetup setup)), noDirect,
      (fun established => noDirect established.2)⟩

theorem
    setup_bounded_grounding_does_not_exhibit_nonvacuous_entropy_production_fluctuation_symmetry :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () groundingWithoutRouteModel ∧
      ¬(groundingWithoutRouteModel
          |>.NonvacuousEntropyProductionFluctuationSymmetryAt) ∧
        ¬(groundingWithoutRouteContext
          |>.EstablishedEntropyProductionFluctuationSymmetryAt
            groundingWithoutRouteModel) := by
  have noDirect :
      ¬(groundingWithoutRouteModel
        |>.NonvacuousEntropyProductionFluctuationSymmetryAt) := by
    intro direct
    rcases direct with
      ⟨_valid, _selected, _construction, _stationary, _dissipative,
        _reversing, _positiveWindow, _negativeWindow, _paired, _assigned,
        _opposite, _positiveMean, positiveProbability, _negativeProbability,
        _ratio, _finite, _negativeIdentification, _suppressed, _dominance,
        _scope⟩
    exact positiveProbability
  exact
    ⟨groundingWithoutTechnicalRoute, noDirect,
      (fun established => noDirect established.2)⟩

def rejectingInterpretation :
    EntropyProductionFluctuationInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesFluctuationModel := fun _ _ => False
  fluctuationModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_technical_route_does_not_supply_grounding :
    completedContext.EstablishedEntropyProductionFluctuationSymmetryAt
        completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () completedModel := by
  refine ⟨completedResult, ?_⟩
  intro grounding
  exact grounding.1.1.2.2.2

theorem theory_and_world_claims_do_not_reconstruct_fluctuation_route :
    (forall claim,
      allClaimsDeclaredTrue.theoryClaim
          () groundingWithoutRouteModel claim ∧
        allClaimsDeclaredTrue.physicalClaim
          () groundingWithoutRouteModel claim) ∧
      ¬groundingWithoutRouteContext.FluctuationSymmetryRouteApplicableAt
        groundingWithoutRouteModel := by
  constructor
  · intro _
    exact ⟨trivial, trivial⟩
  · exact theory_model_grounding_does_not_supply_fluctuation_route.2

namespace ModelSensitivity

def sensitivityContext :
    EntropyProductionFluctuationContext
      Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedSystem := false
  selectedDynamics := false
  selectedPositiveWindow := false
  selectedNegativeWindow := false
  selectedPositiveProduction := false
  selectedNegativeProduction := false
  selectedMeanProduction := false
  selectedPositiveProbability := false
  selectedNegativeProbability := false
  selectedObservationTime := false
  selectedLongTime := false
  selectedRegime := false
  selectedProbabilityConstruction := false
  validAt := fun system regime => system = false ∧ regime = false
  systemSelectedAt := fun system regime => system = false ∧ regime = false
  probabilityConstructionQualifiedAt := fun construction system regime =>
    construction = false ∧ system = false ∧ regime = false
  nonequilibriumStationaryAt := fun system dynamics regime =>
    system = false ∧ dynamics = false ∧ regime = false
  dissipativeAt := fun system dynamics regime =>
    system = false ∧ dynamics = false ∧ regime = false
  reversingSymmetryAt := fun dynamics system regime =>
    dynamics = false ∧ system = false ∧ regime = false
  windowSelectedAt := fun window time system regime =>
    window = false ∧ time = false ∧ system = false ∧ regime = false
  windowsReversalPairedAt :=
    fun positiveWindow negativeWindow dynamics system regime =>
      positiveWindow = false ∧ negativeWindow = false ∧
        dynamics = false ∧ system = false ∧ regime = false
  productionsAssignedToWindowsAt :=
    fun positiveProduction negativeProduction positiveWindow negativeWindow
        system regime =>
      positiveProduction = false ∧ negativeProduction = false ∧
        positiveWindow = false ∧ negativeWindow = false ∧
          system = false ∧ regime = false
  productionValuesOppositeAt :=
    fun positiveProduction negativeProduction system regime =>
      positiveProduction = false ∧ negativeProduction = false ∧
        system = false ∧ regime = false
  meanProductionPositiveAt := fun meanProduction system regime =>
    meanProduction = false ∧ system = false ∧ regime = false
  probabilityConstructionRepresentsWindowAt :=
    fun construction probability window system regime =>
      construction = false ∧ probability = false ∧ window = false ∧
        system = false ∧ regime = false
  leadingLinearRatioCalculatedAt :=
    fun positiveProbability negativeProbability positiveProduction
        observationTime system regime =>
      positiveProbability = false ∧ negativeProbability = false ∧
        positiveProduction = false ∧ observationTime = false ∧
          system = false ∧ regime = false
  finiteNegativeProductionAdmissibleAt :=
    fun negativeProduction negativeWindow system regime =>
      negativeProduction = false ∧ negativeWindow = false ∧
        system = false ∧ regime = false
  negativeWindowHasNegativeEntropyProductionAt :=
    fun negativeProduction negativeWindow system regime =>
      negativeProduction = false ∧ negativeWindow = false ∧
        system = false ∧ regime = false
  negativeProbabilitySuppressedAtLongTimeAt :=
    fun negativeProbability longTime system regime =>
      negativeProbability = false ∧ longTime = false ∧
        system = false ∧ regime = false
  longTimePositiveProductionDominatesAt := fun system regime =>
    system = false ∧ regime = false
  ratioScopeQualifiedAt := fun system regime =>
    system = false ∧ regime = false

def sensitivityModel := sensitivityContext.selectedModel

def changedSystemModel := { sensitivityModel with system := true }
def changedDynamicsModel := { sensitivityModel with dynamics := true }
def changedPositiveWindowModel :=
  { sensitivityModel with positiveWindow := true }
def changedNegativeWindowModel :=
  { sensitivityModel with negativeWindow := true }
def changedPositiveProductionModel :=
  { sensitivityModel with positiveProduction := true }
def changedNegativeProductionModel :=
  { sensitivityModel with negativeProduction := true }
def changedMeanProductionModel :=
  { sensitivityModel with meanProduction := true }
def changedPositiveProbabilityModel :=
  { sensitivityModel with positiveProbability := true }
def changedNegativeProbabilityModel :=
  { sensitivityModel with negativeProbability := true }
def changedObservationTimeModel :=
  { sensitivityModel with observationTime := true }
def changedLongTimeModel := { sensitivityModel with longTime := true }
def changedRegimeModel := { sensitivityModel with regime := true }
def changedProbabilityConstructionModel :=
  { sensitivityModel with probabilityConstruction := true }

theorem all_thirteen_selected_indices_are_observable :
    sensitivityContext.SelectedFluctuationSemanticsAt sensitivityModel ∧
      (¬sensitivityContext.SelectedFluctuationSemanticsAt
        changedSystemModel) ∧
      (¬sensitivityContext.SelectedFluctuationSemanticsAt
        changedDynamicsModel) ∧
      (¬sensitivityContext.SelectedFluctuationSemanticsAt
        changedPositiveWindowModel) ∧
      (¬sensitivityContext.SelectedFluctuationSemanticsAt
        changedNegativeWindowModel) ∧
      (¬sensitivityContext.SelectedFluctuationSemanticsAt
        changedPositiveProductionModel) ∧
      (¬sensitivityContext.SelectedFluctuationSemanticsAt
        changedNegativeProductionModel) ∧
      (¬sensitivityContext.SelectedFluctuationSemanticsAt
        changedMeanProductionModel) ∧
      (¬sensitivityContext.SelectedFluctuationSemanticsAt
        changedPositiveProbabilityModel) ∧
      (¬sensitivityContext.SelectedFluctuationSemanticsAt
        changedNegativeProbabilityModel) ∧
      (¬sensitivityContext.SelectedFluctuationSemanticsAt
        changedObservationTimeModel) ∧
      (¬sensitivityContext.SelectedFluctuationSemanticsAt
        changedLongTimeModel) ∧
      (¬sensitivityContext.SelectedFluctuationSemanticsAt
        changedRegimeModel) ∧
      ¬sensitivityContext.SelectedFluctuationSemanticsAt
        changedProbabilityConstructionModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.system) selected
    simp [changedSystemModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.dynamics) selected
    simp [changedDynamicsModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.positiveWindow) selected
    simp [changedPositiveWindowModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.negativeWindow) selected
    simp [changedNegativeWindowModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.positiveProduction) selected
    simp [changedPositiveProductionModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.negativeProduction) selected
    simp [changedNegativeProductionModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.meanProduction) selected
    simp [changedMeanProductionModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.positiveProbability) selected
    simp [changedPositiveProbabilityModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.negativeProbability) selected
    simp [changedNegativeProbabilityModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.observationTime) selected
    simp [changedObservationTimeModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.longTime) selected
    simp [changedLongTimeModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.probabilityConstruction) selected
    simp [changedProbabilityConstructionModel, sensitivityModel, selectedModel,
      sensitivityContext, modelAt] at changed

theorem probability_construction_is_semantically_active :
    sensitivityModel.probabilityConstructionQualifiedAt
        sensitivityModel.probabilityConstruction sensitivityModel.system
          sensitivityModel.regime ∧
      sensitivityModel.probabilityConstructionRepresentsWindowAt
          sensitivityModel.probabilityConstruction
            sensitivityModel.positiveProbability
              sensitivityModel.positiveWindow sensitivityModel.system
                sensitivityModel.regime ∧
        ¬changedProbabilityConstructionModel.probabilityConstructionQualifiedAt
            changedProbabilityConstructionModel.probabilityConstruction
              changedProbabilityConstructionModel.system
                changedProbabilityConstructionModel.regime ∧
          ¬changedProbabilityConstructionModel.probabilityConstructionRepresentsWindowAt
            changedProbabilityConstructionModel.probabilityConstruction
              changedProbabilityConstructionModel.positiveProbability
                changedProbabilityConstructionModel.positiveWindow
                  changedProbabilityConstructionModel.system
                    changedProbabilityConstructionModel.regime := by
  simp [sensitivityModel, changedProbabilityConstructionModel,
    sensitivityContext, selectedModel, modelAt]

def changedValidityModel :=
  { sensitivityModel with validAt := fun _ _ => False }
def changedSystemSelectionModel :=
  { sensitivityModel with systemSelectedAt := fun _ _ => False }
def changedConstructionQualificationModel :=
  { sensitivityModel with probabilityConstructionQualifiedAt := fun _ _ _ => False }
def changedStationarityModel :=
  { sensitivityModel with nonequilibriumStationaryAt := fun _ _ _ => False }
def changedDissipationModel :=
  { sensitivityModel with dissipativeAt := fun _ _ _ => False }
def changedReversingSymmetryModel :=
  { sensitivityModel with reversingSymmetryAt := fun _ _ _ => False }
def changedWindowSelectionModel :=
  { sensitivityModel with windowSelectedAt := fun _ _ _ _ => False }
def changedWindowPairModel :=
  { sensitivityModel with windowsReversalPairedAt :=
      fun _ _ _ _ _ => False }
def changedProductionAssignmentModel :=
  { sensitivityModel with productionsAssignedToWindowsAt :=
      fun _ _ _ _ _ _ => False }
def changedProductionOppositionModel :=
  { sensitivityModel with productionValuesOppositeAt :=
      fun _ _ _ _ => False }
def changedMeanPositivityModel :=
  { sensitivityModel with meanProductionPositiveAt := fun _ _ _ => False }
def changedProbabilityRepresentationModel :=
  { sensitivityModel with probabilityConstructionRepresentsWindowAt :=
      fun _ _ _ _ _ => False }
def changedRatioCalculationModel :=
  { sensitivityModel with leadingLinearRatioCalculatedAt :=
      fun _ _ _ _ _ _ => False }
def changedFiniteNegativeModel :=
  { sensitivityModel with finiteNegativeProductionAdmissibleAt :=
      fun _ _ _ _ => False }
def changedNegativeProductionIdentificationModel :=
  { sensitivityModel with
      negativeWindowHasNegativeEntropyProductionAt :=
        fun _ _ _ _ => False }
def changedSuppressionModel :=
  { sensitivityModel with negativeProbabilitySuppressedAtLongTimeAt :=
      fun _ _ _ _ => False }
def changedLongTimeDominanceModel :=
  { sensitivityModel with longTimePositiveProductionDominatesAt :=
      fun _ _ => False }
def changedScopeModel :=
  { sensitivityModel with ratioScopeQualifiedAt := fun _ _ => False }

private theorem changed_relation_breaks_selected_semantics
    (changed : EntropyProductionFluctuationModel
      Bool Bool Bool Bool Bool Bool Bool Bool)
    (observe :
      EntropyProductionFluctuationModel
          Bool Bool Bool Bool Bool Bool Bool Bool ->
        Prop)
    (changedFalse : ¬observe changed)
    (selectedTrue : observe sensitivityContext.selectedModel) :
    ¬sensitivityContext.SelectedFluctuationSemanticsAt changed := by
  intro selected
  exact changedFalse (selected ▸ selectedTrue)

theorem all_eighteen_relation_families_are_observable :
    ¬sensitivityContext.SelectedFluctuationSemanticsAt changedValidityModel ∧
      ¬sensitivityContext.SelectedFluctuationSemanticsAt
          changedSystemSelectionModel ∧
        ¬sensitivityContext.SelectedFluctuationSemanticsAt
            changedConstructionQualificationModel ∧
          ¬sensitivityContext.SelectedFluctuationSemanticsAt
              changedStationarityModel ∧
            ¬sensitivityContext.SelectedFluctuationSemanticsAt
                changedDissipationModel ∧
              ¬sensitivityContext.SelectedFluctuationSemanticsAt
                  changedReversingSymmetryModel ∧
                ¬sensitivityContext.SelectedFluctuationSemanticsAt
                    changedWindowSelectionModel ∧
                  ¬sensitivityContext.SelectedFluctuationSemanticsAt
                      changedWindowPairModel ∧
                    ¬sensitivityContext.SelectedFluctuationSemanticsAt
                        changedProductionAssignmentModel ∧
                      ¬sensitivityContext.SelectedFluctuationSemanticsAt
                          changedProductionOppositionModel ∧
                        ¬sensitivityContext.SelectedFluctuationSemanticsAt
                            changedMeanPositivityModel ∧
                          ¬sensitivityContext.SelectedFluctuationSemanticsAt
                              changedProbabilityRepresentationModel ∧
                            ¬sensitivityContext.SelectedFluctuationSemanticsAt
                                changedRatioCalculationModel ∧
                              ¬sensitivityContext.SelectedFluctuationSemanticsAt
                                  changedFiniteNegativeModel ∧
                                ¬sensitivityContext.SelectedFluctuationSemanticsAt
                                    changedNegativeProductionIdentificationModel ∧
                                  ¬sensitivityContext.SelectedFluctuationSemanticsAt
                                      changedSuppressionModel ∧
                                    ¬sensitivityContext.SelectedFluctuationSemanticsAt
                                        changedLongTimeDominanceModel ∧
                                      ¬sensitivityContext.SelectedFluctuationSemanticsAt
                                        changedScopeModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply changed_relation_breaks_selected_semantics
      changedValidityModel (fun model => model.validAt false false)
    · simp [changedValidityModel, sensitivityModel, sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedSystemSelectionModel
        (fun model => model.systemSelectedAt false false)
    · simp [changedSystemSelectionModel, sensitivityModel, sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedConstructionQualificationModel
        (fun model => model.probabilityConstructionQualifiedAt
          false false false)
    · simp [changedConstructionQualificationModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics changedStationarityModel
      (fun model => model.nonequilibriumStationaryAt false false false)
    · simp [changedStationarityModel, sensitivityModel, sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics changedDissipationModel
      (fun model => model.dissipativeAt false false false)
    · simp [changedDissipationModel, sensitivityModel, sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedReversingSymmetryModel
        (fun model => model.reversingSymmetryAt false false false)
    · simp [changedReversingSymmetryModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedWindowSelectionModel
        (fun model => model.windowSelectedAt false false false false)
    · simp [changedWindowSelectionModel, sensitivityModel, sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics changedWindowPairModel
      (fun model => model.windowsReversalPairedAt
        false false false false false)
    · simp [changedWindowPairModel, sensitivityModel, sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedProductionAssignmentModel
        (fun model => model.productionsAssignedToWindowsAt
          false false false false false false)
    · simp [changedProductionAssignmentModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedProductionOppositionModel
        (fun model => model.productionValuesOppositeAt
          false false false false)
    · simp [changedProductionOppositionModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics changedMeanPositivityModel
      (fun model => model.meanProductionPositiveAt false false false)
    · simp [changedMeanPositivityModel, sensitivityModel, sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedProbabilityRepresentationModel
        (fun model => model.probabilityConstructionRepresentsWindowAt
          false false false false false)
    · simp [changedProbabilityRepresentationModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics changedRatioCalculationModel
      (fun model => model.leadingLinearRatioCalculatedAt
        false false false false false false)
    · simp [changedRatioCalculationModel, sensitivityModel, sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics changedFiniteNegativeModel
      (fun model => model.finiteNegativeProductionAdmissibleAt
        false false false false)
    · simp [changedFiniteNegativeModel, sensitivityModel, sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedNegativeProductionIdentificationModel
        (fun model => model.negativeWindowHasNegativeEntropyProductionAt
          false false false false)
    · simp [changedNegativeProductionIdentificationModel, sensitivityModel,
        sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics changedSuppressionModel
      (fun model => model.negativeProbabilitySuppressedAtLongTimeAt
        false false false false)
    · simp [changedSuppressionModel, sensitivityModel, sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply
      changed_relation_breaks_selected_semantics
        changedLongTimeDominanceModel
      (fun model => model.longTimePositiveProductionDominatesAt false false)
    · simp [changedLongTimeDominanceModel, sensitivityModel, sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]
  · apply changed_relation_breaks_selected_semantics changedScopeModel
      (fun model => model.ratioScopeQualifiedAt false false)
    · simp [changedScopeModel, sensitivityModel, sensitivityContext]
    · simp [selectedModel, sensitivityContext, modelAt]

inductive SelectedEntropyProductionFluctuationIndex where
  | system
  | dynamics
  | positiveWindow
  | negativeWindow
  | positiveProduction
  | negativeProduction
  | meanProduction
  | positiveProbability
  | negativeProbability
  | probabilityConstruction
  | observationTime
  | longTime
  | regime
deriving DecidableEq, Repr

def mutateSelectedEntropyProductionFluctuationIndex :
    SelectedEntropyProductionFluctuationIndex →
      EntropyProductionFluctuationModel
        Bool Bool Bool Bool Bool Bool Bool Bool
  | .system => changedSystemModel
  | .dynamics => changedDynamicsModel
  | .positiveWindow => changedPositiveWindowModel
  | .negativeWindow => changedNegativeWindowModel
  | .positiveProduction => changedPositiveProductionModel
  | .negativeProduction => changedNegativeProductionModel
  | .meanProduction => changedMeanProductionModel
  | .positiveProbability => changedPositiveProbabilityModel
  | .negativeProbability => changedNegativeProbabilityModel
  | .probabilityConstruction => changedProbabilityConstructionModel
  | .observationTime => changedObservationTimeModel
  | .longTime => changedLongTimeModel
  | .regime => changedRegimeModel

inductive EntropyProductionFluctuationRetainedFamily where
  | validity
  | systemSelection
  | constructionQualification
  | stationarity
  | dissipation
  | reversingSymmetry
  | windowSelection
  | windowPairing
  | productionAssignment
  | productionOpposition
  | meanPositivity
  | probabilityRepresentation
  | ratioCalculation
  | finiteNegative
  | negativeProductionIdentification
  | suppression
  | longTimeDominance
  | ratioScope
deriving DecidableEq, Repr

def mutateEntropyProductionFluctuationRetainedFamily :
    EntropyProductionFluctuationRetainedFamily →
      EntropyProductionFluctuationModel
        Bool Bool Bool Bool Bool Bool Bool Bool
  | .validity => changedValidityModel
  | .systemSelection => changedSystemSelectionModel
  | .constructionQualification => changedConstructionQualificationModel
  | .stationarity => changedStationarityModel
  | .dissipation => changedDissipationModel
  | .reversingSymmetry => changedReversingSymmetryModel
  | .windowSelection => changedWindowSelectionModel
  | .windowPairing => changedWindowPairModel
  | .productionAssignment => changedProductionAssignmentModel
  | .productionOpposition => changedProductionOppositionModel
  | .meanPositivity => changedMeanPositivityModel
  | .probabilityRepresentation => changedProbabilityRepresentationModel
  | .ratioCalculation => changedRatioCalculationModel
  | .finiteNegative => changedFiniteNegativeModel
  | .negativeProductionIdentification =>
      changedNegativeProductionIdentificationModel
  | .suppression => changedSuppressionModel
  | .longTimeDominance => changedLongTimeDominanceModel
  | .ratioScope => changedScopeModel

theorem
    selected_semantics_model_has_nonvacuous_entropy_production_fluctuation_symmetry :
    sensitivityModel.NonvacuousEntropyProductionFluctuationSymmetryAt := by
  simp [EntropyProductionFluctuationModel.NonvacuousEntropyProductionFluctuationSymmetryAt,
    sensitivityModel, sensitivityContext, selectedModel, modelAt]

theorem
    all_thirteen_selected_indices_directly_change_nonvacuous_entropy_production_fluctuation_symmetry :
    ∀ index : SelectedEntropyProductionFluctuationIndex,
      sensitivityModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
        ¬((mutateSelectedEntropyProductionFluctuationIndex index)
          |>.NonvacuousEntropyProductionFluctuationSymmetryAt) := by
  intro index
  cases index <;>
    simp [EntropyProductionFluctuationModel.NonvacuousEntropyProductionFluctuationSymmetryAt,
      mutateSelectedEntropyProductionFluctuationIndex, sensitivityModel,
      changedSystemModel, changedDynamicsModel, changedPositiveWindowModel,
      changedNegativeWindowModel, changedPositiveProductionModel,
      changedNegativeProductionModel, changedMeanProductionModel,
      changedPositiveProbabilityModel, changedNegativeProbabilityModel,
      changedProbabilityConstructionModel, changedObservationTimeModel,
      changedLongTimeModel, changedRegimeModel, sensitivityContext,
      selectedModel, modelAt]

theorem
    all_eighteen_relation_families_directly_change_nonvacuous_entropy_production_fluctuation_symmetry :
    ∀ family : EntropyProductionFluctuationRetainedFamily,
      sensitivityModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
        ¬((mutateEntropyProductionFluctuationRetainedFamily family)
          |>.NonvacuousEntropyProductionFluctuationSymmetryAt) := by
  intro family
  cases family <;>
    simp [EntropyProductionFluctuationModel.NonvacuousEntropyProductionFluctuationSymmetryAt,
      mutateEntropyProductionFluctuationRetainedFamily, sensitivityModel,
      changedValidityModel, changedSystemSelectionModel,
      changedConstructionQualificationModel, changedStationarityModel,
      changedDissipationModel, changedReversingSymmetryModel,
      changedWindowSelectionModel, changedWindowPairModel,
      changedProductionAssignmentModel, changedProductionOppositionModel,
      changedMeanPositivityModel, changedProbabilityRepresentationModel,
      changedRatioCalculationModel, changedFiniteNegativeModel,
      changedNegativeProductionIdentificationModel, changedSuppressionModel,
      changedLongTimeDominanceModel, changedScopeModel, sensitivityContext,
      selectedModel, modelAt]

end ModelSensitivity

inductive PhysicalFluctuationSystem where
  | isoenergeticSllodShearedWcaDiskFluid
  | chaoticHypothesisShearedManyParticleFluid
deriving DecidableEq, Repr

inductive PhysicalFluctuationDynamics where
  | gaussThermostattedSllodSegmentDynamics
  | reversibleChaoticSrbCollisionMap
deriving DecidableEq, Repr

inductive PhysicalFluctuationWindow where
  | positiveShearEntropyProductionSegment
  | negativeShearEntropyProductionSegment
  | positiveSrbPhaseSpaceContractionTile
  | negativeSrbPhaseSpaceContractionTile
deriving DecidableEq, Repr

inductive PhysicalFluctuationProduction where
  | positiveShearDissipation
  | negativeShearDissipation
  | positiveMeanShearDissipation
  | positiveSrbPhaseSpaceContraction
  | negativeSrbPhaseSpaceContraction
  | positiveMeanSrbContraction
deriving DecidableEq, Repr

inductive PhysicalFluctuationProbability where
  | positiveFiniteTrajectoryWeight
  | negativeFiniteTrajectoryWeight
  | positiveSrbPartitionWeight
  | negativeSrbPartitionWeight
deriving DecidableEq, Repr

inductive PhysicalFluctuationConstruction where
  | conjecturedFiniteSegmentLyapunovWeight
  | assumedHyperbolicSrbMarkovWeight
deriving DecidableEq, Repr

inductive PhysicalFluctuationTime where
  | selectedFiniteShearSegment
  | longShearSuppressionObservation
  | selectedFiniteSrbTileBlock
  | longSrbLargeDeviationObservation
deriving DecidableEq, Repr

inductive PhysicalFluctuationRegime where
  | numericallyTestedFiniteShearSteadyState
  | assumedChaoticAsymptoticShearSteadyState
  | finiteTimeSrbCorrectionRegime
deriving DecidableEq, Repr

inductive PhysicalFluctuationReversal where
  | shearPreservingComposedSpatialTimeReversal
  | chaoticAttractorShearPreservingInvolution
  | bareTimeReversalReversingImposedShear
deriving DecidableEq, Repr

inductive PhysicalFluctuationSourceBridge where
  | gaussConstraintIdentifiesShearStressWithPhaseContraction
  | fixedShearSpatialTimeReversalNegatesLocalLyapunovSpectrum
  | markovTilesRepresentUnstableManifoldSrbWeight
  | stableUnstableTransversalityBoundsJacobianAngleFactor
deriving DecidableEq, Repr

inductive PhysicalFluctuationAssumption where
  | conjecturedFiniteSegmentNaturalMeasure
  | assumedWcaFluidHyperbolicity
  | finiteSegmentConditionalRatioDerivation
  | finiteRatioNumericalAgreement
  | unprovedManyBodyChaoticHypothesis
  | importedHyperbolicSrbConstruction
  | boundedSrbConditionalRatioDerivation
  | positiveMeanContraction
  | boundedAsymptoticCorrection
  | exactFiniteTimeRatio
deriving DecidableEq, Repr

inductive PhysicalFluctuationAssumptionStatus where
  | conjectured
  | assumed
  | importedConditional
  | conditionallyDerived
  | numericallySupported
  | boundedCorrection
  | established
  | unavailable
deriving DecidableEq, Repr

def physicalFluctuationReversalAt :
    PhysicalFluctuationDynamics → PhysicalFluctuationReversal → Prop
  | .gaussThermostattedSllodSegmentDynamics,
      .shearPreservingComposedSpatialTimeReversal => True
  | .reversibleChaoticSrbCollisionMap,
      .chaoticAttractorShearPreservingInvolution => True
  | _, _ => False

def physicalFluctuationSourceBridgeAt :
    PhysicalFluctuationConstruction → PhysicalFluctuationSourceBridge → Prop
  | .conjecturedFiniteSegmentLyapunovWeight,
      .gaussConstraintIdentifiesShearStressWithPhaseContraction => True
  | .conjecturedFiniteSegmentLyapunovWeight,
      .fixedShearSpatialTimeReversalNegatesLocalLyapunovSpectrum => True
  | .assumedHyperbolicSrbMarkovWeight,
      .markovTilesRepresentUnstableManifoldSrbWeight => True
  | .assumedHyperbolicSrbMarkovWeight,
      .stableUnstableTransversalityBoundsJacobianAngleFactor => True
  | _, _ => False

def physicalFluctuationAssumptionStatusAt :
    PhysicalFluctuationConstruction → PhysicalFluctuationAssumption →
      PhysicalFluctuationAssumptionStatus
  | .conjecturedFiniteSegmentLyapunovWeight,
      .conjecturedFiniteSegmentNaturalMeasure => .conjectured
  | .conjecturedFiniteSegmentLyapunovWeight,
      .assumedWcaFluidHyperbolicity => .assumed
  | .conjecturedFiniteSegmentLyapunovWeight,
      .finiteSegmentConditionalRatioDerivation => .conditionallyDerived
  | .conjecturedFiniteSegmentLyapunovWeight,
      .finiteRatioNumericalAgreement => .numericallySupported
  | .assumedHyperbolicSrbMarkovWeight,
      .unprovedManyBodyChaoticHypothesis => .assumed
  | .assumedHyperbolicSrbMarkovWeight,
      .importedHyperbolicSrbConstruction => .importedConditional
  | .assumedHyperbolicSrbMarkovWeight,
      .boundedSrbConditionalRatioDerivation => .conditionallyDerived
  | .assumedHyperbolicSrbMarkovWeight,
      .positiveMeanContraction => .numericallySupported
  | .assumedHyperbolicSrbMarkovWeight,
      .boundedAsymptoticCorrection => .boundedCorrection
  | _, _ => .unavailable

def physicalFluctuationProbabilityConstructionCompatibleAt :
    PhysicalFluctuationConstruction → PhysicalFluctuationSystem →
      PhysicalFluctuationRegime → Prop
  | .conjecturedFiniteSegmentLyapunovWeight,
      .isoenergeticSllodShearedWcaDiskFluid,
      .numericallyTestedFiniteShearSteadyState => True
  | .assumedHyperbolicSrbMarkovWeight,
      .chaoticHypothesisShearedManyParticleFluid,
      .assumedChaoticAsymptoticShearSteadyState => True
  | _, _, _ => False

def physicalFluctuationBoundedAsymptoticCorrectionAt
    (construction : PhysicalFluctuationConstruction) : Prop :=
  physicalFluctuationAssumptionStatusAt construction
    .boundedAsymptoticCorrection = .boundedCorrection

def physicalFluctuationExactFiniteTimeRatioAt
    (construction : PhysicalFluctuationConstruction) : Prop :=
  physicalFluctuationAssumptionStatusAt construction
    .exactFiniteTimeRatio = .established

def physicalEvansFiniteSegmentFluctuationContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime where
  selectedSystem := .isoenergeticSllodShearedWcaDiskFluid
  selectedDynamics := .gaussThermostattedSllodSegmentDynamics
  selectedPositiveWindow := .positiveShearEntropyProductionSegment
  selectedNegativeWindow := .negativeShearEntropyProductionSegment
  selectedPositiveProduction := .positiveShearDissipation
  selectedNegativeProduction := .negativeShearDissipation
  selectedMeanProduction := .positiveMeanShearDissipation
  selectedPositiveProbability := .positiveFiniteTrajectoryWeight
  selectedNegativeProbability := .negativeFiniteTrajectoryWeight
  selectedProbabilityConstruction := .conjecturedFiniteSegmentLyapunovWeight
  selectedObservationTime := .selectedFiniteShearSegment
  selectedLongTime := .longShearSuppressionObservation
  selectedRegime := .numericallyTestedFiniteShearSteadyState
  validAt := fun system regime =>
    match system, regime with
    | .isoenergeticSllodShearedWcaDiskFluid,
        .numericallyTestedFiniteShearSteadyState => True
    | .chaoticHypothesisShearedManyParticleFluid,
        .assumedChaoticAsymptoticShearSteadyState => True
    | _, _ => False
  systemSelectedAt := fun system regime =>
    match system, regime with
    | .isoenergeticSllodShearedWcaDiskFluid,
        .numericallyTestedFiniteShearSteadyState => True
    | .chaoticHypothesisShearedManyParticleFluid,
        .assumedChaoticAsymptoticShearSteadyState => True
    | _, _ => False
  probabilityConstructionQualifiedAt := fun construction system regime =>
    physicalFluctuationProbabilityConstructionCompatibleAt
        construction system regime ∧
      match construction with
      | .conjecturedFiniteSegmentLyapunovWeight =>
          physicalFluctuationAssumptionStatusAt construction
                .conjecturedFiniteSegmentNaturalMeasure = .conjectured ∧
            physicalFluctuationAssumptionStatusAt construction
              .assumedWcaFluidHyperbolicity = .assumed
      | .assumedHyperbolicSrbMarkovWeight =>
          physicalFluctuationAssumptionStatusAt construction
                .unprovedManyBodyChaoticHypothesis = .assumed ∧
            physicalFluctuationAssumptionStatusAt construction
                .importedHyperbolicSrbConstruction = .importedConditional ∧
              physicalFluctuationSourceBridgeAt construction
                .markovTilesRepresentUnstableManifoldSrbWeight
  nonequilibriumStationaryAt := fun system dynamics regime =>
    match system, dynamics, regime with
    | .isoenergeticSllodShearedWcaDiskFluid,
        .gaussThermostattedSllodSegmentDynamics,
        .numericallyTestedFiniteShearSteadyState => True
    | .chaoticHypothesisShearedManyParticleFluid,
        .reversibleChaoticSrbCollisionMap,
        .assumedChaoticAsymptoticShearSteadyState => True
    | _, _, _ => False
  dissipativeAt := fun system dynamics regime =>
    match system, dynamics, regime with
    | .isoenergeticSllodShearedWcaDiskFluid,
        .gaussThermostattedSllodSegmentDynamics,
        .numericallyTestedFiniteShearSteadyState =>
          physicalFluctuationSourceBridgeAt
              .conjecturedFiniteSegmentLyapunovWeight
                .gaussConstraintIdentifiesShearStressWithPhaseContraction
    | .chaoticHypothesisShearedManyParticleFluid,
        .reversibleChaoticSrbCollisionMap,
        .assumedChaoticAsymptoticShearSteadyState => True
    | _, _, _ => False
  reversingSymmetryAt := fun dynamics system regime =>
    match dynamics, system, regime with
    | .gaussThermostattedSllodSegmentDynamics,
        .isoenergeticSllodShearedWcaDiskFluid,
        .numericallyTestedFiniteShearSteadyState =>
          physicalFluctuationReversalAt dynamics
            .shearPreservingComposedSpatialTimeReversal
    | .reversibleChaoticSrbCollisionMap,
        .chaoticHypothesisShearedManyParticleFluid,
        .assumedChaoticAsymptoticShearSteadyState =>
          physicalFluctuationReversalAt dynamics
            .chaoticAttractorShearPreservingInvolution
    | _, _, _ => False
  windowSelectedAt := fun window time system regime =>
    match window, time, system, regime with
    | .positiveShearEntropyProductionSegment,
        .selectedFiniteShearSegment,
        .isoenergeticSllodShearedWcaDiskFluid,
        .numericallyTestedFiniteShearSteadyState => True
    | .negativeShearEntropyProductionSegment,
        .selectedFiniteShearSegment,
        .isoenergeticSllodShearedWcaDiskFluid,
        .numericallyTestedFiniteShearSteadyState => True
    | .positiveSrbPhaseSpaceContractionTile,
        .selectedFiniteSrbTileBlock,
        .chaoticHypothesisShearedManyParticleFluid,
        .assumedChaoticAsymptoticShearSteadyState => True
    | .negativeSrbPhaseSpaceContractionTile,
        .selectedFiniteSrbTileBlock,
        .chaoticHypothesisShearedManyParticleFluid,
        .assumedChaoticAsymptoticShearSteadyState => True
    | _, _, _, _ => False
  windowsReversalPairedAt :=
    fun positiveWindow negativeWindow dynamics system regime =>
      match positiveWindow, negativeWindow, dynamics, system, regime with
      | .positiveShearEntropyProductionSegment,
          .negativeShearEntropyProductionSegment,
          .gaussThermostattedSllodSegmentDynamics,
          .isoenergeticSllodShearedWcaDiskFluid,
          .numericallyTestedFiniteShearSteadyState =>
            physicalFluctuationSourceBridgeAt
                .conjecturedFiniteSegmentLyapunovWeight
                  .fixedShearSpatialTimeReversalNegatesLocalLyapunovSpectrum
      | .positiveSrbPhaseSpaceContractionTile,
          .negativeSrbPhaseSpaceContractionTile,
          .reversibleChaoticSrbCollisionMap,
          .chaoticHypothesisShearedManyParticleFluid,
          .assumedChaoticAsymptoticShearSteadyState => True
      | _, _, _, _, _ => False
  productionsAssignedToWindowsAt :=
    fun positive negative positiveWindow negativeWindow system regime =>
      match positive, negative, positiveWindow, negativeWindow, system,
          regime with
      | .positiveShearDissipation, .negativeShearDissipation,
          .positiveShearEntropyProductionSegment,
          .negativeShearEntropyProductionSegment,
          .isoenergeticSllodShearedWcaDiskFluid,
          .numericallyTestedFiniteShearSteadyState => True
      | .positiveSrbPhaseSpaceContraction,
          .negativeSrbPhaseSpaceContraction,
          .positiveSrbPhaseSpaceContractionTile,
          .negativeSrbPhaseSpaceContractionTile,
          .chaoticHypothesisShearedManyParticleFluid,
          .assumedChaoticAsymptoticShearSteadyState => True
      | _, _, _, _, _, _ => False
  productionValuesOppositeAt := fun positive negative system regime =>
    match positive, negative, system, regime with
    | .positiveShearDissipation, .negativeShearDissipation,
        .isoenergeticSllodShearedWcaDiskFluid,
        .numericallyTestedFiniteShearSteadyState => True
    | .positiveSrbPhaseSpaceContraction,
        .negativeSrbPhaseSpaceContraction,
        .chaoticHypothesisShearedManyParticleFluid,
        .assumedChaoticAsymptoticShearSteadyState => True
    | _, _, _, _ => False
  meanProductionPositiveAt := fun production system regime =>
    match production, system, regime with
    | .positiveMeanShearDissipation,
        .isoenergeticSllodShearedWcaDiskFluid,
        .numericallyTestedFiniteShearSteadyState => True
    | .positiveMeanSrbContraction,
        .chaoticHypothesisShearedManyParticleFluid,
        .assumedChaoticAsymptoticShearSteadyState =>
          physicalFluctuationAssumptionStatusAt
              .assumedHyperbolicSrbMarkovWeight
                .positiveMeanContraction = .numericallySupported
    | _, _, _ => False
  probabilityConstructionRepresentsWindowAt :=
    fun construction probability window system regime =>
      match construction, probability, window, system, regime with
      | .conjecturedFiniteSegmentLyapunovWeight,
          .positiveFiniteTrajectoryWeight,
          .positiveShearEntropyProductionSegment,
          .isoenergeticSllodShearedWcaDiskFluid,
          .numericallyTestedFiniteShearSteadyState => True
      | .conjecturedFiniteSegmentLyapunovWeight,
          .negativeFiniteTrajectoryWeight,
          .negativeShearEntropyProductionSegment,
          .isoenergeticSllodShearedWcaDiskFluid,
          .numericallyTestedFiniteShearSteadyState => True
      | .assumedHyperbolicSrbMarkovWeight,
          .positiveSrbPartitionWeight,
          .positiveSrbPhaseSpaceContractionTile,
          .chaoticHypothesisShearedManyParticleFluid,
          .assumedChaoticAsymptoticShearSteadyState => True
      | .assumedHyperbolicSrbMarkovWeight,
          .negativeSrbPartitionWeight,
          .negativeSrbPhaseSpaceContractionTile,
          .chaoticHypothesisShearedManyParticleFluid,
          .assumedChaoticAsymptoticShearSteadyState => True
      | _, _, _, _, _ => False
  leadingLinearRatioCalculatedAt :=
    fun positiveProbability negativeProbability positiveProduction time
        system regime =>
      match positiveProbability, negativeProbability, positiveProduction,
          time, system, regime with
      | .positiveFiniteTrajectoryWeight,
          .negativeFiniteTrajectoryWeight, .positiveShearDissipation,
          .selectedFiniteShearSegment,
          .isoenergeticSllodShearedWcaDiskFluid,
          .numericallyTestedFiniteShearSteadyState =>
            physicalFluctuationAssumptionStatusAt
                .conjecturedFiniteSegmentLyapunovWeight
                  .finiteSegmentConditionalRatioDerivation =
                    .conditionallyDerived
      | .positiveSrbPartitionWeight, .negativeSrbPartitionWeight,
          .positiveSrbPhaseSpaceContraction, .selectedFiniteSrbTileBlock,
          .chaoticHypothesisShearedManyParticleFluid,
          .assumedChaoticAsymptoticShearSteadyState =>
            physicalFluctuationAssumptionStatusAt
                  .assumedHyperbolicSrbMarkovWeight
                    .boundedSrbConditionalRatioDerivation =
                      .conditionallyDerived ∧
              physicalFluctuationSourceBridgeAt
                  .assumedHyperbolicSrbMarkovWeight
                    .stableUnstableTransversalityBoundsJacobianAngleFactor ∧
                physicalFluctuationBoundedAsymptoticCorrectionAt
                  .assumedHyperbolicSrbMarkovWeight
      | _, _, _, _, _, _ => False
  finiteNegativeProductionAdmissibleAt :=
    fun negativeProduction negativeWindow system regime =>
      match negativeProduction, negativeWindow, system, regime with
      | .negativeShearDissipation,
          .negativeShearEntropyProductionSegment,
          .isoenergeticSllodShearedWcaDiskFluid,
          .numericallyTestedFiniteShearSteadyState => True
      | .negativeSrbPhaseSpaceContraction,
          .negativeSrbPhaseSpaceContractionTile,
          .chaoticHypothesisShearedManyParticleFluid,
          .assumedChaoticAsymptoticShearSteadyState => True
      | _, _, _, _ => False
  negativeWindowHasNegativeEntropyProductionAt :=
    fun negativeProduction negativeWindow system regime =>
      match negativeProduction, negativeWindow, system, regime with
      | .negativeShearDissipation,
          .negativeShearEntropyProductionSegment,
          .isoenergeticSllodShearedWcaDiskFluid,
          .numericallyTestedFiniteShearSteadyState => True
      | .negativeSrbPhaseSpaceContraction,
          .negativeSrbPhaseSpaceContractionTile,
          .chaoticHypothesisShearedManyParticleFluid,
          .assumedChaoticAsymptoticShearSteadyState => True
      | _, _, _, _ => False
  negativeProbabilitySuppressedAtLongTimeAt :=
    fun probability time system regime =>
      match probability, time, system, regime with
      | .negativeFiniteTrajectoryWeight,
          .longShearSuppressionObservation,
          .isoenergeticSllodShearedWcaDiskFluid,
          .numericallyTestedFiniteShearSteadyState => True
      | .negativeSrbPartitionWeight,
          .longSrbLargeDeviationObservation,
          .chaoticHypothesisShearedManyParticleFluid,
          .assumedChaoticAsymptoticShearSteadyState => True
      | _, _, _, _ => False
  longTimePositiveProductionDominatesAt := fun system regime =>
    match system, regime with
    | .isoenergeticSllodShearedWcaDiskFluid,
        .numericallyTestedFiniteShearSteadyState => True
    | .chaoticHypothesisShearedManyParticleFluid,
        .assumedChaoticAsymptoticShearSteadyState => True
    | _, _ => False
  ratioScopeQualifiedAt := fun system regime =>
    match system, regime with
    | .isoenergeticSllodShearedWcaDiskFluid,
        .numericallyTestedFiniteShearSteadyState =>
          physicalFluctuationAssumptionStatusAt
              .conjecturedFiniteSegmentLyapunovWeight
                .conjecturedFiniteSegmentNaturalMeasure = .conjectured
    | .chaoticHypothesisShearedManyParticleFluid,
        .assumedChaoticAsymptoticShearSteadyState =>
          physicalFluctuationBoundedAsymptoticCorrectionAt
            .assumedHyperbolicSrbMarkovWeight
    | _, _ => False

def physicalEvansFiniteSegmentFluctuationModel :=
  physicalEvansFiniteSegmentFluctuationContext.selectedModel

def physicalEvansWithoutConjecturedSegmentMeasureContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalEvansFiniteSegmentFluctuationContext with
    probabilityConstructionQualifiedAt := fun construction system regime =>
      physicalFluctuationProbabilityConstructionCompatibleAt
          construction system regime ∧
        physicalFluctuationAssumptionStatusAt construction
          .conjecturedFiniteSegmentNaturalMeasure = .established }

def physicalEvansWithoutConjecturedSegmentMeasureModel :=
  physicalEvansWithoutConjecturedSegmentMeasureContext.selectedModel

def physicalEvansWithoutAssumedWcaHyperbolicityContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalEvansFiniteSegmentFluctuationContext with
    probabilityConstructionQualifiedAt := fun construction system regime =>
      physicalFluctuationProbabilityConstructionCompatibleAt
          construction system regime ∧
        physicalFluctuationAssumptionStatusAt construction
          .assumedWcaFluidHyperbolicity = .established }

def physicalEvansWithoutAssumedWcaHyperbolicityModel :=
  physicalEvansWithoutAssumedWcaHyperbolicityContext.selectedModel

def physicalEvansWithoutGaussThermostatContractionBridgeContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalEvansFiniteSegmentFluctuationContext with
    dissipativeAt := fun system dynamics regime =>
      match system, dynamics, regime with
      | .chaoticHypothesisShearedManyParticleFluid,
          .reversibleChaoticSrbCollisionMap,
          .assumedChaoticAsymptoticShearSteadyState => True
      | _, _, _ => False }

def physicalEvansWithoutGaussThermostatContractionBridgeModel :=
  physicalEvansWithoutGaussThermostatContractionBridgeContext.selectedModel

def physicalEvansWithoutShearPreservingReversalContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalEvansFiniteSegmentFluctuationContext with
    reversingSymmetryAt := fun dynamics _system _regime =>
      physicalFluctuationReversalAt dynamics
        .bareTimeReversalReversingImposedShear }

def physicalEvansWithoutShearPreservingReversalModel :=
  physicalEvansWithoutShearPreservingReversalContext.selectedModel

def physicalEvansWithoutReversedLyapunovSpectrumBridgeContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalEvansFiniteSegmentFluctuationContext with
    windowsReversalPairedAt :=
      fun positive negative dynamics system regime =>
        match positive, negative, dynamics, system, regime with
        | .positiveSrbPhaseSpaceContractionTile,
            .negativeSrbPhaseSpaceContractionTile,
            .reversibleChaoticSrbCollisionMap,
            .chaoticHypothesisShearedManyParticleFluid,
            .assumedChaoticAsymptoticShearSteadyState => True
        | _, _, _, _, _ => False }

def physicalEvansWithoutReversedLyapunovSpectrumBridgeModel :=
  physicalEvansWithoutReversedLyapunovSpectrumBridgeContext.selectedModel

def physicalEvansWithoutOppositeProductionContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalEvansFiniteSegmentFluctuationContext with
    productionValuesOppositeAt := fun positive negative _system _regime =>
      match positive, negative with
      | .positiveSrbPhaseSpaceContraction,
          .negativeSrbPhaseSpaceContraction => True
      | _, _ => False }

def physicalEvansWithoutOppositeProductionModel :=
  physicalEvansWithoutOppositeProductionContext.selectedModel

def physicalEvansWithoutRatioCalculationContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalEvansFiniteSegmentFluctuationContext with
    leadingLinearRatioCalculatedAt :=
      fun positive negative _production _time _system _regime =>
        match positive, negative with
        | .positiveSrbPartitionWeight, .negativeSrbPartitionWeight => True
        | _, _ => False }

def physicalEvansWithoutRatioCalculationModel :=
  physicalEvansWithoutRatioCalculationContext.selectedModel

def physicalEvansWithoutFiniteNegativeWindowContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalEvansFiniteSegmentFluctuationContext with
    finiteNegativeProductionAdmissibleAt :=
      fun production window _system _regime =>
        match production, window with
        | .negativeSrbPhaseSpaceContraction,
            .negativeSrbPhaseSpaceContractionTile => True
        | _, _ => False }

def physicalEvansWithoutFiniteNegativeWindowModel :=
  physicalEvansWithoutFiniteNegativeWindowContext.selectedModel

def physicalEvansWithoutLongTimeSuppressionContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalEvansFiniteSegmentFluctuationContext with
    negativeProbabilitySuppressedAtLongTimeAt :=
      fun probability time _system _regime =>
        match probability, time with
        | .negativeSrbPartitionWeight,
            .longSrbLargeDeviationObservation => True
        | _, _ => False }

def physicalEvansWithoutLongTimeSuppressionModel :=
  physicalEvansWithoutLongTimeSuppressionContext.selectedModel

def physicalGallavottiChaoticSrbFluctuationControlContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalEvansFiniteSegmentFluctuationContext with
    selectedSystem := .chaoticHypothesisShearedManyParticleFluid
    selectedDynamics := .reversibleChaoticSrbCollisionMap
    selectedPositiveWindow := .positiveSrbPhaseSpaceContractionTile
    selectedNegativeWindow := .negativeSrbPhaseSpaceContractionTile
    selectedPositiveProduction := .positiveSrbPhaseSpaceContraction
    selectedNegativeProduction := .negativeSrbPhaseSpaceContraction
    selectedMeanProduction := .positiveMeanSrbContraction
    selectedPositiveProbability := .positiveSrbPartitionWeight
    selectedNegativeProbability := .negativeSrbPartitionWeight
    selectedProbabilityConstruction := .assumedHyperbolicSrbMarkovWeight
    selectedObservationTime := .selectedFiniteSrbTileBlock
    selectedLongTime := .longSrbLargeDeviationObservation
    selectedRegime := .assumedChaoticAsymptoticShearSteadyState }

def physicalGallavottiChaoticSrbFluctuationControlModel :=
  physicalGallavottiChaoticSrbFluctuationControlContext.selectedModel

def physicalGallavottiWithoutChaoticHypothesisContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalGallavottiChaoticSrbFluctuationControlContext with
    probabilityConstructionQualifiedAt := fun construction system regime =>
      physicalFluctuationProbabilityConstructionCompatibleAt
          construction system regime ∧
        physicalFluctuationAssumptionStatusAt construction
          .unprovedManyBodyChaoticHypothesis = .established }

def physicalGallavottiWithoutChaoticHypothesisModel :=
  physicalGallavottiWithoutChaoticHypothesisContext.selectedModel

def physicalGallavottiWithoutImportedSrbConstructionContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalGallavottiChaoticSrbFluctuationControlContext with
    probabilityConstructionQualifiedAt := fun construction system regime =>
      physicalFluctuationProbabilityConstructionCompatibleAt
          construction system regime ∧
        physicalFluctuationAssumptionStatusAt construction
          .importedHyperbolicSrbConstruction = .established }

def physicalGallavottiWithoutImportedSrbConstructionModel :=
  physicalGallavottiWithoutImportedSrbConstructionContext.selectedModel

def physicalGallavottiWithoutUnstableManifoldMarkovBridgeContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalGallavottiChaoticSrbFluctuationControlContext with
    probabilityConstructionQualifiedAt := fun construction system regime =>
      physicalFluctuationProbabilityConstructionCompatibleAt
          construction system regime ∧
        physicalFluctuationSourceBridgeAt construction
          .fixedShearSpatialTimeReversalNegatesLocalLyapunovSpectrum }

def physicalGallavottiWithoutUnstableManifoldMarkovBridgeModel :=
  physicalGallavottiWithoutUnstableManifoldMarkovBridgeContext.selectedModel

def physicalGallavottiWithoutBoundedCorrectionScopeContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalGallavottiChaoticSrbFluctuationControlContext with
    ratioScopeQualifiedAt := fun system regime =>
      match system, regime with
      | .isoenergeticSllodShearedWcaDiskFluid,
          .numericallyTestedFiniteShearSteadyState => True
      | _, _ => False }

def physicalGallavottiWithoutBoundedCorrectionScopeModel :=
  physicalGallavottiWithoutBoundedCorrectionScopeContext.selectedModel

def physicalGallavottiWithoutTransverseAngleBoundBridgeContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalGallavottiChaoticSrbFluctuationControlContext with
    leadingLinearRatioCalculatedAt :=
      fun _positive _negative _production _time system regime =>
        match system, regime with
        | .isoenergeticSllodShearedWcaDiskFluid,
            .numericallyTestedFiniteShearSteadyState => True
        | .chaoticHypothesisShearedManyParticleFluid,
            .assumedChaoticAsymptoticShearSteadyState =>
              physicalFluctuationSourceBridgeAt
                  .assumedHyperbolicSrbMarkovWeight
                    .gaussConstraintIdentifiesShearStressWithPhaseContraction
        | _, _ => False }

def physicalGallavottiWithoutTransverseAngleBoundBridgeModel :=
  physicalGallavottiWithoutTransverseAngleBoundBridgeContext.selectedModel

def physicalGallavottiWithEvansSegmentConstructionContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalGallavottiChaoticSrbFluctuationControlContext with
    selectedProbabilityConstruction :=
      .conjecturedFiniteSegmentLyapunovWeight }

def physicalGallavottiWithEvansSegmentConstructionModel :=
  physicalGallavottiWithEvansSegmentConstructionContext.selectedModel

def physicalEvansWithSrbConstructionContext :
    EntropyProductionFluctuationContext
      PhysicalFluctuationSystem PhysicalFluctuationDynamics
        PhysicalFluctuationWindow PhysicalFluctuationProduction
          PhysicalFluctuationProbability PhysicalFluctuationConstruction
            PhysicalFluctuationTime PhysicalFluctuationRegime :=
  { physicalEvansFiniteSegmentFluctuationContext with
    selectedProbabilityConstruction := .assumedHyperbolicSrbMarkovWeight }

def physicalEvansWithSrbConstructionModel :=
  physicalEvansWithSrbConstructionContext.selectedModel

def physicalFluctuationProductionContext :
    ProductionFluctuationContext
      PhysicalFluctuationWindow PhysicalFluctuationProduction
        PhysicalFluctuationSystem PhysicalFluctuationSystem where
  reverseTrajectory
    | .positiveShearEntropyProductionSegment =>
        .negativeShearEntropyProductionSegment
    | .negativeShearEntropyProductionSegment =>
        .positiveShearEntropyProductionSegment
    | .positiveSrbPhaseSpaceContractionTile =>
        .negativeSrbPhaseSpaceContractionTile
    | .negativeSrbPhaseSpaceContractionTile =>
        .positiveSrbPhaseSpaceContractionTile
  forwardAdmissible := fun system trajectory =>
    match system, trajectory with
    | .isoenergeticSllodShearedWcaDiskFluid,
        .positiveShearEntropyProductionSegment => True
    | .chaoticHypothesisShearedManyParticleFluid,
        .positiveSrbPhaseSpaceContractionTile => True
    | _, _ => False
  reverseAdmissible := fun system trajectory =>
    match system, trajectory with
    | .isoenergeticSllodShearedWcaDiskFluid,
        .negativeShearEntropyProductionSegment => True
    | .chaoticHypothesisShearedManyParticleFluid,
        .negativeSrbPhaseSpaceContractionTile => True
    | _, _ => False
  production
    | .positiveShearEntropyProductionSegment => .positiveShearDissipation
    | .negativeShearEntropyProductionSegment => .negativeShearDissipation
    | .positiveSrbPhaseSpaceContractionTile =>
        .positiveSrbPhaseSpaceContraction
    | .negativeSrbPhaseSpaceContractionTile =>
        .negativeSrbPhaseSpaceContraction
  oppositeProduction := fun positive negative =>
    match positive, negative with
    | .positiveShearDissipation, .negativeShearDissipation => True
    | .positiveSrbPhaseSpaceContraction,
        .negativeSrbPhaseSpaceContraction => True
    | _, _ => False
  nonnegativeProduction
    | .positiveShearDissipation => True
    | .positiveMeanShearDissipation => True
    | .positiveSrbPhaseSpaceContraction => True
    | .positiveMeanSrbContraction => True
    | .negativeShearDissipation => False
    | .negativeSrbPhaseSpaceContraction => False
  negativeProduction
    | .negativeShearDissipation => True
    | .negativeSrbPhaseSpaceContraction => True
    | _ => False
  forwardReverseRelated := fun system forward reverse =>
    match system, forward, reverse with
    | .isoenergeticSllodShearedWcaDiskFluid,
        .positiveShearEntropyProductionSegment,
        .negativeShearEntropyProductionSegment => True
    | .chaoticHypothesisShearedManyParticleFluid,
        .positiveSrbPhaseSpaceContractionTile,
        .negativeSrbPhaseSpaceContractionTile => True
    | _, _, _ => False
  forwardEnsemble := id
  member := fun trajectory ensemble =>
    match trajectory, ensemble with
    | .positiveShearEntropyProductionSegment,
        .isoenergeticSllodShearedWcaDiskFluid => True
    | .negativeShearEntropyProductionSegment,
        .isoenergeticSllodShearedWcaDiskFluid => True
    | .positiveSrbPhaseSpaceContractionTile,
        .chaoticHypothesisShearedManyParticleFluid => True
    | .negativeSrbPhaseSpaceContractionTile,
        .chaoticHypothesisShearedManyParticleFluid => True
    | _, _ => False
  ensembleProductionNonnegative := fun _ => True

theorem
    physical_negative_fluctuations_preserve_ensemble_second_laws_without_pathwise_claims :
    physicalFluctuationProductionContext.EnsembleSecondLaw
        .isoenergeticSllodShearedWcaDiskFluid ∧
      ¬physicalFluctuationProductionContext.PathwiseSecondLaw
          .isoenergeticSllodShearedWcaDiskFluid ∧
        physicalFluctuationProductionContext.EnsembleSecondLaw
            .chaoticHypothesisShearedManyParticleFluid ∧
          ¬physicalFluctuationProductionContext.PathwiseSecondLaw
            .chaoticHypothesisShearedManyParticleFluid := by
  refine ⟨trivial, ?_, trivial, ?_⟩
  · intro pathwise
    have impossible :=
      pathwise .negativeShearEntropyProductionSegment trivial
    exact impossible
  · intro pathwise
    have impossible :=
      pathwise .negativeSrbPhaseSpaceContractionTile trivial
    exact impossible

theorem
    entropy_fluctuations_distinguish_sheared_segments_srb_measures_reversal_assumptions_and_temporal_arrows :
    physicalEvansFiniteSegmentFluctuationModel.system ≠
        physicalGallavottiChaoticSrbFluctuationControlModel.system ∧
      physicalEvansFiniteSegmentFluctuationModel.dynamics ≠
          physicalGallavottiChaoticSrbFluctuationControlModel.dynamics ∧
        physicalEvansFiniteSegmentFluctuationModel.positiveWindow ≠
            physicalGallavottiChaoticSrbFluctuationControlModel.positiveWindow ∧
          physicalEvansFiniteSegmentFluctuationModel.negativeWindow ≠
              physicalGallavottiChaoticSrbFluctuationControlModel.negativeWindow ∧
            physicalEvansFiniteSegmentFluctuationModel.positiveProduction ≠
                physicalGallavottiChaoticSrbFluctuationControlModel.positiveProduction ∧
              physicalEvansFiniteSegmentFluctuationModel.negativeProduction ≠
                  physicalGallavottiChaoticSrbFluctuationControlModel.negativeProduction ∧
                physicalEvansFiniteSegmentFluctuationModel.meanProduction ≠
                    physicalGallavottiChaoticSrbFluctuationControlModel.meanProduction ∧
                  physicalEvansFiniteSegmentFluctuationModel.positiveProbability ≠
                      physicalGallavottiChaoticSrbFluctuationControlModel.positiveProbability ∧
                    physicalEvansFiniteSegmentFluctuationModel.negativeProbability ≠
                        physicalGallavottiChaoticSrbFluctuationControlModel.negativeProbability ∧
                      physicalEvansFiniteSegmentFluctuationModel.probabilityConstruction ≠
                          physicalGallavottiChaoticSrbFluctuationControlModel.probabilityConstruction ∧
                        physicalEvansFiniteSegmentFluctuationModel.observationTime ≠
                            physicalGallavottiChaoticSrbFluctuationControlModel.observationTime ∧
                          physicalEvansFiniteSegmentFluctuationModel.longTime ≠
                              physicalGallavottiChaoticSrbFluctuationControlModel.longTime ∧
                            physicalEvansFiniteSegmentFluctuationModel.regime ≠
                                physicalGallavottiChaoticSrbFluctuationControlModel.regime ∧
                              physicalFluctuationReversalAt
                                  .gaussThermostattedSllodSegmentDynamics
                                    .shearPreservingComposedSpatialTimeReversal ∧
                                ¬physicalFluctuationReversalAt
                                    .gaussThermostattedSllodSegmentDynamics
                                      .bareTimeReversalReversingImposedShear ∧
                                  physicalFluctuationReversalAt
                                      .reversibleChaoticSrbCollisionMap
                                        .chaoticAttractorShearPreservingInvolution ∧
                                    ¬physicalFluctuationReversalAt
                                        .reversibleChaoticSrbCollisionMap
                                          .shearPreservingComposedSpatialTimeReversal ∧
                                      physicalFluctuationSourceBridgeAt
                                          .conjecturedFiniteSegmentLyapunovWeight
                                            .gaussConstraintIdentifiesShearStressWithPhaseContraction ∧
                                        physicalFluctuationSourceBridgeAt
                                            .conjecturedFiniteSegmentLyapunovWeight
                                              .fixedShearSpatialTimeReversalNegatesLocalLyapunovSpectrum ∧
                                          ¬physicalFluctuationSourceBridgeAt
                                              .conjecturedFiniteSegmentLyapunovWeight
                                                .markovTilesRepresentUnstableManifoldSrbWeight ∧
                                            physicalFluctuationSourceBridgeAt
                                                .assumedHyperbolicSrbMarkovWeight
                                                  .markovTilesRepresentUnstableManifoldSrbWeight ∧
                                              physicalFluctuationSourceBridgeAt
                                                  .assumedHyperbolicSrbMarkovWeight
                                                    .stableUnstableTransversalityBoundsJacobianAngleFactor ∧
                                                ¬physicalFluctuationSourceBridgeAt
                                                    .assumedHyperbolicSrbMarkovWeight
                                                      .fixedShearSpatialTimeReversalNegatesLocalLyapunovSpectrum ∧
                                                  physicalFluctuationAssumptionStatusAt
                                                      .conjecturedFiniteSegmentLyapunovWeight
                                                        .conjecturedFiniteSegmentNaturalMeasure = .conjectured ∧
                                                    physicalFluctuationAssumptionStatusAt
                                                        .conjecturedFiniteSegmentLyapunovWeight
                                                          .assumedWcaFluidHyperbolicity = .assumed ∧
                                                      physicalFluctuationAssumptionStatusAt
                                                          .conjecturedFiniteSegmentLyapunovWeight
                                                            .finiteSegmentConditionalRatioDerivation = .conditionallyDerived ∧
                                                        physicalFluctuationAssumptionStatusAt
                                                            .conjecturedFiniteSegmentLyapunovWeight
                                                              .finiteRatioNumericalAgreement = .numericallySupported ∧
                                                          physicalFluctuationAssumptionStatusAt
                                                              .assumedHyperbolicSrbMarkovWeight
                                                                .unprovedManyBodyChaoticHypothesis = .assumed ∧
                                                            physicalFluctuationAssumptionStatusAt
                                                                .assumedHyperbolicSrbMarkovWeight
                                                                  .importedHyperbolicSrbConstruction = .importedConditional ∧
                                                              physicalFluctuationAssumptionStatusAt
                                                                  .assumedHyperbolicSrbMarkovWeight
                                                                    .boundedSrbConditionalRatioDerivation = .conditionallyDerived ∧
                                                                physicalFluctuationAssumptionStatusAt
                                                                    .assumedHyperbolicSrbMarkovWeight
                                                                      .positiveMeanContraction = .numericallySupported ∧
                                                                  physicalFluctuationBoundedAsymptoticCorrectionAt
                                                                      .assumedHyperbolicSrbMarkovWeight ∧
                                                                    ¬physicalFluctuationBoundedAsymptoticCorrectionAt
                                                                        .conjecturedFiniteSegmentLyapunovWeight ∧
                                                                      ¬physicalFluctuationExactFiniteTimeRatioAt
                                                                          .conjecturedFiniteSegmentLyapunovWeight ∧
                                                                        ¬physicalFluctuationExactFiniteTimeRatioAt
                                                                            .assumedHyperbolicSrbMarkovWeight ∧
                                                                          ¬physicalEvansWithoutConjecturedSegmentMeasureModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
                                                                            ¬physicalEvansWithoutAssumedWcaHyperbolicityModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
                                                                              ¬physicalEvansWithoutGaussThermostatContractionBridgeModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
                                                                                ¬physicalEvansWithoutShearPreservingReversalModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
                                                                                  ¬physicalEvansWithoutReversedLyapunovSpectrumBridgeModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
                                                                                    ¬physicalEvansWithoutOppositeProductionModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
                                                                                      ¬physicalEvansWithoutRatioCalculationModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
                                                                                        ¬physicalEvansWithoutFiniteNegativeWindowModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
                                                                                          ¬physicalEvansWithoutLongTimeSuppressionModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
                                                                                            ¬physicalGallavottiWithoutChaoticHypothesisModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
                                                                                              ¬physicalGallavottiWithoutImportedSrbConstructionModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
                                                                                                ¬physicalGallavottiWithoutUnstableManifoldMarkovBridgeModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
                                                                                                  ¬physicalGallavottiWithoutBoundedCorrectionScopeModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
                                                                                                    ¬physicalGallavottiWithoutTransverseAngleBoundBridgeModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
                                                                                                      ¬physicalGallavottiWithEvansSegmentConstructionModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
                                                                                                        ¬physicalEvansWithSrbConstructionModel.NonvacuousEntropyProductionFluctuationSymmetryAt ∧
                                                                                                          physicalEvansFiniteSegmentFluctuationContext.EstablishedEntropyProductionFluctuationSymmetryAt
                                                                                                              physicalEvansFiniteSegmentFluctuationModel ∧
                                                                                                            physicalGallavottiChaoticSrbFluctuationControlContext.EstablishedEntropyProductionFluctuationSymmetryAt
                                                                                                                physicalGallavottiChaoticSrbFluctuationControlModel ∧
                                                                                                              physicalEvansFiniteSegmentFluctuationModel.selectedTemporalAsymmetryContext.DirectedTemporalAsymmetryAt
                                                                                          physicalEvansFiniteSegmentFluctuationModel.system
                                                                                            physicalEvansFiniteSegmentFluctuationModel.dynamics
                                                                                              physicalEvansFiniteSegmentFluctuationModel.probabilityConstruction
                                                                                                physicalEvansFiniteSegmentFluctuationModel.positiveWindow
                                                                                                  physicalEvansFiniteSegmentFluctuationModel.negativeWindow
                                                                                                    physicalEvansFiniteSegmentFluctuationModel.positiveProbability
                                                                                                      physicalEvansFiniteSegmentFluctuationModel.negativeProbability
                                                                                                        physicalEvansFiniteSegmentFluctuationModel.regime ∧
                                                                                                                physicalGallavottiChaoticSrbFluctuationControlModel.selectedTemporalAsymmetryContext.DirectedTemporalAsymmetryAt
                                                                                            physicalGallavottiChaoticSrbFluctuationControlModel.system
                                                                                              physicalGallavottiChaoticSrbFluctuationControlModel.dynamics
                                                                                                physicalGallavottiChaoticSrbFluctuationControlModel.probabilityConstruction
                                                                                                  physicalGallavottiChaoticSrbFluctuationControlModel.positiveWindow
                                                                                                    physicalGallavottiChaoticSrbFluctuationControlModel.negativeWindow
                                                                                                      physicalGallavottiChaoticSrbFluctuationControlModel.positiveProbability
                                                                                                        physicalGallavottiChaoticSrbFluctuationControlModel.negativeProbability
                                                                                                          physicalGallavottiChaoticSrbFluctuationControlModel.regime ∧
                                                                                                                  physicalFluctuationProductionContext.EnsembleSecondLaw
                                                                                              .isoenergeticSllodShearedWcaDiskFluid ∧
                                                                                                                    ¬physicalFluctuationProductionContext.PathwiseSecondLaw
                                                                                                .isoenergeticSllodShearedWcaDiskFluid ∧
                                                                                                                      physicalFluctuationProductionContext.EnsembleSecondLaw
                                                                                                  .chaoticHypothesisShearedManyParticleFluid ∧
                                                                                                                        ¬physicalFluctuationProductionContext.PathwiseSecondLaw
                                                                                                  .chaoticHypothesisShearedManyParticleFluid := by
  have evansSymmetry :
      physicalEvansFiniteSegmentFluctuationModel.NonvacuousEntropyProductionFluctuationSymmetryAt := by
    simp [EntropyProductionFluctuationModel.NonvacuousEntropyProductionFluctuationSymmetryAt,
      physicalEvansFiniteSegmentFluctuationModel,
      physicalEvansFiniteSegmentFluctuationContext,
      physicalFluctuationProbabilityConstructionCompatibleAt,
      physicalFluctuationAssumptionStatusAt,
      physicalFluctuationSourceBridgeAt,
      physicalFluctuationReversalAt, selectedModel, modelAt]
  have gallavottiSymmetry :
      physicalGallavottiChaoticSrbFluctuationControlModel.NonvacuousEntropyProductionFluctuationSymmetryAt := by
    simp [EntropyProductionFluctuationModel.NonvacuousEntropyProductionFluctuationSymmetryAt,
      physicalGallavottiChaoticSrbFluctuationControlModel,
      physicalGallavottiChaoticSrbFluctuationControlContext,
      physicalEvansFiniteSegmentFluctuationContext,
      physicalFluctuationProbabilityConstructionCompatibleAt,
      physicalFluctuationAssumptionStatusAt,
      physicalFluctuationSourceBridgeAt,
      physicalFluctuationBoundedAsymptoticCorrectionAt,
      physicalFluctuationReversalAt, selectedModel, modelAt]
  have evansArrow :=
    EntropyProductionFluctuationModel.nonvacuous_fluctuation_symmetry_establishes_temporal_asymmetry
      physicalEvansFiniteSegmentFluctuationModel evansSymmetry
  have gallavottiArrow :=
    EntropyProductionFluctuationModel.nonvacuous_fluctuation_symmetry_establishes_temporal_asymmetry
      physicalGallavottiChaoticSrbFluctuationControlModel gallavottiSymmetry
  have lawSeparation :=
    physical_negative_fluctuations_preserve_ensemble_second_laws_without_pathwise_claims
  simp [physicalEvansFiniteSegmentFluctuationModel,
    physicalEvansFiniteSegmentFluctuationContext,
    physicalEvansWithoutConjecturedSegmentMeasureModel,
    physicalEvansWithoutConjecturedSegmentMeasureContext,
    physicalEvansWithoutAssumedWcaHyperbolicityModel,
    physicalEvansWithoutAssumedWcaHyperbolicityContext,
    physicalEvansWithoutGaussThermostatContractionBridgeModel,
    physicalEvansWithoutGaussThermostatContractionBridgeContext,
    physicalEvansWithoutShearPreservingReversalModel,
    physicalEvansWithoutShearPreservingReversalContext,
    physicalEvansWithoutReversedLyapunovSpectrumBridgeModel,
    physicalEvansWithoutReversedLyapunovSpectrumBridgeContext,
    physicalEvansWithoutOppositeProductionModel,
    physicalEvansWithoutOppositeProductionContext,
    physicalEvansWithoutRatioCalculationModel,
    physicalEvansWithoutRatioCalculationContext,
    physicalEvansWithoutFiniteNegativeWindowModel,
    physicalEvansWithoutFiniteNegativeWindowContext,
    physicalEvansWithoutLongTimeSuppressionModel,
    physicalEvansWithoutLongTimeSuppressionContext,
    physicalGallavottiChaoticSrbFluctuationControlModel,
    physicalGallavottiChaoticSrbFluctuationControlContext,
    physicalGallavottiWithoutChaoticHypothesisModel,
    physicalGallavottiWithoutChaoticHypothesisContext,
    physicalGallavottiWithoutImportedSrbConstructionModel,
    physicalGallavottiWithoutImportedSrbConstructionContext,
    physicalGallavottiWithoutUnstableManifoldMarkovBridgeModel,
    physicalGallavottiWithoutUnstableManifoldMarkovBridgeContext,
    physicalGallavottiWithoutBoundedCorrectionScopeModel,
    physicalGallavottiWithoutBoundedCorrectionScopeContext,
    physicalGallavottiWithoutTransverseAngleBoundBridgeModel,
    physicalGallavottiWithoutTransverseAngleBoundBridgeContext,
    physicalGallavottiWithEvansSegmentConstructionModel,
    physicalGallavottiWithEvansSegmentConstructionContext,
    physicalEvansWithSrbConstructionModel,
    physicalEvansWithSrbConstructionContext,
    physicalFluctuationProbabilityConstructionCompatibleAt,
    physicalFluctuationAssumptionStatusAt,
    physicalFluctuationSourceBridgeAt,
    physicalFluctuationBoundedAsymptoticCorrectionAt,
    physicalFluctuationExactFiniteTimeRatioAt,
    physicalFluctuationReversalAt,
    EntropyProductionFluctuationModel.NonvacuousEntropyProductionFluctuationSymmetryAt,
    EstablishedEntropyProductionFluctuationSymmetryAt,
    SelectedFluctuationSemanticsAt, selectedModel, modelAt,
    lawSeparation.1, lawSeparation.2.1, lawSeparation.2.2.1,
    lawSeparation.2.2.2]
  constructor
  · simpa [physicalEvansFiniteSegmentFluctuationModel,
      physicalEvansFiniteSegmentFluctuationContext,
      physicalFluctuationProbabilityConstructionCompatibleAt,
      physicalFluctuationAssumptionStatusAt,
      physicalFluctuationSourceBridgeAt,
      physicalFluctuationReversalAt, selectedModel, modelAt] using evansArrow
  · simpa [physicalGallavottiChaoticSrbFluctuationControlModel,
      physicalGallavottiChaoticSrbFluctuationControlContext,
      physicalEvansFiniteSegmentFluctuationContext,
      physicalFluctuationProbabilityConstructionCompatibleAt,
      physicalFluctuationAssumptionStatusAt,
      physicalFluctuationSourceBridgeAt,
      physicalFluctuationBoundedAsymptoticCorrectionAt,
      physicalFluctuationReversalAt, selectedModel, modelAt] using
        gallavottiArrow

end Countermodels

end EntropyProductionFluctuationContext

end PhysicsLogic.Framework

/-!
Finite weighted-event inference shared by ECM's segment construction and
GC's refined partition. Physical reversal, source weights and approximation
bounds remain inputs. Normalization, reindexing and aggregation are derived;
this does not identify a finite approximation with the limiting SRB measure.
-/
namespace PhysicsLogic.Framework.WeightedReversalEvents

open PhysicsLogic.Paradigm.FluctuationsAndArrow
open PhysicsLogic.Paradigm.ScaleAndRegime

noncomputable section

structure Model (Sample : Type*) where
  weight : Sample -> Real
  reverse : Sample -> Sample

/-- Closed finite-resolution events retain both endpoints. Their reversal
reflects both endpoints, not just the nominal center or lower endpoint. -/
def observationWindow {Sample : Type*} [Fintype Sample]
    (observable : Sample -> Real) (lower upper : Real) : Finset Sample := by
  classical
  exact Finset.univ.filter (fun sample => lower ≤ observable sample ∧ observable sample ≤ upper)

def exponentSpread {Sample : Type*} (event : Finset Sample)
    (exponent : Sample -> Real) (center : Real) : Real := by
  classical
  exact if inhabited : event.Nonempty then
    event.sup' inhabited (fun sample => |exponent sample - center|) else 0

theorem every_selected_deviation_is_bounded_by_the_actual_spread
    {Sample : Type*} (event : Finset Sample) (exponent : Sample -> Real)
    (center : Real) (sample : Sample) (inside : sample ∈ event) :
    |exponent sample - center| ≤ exponentSpread event exponent center := by
  classical
  unfold exponentSpread
  rw [dif_pos ⟨sample, inside⟩]
  exact Finset.le_sup' (fun candidate => |exponent candidate - center|) inside

theorem actual_exponent_spread_is_nonnegative
    {Sample : Type*} (event : Finset Sample) (exponent : Sample -> Real) (center : Real) :
    0 ≤ exponentSpread event exponent center := by
  classical
  by_cases inhabited : event.Nonempty
  · obtain ⟨sample, inside⟩ := inhabited
    exact (abs_nonneg _).trans
      (every_selected_deviation_is_bounded_by_the_actual_spread event exponent center sample inside)
  · simp [exponentSpread, inhabited]

theorem a_pointwise_error_bound_controls_the_actual_spread
    {Sample : Type*} (event : Finset Sample) (exponent : Sample -> Real)
    (center radius : Real) (nonnegative : 0 ≤ radius)
    (bound : ∀ sample ∈ event, |exponent sample - center| ≤ radius) :
    exponentSpread event exponent center ≤ radius := by
  classical
  by_cases inhabited : event.Nonempty
  · simpa only [exponentSpread, dif_pos inhabited] using
      Finset.sup'_le inhabited (fun sample => |exponent sample - center|) bound
  · simpa [exponentSpread, inhabited] using nonnegative

theorem membership_in_a_centered_window_bounds_the_observed_deviation
    {Sample : Type*} [Fintype Sample] (observable : Sample -> Real)
    (center radius : Real) (sample : Sample)
    (inside : sample ∈ observationWindow observable (center - radius) (center + radius)) :
    |observable sample - center| ≤ radius := by
  classical
  simp only [observationWindow, Finset.mem_filter, Finset.mem_univ, true_and] at inside
  exact abs_le.mpr ⟨by linarith [inside.1], by linarith [inside.2]⟩

def correctionLogRadius (lower upper : Real) : Real :=
  max |Real.log lower| |Real.log upper|

def windowReferenceRadius (lower upper reference : Real) : Real :=
  max |lower - reference| |upper - reference|

theorem window_reference_radius_is_nonnegative (lower upper reference : Real) :
    0 ≤ windowReferenceRadius lower upper reference :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem membership_in_a_window_bounds_the_reference_error
    {Sample : Type*} [Fintype Sample] (observable : Sample -> Real)
    (lower upper reference : Real) (sample : Sample)
    (inside : sample ∈ observationWindow observable lower upper) :
    |observable sample - reference| ≤ windowReferenceRadius lower upper reference := by
  classical
  simp only [observationWindow, Finset.mem_filter, Finset.mem_univ, true_and] at inside
  have lowerBound : |lower - reference| ≤ windowReferenceRadius lower upper reference := le_max_left _ _
  have upperBound : |upper - reference| ≤ windowReferenceRadius lower upper reference := le_max_right _ _
  exact abs_le.mpr ⟨by linarith [neg_abs_le (lower - reference), inside.1],
    by linarith [le_abs_self (upper - reference), inside.2]⟩

namespace Model

variable {Sample : Type*} [Fintype Sample] [DecidableEq Sample]

def reverseEvent (model : Model Sample) (event : Finset Sample) : Finset Sample :=
  event.image model.reverse

def eventWeight (model : Model Sample) (event : Finset Sample) : Real :=
  ∑ sample ∈ event, model.weight sample

def totalWeight (model : Model Sample) : Real :=
  model.eventWeight Finset.univ

def probability (model : Model Sample) (event : Finset Sample) : Real :=
  model.eventWeight event / model.totalWeight

def ratio (model : Model Sample) (event : Finset Sample) : Real :=
  model.probability event / model.probability (model.reverseEvent event)

def PositiveWeights (model : Model Sample) : Prop := ∀ sample, 0 < model.weight sample

def ReversalInvolutive (model : Model Sample) : Prop :=
  Function.Involutive model.reverse

def PointwiseRatioBoundsAt (model : Model Sample) (event : Finset Sample)
    (lower upper : Real) : Prop :=
  ∀ sample ∈ event,
    lower * model.weight (model.reverse sample) ≤ model.weight sample ∧
      model.weight sample ≤ upper * model.weight (model.reverse sample)

def reverseWeightedAverage (model : Model Sample) (event : Finset Sample)
    (quantity : Sample -> Real) : Real :=
  (∑ sample ∈ event, model.weight (model.reverse sample) * quantity sample) /
    model.eventWeight (model.reverseEvent event)

def correctionFactor (model : Model Sample) (event : Finset Sample) (exponent : Real) : Real :=
  model.ratio event / Real.exp exponent

def toWeightedReversalContext (model : Model Sample) :
    WeightedReversalContext (Finset Sample) Real where
  admissible := Finset.Nonempty
  reverse := model.reverseEvent
  weight := model.probability

def NonvacuousWeightedAggregationAt (model : Model Sample) (event : Finset Sample) : Prop :=
  model.toWeightedReversalContext.ClosedPairAt event ∧
    model.probability Finset.univ = 1 ∧
      0 < model.probability event ∧ model.probability event ≤ 1 ∧
        0 < model.probability (model.reverseEvent event) ∧
          model.probability (model.reverseEvent event) ≤ 1 ∧
            model.ratio event = model.reverseWeightedAverage event
              (fun sample => model.weight sample / model.weight (model.reverse sample))

def NonvacuousRatioBoundsAt (model : Model Sample) (event : Finset Sample)
    (lower upper : Real) : Prop :=
  model.NonvacuousWeightedAggregationAt event ∧
    lower ≤ model.ratio event ∧ model.ratio event ≤ upper

def NonvacuousLogarithmicEstimateAt (model : Model Sample) (event : Finset Sample)
    (center error : Real) : Prop :=
  model.NonvacuousWeightedAggregationAt event ∧
    0 ≤ error ∧ |Real.log (model.ratio event) - center| ≤ error

def PairExponentBoundsAt (model : Model Sample) (event : Finset Sample)
    (exponent : Sample -> Real) (lower upper : Real) : Prop :=
  ∀ sample ∈ event,
    lower * Real.exp (exponent sample) ≤ model.weight sample / model.weight (model.reverse sample) ∧
      model.weight sample / model.weight (model.reverse sample) ≤ upper * Real.exp (exponent sample)

/-- The target predicts the computed event log ratio; its approximation
predicts the selected central exponent. Validity supplies no agreement. -/
def logRatioApproximationContext (model : Model Sample) (center : Real) :
    ApproximationContext Bool Unit (Finset Sample) Real Real where
  predictions := {
    observableIn := fun event _ => event.Nonempty
    predicts := fun exact event value => value = if exact then Real.log (model.ratio event) else center
  }
  validity := { validAt := fun _ _ => model.PositiveWeights ∧ model.ReversalInvolutive }
  agreesWithin := fun error approximate target => 0 ≤ error ∧ |target - approximate| ≤ error

def reweight (model : Model Sample) (weight : Sample -> Real) : Model Sample where
  weight := weight
  reverse := model.reverse

def RelativeWeightBoundsAt (model : Model Sample) (weight : Sample -> Real)
    (lower upper : Real) : Prop :=
  ∀ sample, lower * model.weight sample ≤ weight sample ∧
    weight sample ≤ upper * model.weight sample

omit [Fintype Sample] in
theorem reverse_event_is_nonempty (model : Model Sample) (event : Finset Sample)
    (inhabited : event.Nonempty) : (model.reverseEvent event).Nonempty :=
  Finset.image_nonempty.mpr inhabited

omit [Fintype Sample] in
theorem reversing_an_event_twice_recovers_the_same_event
    (model : Model Sample) (involution : model.ReversalInvolutive) (event : Finset Sample) :
    model.reverseEvent (model.reverseEvent event) = event := by
  have reverseTwice : model.reverse ∘ model.reverse = id := funext involution
  simp only [reverseEvent, Finset.image_image, reverseTwice, Finset.image_id]

omit [Fintype Sample] in
theorem reverse_event_weight_is_the_sum_of_paired_weights
    (model : Model Sample) (involution : model.ReversalInvolutive) (event : Finset Sample) :
    model.eventWeight (model.reverseEvent event) =
      ∑ sample ∈ event, model.weight (model.reverse sample) := by
  unfold eventWeight reverseEvent
  apply Finset.sum_image
  intro first _ second _ same
  exact involution.injective same

omit [Fintype Sample] [DecidableEq Sample] in
theorem positive_weights_give_positive_event_weight
    (model : Model Sample) (positive : model.PositiveWeights) (event : Finset Sample)
    (inhabited : event.Nonempty) : 0 < model.eventWeight event :=
  Finset.sum_pos (fun sample _ => positive sample) inhabited

omit [DecidableEq Sample] in
theorem event_weight_is_bounded_by_total_weight
    (model : Model Sample) (positive : model.PositiveWeights) (event : Finset Sample) :
    model.eventWeight event ≤ model.totalWeight := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ event)
    (fun sample _ _ => (positive sample).le)

omit [DecidableEq Sample] in
theorem an_inhabited_event_gives_positive_total_weight
    (model : Model Sample) (positive : model.PositiveWeights) (event : Finset Sample)
    (inhabited : event.Nonempty) : 0 < model.totalWeight :=
  (model.positive_weights_give_positive_event_weight positive event inhabited).trans_le
    (model.event_weight_is_bounded_by_total_weight positive event)

omit [DecidableEq Sample] in
theorem the_same_positive_weights_give_normalized_probabilities
    (model : Model Sample) (positive : model.PositiveWeights) (event : Finset Sample)
    (inhabited : event.Nonempty) : model.probability Finset.univ = 1 := by
  have nonzero := ne_of_gt (model.an_inhabited_event_gives_positive_total_weight positive event inhabited)
  exact div_self nonzero

omit [DecidableEq Sample] in
theorem an_inhabited_event_has_positive_probability
    (model : Model Sample) (positive : model.PositiveWeights) (event : Finset Sample)
    (inhabited : event.Nonempty) : 0 < model.probability event :=
  div_pos (model.positive_weights_give_positive_event_weight positive event inhabited)
    (model.an_inhabited_event_gives_positive_total_weight positive event inhabited)

omit [DecidableEq Sample] in
theorem event_probability_is_at_most_one
    (model : Model Sample) (positive : model.PositiveWeights) (event : Finset Sample)
    (inhabited : event.Nonempty) : model.probability event ≤ 1 := by
  apply (div_le_iff₀ (model.an_inhabited_event_gives_positive_total_weight positive event inhabited)).2
  simpa using model.event_weight_is_bounded_by_total_weight positive event

theorem event_ratio_cancels_the_common_normalizer
    (model : Model Sample) (positive : model.PositiveWeights) (event : Finset Sample)
    (inhabited : event.Nonempty) :
    model.ratio event = model.eventWeight event / model.eventWeight (model.reverseEvent event) := by
  have totalNonzero := ne_of_gt
    (model.an_inhabited_event_gives_positive_total_weight positive event inhabited)
  have reverseNonzero := ne_of_gt (model.positive_weights_give_positive_event_weight positive
    (model.reverseEvent event) (model.reverse_event_is_nonempty event inhabited))
  unfold ratio probability
  field_simp

theorem event_ratio_is_a_reverse_weighted_average_of_pair_ratios
    (model : Model Sample) (positive : model.PositiveWeights) (event : Finset Sample)
    (inhabited : event.Nonempty) :
    model.ratio event = model.reverseWeightedAverage event
      (fun sample => model.weight sample / model.weight (model.reverse sample)) := by
  rw [model.event_ratio_cancels_the_common_normalizer positive event inhabited]
  unfold reverseWeightedAverage eventWeight
  congr 1
  apply Finset.sum_congr rfl
  intro sample _
  have nonzero := ne_of_gt (positive (model.reverse sample))
  field_simp

theorem pointwise_weight_bounds_control_the_actual_event_ratio
    (model : Model Sample) (positive : model.PositiveWeights)
    (involution : model.ReversalInvolutive) (event : Finset Sample)
    (inhabited : event.Nonempty) (lower upper : Real)
    (bounds : model.PointwiseRatioBoundsAt event lower upper) :
    lower ≤ model.ratio event ∧ model.ratio event ≤ upper := by
  have denominatorPositive := model.positive_weights_give_positive_event_weight positive
    (model.reverseEvent event) (model.reverse_event_is_nonempty event inhabited)
  rw [model.event_ratio_cancels_the_common_normalizer positive event inhabited]
  constructor
  · apply (le_div_iff₀ denominatorPositive).2
    rw [model.reverse_event_weight_is_the_sum_of_paired_weights involution event, Finset.mul_sum]
    exact Finset.sum_le_sum (fun sample inside => (bounds sample inside).1)
  · apply (div_le_iff₀ denominatorPositive).2
    rw [model.reverse_event_weight_is_the_sum_of_paired_weights involution event, Finset.mul_sum]
    exact Finset.sum_le_sum (fun sample inside => (bounds sample inside).2)

theorem constant_pair_ratios_give_the_exact_event_ratio
    (model : Model Sample) (positive : model.PositiveWeights)
    (involution : model.ReversalInvolutive) (event : Finset Sample)
    (inhabited : event.Nonempty) (factor : Real)
    (constant : ∀ sample ∈ event, model.weight sample = factor * model.weight (model.reverse sample)) :
    model.ratio event = factor := by
  have bounds := model.pointwise_weight_bounds_control_the_actual_event_ratio positive involution
    event inhabited factor factor (fun sample inside => ⟨(constant sample inside).ge, (constant sample inside).le⟩)
  exact le_antisymm bounds.2 bounds.1

theorem physical_weight_inputs_derive_nonvacuous_aggregation
    (model : Model Sample) (positive : model.PositiveWeights)
    (involution : model.ReversalInvolutive) (event : Finset Sample)
    (inhabited : event.Nonempty) :
    model.NonvacuousWeightedAggregationAt event := by
  have reverseInhabited := model.reverse_event_is_nonempty event inhabited
  exact ⟨⟨inhabited, reverseInhabited, model.reversing_an_event_twice_recovers_the_same_event involution event⟩,
    model.the_same_positive_weights_give_normalized_probabilities positive event inhabited,
    model.an_inhabited_event_has_positive_probability positive event inhabited,
    model.event_probability_is_at_most_one positive event inhabited,
    model.an_inhabited_event_has_positive_probability positive (model.reverseEvent event) reverseInhabited,
    model.event_probability_is_at_most_one positive (model.reverseEvent event) reverseInhabited,
    model.event_ratio_is_a_reverse_weighted_average_of_pair_ratios positive event inhabited⟩

theorem physical_weight_inputs_derive_nonvacuous_ratio_bounds
    (model : Model Sample) (positive : model.PositiveWeights)
    (involution : model.ReversalInvolutive) (event : Finset Sample)
    (inhabited : event.Nonempty) (lower upper : Real)
    (bounds : model.PointwiseRatioBoundsAt event lower upper) :
    model.NonvacuousRatioBoundsAt event lower upper :=
  ⟨model.physical_weight_inputs_derive_nonvacuous_aggregation positive involution event inhabited,
    model.pointwise_weight_bounds_control_the_actual_event_ratio positive involution event inhabited
      lower upper bounds⟩

theorem a_ratio_bound_above_one_gives_statistical_asymmetry
    (model : Model Sample) (event : Finset Sample) (lower upper : Real)
    (result : model.NonvacuousRatioBoundsAt event lower upper) (preferred : 1 < lower) :
    model.probability (model.reverseEvent event) < model.probability event ∧
      model.toWeightedReversalContext.StatisticalAsymmetryAt event := by
  have ratioAboveOne : 1 < model.ratio event := preferred.trans_le result.2.1
  have probabilityPreference : model.probability (model.reverseEvent event) < model.probability event := by
    have comparison := (lt_div_iff₀ result.1.2.2.2.2.1).1 ratioAboveOne
    simpa using comparison
  exact ⟨probabilityPreference, result.1.1, ne_of_gt probabilityPreference⟩

theorem bounded_pair_corrections_give_the_computed_aggregate_correction
    (model : Model Sample) (positive : model.PositiveWeights)
    (involution : model.ReversalInvolutive) (event : Finset Sample)
    (inhabited : event.Nonempty) (exponent lower upper : Real)
    (bounds : model.PointwiseRatioBoundsAt event
      (lower * Real.exp exponent) (upper * Real.exp exponent)) :
    lower ≤ model.correctionFactor event exponent ∧
      model.correctionFactor event exponent ≤ upper ∧
        model.ratio event = model.correctionFactor event exponent * Real.exp exponent := by
  have aggregate := model.pointwise_weight_bounds_control_the_actual_event_ratio positive involution
    event inhabited _ _ bounds
  exact ⟨(le_div_iff₀ (Real.exp_pos exponent)).2 aggregate.1,
    (div_le_iff₀ (Real.exp_pos exponent)).2 aggregate.2,
    (div_mul_cancel₀ _ (ne_of_gt (Real.exp_pos exponent))).symm⟩

omit [Fintype Sample] [DecidableEq Sample] in
theorem a_positive_lower_comparison_retains_positive_weights
    (model : Model Sample) (positive : model.PositiveWeights)
    (weight : Sample -> Real) (lower upper : Real) (lowerPositive : 0 < lower)
    (comparison : model.RelativeWeightBoundsAt weight lower upper) :
    (model.reweight weight).PositiveWeights := by
  intro sample
  exact (mul_pos lowerPositive (positive sample)).trans_le (comparison sample).1

omit [Fintype Sample] [DecidableEq Sample] in
theorem bounded_reweighting_transfers_pointwise_ratio_bounds
    (model : Model Sample) (weight : Sample -> Real)
    (event : Finset Sample) (lower upper changeLower changeUpper : Real)
    (lowerNonnegative : 0 ≤ lower) (upperNonnegative : 0 ≤ upper)
    (changeLowerPositive : 0 < changeLower) (changeUpperPositive : 0 < changeUpper)
    (bounds : model.PointwiseRatioBoundsAt event lower upper)
    (comparison : model.RelativeWeightBoundsAt weight changeLower changeUpper) :
    (model.reweight weight).PointwiseRatioBoundsAt event
      (changeLower / changeUpper * lower) (changeUpper / changeLower * upper) := by
  intro sample inside
  constructor
  · change (changeLower / changeUpper * lower) * weight (model.reverse sample) ≤ weight sample
    calc
      (changeLower / changeUpper * lower) * weight (model.reverse sample) ≤
          (changeLower / changeUpper * lower) * (changeUpper * model.weight (model.reverse sample)) :=
        mul_le_mul_of_nonneg_left (comparison (model.reverse sample)).2
          (mul_nonneg (div_pos changeLowerPositive changeUpperPositive).le lowerNonnegative)
      _ = changeLower * (lower * model.weight (model.reverse sample)) := by
        field_simp
      _ ≤ changeLower * model.weight sample :=
        mul_le_mul_of_nonneg_left (bounds sample inside).1 changeLowerPositive.le
      _ ≤ weight sample := (comparison sample).1
  · change weight sample ≤ (changeUpper / changeLower * upper) * weight (model.reverse sample)
    calc
      weight sample ≤ changeUpper * model.weight sample := (comparison sample).2
      _ ≤ changeUpper * (upper * model.weight (model.reverse sample)) :=
        mul_le_mul_of_nonneg_left (bounds sample inside).2 changeUpperPositive.le
      _ = (changeUpper / changeLower * upper) * (changeLower * model.weight (model.reverse sample)) := by
        field_simp
      _ ≤ (changeUpper / changeLower * upper) * weight (model.reverse sample) :=
        mul_le_mul_of_nonneg_left (comparison (model.reverse sample)).1
          (mul_nonneg (div_pos changeUpperPositive changeLowerPositive).le upperNonnegative)

theorem bounded_reweighting_controls_actual_event_probabilities
    (model : Model Sample) (positive : model.PositiveWeights)
    (involution : model.ReversalInvolutive) (weight : Sample -> Real)
    (event : Finset Sample) (inhabited : event.Nonempty)
    (lower upper changeLower changeUpper : Real)
    (lowerNonnegative : 0 ≤ lower) (upperNonnegative : 0 ≤ upper)
    (changeLowerPositive : 0 < changeLower) (changeUpperPositive : 0 < changeUpper)
    (bounds : model.PointwiseRatioBoundsAt event lower upper)
    (comparison : model.RelativeWeightBoundsAt weight changeLower changeUpper) :
    (model.reweight weight).NonvacuousRatioBoundsAt event
      (changeLower / changeUpper * lower) (changeUpper / changeLower * upper) := by
  have reweightedPositive := model.a_positive_lower_comparison_retains_positive_weights positive
    weight changeLower changeUpper changeLowerPositive comparison
  exact (model.reweight weight).physical_weight_inputs_derive_nonvacuous_ratio_bounds
    reweightedPositive involution event inhabited _ _
      (model.bounded_reweighting_transfers_pointwise_ratio_bounds weight event lower upper
        changeLower changeUpper lowerNonnegative upperNonnegative changeLowerPositive
          changeUpperPositive bounds comparison)

theorem reversal_reflects_both_observation_window_endpoints
    (model : Model Sample) (involution : model.ReversalInvolutive)
    (observable : Sample -> Real) (odd : ∀ sample, observable (model.reverse sample) = -observable sample)
    (lower upper : Real) :
    model.reverseEvent (observationWindow observable lower upper) =
      observationWindow observable (-upper) (-lower) := by
  classical
  ext sample
  constructor
  · intro inside
    obtain ⟨original, selected, rfl⟩ := Finset.mem_image.mp inside
    simp only [observationWindow, Finset.mem_filter, Finset.mem_univ, true_and] at selected ⊢
    rw [odd]
    exact ⟨by linarith [selected.2], by linarith [selected.1]⟩
  · intro inside
    simp only [observationWindow, Finset.mem_filter, Finset.mem_univ, true_and] at inside
    apply Finset.mem_image.mpr
    refine ⟨model.reverse sample, ?_, involution sample⟩
    simp only [observationWindow, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [odd]
    exact ⟨by linarith [inside.2], by linarith [inside.1]⟩

theorem reversal_negates_the_center_of_a_symmetric_window
    (model : Model Sample) (involution : model.ReversalInvolutive)
    (observable : Sample -> Real) (odd : ∀ sample, observable (model.reverse sample) = -observable sample)
    (center radius : Real) :
    model.reverseEvent (observationWindow observable (center - radius) (center + radius)) =
      observationWindow observable (-center - radius) (-center + radius) := by
  have reflected := model.reversal_reflects_both_observation_window_endpoints involution observable odd
    (center - radius) (center + radius)
  convert reflected using 1; congr 1 <;> ring

omit [Fintype Sample] [DecidableEq Sample] in
theorem exponent_variation_gives_pointwise_weight_bounds
    (model : Model Sample) (positive : model.PositiveWeights) (event : Finset Sample)
    (exponent : Sample -> Real) (center radius lower upper : Real)
    (lowerNonnegative : 0 ≤ lower) (upperNonnegative : 0 ≤ upper)
    (variation : ∀ sample ∈ event, |exponent sample - center| ≤ radius)
    (pairs : model.PairExponentBoundsAt event exponent lower upper) :
    model.PointwiseRatioBoundsAt event
      (lower * Real.exp (center - radius)) (upper * Real.exp (center + radius)) := by
  intro sample inside
  have band := abs_le.mp (variation sample inside)
  have exponentLower : center - radius ≤ exponent sample := by linarith [band.1]
  have exponentUpper : exponent sample ≤ center + radius := by linarith [band.2]
  constructor
  · apply (le_div_iff₀ (positive (model.reverse sample))).1
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponentLower) lowerNonnegative).trans
      (pairs sample inside).1
  · apply (div_le_iff₀ (positive (model.reverse sample))).1
    exact (pairs sample inside).2.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponentUpper) upperNonnegative)

theorem exponential_ratio_bounds_control_the_logarithmic_remainder
    (model : Model Sample) (event : Finset Sample) (center radius lower upper : Real)
    (lowerPositive : 0 < lower) (upperPositive : 0 < upper)
    (bounds : model.NonvacuousRatioBoundsAt event
      (lower * Real.exp (center - radius)) (upper * Real.exp (center + radius))) :
    Real.log lower - radius ≤ Real.log (model.ratio event) - center ∧
      Real.log (model.ratio event) - center ≤ Real.log upper + radius := by
  have ratioPositive : 0 < model.ratio event := div_pos bounds.1.2.2.1 bounds.1.2.2.2.2.1
  have logLower := (Real.log_le_log_iff
    (mul_pos lowerPositive (Real.exp_pos _)) ratioPositive).2 bounds.2.1
  have logUpper := (Real.log_le_log_iff ratioPositive
    (mul_pos upperPositive (Real.exp_pos _))).2 bounds.2.2
  rw [Real.log_mul (ne_of_gt lowerPositive) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at logLower
  rw [Real.log_mul (ne_of_gt upperPositive) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at logUpper
  exact ⟨by linarith, by linarith⟩

theorem exponential_ratio_bounds_give_nonvacuous_logarithmic_estimate
    (model : Model Sample) (event : Finset Sample) (center radius lower upper : Real)
    (radiusNonnegative : 0 ≤ radius) (lowerPositive : 0 < lower) (upperPositive : 0 < upper)
    (bounds : model.NonvacuousRatioBoundsAt event
      (lower * Real.exp (center - radius)) (upper * Real.exp (center + radius))) :
    model.NonvacuousLogarithmicEstimateAt event center (correctionLogRadius lower upper + radius) := by
  have remainder := model.exponential_ratio_bounds_control_the_logarithmic_remainder
    event center radius lower upper lowerPositive upperPositive bounds
  have lowerAbs : |Real.log lower| ≤ correctionLogRadius lower upper := le_max_left _ _
  have upperAbs : |Real.log upper| ≤ correctionLogRadius lower upper := le_max_right _ _
  refine ⟨bounds.1, add_nonneg ((abs_nonneg _).trans lowerAbs) radiusNonnegative, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [neg_abs_le (Real.log lower), remainder.1]
  · linarith [le_abs_self (Real.log upper), remainder.2]

theorem finite_resolution_inputs_derive_nonvacuous_logarithmic_estimate
    (model : Model Sample) (positive : model.PositiveWeights) (involution : model.ReversalInvolutive)
    (event : Finset Sample) (inhabited : event.Nonempty) (exponent : Sample -> Real)
    (center radius lower upper : Real) (radiusNonnegative : 0 ≤ radius)
    (lowerPositive : 0 < lower) (upperPositive : 0 < upper)
    (variation : ∀ sample ∈ event, |exponent sample - center| ≤ radius)
    (pairs : model.PairExponentBoundsAt event exponent lower upper) :
    model.NonvacuousLogarithmicEstimateAt event center (correctionLogRadius lower upper + radius) :=
  model.exponential_ratio_bounds_give_nonvacuous_logarithmic_estimate event center radius lower upper
    radiusNonnegative lowerPositive upperPositive
    (model.physical_weight_inputs_derive_nonvacuous_ratio_bounds positive involution event inhabited _ _
      (model.exponent_variation_gives_pointwise_weight_bounds positive event exponent center radius
        lower upper lowerPositive.le upperPositive.le variation pairs))

theorem logarithmic_estimate_realizes_controlled_approximation
    (model : Model Sample) (positive : model.PositiveWeights) (involution : model.ReversalInvolutive)
    (event : Finset Sample) (center error : Real)
    (estimate : model.NonvacuousLogarithmicEstimateAt event center error) :
    (model.logRatioApproximationContext center).ControlledApproximation false true ()
      (fun candidate => candidate = event) error := by
  refine ⟨⟨positive, involution⟩, ⟨positive, involution⟩, ?_, ?_⟩
  · exact ⟨event, Real.log (model.ratio event), rfl, estimate.1.1.1, rfl⟩
  · intro candidate selected _available targetValue targetPrediction
    subst candidate
    change targetValue = Real.log (model.ratio event) at targetPrediction
    refine ⟨center, rfl, estimate.2.1, ?_⟩
    rw [targetPrediction]
    exact estimate.2.2

theorem zero_logarithmic_error_recovers_the_exact_exponential
    (model : Model Sample) (event : Finset Sample) (center : Real)
    (estimate : model.NonvacuousLogarithmicEstimateAt event center 0) :
    model.ratio event = Real.exp center := by
  have ratioPositive : 0 < model.ratio event := div_pos estimate.1.2.2.1 estimate.1.2.2.2.2.1
  have zeroError := abs_eq_zero.mp (le_antisymm estimate.2.2 (abs_nonneg _))
  have logValue := sub_eq_zero.mp zeroError
  calc
    model.ratio event = Real.exp (Real.log (model.ratio event)) := (Real.exp_log ratioPositive).symm
    _ = Real.exp center := by rw [logValue]

theorem a_positive_lower_logarithmic_estimate_gives_statistical_preference
    (model : Model Sample) (event : Finset Sample) (center error : Real)
    (estimate : model.NonvacuousLogarithmicEstimateAt event center error) (resolved : error < center) :
    model.probability (model.reverseEvent event) < model.probability event ∧
      model.toWeightedReversalContext.StatisticalAsymmetryAt event := by
  have ratioPositive : 0 < model.ratio event := div_pos estimate.1.2.2.1 estimate.1.2.2.2.2.1
  have logPositive : 0 < Real.log (model.ratio event) := by
    linarith [(abs_le.mp estimate.2.2).1]
  have ratioAboveOne : 1 < model.ratio event := by
    calc
      1 = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp (Real.log (model.ratio event)) := Real.exp_lt_exp.mpr logPositive
      _ = model.ratio event := Real.exp_log ratioPositive
  have preferred : model.probability (model.reverseEvent event) < model.probability event := by
    simpa using (lt_div_iff₀ estimate.1.2.2.2.2.1).1 ratioAboveOne
  exact ⟨preferred, estimate.1.1, ne_of_gt preferred⟩

end Model

/-- The same positive constants bound every positive observation time.
Pointwise existence of time-dependent constants is a different statement. -/
def UniformCorrectionBoundsAt (ratio exponent : Nat -> Real) (lower upper : Real) : Prop :=
  0 < lower ∧ 0 < upper ∧
    ∀ time, 0 < time -> lower ≤ ratio time / Real.exp (exponent time) ∧
      ratio time / Real.exp (exponent time) ≤ upper

theorem uniform_corrections_bound_the_time_normalized_logarithmic_remainder
    (ratio exponent : Nat -> Real) (lower upper : Real)
    (uniform : UniformCorrectionBoundsAt ratio exponent lower upper)
    (time : Nat) (positiveTime : 0 < time) :
    Real.log lower / (time : Real) ≤ (Real.log (ratio time) - exponent time) / (time : Real) ∧
      (Real.log (ratio time) - exponent time) / (time : Real) ≤ Real.log upper / (time : Real) := by
  have bounds := uniform.2.2 time positiveTime
  have correctionPositive : 0 < ratio time / Real.exp (exponent time) := uniform.1.trans_le bounds.1
  have factorization : ratio time = (ratio time / Real.exp (exponent time)) * Real.exp (exponent time) :=
    (div_mul_cancel₀ _ (ne_of_gt (Real.exp_pos _))).symm
  have logarithm : Real.log (ratio time) - exponent time =
      Real.log (ratio time / Real.exp (exponent time)) := by
    conv_lhs => rw [factorization, Real.log_mul (ne_of_gt correctionPositive) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    ring
  rw [logarithm]
  exact ⟨div_le_div_of_nonneg_right ((Real.log_le_log_iff uniform.1 correctionPositive).2 bounds.1) (Nat.cast_nonneg time),
    div_le_div_of_nonneg_right ((Real.log_le_log_iff correctionPositive uniform.2.1).2 bounds.2) (Nat.cast_nonneg time)⟩

theorem uniform_corrections_vanish_in_the_time_normalized_log_ratio
    (ratio exponent : Nat -> Real) (lower upper : Real)
    (uniform : UniformCorrectionBoundsAt ratio exponent lower upper) :
    Filter.Tendsto (fun time : Nat => (Real.log (ratio time) - exponent time) / (time : Real))
      Filter.atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log lower))
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log upper))
  · filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with time positiveTime
    exact (uniform_corrections_bound_the_time_normalized_logarithmic_remainder ratio exponent
      lower upper uniform time positiveTime).1
  · filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with time positiveTime
    exact (uniform_corrections_bound_the_time_normalized_logarithmic_remainder ratio exponent
      lower upper uniform time positiveTime).2

theorem a_linear_exponent_and_uniform_correction_give_the_logarithmic_rate
    (ratio : Nat -> Real) (rate lower upper : Real)
    (uniform : UniformCorrectionBoundsAt ratio (fun time => rate * (time : Real)) lower upper) :
    Filter.Tendsto (fun time : Nat => Real.log (ratio time) / (time : Real)) Filter.atTop (nhds rate) := by
  have remainder := uniform_corrections_vanish_in_the_time_normalized_log_ratio ratio
    (fun time => rate * (time : Real)) lower upper uniform
  have combined := remainder.add (tendsto_const_nhds (x := rate))
  simp only [zero_add] at combined
  apply combined.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with time positiveTime
  have timeNonzero : (time : Real) ≠ 0 := by exact_mod_cast (ne_of_gt positiveTime)
  field_simp
  ring

/-- A sublinear logarithmic error suffices for the leading rate. It need
not come from a uniformly bounded multiplicative correction. -/
theorem sublinear_logarithmic_error_preserves_the_leading_rate
    (ratio exponent error duration : Nat -> Real) (rate : Real)
    (durationPositive : ∀ time, 0 < time -> 0 < duration time)
    (errorBound : ∀ time, 0 < time -> |Real.log (ratio time) - exponent time| ≤ error time)
    (errorLimit : Filter.Tendsto (fun time => error time / duration time) Filter.atTop (nhds 0))
    (exponentLimit : Filter.Tendsto (fun time => exponent time / duration time) Filter.atTop (nhds rate)) :
    Filter.Tendsto (fun time => Real.log (ratio time) / duration time) Filter.atTop (nhds rate) := by
  have remainder : Filter.Tendsto
      (fun time => (Real.log (ratio time) - exponent time) / duration time) Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using errorLimit.neg) errorLimit
    · filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with time positiveTime
      have bound := div_le_div_of_nonneg_right (abs_le.mp (errorBound time positiveTime)).1
        (durationPositive time positiveTime).le
      simpa only [neg_div] using bound
    · filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with time positiveTime
      exact div_le_div_of_nonneg_right (abs_le.mp (errorBound time positiveTime)).2
        (durationPositive time positiveTime).le
  have combined := remainder.add exponentLimit
  simp only [zero_add] at combined
  apply combined.congr'
  filter_upwards [] with time
  simp only [sub_div]
  ring

theorem fixed_correction_and_vanishing_resolution_give_sublinear_error
    (duration resolution : Nat -> Real) (constant coefficient : Real)
    (durationPositive : ∀ time, 0 < time -> 0 < duration time)
    (durationLimit : Filter.Tendsto duration Filter.atTop Filter.atTop)
    (resolutionLimit : Filter.Tendsto resolution Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun time => (constant + duration time * coefficient * resolution time) / duration time)
      Filter.atTop (nhds 0) := by
  have constantLimit : Filter.Tendsto (fun time => constant / duration time) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := constant)).div_atTop durationLimit
  have sumLimit := constantLimit.add ((tendsto_const_nhds (x := coefficient)).mul resolutionLimit)
  simp only [mul_zero, add_zero] at sumLimit
  apply sumLimit.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with time positiveTime
  have nonzero := ne_of_gt (durationPositive time positiveTime)
  field_simp

end

end PhysicsLogic.Framework.WeightedReversalEvents
