import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.Dynamics
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.NormNum

/-!
# Finite-Precision Trajectory Predictability

Miller 1964, Portegies Zwart-Boekholt 2014, and Lorenz 1963 independently use
the same narrow inference across gravitational many-body and fluid-derived
dynamics.

Two initial states are compatible with one finite-resolution specification.
A paper-local calculation evolves both states and finds their selected-time
states separated beyond the requested prediction resolution. A separate
bridge says that a reliable point prediction from that finite-resolution
input would exclude precisely such a pair. The calculated divergence
therefore rules out the selected point prediction while retaining
deterministic dynamics.

The established endpoint is output-led. It stores exact selected semantics,
the actual finite-resolution setup, an actual separated trajectory pair,
nonvacuously unique reference evolution, and failure of the selected point
prediction. The implication-valued divergence calculation, determinism
realization, and reliability bridge remain reconstructible route contracts.
Theory/model/world grounding requires the complete selected pre-divergence
setup, including the explicit determinism realization, but no divergence or
prediction-failure output.

The ordinary structural explanation intentionally forgets which primary-
paper argument supplied that route. A source-sensitive variant retains a
typed paper-local derivation and proposition-valued realization relation.
Lorenz's instability argument, Miller's controlled parallel experiment, and
Portegies Zwart-Boekholt's converged-reference comparison remain distinct
even when they produce the same finite-resolution prediction failure. A
finite countermodel proves that a completed route and ordinary explanation do
not reconstruct this derivational source.

This component does not define Newtonian gravity, numerical roundoff,
Lyapunov exponents, exponential growth, entropy production, macroscopic
irreversibility, or convergence of an integrator. Its reduced scope-boundary
readout distinguishes a tested selected ensemble fraction from an untested
one without defining or inferring universal ensemble validity.
Miller's collision and collective-effect calculations, Portegies
Zwart-Boekholt's arbitrary-precision and ensemble calculations, and Lorenz's
stability, return-map, convection-truncation, and atmospheric-scope arguments
remain paper-local. In particular, failure of an individual trajectory
prediction implies neither ontic indeterminism nor failure of ensemble
predictions.

The context owns the selected system, both initial states, prediction time,
both resolutions, and regime. Exact semantics compares a candidate with that
fixed seven-index model rather than rebuilding a model from the candidate's
own indices.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uSystem uState uTime uResolution uRegime uTheory uWorld uDerivation

namespace UniformPointForecast

open PhysicsLogic.Paradigm.Dynamics

/-- A common forecast with closed error radius bounds pair separation by
twice that radius. Failure of a nominal forecast alone is weaker. -/
theorem separated_outcomes_have_no_common_error_ball
    {State : Type uState} [MetricSpace State] (first second : State) (error : Real)
    (separated : 2 * error < dist first second) :
    ∀ forecast, ¬(dist forecast first ≤ error ∧ dist forecast second ≤ error) := by
  rintro forecast ⟨firstBound, secondBound⟩
  have diameter : dist first second ≤ error + error := calc
    dist first second ≤ dist first forecast + dist forecast second := dist_triangle _ _ _
    _ = dist forecast first + dist forecast second := by rw [dist_comm first forecast]
    _ ≤ error + error := add_le_add firstBound secondBound
  exact (not_le_of_gt separated) (by simpa only [two_mul] using diameter)

/-- The two actual futures must be compatible with one and the same input.
The strict factor-two bound is a sufficient obstruction, not a converse or
a numerical forecast horizon asserted by Lorenz or Miller. -/
theorem separated_compatible_outcomes_exclude_uniform_forecasting
    {State : Type uState} {Time : Type uTime} {Information : Type uResolution}
    [MetricSpace State] (dynamics : Dynamics State Time)
    (compatible : Information → State → Prop) (information : Information)
    (time : Time) (first second : State) (error : Real)
    (firstPossible : FiniteInformation.PossibleOutcomeAt dynamics compatible information time first)
    (secondPossible : FiniteInformation.PossibleOutcomeAt dynamics compatible information time second)
    (separated : 2 * error < dist first second) :
    ¬FiniteInformation.HasUniformForecastAt dynamics compatible
      (fun forecast actual => dist forecast actual ≤ error) information time :=
  FiniteInformation.incompatible_possible_outcomes_exclude_uniform_forecasting
    dynamics compatible (fun forecast actual => dist forecast actual ≤ error)
    information time first second firstPossible secondPossible
    (separated_outcomes_have_no_common_error_ball first second error separated)

end UniformPointForecast

/--
The proof-free finite-resolution constraint responsible for the selected
prediction limit. It retains both nearby initial states and both resolution
scales rather than collapsing the argument into a generic chaos label.
-/
structure DeterministicFiniteResolutionDivergenceConstraint
    (System : Type uSystem) (State : Type uState) (Time : Type uTime)
    (Resolution : Type uResolution) (Regime : Type uRegime) where
  system : System
  referenceInitialState : State
  comparisonInitialState : State
  selectedTime : Time
  inputResolution : Resolution
  predictionResolution : Resolution
  regime : Regime

/-!
The source-sensitive constraint retains the ordinary selected trajectory data
together with one typed paper-local derivation and its proposition-valued
realization relation. It stores neither the technical route nor a prediction-
failure proof.
-/
structure FinitePrecisionTrajectoryDerivationSourceConstraint
    (System : Type uSystem) (State : Type uState) (Time : Type uTime)
    (Resolution : Type uResolution) (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  divergenceConstraint :
    DeterministicFiniteResolutionDivergenceConstraint
      System State Time Resolution Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected phenomenon: unique deterministic evolution exists for the
reference state, but its successor is not predictively accessible at the
declared input and output resolutions.
-/
structure DeterministicPointPredictionFailurePhenomenon
    (System : Type uSystem) (State : Type uState) (Time : Type uTime)
    (Resolution : Type uResolution) (Regime : Type uRegime) where
  system : System
  referenceInitialState : State
  selectedTime : Time
  inputResolution : Resolution
  predictionResolution : Resolution
  regime : Regime

/--
A reduced value readout for the boundary between deterministic pointwise
prediction failure, ontic branching, and reliability of a selected ensemble
statistic. It retains the finite input and output resolutions, actual
initial and final separations, the number of physical successors of the
reference state, and a separately tested pair of ensemble fractions.
-/
structure FinitePrecisionTrajectoryBoundaryReadout
    (State : Type uState) where
  referenceInitialState : State
  comparisonInitialState : State
  referenceFinalState : State
  comparisonFinalState : State
  initialStateDistance : Real
  inputResolution : Real
  finalStateDistance : Real
  predictionResolution : Real
  referenceSuccessorCount : Nat
  firstReferenceSuccessorState : State
  secondReferenceSuccessorState : State
  ensembleRealizationCount : Nat
  referenceEnsembleFraction : Real
  approximateEnsembleFraction : Real
  statisticalTolerance : Real

namespace FinitePrecisionTrajectoryBoundaryReadout

variable {State : Type uState}

def HasFiniteResolutionDivergenceAt
    (readout : FinitePrecisionTrajectoryBoundaryReadout State) : Prop :=
  readout.referenceInitialState ≠ readout.comparisonInitialState ∧
    readout.referenceFinalState ≠ readout.comparisonFinalState ∧
      0 < readout.inputResolution ∧
        0 ≤ readout.initialStateDistance ∧
          readout.initialStateDistance ≤ readout.inputResolution ∧
            0 < readout.predictionResolution ∧
              readout.predictionResolution < readout.finalStateDistance

def HasUniqueReferenceEvolutionAt
    (readout : FinitePrecisionTrajectoryBoundaryReadout State) : Prop :=
  readout.referenceSuccessorCount = 1 ∧
    readout.firstReferenceSuccessorState = readout.referenceFinalState ∧
      readout.secondReferenceSuccessorState = readout.referenceFinalState

def HasOnticIndeterminismAt
    (readout : FinitePrecisionTrajectoryBoundaryReadout State) : Prop :=
  1 < readout.referenceSuccessorCount ∧
    readout.firstReferenceSuccessorState ≠
      readout.secondReferenceSuccessorState

def HasTestedEnsembleAgreementAt
    (readout : FinitePrecisionTrajectoryBoundaryReadout State) : Prop :=
  0 < readout.ensembleRealizationCount ∧
    0 ≤ readout.referenceEnsembleFraction ∧
      readout.referenceEnsembleFraction ≤ 1 ∧
        0 ≤ readout.approximateEnsembleFraction ∧
          readout.approximateEnsembleFraction ≤ 1 ∧
            0 < readout.statisticalTolerance ∧
              |readout.approximateEnsembleFraction -
                  readout.referenceEnsembleFraction| ≤
                readout.statisticalTolerance

end FinitePrecisionTrajectoryBoundaryReadout

/--
Proof-free data selected from one finite-precision trajectory argument.

The model retains all seven selected indices and all eight proposition-valued
relation families used by the shared route. It stores no proof that the
dynamics is deterministic, that the two initial states are experimentally
indistinguishable, or that their trajectories diverge.
-/
structure FinitePrecisionTrajectoryModel
    (System : Type uSystem)
    (State : Type uState)
    (Time : Type uTime)
    (Resolution : Type uResolution)
    (Regime : Type uRegime) where
  system : System
  referenceInitialState : State
  comparisonInitialState : State
  selectedTime : Time
  inputResolution : Resolution
  predictionResolution : Resolution
  regime : Regime
  validAt : System → Regime → Prop
  deterministicEvolutionAt : System → Regime → Prop
  admissibleInitialStateAt : System → State → Regime → Prop
  finiteResolutionSpecificationAt :
    System → Resolution → Regime → Prop
  initialStatesCompatibleAt :
    State → State → Resolution → Regime → Prop
  trajectoryAt :
    System → State → Time → State → Regime → Prop
  statesSeparatedBeyondAt :
    State → State → Resolution → Regime → Prop
  pointPredictionReliableAt :
    System → State → Time → Resolution → Resolution → Regime → Prop

structure FinitePrecisionTrajectoryTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (State : Type uState)
    (Time : Type uTime)
    (Resolution : Type uResolution)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    FinitePrecisionTrajectoryModel
      System State Time Resolution Regime

structure FinitePrecisionTrajectoryWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (State : Type uState)
    (Time : Type uTime)
    (Resolution : Type uResolution)
    (Regime : Type uRegime) where
  world : World
  model :
    FinitePrecisionTrajectoryModel
      System State Time Resolution Regime

inductive FinitePrecisionTrajectoryClaim where
  | selectedFinitePrecisionTrajectorySemantics
  | nearbyInitialSetup
  | trajectoryDeterminismRealization
  | divergenceCalculation
  | reliabilityExclusionBridge
  | routeApplicable
  | selectedTimeDivergence
  | selectedReferenceDeterminism
  | uniqueReferenceEvolution
  | pointPredictionUnreliable
  | deterministicButNotPointPredictable
  | establishedPredictabilityLimit
deriving DecidableEq, Repr

/--
Explicit interpretation of one technical trajectory model in a containing
theory and represented physical system.
-/
structure FinitePrecisionTrajectoryInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (State : Type uState)
    (Time : Type uTime)
    (Resolution : Type uResolution)
    (Regime : Type uRegime) where
  theoryUsesTrajectoryModel :
    Theory →
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime →
      Prop
  trajectoryModelRepresentsWorld :
    FinitePrecisionTrajectoryModel
        System State Time Resolution Regime →
      World → Prop
  theoryClaim :
    Theory →
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime →
      FinitePrecisionTrajectoryClaim → Prop
  physicalClaim :
    World →
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime →
      FinitePrecisionTrajectoryClaim → Prop

/--
Shared semantics for the repeated deterministic-predictability distinction.
The exact dynamics, state metric, finite-resolution specification, divergence
calculation, and reliability criterion are supplied by paper-local adapters.
-/
structure FinitePrecisionTrajectoryContext
    (System : Type uSystem)
    (State : Type uState)
    (Time : Type uTime)
    (Resolution : Type uResolution)
    (Regime : Type uRegime) where
  selectedSystem : System
  selectedReferenceInitialState : State
  selectedComparisonInitialState : State
  selectedTime : Time
  selectedInputResolution : Resolution
  selectedPredictionResolution : Resolution
  selectedRegime : Regime
  validity : ValidityContext System Regime
  deterministicEvolutionAt : System → Regime → Prop
  admissibleInitialStateAt : System → State → Regime → Prop
  finiteResolutionSpecificationAt :
    System → Resolution → Regime → Prop
  initialStatesCompatibleAt :
    State → State → Resolution → Regime → Prop
  trajectoryAt :
    System → State → Time → State → Regime → Prop
  statesSeparatedBeyondAt :
    State → State → Resolution → Regime → Prop
  pointPredictionReliableAt :
    System → State → Time → Resolution → Resolution → Regime → Prop

namespace FinitePrecisionTrajectoryModel

variable
  {System : Type uSystem}
  {State : Type uState}
  {Time : Type uTime}
  {Resolution : Type uResolution}
  {Regime : Type uRegime}

/--
The reduced value readout is tied to the same two selected initial states,
actual trajectory relation, final-state pair, and separation judgment as a
completed finite-precision model. The numerical distances make the failure of
the selected point prediction substantive; ensemble agreement and ontic
branching remain separate questions.
-/
def MatchesPredictabilityModelAt
    (readout : FinitePrecisionTrajectoryBoundaryReadout State)
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  readout.referenceInitialState = model.referenceInitialState ∧
    readout.comparisonInitialState = model.comparisonInitialState ∧
      model.trajectoryAt model.system model.referenceInitialState
          model.selectedTime readout.referenceFinalState model.regime ∧
        model.trajectoryAt model.system model.referenceInitialState
            model.selectedTime readout.firstReferenceSuccessorState
              model.regime ∧
          model.trajectoryAt model.system model.referenceInitialState
              model.selectedTime readout.secondReferenceSuccessorState
                model.regime ∧
            model.trajectoryAt model.system model.comparisonInitialState
                model.selectedTime readout.comparisonFinalState
                  model.regime ∧
              model.statesSeparatedBeyondAt
                  readout.referenceFinalState readout.comparisonFinalState
                    model.predictionResolution model.regime ∧
                readout.HasFiniteResolutionDivergenceAt

/-- The actual trajectory relation selected by this finite-precision test. -/
def SelectedTrajectoryDynamics
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) :
    PhysicsLogic.Paradigm.Dynamics.Dynamics State Time where
  evolves := fun time initial final =>
    model.trajectoryAt model.system initial time final model.regime

/--
Predictive access for the same trajectory relation, time, state, and pair of
resolutions used by the technical route.
-/
def SelectedTrajectoryPredictiveAccess
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) :
    PhysicsLogic.Paradigm.Dynamics.PredictiveAccess State Time where
  evolves := model.SelectedTrajectoryDynamics.evolves
  successorPredictable := fun time state =>
    model.pointPredictionReliableAt model.system state time
      model.inputResolution model.predictionResolution model.regime

/--
The paper-local deterministic classification must be realized as forward
uniqueness of the actual selected trajectory relation. The implication is an
explicit imported physics or mathematics premise, not a consequence of the
name of the classification predicate.
-/
def TrajectoryDeterminismRealization
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  model.deterministicEvolutionAt model.system model.regime ->
    model.SelectedTrajectoryDynamics.ForwardDeterministicAt
      model.selectedTime model.referenceInitialState

/-- Nonvacuous unique evolution for the selected reference test. -/
def UniqueReferenceEvolution
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  model.SelectedTrajectoryDynamics.UniqueForwardEvolutionAt
    model.selectedTime model.referenceInitialState

def NearbyInitialTrajectorySetup
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  model.validAt model.system model.regime ∧
    model.deterministicEvolutionAt model.system model.regime ∧
      model.admissibleInitialStateAt
          model.system model.referenceInitialState model.regime ∧
        model.admissibleInitialStateAt
            model.system model.comparisonInitialState model.regime ∧
          model.finiteResolutionSpecificationAt
              model.system model.inputResolution model.regime ∧
            model.initialStatesCompatibleAt
              model.referenceInitialState model.comparisonInitialState
                model.inputResolution model.regime

/--
The exact output of the paper-local divergence calculation. It retains the
two selected-time states and both trajectory relations.
-/
def SelectedTimeTrajectoryDivergence
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  ∃ referenceFinal comparisonFinal,
    model.trajectoryAt
        model.system model.referenceInitialState model.selectedTime
          referenceFinal model.regime ∧
      model.trajectoryAt
          model.system model.comparisonInitialState model.selectedTime
            comparisonFinal model.regime ∧
        model.statesSeparatedBeyondAt
          referenceFinal comparisonFinal model.predictionResolution
            model.regime

def TrajectoryDivergenceCalculation
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  model.NearbyInitialTrajectorySetup →
    model.SelectedTimeTrajectoryDivergence

/--
This bridge states the point-prediction consequence of reliability at the
selected resolutions. It is separate from the divergence calculation.
-/
def ReliablePointPredictionExcludesDivergence
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  model.NearbyInitialTrajectorySetup →
    model.pointPredictionReliableAt
        model.system model.referenceInitialState model.selectedTime
          model.inputResolution model.predictionResolution model.regime →
      ¬model.SelectedTimeTrajectoryDivergence

def TechnicalRouteApplicable
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  model.NearbyInitialTrajectorySetup ∧
    model.TrajectoryDeterminismRealization ∧
      model.TrajectoryDivergenceCalculation ∧
        model.ReliablePointPredictionExcludesDivergence

def DeterministicButNotPointPredictable
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  model.SelectedTrajectoryPredictiveAccess.UniqueButUnpredictableAt
    model.selectedTime model.referenceInitialState

/-- The exact finite-resolution divergence constraint selected by this model. -/
def selectedDeterministicFiniteResolutionDivergenceConstraint
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) :
    DeterministicFiniteResolutionDivergenceConstraint
      System State Time Resolution Regime where
  system := model.system
  referenceInitialState := model.referenceInitialState
  comparisonInitialState := model.comparisonInitialState
  selectedTime := model.selectedTime
  inputResolution := model.inputResolution
  predictionResolution := model.predictionResolution
  regime := model.regime

/-- The exact paper-local derivation selected for this trajectory route. -/
def selectedFinitePrecisionTrajectoryDerivationSourceConstraint
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    FinitePrecisionTrajectoryDerivationSourceConstraint
      System State Time Resolution Regime Derivation where
  divergenceConstraint :=
    model.selectedDeterministicFiniteResolutionDivergenceConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The deterministic point-prediction failure selected by this model. -/
def selectedDeterministicPointPredictionFailurePhenomenon
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) :
    DeterministicPointPredictionFailurePhenomenon
      System State Time Resolution Regime where
  system := model.system
  referenceInitialState := model.referenceInitialState
  selectedTime := model.selectedTime
  inputResolution := model.inputResolution
  predictionResolution := model.predictionResolution
  regime := model.regime

/--
Structural-explanation semantics for the deterministic finite-precision
prediction limit. A candidate satisfies the selected constraint only when the
nearby-state setup, explicit realization of deterministic dynamics, actual
selected-time divergence, and reliability-exclusion bridge all hold. The
explained phenomenon is unique evolution together with failed selected point
prediction, not divergence or determinism alone.
-/
def toStructuralExplanationContext
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) :
    StructuralExplanationContext
      (FinitePrecisionTrajectoryModel
        System State Time Resolution Regime)
      (DeterministicFiniteResolutionDivergenceConstraint
        System State Time Resolution Regime)
      (DeterministicPointPredictionFailurePhenomenon
        System State Time Resolution Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedDeterministicFiniteResolutionDivergenceConstraint ∧
        regime = model.regime ∧
          candidate.NearbyInitialTrajectorySetup ∧
            candidate.TrajectoryDeterminismRealization ∧
              candidate.SelectedTimeTrajectoryDivergence ∧
                candidate.ReliablePointPredictionExcludesDivergence
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          model.selectedDeterministicPointPredictionFailurePhenomenon ∧
        regime = model.regime ∧
          candidate.DeterministicButNotPointPredictable

/--
The realized deterministic finite-resolution divergence constraint
structurally explains the selected deterministic point-prediction failure.
-/
def DirectStructuralFinitePrecisionPredictionFailureExplanationAt
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  model.toStructuralExplanationContext.StructurallyExplains
    model model.selectedDeterministicPointPredictionFailurePhenomenon
      model.regime

/-!
The source-sensitive projection keeps the same selected trajectory problem,
scope, and phenomenon, but pairs its divergence constraint with a realized
paper-local derivation. Identical prediction-failure outputs therefore do not
identify which physical calculation produced them.
-/
def toSourceSensitiveStructuralExplanationContext
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (FinitePrecisionTrajectoryModel
        System State Time Resolution Regime)
      (FinitePrecisionTrajectoryDerivationSourceConstraint
        System State Time Resolution Regime Derivation)
      (DeterministicPointPredictionFailurePhenomenon
        System State Time Resolution Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedFinitePrecisionTrajectoryDerivationSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            candidate.NearbyInitialTrajectorySetup ∧
              candidate.TrajectoryDeterminismRealization ∧
                candidate.SelectedTimeTrajectoryDivergence ∧
                  candidate.ReliablePointPredictionExcludesDivergence
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          model.selectedDeterministicPointPredictionFailurePhenomenon ∧
        regime = model.regime ∧
          candidate.DeterministicButNotPointPredictable

/-- A source-sensitive explanation of finite-resolution prediction failure. -/
def DirectSourceStructuralFinitePrecisionPredictionFailureExplanationAt
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (model.toSourceSensitiveStructuralExplanationContext
      sourceDerivation derivationObtains).StructurallyExplains model
    model.selectedDeterministicPointPredictionFailurePhenomenon model.regime

/--
An inhabited nearby-state setup, realized determinism, actual divergence, and
the reliability-exclusion bridge realize the scoped structural explanation.
-/
theorem finite_resolution_divergence_realizes_structural_prediction_failure
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime)
    (setup : model.NearbyInitialTrajectorySetup)
    (determinism : model.TrajectoryDeterminismRealization)
    (divergence : model.SelectedTimeTrajectoryDivergence)
    (bridge : model.ReliablePointPredictionExcludesDivergence) :
    model.DirectStructuralFinitePrecisionPredictionFailureExplanationAt := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    model.toStructuralExplanationContext model
      model.selectedDeterministicFiniteResolutionDivergenceConstraint
      model.selectedDeterministicPointPredictionFailurePhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, setup, determinism, divergence, bridge⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, candidateSetup, candidateDeterminism,
        candidateDivergence, candidateBridge⟩
    have referenceExistence :
        candidate.SelectedTrajectoryDynamics.HasForwardEvolutionAt
          candidate.selectedTime candidate.referenceInitialState := by
      rcases candidateDivergence with
        ⟨referenceFinal, comparisonFinal, referenceTrajectory,
          comparisonTrajectory, separated⟩
      exact ⟨referenceFinal, referenceTrajectory⟩
    have uniqueReference : candidate.UniqueReferenceEvolution :=
      PhysicsLogic.Paradigm.Dynamics.forward_existence_and_determinism_at_establish_unique_evolution_at
        candidate.SelectedTrajectoryDynamics candidate.selectedTime
          candidate.referenceInitialState referenceExistence
            (candidateDeterminism candidateSetup.2.1)
    have unreliable :
        ¬candidate.pointPredictionReliableAt
          candidate.system candidate.referenceInitialState
            candidate.selectedTime candidate.inputResolution
              candidate.predictionResolution candidate.regime := by
      intro reliable
      exact candidateBridge candidateSetup reliable candidateDivergence
    exact ⟨rfl, rfl, rfl, uniqueReference, unreliable⟩

/--
A realized paper-local derivation and the complete technical route establish
the source-sensitive explanation directly, without consuming the ordinary
explanation or an established predictability endpoint.
-/
theorem
    source_derivation_and_technical_route_realize_source_structural_prediction_failure
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : model.TechnicalRouteApplicable) :
    model.DirectSourceStructuralFinitePrecisionPredictionFailureExplanationAt
      sourceDerivation derivationObtains := by
  have divergence := route.2.2.1 route.1
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (model.toSourceSensitiveStructuralExplanationContext
      sourceDerivation derivationObtains)
    model
      (model.selectedFinitePrecisionTrajectoryDerivationSourceConstraint
        sourceDerivation derivationObtains)
      model.selectedDeterministicPointPredictionFailurePhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized, route.1, route.2.1, divergence,
        route.2.2.2⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _source, candidateSetup,
        candidateDeterminism, candidateDivergence, candidateBridge⟩
    have referenceExistence :
        candidate.SelectedTrajectoryDynamics.HasForwardEvolutionAt
          candidate.selectedTime candidate.referenceInitialState := by
      rcases candidateDivergence with
        ⟨referenceFinal, comparisonFinal, referenceTrajectory,
          comparisonTrajectory, separated⟩
      exact ⟨referenceFinal, referenceTrajectory⟩
    have uniqueReference : candidate.UniqueReferenceEvolution :=
      PhysicsLogic.Paradigm.Dynamics.forward_existence_and_determinism_at_establish_unique_evolution_at
        candidate.SelectedTrajectoryDynamics candidate.selectedTime
          candidate.referenceInitialState referenceExistence
            (candidateDeterminism candidateSetup.2.1)
    have unreliable :
        ¬candidate.pointPredictionReliableAt
          candidate.system candidate.referenceInitialState
            candidate.selectedTime candidate.inputResolution
              candidate.predictionResolution candidate.regime := by
      intro reliable
      exact
        candidateBridge candidateSetup reliable candidateDivergence
    exact ⟨rfl, rfl, rfl, uniqueReference, unreliable⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_prediction_failure_explanation_exposes_derivation
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceStructuralFinitePrecisionPredictionFailureExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary finite-
precision prediction-failure explanation. The nearby-state setup, realized
determinism, selected-time divergence, and reliability-exclusion bridge are
unchanged; only the independently realized source derivation is discarded.
-/
theorem
    source_structural_prediction_failure_explanation_entails_ordinary_explanation
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceStructuralFinitePrecisionPredictionFailureExplanationAt
        sourceDerivation derivationObtains) :
    model.DirectStructuralFinitePrecisionPredictionFailureExplanationAt := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  rcases satisfied with
    ⟨_modelEq, _constraintEq, _regimeEq, _sourceRealized, setup,
      determinism, divergence, bridge⟩
  exact
    model.finite_resolution_divergence_realizes_structural_prediction_failure
      setup determinism divergence bridge

/-- A structural explanation exposes the exact selected prediction failure. -/
theorem structural_prediction_failure_explanation_exposes_deterministic_limit
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime)
    (explanation :
      model.DirectStructuralFinitePrecisionPredictionFailureExplanationAt) :
    model.DeterministicButNotPointPredictable := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      model.toStructuralExplanationContext model
        model.selectedDeterministicPointPredictionFailurePhenomenon
          model.regime explanation
  exact obtains.2.2.2

/--
The complete finite-precision prediction limit as a direct proposition on one
trajectory model. It retains the actual nearby-state setup, the calculated
pair of separated selected-time trajectories, and unique deterministic
reference evolution together with failure of the selected point prediction.
No implication-valued calculation or interpretation contract is stored.
-/
def NonvacuousFinitePrecisionPredictabilityAt
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  model.NearbyInitialTrajectorySetup ∧
    model.SelectedTimeTrajectoryDivergence ∧
      model.DeterministicButNotPointPredictable

end FinitePrecisionTrajectoryModel

namespace FinitePrecisionTrajectoryContext

variable
  {System : Type uSystem}
  {State : Type uState}
  {Time : Type uTime}
  {Resolution : Type uResolution}
  {Regime : Type uRegime}
  (context :
    FinitePrecisionTrajectoryContext
      System State Time Resolution Regime)

def modelAt
    (system : System)
    (referenceInitial comparisonInitial : State)
    (selectedTime : Time)
    (inputResolution predictionResolution : Resolution)
    (regime : Regime) :
    FinitePrecisionTrajectoryModel
      System State Time Resolution Regime :=
  {
    system := system
    referenceInitialState := referenceInitial
    comparisonInitialState := comparisonInitial
    selectedTime := selectedTime
    inputResolution := inputResolution
    predictionResolution := predictionResolution
    regime := regime
    validAt := context.validity.validAt
    deterministicEvolutionAt := context.deterministicEvolutionAt
    admissibleInitialStateAt := context.admissibleInitialStateAt
    finiteResolutionSpecificationAt :=
      context.finiteResolutionSpecificationAt
    initialStatesCompatibleAt := context.initialStatesCompatibleAt
    trajectoryAt := context.trajectoryAt
    statesSeparatedBeyondAt := context.statesSeparatedBeyondAt
    pointPredictionReliableAt := context.pointPredictionReliableAt
  }

/-- The unique seven-index trajectory test selected by this context. -/
def selectedModel :
    FinitePrecisionTrajectoryModel
      System State Time Resolution Regime :=
  context.modelAt
    context.selectedSystem context.selectedReferenceInitialState
      context.selectedComparisonInitialState context.selectedTime
        context.selectedInputResolution context.selectedPredictionResolution
          context.selectedRegime

/--
The selected model is exactly the seven-index model induced by this context,
including all eight proposition-valued relation families.
-/
def SelectedFinitePrecisionTrajectorySemanticsAt
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  model = context.selectedModel

def NearbyInitialTrajectorySetupAt
    (_context :
      FinitePrecisionTrajectoryContext
        System State Time Resolution Regime)
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  model.NearbyInitialTrajectorySetup

def SelectedTimeTrajectoryDivergenceAt
    (_context :
      FinitePrecisionTrajectoryContext
        System State Time Resolution Regime)
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  model.SelectedTimeTrajectoryDivergence

def TrajectoryDivergenceCalculationAt
    (_context :
      FinitePrecisionTrajectoryContext
        System State Time Resolution Regime)
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  model.TrajectoryDivergenceCalculation

def TrajectoryDeterminismRealizationAt
    (_context :
      FinitePrecisionTrajectoryContext
        System State Time Resolution Regime)
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  model.TrajectoryDeterminismRealization

/--
The complete selected pre-output boundary for grounding this trajectory test.
It fixes the context-owned model, requires the actual finite-resolution nearby
state setup, and realizes the paper's deterministic classification as forward
uniqueness of the selected trajectory relation. Divergence and prediction
failure remain outside it.
-/
def SelectedFinitePrecisionTrajectorySetupAt
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  context.SelectedFinitePrecisionTrajectorySemanticsAt model ∧
    context.NearbyInitialTrajectorySetupAt model ∧
      context.TrajectoryDeterminismRealizationAt model

def ReliablePointPredictionExcludesDivergenceAt
    (_context :
      FinitePrecisionTrajectoryContext
        System State Time Resolution Regime)
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  model.ReliablePointPredictionExcludesDivergence

def FinitePrecisionPredictabilityRouteApplicableAt
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  context.SelectedFinitePrecisionTrajectorySemanticsAt model ∧
    model.TechnicalRouteApplicable

def EstablishedFinitePrecisionPredictabilityLimitAt
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  context.SelectedFinitePrecisionTrajectorySemanticsAt model ∧
    model.NonvacuousFinitePrecisionPredictabilityAt

theorem established_limit_iff_selected_and_nonvacuous
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime} :
    context.EstablishedFinitePrecisionPredictabilityLimitAt model ↔
      context.SelectedFinitePrecisionTrajectorySemanticsAt model ∧
        model.NonvacuousFinitePrecisionPredictabilityAt := by
  rfl

def TrajectoryClaimHoldsAt
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime)
    (claim : FinitePrecisionTrajectoryClaim) : Prop :=
  match claim with
  | .selectedFinitePrecisionTrajectorySemantics =>
      context.SelectedFinitePrecisionTrajectorySemanticsAt model
  | .nearbyInitialSetup =>
      context.NearbyInitialTrajectorySetupAt model
  | .trajectoryDeterminismRealization =>
      context.TrajectoryDeterminismRealizationAt model
  | .divergenceCalculation =>
      context.TrajectoryDivergenceCalculationAt model
  | .reliabilityExclusionBridge =>
      context.ReliablePointPredictionExcludesDivergenceAt model
  | .routeApplicable =>
      context.FinitePrecisionPredictabilityRouteApplicableAt model
  | .selectedTimeDivergence =>
      context.SelectedTimeTrajectoryDivergenceAt model
  | .selectedReferenceDeterminism =>
      model.SelectedTrajectoryDynamics.ForwardDeterministicAt
        model.selectedTime model.referenceInitialState
  | .uniqueReferenceEvolution =>
      model.UniqueReferenceEvolution
  | .pointPredictionUnreliable =>
      ¬model.pointPredictionReliableAt
        model.system model.referenceInitialState model.selectedTime
          model.inputResolution model.predictionResolution model.regime
  | .deterministicButNotPointPredictable =>
      model.DeterministicButNotPointPredictable
  | .establishedPredictabilityLimit =>
      context.EstablishedFinitePrecisionPredictabilityLimitAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FinitePrecisionTrajectoryInterpretation
        Theory World System State Time Resolution Regime) :
    TheoryModelContext
      (FinitePrecisionTrajectoryWorld
        World System State Time Resolution Regime)
      (FinitePrecisionTrajectoryTheory
        Theory System State Time Resolution Regime)
      (FinitePrecisionTrajectoryModel
        System State Time Resolution Regime)
      FinitePrecisionTrajectoryClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedFinitePrecisionTrajectorySetupAt model ∧
        interpretation.theoryUsesTrajectoryModel theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedFinitePrecisionTrajectorySetupAt model ∧
        interpretation.trajectoryModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedFinitePrecisionTrajectorySemanticsAt model ∧
      context.TrajectoryClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesTrajectoryModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.trajectoryModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def trajectoryTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) :
    FinitePrecisionTrajectoryTheory
      Theory System State Time Resolution Regime :=
  ⟨theory, model⟩

def trajectoryWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) :
    FinitePrecisionTrajectoryWorld
      World System State Time Resolution Regime :=
  ⟨world, model⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FinitePrecisionTrajectoryInterpretation
        Theory World System State Time Resolution Regime)
    (theory : Theory)
    (world : World)
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (trajectoryTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (trajectoryWorldAt world model) ()

def TheoryModelGroundedFinitePrecisionPredictabilityLimitAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FinitePrecisionTrajectoryInterpretation
        Theory World System State Time Resolution Regime)
    (theory : Theory)
    (world : World)
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime) : Prop :=
  context.EstablishedFinitePrecisionPredictabilityLimitAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculation_and_bridge_make_route_applicable
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (selected :
      context.SelectedFinitePrecisionTrajectorySemanticsAt model)
    (setup : context.NearbyInitialTrajectorySetupAt model)
    (determinism :
      context.TrajectoryDeterminismRealizationAt model)
    (calculation :
      context.TrajectoryDivergenceCalculationAt model)
    (bridge :
      context.ReliablePointPredictionExcludesDivergenceAt model) :
    context.FinitePrecisionPredictabilityRouteApplicableAt model :=
  ⟨selected, setup, determinism, calculation, bridge⟩

theorem applicable_route_establishes_finite_precision_predictability_limit
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (applicable :
      context.FinitePrecisionPredictabilityRouteApplicableAt model) :
    context.EstablishedFinitePrecisionPredictabilityLimitAt model := by
  rcases applicable with
    ⟨selected, setup, determinism, calculation, bridge⟩
  have divergence := calculation setup
  have referenceExistence :
      model.SelectedTrajectoryDynamics.HasForwardEvolutionAt
        model.selectedTime model.referenceInitialState := by
    rcases divergence with
      ⟨referenceFinal, comparisonFinal, referenceTrajectory,
        comparisonTrajectory, separated⟩
    exact ⟨referenceFinal, referenceTrajectory⟩
  have uniqueReference : model.UniqueReferenceEvolution :=
    PhysicsLogic.Paradigm.Dynamics.forward_existence_and_determinism_at_establish_unique_evolution_at
        model.SelectedTrajectoryDynamics model.selectedTime
          model.referenceInitialState referenceExistence
            (determinism setup.2.1)
  have unreliable :
      ¬model.pointPredictionReliableAt
        model.system model.referenceInitialState model.selectedTime
          model.inputResolution model.predictionResolution model.regime := by
    intro reliable
    exact bridge setup reliable divergence
  exact
    ⟨selected, setup, divergence, uniqueReference, unreliable⟩

/--
The same applicable route also realizes the structural explanation of why
deterministic evolution does not provide finite-resolution point prediction.
-/
theorem applicable_route_realizes_structural_finite_precision_prediction_failure
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (applicable :
      context.FinitePrecisionPredictabilityRouteApplicableAt model) :
    model.DirectStructuralFinitePrecisionPredictionFailureExplanationAt :=
  model.finite_resolution_divergence_realizes_structural_prediction_failure
    applicable.2.1
    applicable.2.2.1
    (applicable.2.2.2.1 applicable.2.1)
    applicable.2.2.2.2

/-- Strip only the exact-selection certificate from an established result. -/
theorem established_limit_exhibits_nonvacuous_finite_precision_predictability
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (established :
      context.EstablishedFinitePrecisionPredictabilityLimitAt model) :
    model.NonvacuousFinitePrecisionPredictabilityAt :=
  established.2

theorem established_limit_exposes_selected_semantics
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (established :
      context.EstablishedFinitePrecisionPredictabilityLimitAt model) :
    context.SelectedFinitePrecisionTrajectorySemanticsAt model :=
  established.1

theorem established_limit_exposes_nearby_initial_setup
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (established :
      context.EstablishedFinitePrecisionPredictabilityLimitAt model) :
    context.NearbyInitialTrajectorySetupAt model :=
  established.2.1

theorem established_limit_exposes_complete_route
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (established :
      context.EstablishedFinitePrecisionPredictabilityLimitAt model) :
    context.FinitePrecisionPredictabilityRouteApplicableAt model := by
  rcases established with
    ⟨selected, setup, divergence, uniqueReference, unreliable⟩
  have deterministicAt :
      model.SelectedTrajectoryDynamics.ForwardDeterministicAt
        model.selectedTime model.referenceInitialState := by
    intro first second firstEvolution secondEvolution
    rcases uniqueReference with
      ⟨final, finalEvolution, everyCandidate⟩
    exact
      (everyCandidate first firstEvolution).trans
        (everyCandidate second secondEvolution).symm
  have determinism : context.TrajectoryDeterminismRealizationAt model :=
    fun _classification => deterministicAt
  have calculation : context.TrajectoryDivergenceCalculationAt model :=
    fun _setup => divergence
  have bridge :
      context.ReliablePointPredictionExcludesDivergenceAt model :=
    fun _setup reliable _divergence => unreliable reliable
  exact ⟨selected, setup, determinism, calculation, bridge⟩

theorem established_limit_exposes_selected_setup
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (established :
      context.EstablishedFinitePrecisionPredictabilityLimitAt model) :
    context.SelectedFinitePrecisionTrajectorySetupAt model :=
  ⟨established.1, established.2.1,
    (context.established_limit_exposes_complete_route established).2.2.1⟩

theorem established_limit_exposes_divergent_trajectory_pair
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (established :
      context.EstablishedFinitePrecisionPredictabilityLimitAt model) :
    context.SelectedTimeTrajectoryDivergenceAt model :=
  established.2.2.1

theorem established_limit_exposes_determinism_realization
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (established :
      context.EstablishedFinitePrecisionPredictabilityLimitAt model) :
    context.TrajectoryDeterminismRealizationAt model :=
  (context.established_limit_exposes_complete_route established).2.2.1

theorem established_limit_has_unique_reference_evolution
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (established :
      context.EstablishedFinitePrecisionPredictabilityLimitAt model) :
    model.UniqueReferenceEvolution :=
  established.2.2.2.1

theorem established_limit_is_deterministic_but_not_point_predictable
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (established :
      context.EstablishedFinitePrecisionPredictabilityLimitAt model) :
    model.DeterministicButNotPointPredictable :=
  established.2.2.2

theorem established_limit_realizes_every_shared_claim
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (established :
      context.EstablishedFinitePrecisionPredictabilityLimitAt model) :
    ∀ claim, context.TrajectoryClaimHoldsAt model claim := by
  have route := context.established_limit_exposes_complete_route established
  intro claim
  rcases established with
    ⟨selected, setup, divergence, uniqueReference, unreliable⟩
  cases claim with
  | selectedFinitePrecisionTrajectorySemantics => exact selected
  | nearbyInitialSetup => exact setup
  | trajectoryDeterminismRealization => exact route.2.2.1
  | divergenceCalculation => exact route.2.2.2.1
  | reliabilityExclusionBridge => exact route.2.2.2.2
  | routeApplicable => exact route
  | selectedTimeDivergence => exact divergence
  | selectedReferenceDeterminism =>
      exact route.2.2.1 setup.2.1
  | uniqueReferenceEvolution => exact uniqueReference
  | pointPredictionUnreliable => exact unreliable
  | deterministicButNotPointPredictable =>
      exact ⟨uniqueReference, unreliable⟩
  | establishedPredictabilityLimit =>
      exact ⟨selected, setup, divergence, uniqueReference, unreliable⟩

/--
An exactly selected finite-precision trajectory model can be connected to its
paper-local theory and represented system from the complete pre-output setup:
nearby finite-resolution-compatible states and an explicit determinism
realization. Divergence, the reliability-exclusion bridge, and the prediction
limit remain outside grounding.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FinitePrecisionTrajectoryInterpretation
        Theory World System State Time Resolution Regime)
    (theory : Theory)
    (world : World)
    (model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime)
    (setup : context.SelectedFinitePrecisionTrajectorySetupAt model)
    (theoryUses :
      interpretation.theoryUsesTrajectoryModel theory model)
    (represents :
      interpretation.trajectoryModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.TrajectoryClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.TrajectoryClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (trajectoryTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (trajectoryWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem established_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FinitePrecisionTrajectoryInterpretation
        Theory World System State Time Resolution Regime)
    {theory : Theory}
    {world : World}
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (established :
      context.EstablishedFinitePrecisionPredictabilityLimitAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedFinitePrecisionPredictabilityLimitAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_limit_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FinitePrecisionTrajectoryInterpretation
        Theory World System State Time Resolution Regime}
    {theory : Theory}
    {world : World}
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (grounded :
      context.TheoryModelGroundedFinitePrecisionPredictabilityLimitAt
        interpretation theory world model) :
    context.FinitePrecisionPredictabilityRouteApplicableAt model :=
  context.established_limit_exposes_complete_route grounded.1

theorem grounded_limit_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FinitePrecisionTrajectoryInterpretation
        Theory World System State Time Resolution Regime}
    {theory : Theory}
    {world : World}
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (grounded :
      context.TheoryModelGroundedFinitePrecisionPredictabilityLimitAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_limit_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FinitePrecisionTrajectoryInterpretation
        Theory World System State Time Resolution Regime}
    {theory : Theory}
    {world : World}
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (grounded :
      context.TheoryModelGroundedFinitePrecisionPredictabilityLimitAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (trajectoryTheoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (trajectoryWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_limit_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨grounded.2.1.2 claim modelConclusion,
      grounded.2.2.2 claim modelConclusion⟩

theorem grounded_result_transfers_established_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FinitePrecisionTrajectoryInterpretation
        Theory World System State Time Resolution Regime}
    {theory : Theory}
    {world : World}
    {model :
      FinitePrecisionTrajectoryModel
        System State Time Resolution Regime}
    (grounded :
      context.TheoryModelGroundedFinitePrecisionPredictabilityLimitAt
        interpretation theory world model) :
    interpretation.theoryClaim
        theory model .establishedPredictabilityLimit ∧
      interpretation.physicalClaim
        world model .establishedPredictabilityLimit := by
  have transferred :=
    context.grounded_limit_transfers_all_claims_to_theory_and_world
      grounded .establishedPredictabilityLimit
  exact ⟨transferred.1.2, transferred.2.2⟩

namespace Countermodels

def deterministicNearbyWithoutDivergence :
    FinitePrecisionTrajectoryContext Unit Bool Unit Unit Unit where
  selectedSystem := ()
  selectedReferenceInitialState := false
  selectedComparisonInitialState := true
  selectedTime := ()
  selectedInputResolution := ()
  selectedPredictionResolution := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  deterministicEvolutionAt := fun _ _ => True
  admissibleInitialStateAt := fun _ _ _ => True
  finiteResolutionSpecificationAt := fun _ _ _ => True
  initialStatesCompatibleAt := fun _ _ _ _ => True
  trajectoryAt := fun _ initial _ final _ => initial = final
  statesSeparatedBeyondAt := fun _ _ _ _ => False
  pointPredictionReliableAt := fun _ _ _ _ _ _ => True

def deterministicNearbyWithoutDivergenceModel :
    FinitePrecisionTrajectoryModel Unit Bool Unit Unit Unit :=
  deterministicNearbyWithoutDivergence.selectedModel

theorem deterministic_nearby_initial_states_do_not_supply_divergence :
      (deterministicNearbyWithoutDivergence
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          deterministicNearbyWithoutDivergenceModel) ∧
      (deterministicNearbyWithoutDivergenceModel
        |>.NearbyInitialTrajectorySetup) ∧
      ¬(deterministicNearbyWithoutDivergenceModel
        |>.SelectedTimeTrajectoryDivergence) := by
  refine ⟨rfl, ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩, ?_⟩
  intro divergence
  rcases divergence with ⟨referenceFinal, comparisonFinal, _, _, separated⟩
  exact separated

theorem deterministic_nearby_without_divergence_does_not_explain_prediction_failure :
    ¬(deterministicNearbyWithoutDivergenceModel
      |>.DirectStructuralFinitePrecisionPredictionFailureExplanationAt) := by
  intro explanation
  obtain ⟨_constraint, satisfies, _necessitates⟩ := explanation
  rcases satisfies with
    ⟨_model, _constraintSelection, _regime, _setup, _determinism,
      divergence, _bridge⟩
  exact
    deterministic_nearby_initial_states_do_not_supply_divergence.2.2
      divergence

/--
Actual divergence in a deterministic model does not explain prediction
failure when reliable point prediction has not been excluded.
-/
def deterministicDivergenceWithoutReliabilityBridge :
    FinitePrecisionTrajectoryContext Unit Bool Unit Unit Unit where
  selectedSystem := ()
  selectedReferenceInitialState := false
  selectedComparisonInitialState := true
  selectedTime := ()
  selectedInputResolution := ()
  selectedPredictionResolution := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  deterministicEvolutionAt := fun _ _ => True
  admissibleInitialStateAt := fun _ _ _ => True
  finiteResolutionSpecificationAt := fun _ _ _ => True
  initialStatesCompatibleAt := fun _ _ _ _ => True
  trajectoryAt := fun _ initial _ final _ => initial = final
  statesSeparatedBeyondAt := fun first second _ _ => first ≠ second
  pointPredictionReliableAt := fun _ _ _ _ _ _ => True

def deterministicDivergenceWithoutReliabilityBridgeModel :
    FinitePrecisionTrajectoryModel Unit Bool Unit Unit Unit :=
  deterministicDivergenceWithoutReliabilityBridge.selectedModel

theorem deterministic_divergence_without_reliability_bridge_is_insufficient :
    (deterministicDivergenceWithoutReliabilityBridgeModel
        |>.NearbyInitialTrajectorySetup) ∧
      (deterministicDivergenceWithoutReliabilityBridgeModel
        |>.TrajectoryDeterminismRealization) ∧
      (deterministicDivergenceWithoutReliabilityBridgeModel
        |>.SelectedTimeTrajectoryDivergence) ∧
      ¬(deterministicDivergenceWithoutReliabilityBridgeModel
        |>.ReliablePointPredictionExcludesDivergence) ∧
      ¬(deterministicDivergenceWithoutReliabilityBridgeModel
        |>.DeterministicButNotPointPredictable) ∧
      ¬(deterministicDivergenceWithoutReliabilityBridgeModel
        |>.DirectStructuralFinitePrecisionPredictionFailureExplanationAt) := by
  have setup :
      deterministicDivergenceWithoutReliabilityBridgeModel
        |>.NearbyInitialTrajectorySetup :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  have determinism :
      deterministicDivergenceWithoutReliabilityBridgeModel
        |>.TrajectoryDeterminismRealization := by
    intro _classification first second firstEvolution secondEvolution
    exact firstEvolution.symm.trans secondEvolution
  have divergence :
      deterministicDivergenceWithoutReliabilityBridgeModel
        |>.SelectedTimeTrajectoryDivergence :=
    ⟨false, true, rfl, rfl, by
      simp [
        deterministicDivergenceWithoutReliabilityBridgeModel,
        deterministicDivergenceWithoutReliabilityBridge,
        selectedModel, modelAt]⟩
  have noBridge :
      ¬(deterministicDivergenceWithoutReliabilityBridgeModel
        |>.ReliablePointPredictionExcludesDivergence) := by
    intro bridge
    exact bridge setup trivial divergence
  have noPredictionFailure :
      ¬(deterministicDivergenceWithoutReliabilityBridgeModel
        |>.DeterministicButNotPointPredictable) := by
    intro failure
    exact failure.2 trivial
  have noExplanation :
      ¬(deterministicDivergenceWithoutReliabilityBridgeModel
        |>.DirectStructuralFinitePrecisionPredictionFailureExplanationAt) := by
    intro explanation
    exact noPredictionFailure
      (deterministicDivergenceWithoutReliabilityBridgeModel
        |>.structural_prediction_failure_explanation_exposes_deterministic_limit
          explanation)
  exact
    ⟨setup, determinism, divergence, noBridge, noPredictionFailure,
      noExplanation⟩

/--
A true proposition named deterministic does not make a branching trajectory
relation forward deterministic. The explicit realization premise is therefore
independent of the paper-local classification.
-/
def nominalDeterminismWithoutTrajectoryUniqueness :
    FinitePrecisionTrajectoryContext Unit Bool Unit Unit Unit where
  selectedSystem := ()
  selectedReferenceInitialState := false
  selectedComparisonInitialState := true
  selectedTime := ()
  selectedInputResolution := ()
  selectedPredictionResolution := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  deterministicEvolutionAt := fun _ _ => True
  admissibleInitialStateAt := fun _ _ _ => True
  finiteResolutionSpecificationAt := fun _ _ _ => True
  initialStatesCompatibleAt := fun _ _ _ _ => True
  trajectoryAt := fun _ _ _ _ _ => True
  statesSeparatedBeyondAt := fun _ _ _ _ => False
  pointPredictionReliableAt := fun _ _ _ _ _ _ => True

def nominalDeterminismWithoutTrajectoryUniquenessModel :
    FinitePrecisionTrajectoryModel Unit Bool Unit Unit Unit :=
  nominalDeterminismWithoutTrajectoryUniqueness.selectedModel

theorem nominal_determinism_does_not_realize_trajectory_uniqueness :
    nominalDeterminismWithoutTrajectoryUniquenessModel.NearbyInitialTrajectorySetup ∧
      ¬(nominalDeterminismWithoutTrajectoryUniquenessModel
        |>.TrajectoryDeterminismRealization) := by
  constructor
  · exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  · intro realization
    have deterministic := realization trivial
    have equality : false = true :=
      deterministic false true trivial trivial
    exact Bool.noConfusion equality

def vacuousBridgesWithoutSetup :
    FinitePrecisionTrajectoryContext Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedReferenceInitialState := ()
  selectedComparisonInitialState := ()
  selectedTime := ()
  selectedInputResolution := ()
  selectedPredictionResolution := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  deterministicEvolutionAt := fun _ _ => False
  admissibleInitialStateAt := fun _ _ _ => False
  finiteResolutionSpecificationAt := fun _ _ _ => False
  initialStatesCompatibleAt := fun _ _ _ _ => False
  trajectoryAt := fun _ _ _ _ _ => False
  statesSeparatedBeyondAt := fun _ _ _ _ => False
  pointPredictionReliableAt := fun _ _ _ _ _ _ => False

def vacuousBridgesWithoutSetupModel :
    FinitePrecisionTrajectoryModel Unit Unit Unit Unit Unit :=
  vacuousBridgesWithoutSetup.selectedModel

theorem
    implication_valued_calculation_and_bridge_without_setup_are_not_applicable :
      (vacuousBridgesWithoutSetup
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          vacuousBridgesWithoutSetupModel) ∧
      vacuousBridgesWithoutSetupModel.TrajectoryDeterminismRealization ∧
        vacuousBridgesWithoutSetupModel.TrajectoryDivergenceCalculation ∧
          (vacuousBridgesWithoutSetupModel
            |>.ReliablePointPredictionExcludesDivergence) ∧
          ¬(vacuousBridgesWithoutSetup
            |>.FinitePrecisionPredictabilityRouteApplicableAt
              vacuousBridgesWithoutSetupModel) ∧
            ¬(vacuousBridgesWithoutSetup
              |>.EstablishedFinitePrecisionPredictabilityLimitAt
                vacuousBridgesWithoutSetupModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro classification
    exact False.elim classification
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro applicable
    exact applicable.2.1.1
  · intro established
    exact established.2.1.1

def completeDeterministicDivergence :
    FinitePrecisionTrajectoryContext Unit Bool Unit Unit Unit where
  selectedSystem := ()
  selectedReferenceInitialState := false
  selectedComparisonInitialState := true
  selectedTime := ()
  selectedInputResolution := ()
  selectedPredictionResolution := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  deterministicEvolutionAt := fun _ _ => True
  admissibleInitialStateAt := fun _ _ _ => True
  finiteResolutionSpecificationAt := fun _ _ _ => True
  initialStatesCompatibleAt := fun _ _ _ _ => True
  trajectoryAt := fun _ initial _ final _ => initial = final
  statesSeparatedBeyondAt := fun first second _ _ => first ≠ second
  pointPredictionReliableAt := fun _ _ _ _ _ _ => False

def completeDeterministicDivergenceModel :
    FinitePrecisionTrajectoryModel Unit Bool Unit Unit Unit :=
  completeDeterministicDivergence.selectedModel

def completeRoute :
    completeDeterministicDivergence
      |>.FinitePrecisionPredictabilityRouteApplicableAt
        completeDeterministicDivergenceModel := by
  have setup :
      completeDeterministicDivergenceModel.NearbyInitialTrajectorySetup :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  refine ⟨rfl, setup, ?_, ?_, ?_⟩
  · intro _classification first second firstEvolution secondEvolution
    exact firstEvolution.symm.trans secondEvolution
  · intro _
    exact
      ⟨false, true, rfl, rfl, by
        simp [
          completeDeterministicDivergenceModel,
          completeDeterministicDivergence, selectedModel, modelAt]⟩
  · intro _ reliable
    exact False.elim reliable

def establishedLimit :
    completeDeterministicDivergence
      |>.EstablishedFinitePrecisionPredictabilityLimitAt
        completeDeterministicDivergenceModel :=
  completeDeterministicDivergence
    |>.applicable_route_establishes_finite_precision_predictability_limit
      completeRoute

/-!
Exact selected semantics, a completed route, the established prediction
limit, and its ordinary structural explanation do not determine which paper-
local derivation produced the result.
-/
theorem
    completed_predictability_route_without_source_derivation_has_no_source_structural_explanation :
    (completeDeterministicDivergence
        |>.EstablishedFinitePrecisionPredictabilityLimitAt
          completeDeterministicDivergenceModel) ∧
      (completeDeterministicDivergence
        |>.FinitePrecisionPredictabilityRouteApplicableAt
          completeDeterministicDivergenceModel) ∧
        (completeDeterministicDivergenceModel
            |>.DirectStructuralFinitePrecisionPredictionFailureExplanationAt) ∧
          ¬(completeDeterministicDivergenceModel
            |>.DirectSourceStructuralFinitePrecisionPredictionFailureExplanationAt
              () (fun _ : Unit => False)) := by
  have ordinary :=
    completeDeterministicDivergence
      |>.applicable_route_realizes_structural_finite_precision_prediction_failure
        completeRoute
  refine ⟨establishedLimit, completeRoute, ordinary, ?_⟩
  intro sourced
  exact
    completeDeterministicDivergenceModel
      |>.source_structural_prediction_failure_explanation_exposes_derivation
        sourced

noncomputable def deterministicPointFailureWithEnsembleAgreement :
    FinitePrecisionTrajectoryBoundaryReadout Bool where
  referenceInitialState := false
  comparisonInitialState := true
  referenceFinalState := false
  comparisonFinalState := true
  initialStateDistance := 1 / 10000
  inputResolution := 1 / 1000
  finalStateDistance := 1 / 5
  predictionResolution := 1 / 10
  referenceSuccessorCount := 1
  firstReferenceSuccessorState := false
  secondReferenceSuccessorState := false
  ensembleRealizationCount := 10000
  referenceEnsembleFraction := 4 / 5
  approximateEnsembleFraction := 4 / 5
  statisticalTolerance := 1 / 100

noncomputable def deterministicPointFailureWithoutEnsembleEvidence :
    FinitePrecisionTrajectoryBoundaryReadout Bool :=
  { deterministicPointFailureWithEnsembleAgreement with
      ensembleRealizationCount := 0 }

theorem finite_precision_prediction_failure_does_not_imply_ontic_indeterminism :
    (completeDeterministicDivergence
        |>.EstablishedFinitePrecisionPredictabilityLimitAt
          completeDeterministicDivergenceModel) ∧
      FinitePrecisionTrajectoryModel.MatchesPredictabilityModelAt
          deterministicPointFailureWithEnsembleAgreement
            completeDeterministicDivergenceModel ∧
        deterministicPointFailureWithEnsembleAgreement.HasUniqueReferenceEvolutionAt ∧
          ¬deterministicPointFailureWithEnsembleAgreement.HasOnticIndeterminismAt := by
  refine ⟨establishedLimit, ?_, ?_, ?_⟩
  all_goals
    norm_num [FinitePrecisionTrajectoryModel.MatchesPredictabilityModelAt,
      FinitePrecisionTrajectoryBoundaryReadout.HasFiniteResolutionDivergenceAt,
      FinitePrecisionTrajectoryBoundaryReadout.HasUniqueReferenceEvolutionAt,
      FinitePrecisionTrajectoryBoundaryReadout.HasOnticIndeterminismAt,
      deterministicPointFailureWithEnsembleAgreement,
      completeDeterministicDivergenceModel,
      completeDeterministicDivergence, selectedModel, modelAt]

theorem point_prediction_failure_is_compatible_with_ensemble_reliability :
    (completeDeterministicDivergence
        |>.EstablishedFinitePrecisionPredictabilityLimitAt
          completeDeterministicDivergenceModel) ∧
      FinitePrecisionTrajectoryModel.MatchesPredictabilityModelAt
          deterministicPointFailureWithEnsembleAgreement
            completeDeterministicDivergenceModel ∧
        deterministicPointFailureWithEnsembleAgreement.HasTestedEnsembleAgreementAt := by
  refine ⟨establishedLimit, ?_, ?_⟩
  all_goals
    norm_num [FinitePrecisionTrajectoryModel.MatchesPredictabilityModelAt,
      FinitePrecisionTrajectoryBoundaryReadout.HasFiniteResolutionDivergenceAt,
      FinitePrecisionTrajectoryBoundaryReadout.HasTestedEnsembleAgreementAt,
      deterministicPointFailureWithEnsembleAgreement,
      completeDeterministicDivergenceModel,
      completeDeterministicDivergence, selectedModel, modelAt, abs_of_nonneg]

theorem point_prediction_failure_does_not_establish_ensemble_reliability :
    (completeDeterministicDivergence
        |>.EstablishedFinitePrecisionPredictabilityLimitAt
          completeDeterministicDivergenceModel) ∧
      FinitePrecisionTrajectoryModel.MatchesPredictabilityModelAt
          deterministicPointFailureWithoutEnsembleEvidence
            completeDeterministicDivergenceModel ∧
        ¬deterministicPointFailureWithoutEnsembleEvidence.HasTestedEnsembleAgreementAt := by
  refine ⟨establishedLimit, ?_, ?_⟩
  all_goals
    norm_num [FinitePrecisionTrajectoryModel.MatchesPredictabilityModelAt,
      FinitePrecisionTrajectoryBoundaryReadout.HasFiniteResolutionDivergenceAt,
      FinitePrecisionTrajectoryBoundaryReadout.HasTestedEnsembleAgreementAt,
      deterministicPointFailureWithoutEnsembleEvidence,
      deterministicPointFailureWithEnsembleAgreement,
      completeDeterministicDivergenceModel,
      completeDeterministicDivergence, selectedModel, modelAt, abs_of_nonneg]

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def theoryRejectsEstablishedLimit :
    FinitePrecisionTrajectoryInterpretation
      TestTheory TestWorld Unit Bool Unit Unit Unit where
  theoryUsesTrajectoryModel := fun _ _ => True
  trajectoryModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .establishedPredictabilityLimit => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_technical_route_does_not_supply_theory_model_grounding :
    (completeDeterministicDivergence
        |>.EstablishedFinitePrecisionPredictabilityLimitAt
          completeDeterministicDivergenceModel) ∧
      ¬completeDeterministicDivergence.TheoryModelGroundingAt
        theoryRejectsEstablishedLimit .selected .selected
          completeDeterministicDivergenceModel := by
  refine ⟨establishedLimit, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2 .establishedPredictabilityLimit
      ⟨establishedLimit.1, establishedLimit⟩
  exact transferred.2

def declaredTrajectoryClaimsInterpretation :
    FinitePrecisionTrajectoryInterpretation
      TestTheory TestWorld Unit Bool Unit Unit Unit where
  theoryUsesTrajectoryModel := fun _ _ => True
  trajectoryModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def deterministicNearbySelectedSetup :
    deterministicNearbyWithoutDivergence
      |>.SelectedFinitePrecisionTrajectorySetupAt
        deterministicNearbyWithoutDivergenceModel := by
  refine
    ⟨rfl,
      deterministic_nearby_initial_states_do_not_supply_divergence.2.1,
      ?_⟩
  intro _classification first second firstEvolution secondEvolution
  exact firstEvolution.symm.trans secondEvolution

def declaredClaimsGroundingWithoutTechnicalRoute :
    deterministicNearbyWithoutDivergence.TheoryModelGroundingAt
      declaredTrajectoryClaimsInterpretation
      .selected .selected deterministicNearbyWithoutDivergenceModel := by
  apply
    deterministicNearbyWithoutDivergence
      |>.theory_model_inputs_establish_grounding
      declaredTrajectoryClaimsInterpretation
      .selected .selected deterministicNearbyWithoutDivergenceModel
  · exact deterministicNearbySelectedSetup
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_technical_route :
    deterministicNearbyWithoutDivergence.TheoryModelGroundingAt
        declaredTrajectoryClaimsInterpretation
        .selected .selected deterministicNearbyWithoutDivergenceModel ∧
      ¬(deterministicNearbyWithoutDivergence
        |>.FinitePrecisionPredictabilityRouteApplicableAt
          deterministicNearbyWithoutDivergenceModel) := by
  refine ⟨declaredClaimsGroundingWithoutTechnicalRoute, ?_⟩
  intro applicable
  exact
    deterministic_nearby_initial_states_do_not_supply_divergence.2.2
      (applicable.2.2.2.1 applicable.2.1)

theorem
    setup_bounded_grounding_does_not_supply_direct_predictability_limit :
    deterministicNearbyWithoutDivergence.TheoryModelGroundingAt
        declaredTrajectoryClaimsInterpretation
        .selected .selected deterministicNearbyWithoutDivergenceModel ∧
      ¬(deterministicNearbyWithoutDivergenceModel
        |>.NonvacuousFinitePrecisionPredictabilityAt) ∧
      ¬(deterministicNearbyWithoutDivergence
        |>.EstablishedFinitePrecisionPredictabilityLimitAt
          deterministicNearbyWithoutDivergenceModel) := by
  refine ⟨declaredClaimsGroundingWithoutTechnicalRoute, ?_, ?_⟩
  · intro direct
    exact
      deterministic_nearby_initial_states_do_not_supply_divergence.2.2
        direct.2.1
  · intro established
    exact
      deterministic_nearby_initial_states_do_not_supply_divergence.2.2
        established.2.2.1

theorem theory_and_world_trajectory_claims_do_not_reconstruct_route :
      (∀ claim,
      (deterministicNearbyWithoutDivergence.toTheoryModelContext
        declaredTrajectoryClaimsInterpretation
        |>.theoryEntails
          (trajectoryTheoryAt
            TestTheory.selected deterministicNearbyWithoutDivergenceModel)
          claim ()) ∧
        (deterministicNearbyWithoutDivergence.toTheoryModelContext
          declaredTrajectoryClaimsInterpretation
          |>.trueIn
            (trajectoryWorldAt
              TestWorld.selected deterministicNearbyWithoutDivergenceModel)
            claim ())) ∧
      ¬(deterministicNearbyWithoutDivergence
        |>.EstablishedFinitePrecisionPredictabilityLimitAt
          deterministicNearbyWithoutDivergenceModel) := by
  constructor
  · intro claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro established
    exact
      deterministic_nearby_initial_states_do_not_supply_divergence.2.2
        established.2.2.1

def selectedSemanticsContext :
    FinitePrecisionTrajectoryContext Bool Bool Bool Bool Bool where
  selectedSystem := false
  selectedReferenceInitialState := false
  selectedComparisonInitialState := true
  selectedTime := false
  selectedInputResolution := false
  selectedPredictionResolution := false
  selectedRegime := false
  validity := {
    validAt := fun system regime => system = false ∧ regime = false
  }
  deterministicEvolutionAt := fun system regime =>
    system = false ∧ regime = false
  admissibleInitialStateAt := fun system _state regime =>
    system = false ∧ regime = false
  finiteResolutionSpecificationAt := fun system resolution regime =>
    system = false ∧ resolution = false ∧ regime = false
  initialStatesCompatibleAt := fun reference comparison resolution regime =>
    reference = false ∧ comparison = true ∧ resolution = false ∧
      regime = false
  trajectoryAt := fun system initial time final regime =>
    system = false ∧ time = false ∧ final = initial ∧ regime = false
  statesSeparatedBeyondAt := fun first second resolution regime =>
    first = false ∧ second = true ∧ resolution = false ∧ regime = false
  pointPredictionReliableAt := fun _ _ _ _ _ _ => False

def selectedSemanticsModel :
    FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedSystemModel :
    FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with system := true }

def changedReferenceInitialStateModel :
    FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with referenceInitialState := true }

def changedComparisonInitialStateModel :
    FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with comparisonInitialState := false }

def changedSelectedTimeModel :
    FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with selectedTime := true }

def changedInputResolutionModel :
    FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with inputResolution := true }

def changedPredictionResolutionModel :
    FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with predictionResolution := true }

def changedRegimeModel :
    FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with regime := true }

def changedValidityModel :
    FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with validAt := fun _ _ => False }

def changedDeterministicEvolutionModel :
    FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    deterministicEvolutionAt := fun _ _ => False
  }

def changedAdmissibleInitialStateModel :
    FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    admissibleInitialStateAt := fun _ _ _ => False
  }

def changedFiniteResolutionSpecificationModel :
    FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    finiteResolutionSpecificationAt := fun _ _ _ => False
  }

def changedInitialStatesCompatibleModel :
    FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    initialStatesCompatibleAt := fun _ _ _ _ => False
  }

def changedTrajectoryModel :
    FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with trajectoryAt := fun _ _ _ _ _ => False }

def changedStatesSeparatedBeyondModel :
    FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    statesSeparatedBeyondAt := fun _ _ _ _ => False
  }

def changedPointPredictionReliableModel :
    FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    pointPredictionReliableAt := fun _ _ _ _ _ _ => True
  }

def selectedSemanticsRoute :
    selectedSemanticsContext
      |>.FinitePrecisionPredictabilityRouteApplicableAt
        selectedSemanticsModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [FinitePrecisionTrajectoryModel.NearbyInitialTrajectorySetup,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel,
      modelAt]
  · intro _classified first second firstEvolution secondEvolution
    simp [FinitePrecisionTrajectoryModel.SelectedTrajectoryDynamics,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel,
      modelAt] at firstEvolution secondEvolution
    exact firstEvolution.trans secondEvolution.symm
  · intro _setup
    exact
      ⟨false, true,
        by simp [selectedSemanticsModel, selectedSemanticsContext,
          selectedModel, modelAt],
        by simp [selectedSemanticsModel, selectedSemanticsContext,
          selectedModel, modelAt],
        by simp [selectedSemanticsModel, selectedSemanticsContext,
          selectedModel, modelAt]⟩
  · intro _setup reliable
    have impossible : False := by
      simp [selectedSemanticsModel, selectedSemanticsContext,
        selectedModel, modelAt] at reliable
    exact impossible.elim

def selectedSemanticsEstablishedLimit :
    selectedSemanticsContext
      |>.EstablishedFinitePrecisionPredictabilityLimitAt
        selectedSemanticsModel :=
  selectedSemanticsContext
    |>.applicable_route_establishes_finite_precision_predictability_limit
      selectedSemanticsRoute

theorem selected_semantics_model_realizes_nonvacuous_finite_precision_predictability :
    selectedSemanticsModel.NonvacuousFinitePrecisionPredictabilityAt :=
  selectedSemanticsContext
    |>.established_limit_exhibits_nonvacuous_finite_precision_predictability
      selectedSemanticsEstablishedLimit

inductive SelectedFinitePrecisionTrajectoryIndex where
  | system
  | referenceInitialState
  | comparisonInitialState
  | selectedTime
  | inputResolution
  | predictionResolution
  | regime
deriving DecidableEq, Repr

def modelWithChangedSelectedFinitePrecisionTrajectoryIndex :
    SelectedFinitePrecisionTrajectoryIndex →
      FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool
  | .system => changedSystemModel
  | .referenceInitialState => changedReferenceInitialStateModel
  | .comparisonInitialState => changedComparisonInitialStateModel
  | .selectedTime => changedSelectedTimeModel
  | .inputResolution => changedInputResolutionModel
  | .predictionResolution => changedPredictionResolutionModel
  | .regime => changedRegimeModel

inductive FinitePrecisionTrajectoryRelationComponent where
  | validity
  | deterministicEvolution
  | initialStateAdmissibility
  | finiteResolutionSpecification
  | initialStateCompatibility
  | trajectory
  | stateSeparation
  | pointPredictionReliability
deriving DecidableEq, Repr

def modelWithChangedFinitePrecisionTrajectoryRelation :
    FinitePrecisionTrajectoryRelationComponent →
      FinitePrecisionTrajectoryModel Bool Bool Bool Bool Bool
  | .validity => changedValidityModel
  | .deterministicEvolution => changedDeterministicEvolutionModel
  | .initialStateAdmissibility => changedAdmissibleInitialStateModel
  | .finiteResolutionSpecification =>
      changedFiniteResolutionSpecificationModel
  | .initialStateCompatibility => changedInitialStatesCompatibleModel
  | .trajectory => changedTrajectoryModel
  | .stateSeparation => changedStatesSeparatedBeyondModel
  | .pointPredictionReliability => changedPointPredictionReliableModel

theorem all_seven_selected_finite_precision_trajectory_indices_change_route_used_semantics :
    ∀ index : SelectedFinitePrecisionTrajectoryIndex,
      ¬FinitePrecisionTrajectoryModel.NonvacuousFinitePrecisionPredictabilityAt
        (modelWithChangedSelectedFinitePrecisionTrajectoryIndex index) := by
  intro index
  cases index with
  | system =>
      intro route
      simpa [modelWithChangedSelectedFinitePrecisionTrajectoryIndex,
        FinitePrecisionTrajectoryModel.NearbyInitialTrajectorySetup,
        changedSystemModel, selectedSemanticsModel, selectedSemanticsContext,
        selectedModel, modelAt] using route.1.1
  | referenceInitialState =>
      intro route
      simpa [modelWithChangedSelectedFinitePrecisionTrajectoryIndex,
        FinitePrecisionTrajectoryModel.NearbyInitialTrajectorySetup,
        changedReferenceInitialStateModel, selectedSemanticsModel,
        selectedSemanticsContext, selectedModel, modelAt]
        using route.1.2.2.2.2.2
  | comparisonInitialState =>
      intro route
      simpa [modelWithChangedSelectedFinitePrecisionTrajectoryIndex,
        FinitePrecisionTrajectoryModel.NearbyInitialTrajectorySetup,
        changedComparisonInitialStateModel, selectedSemanticsModel,
        selectedSemanticsContext, selectedModel, modelAt]
        using route.1.2.2.2.2.2
  | selectedTime =>
      intro route
      rcases route.2.1 with
        ⟨referenceFinal, comparisonFinal, referenceTrajectory,
          comparisonTrajectory, separated⟩
      simp [modelWithChangedSelectedFinitePrecisionTrajectoryIndex,
        changedSelectedTimeModel, selectedSemanticsModel,
        selectedSemanticsContext, selectedModel, modelAt]
        at referenceTrajectory
  | inputResolution =>
      intro route
      simpa [modelWithChangedSelectedFinitePrecisionTrajectoryIndex,
        FinitePrecisionTrajectoryModel.NearbyInitialTrajectorySetup,
        changedInputResolutionModel, selectedSemanticsModel,
        selectedSemanticsContext, selectedModel, modelAt]
        using route.1.2.2.2.2.1
  | predictionResolution =>
      intro route
      rcases route.2.1 with
        ⟨referenceFinal, comparisonFinal, referenceTrajectory,
          comparisonTrajectory, separated⟩
      simp [modelWithChangedSelectedFinitePrecisionTrajectoryIndex,
        changedPredictionResolutionModel, selectedSemanticsModel,
        selectedSemanticsContext, selectedModel, modelAt] at separated
  | regime =>
      intro route
      simpa [modelWithChangedSelectedFinitePrecisionTrajectoryIndex,
        FinitePrecisionTrajectoryModel.NearbyInitialTrajectorySetup,
        changedRegimeModel, selectedSemanticsModel, selectedSemanticsContext,
        selectedModel, modelAt] using route.1.1

theorem all_eight_finite_precision_trajectory_relation_families_change_route_used_semantics :
    ∀ component : FinitePrecisionTrajectoryRelationComponent,
      ¬FinitePrecisionTrajectoryModel.NonvacuousFinitePrecisionPredictabilityAt
        (modelWithChangedFinitePrecisionTrajectoryRelation component) := by
  intro component
  cases component with
  | validity =>
      intro route
      exact route.1.1
  | deterministicEvolution =>
      intro route
      exact route.1.2.1
  | initialStateAdmissibility =>
      intro route
      exact route.1.2.2.1
  | finiteResolutionSpecification =>
      intro route
      exact route.1.2.2.2.2.1
  | initialStateCompatibility =>
      intro route
      exact route.1.2.2.2.2.2
  | trajectory =>
      intro route
      rcases route.2.1 with
        ⟨referenceFinal, comparisonFinal, referenceTrajectory,
          comparisonTrajectory, separated⟩
      exact referenceTrajectory
  | stateSeparation =>
      intro route
      rcases route.2.1 with
        ⟨referenceFinal, comparisonFinal, referenceTrajectory,
          comparisonTrajectory, separated⟩
      exact separated
  | pointPredictionReliability =>
      intro route
      exact route.2.2.2 trivial

theorem selected_finite_precision_trajectory_indices_are_distinct :
    (selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          selectedSemanticsModel) ∧
      (¬selectedSemanticsContext.SelectedFinitePrecisionTrajectorySemanticsAt
        changedSystemModel) ∧
      (¬selectedSemanticsContext.SelectedFinitePrecisionTrajectorySemanticsAt
        changedReferenceInitialStateModel) ∧
      (¬selectedSemanticsContext.SelectedFinitePrecisionTrajectorySemanticsAt
        changedComparisonInitialStateModel) ∧
      (¬selectedSemanticsContext.SelectedFinitePrecisionTrajectorySemanticsAt
        changedSelectedTimeModel) ∧
      (¬selectedSemanticsContext.SelectedFinitePrecisionTrajectorySemanticsAt
        changedInputResolutionModel) ∧
      (¬selectedSemanticsContext.SelectedFinitePrecisionTrajectorySemanticsAt
        changedPredictionResolutionModel) ∧
      ¬selectedSemanticsContext.SelectedFinitePrecisionTrajectorySemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.system) selected
    simp [
      changedSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.referenceInitialState) selected
    simp [
      changedReferenceInitialStateModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.comparisonInitialState) selected
    simp [
      changedComparisonInitialStateModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.selectedTime) selected
    simp [
      changedSelectedTimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.inputResolution) selected
    simp [
      changedInputResolutionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.predictionResolution) selected
    simp [
      changedPredictionResolutionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [
      changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem
    selected_finite_precision_trajectory_relations_are_not_semantically_inert :
    (¬(selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          changedValidityModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          changedDeterministicEvolutionModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          changedAdmissibleInitialStateModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          changedFiniteResolutionSpecificationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          changedInitialStatesCompatibleModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          changedTrajectoryModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          changedStatesSeparatedBeyondModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          changedPointPredictionReliableModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse := congrArg (fun model => model.validAt false false) selected
    simp [
      changedValidityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.deterministicEvolutionAt false false)
        selected
    simp [
      changedDeterministicEvolutionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.admissibleInitialStateAt false false false)
        selected
    simp [
      changedAdmissibleInitialStateModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.finiteResolutionSpecificationAt false false false)
        selected
    simp [
      changedFiniteResolutionSpecificationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.initialStatesCompatibleAt false true false false)
        selected
    simp [
      changedInitialStatesCompatibleModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.trajectoryAt false false false false false)
        selected
    simp [
      changedTrajectoryModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.statesSeparatedBeyondAt false true false false)
        selected
    simp [
      changedStatesSeparatedBeyondModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.pointPredictionReliableAt
            false false false false false false)
        selected
    simp [
      changedPointPredictionReliableModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse

theorem
    selected_finite_precision_trajectory_indices_and_relations_are_not_semantically_inert :
    ((selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          selectedSemanticsModel) ∧
      (¬selectedSemanticsContext.SelectedFinitePrecisionTrajectorySemanticsAt
        changedSystemModel) ∧
      (¬selectedSemanticsContext.SelectedFinitePrecisionTrajectorySemanticsAt
        changedReferenceInitialStateModel) ∧
      (¬selectedSemanticsContext.SelectedFinitePrecisionTrajectorySemanticsAt
        changedComparisonInitialStateModel) ∧
      (¬selectedSemanticsContext.SelectedFinitePrecisionTrajectorySemanticsAt
        changedSelectedTimeModel) ∧
      (¬selectedSemanticsContext.SelectedFinitePrecisionTrajectorySemanticsAt
        changedInputResolutionModel) ∧
      (¬selectedSemanticsContext.SelectedFinitePrecisionTrajectorySemanticsAt
        changedPredictionResolutionModel) ∧
      ¬selectedSemanticsContext.SelectedFinitePrecisionTrajectorySemanticsAt
        changedRegimeModel) ∧
    ((¬(selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          changedValidityModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          changedDeterministicEvolutionModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          changedAdmissibleInitialStateModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          changedFiniteResolutionSpecificationModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          changedInitialStatesCompatibleModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          changedTrajectoryModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          changedStatesSeparatedBeyondModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedFinitePrecisionTrajectorySemanticsAt
          changedPointPredictionReliableModel)) :=
  ⟨selected_finite_precision_trajectory_indices_are_distinct,
    selected_finite_precision_trajectory_relations_are_not_semantically_inert⟩

inductive PhysicalPredictabilitySystem where
  | lorenzDissipativeThreeModeConvection
  | lorenzUncontrolledAtmosphere
  | millerInverseSquareStellarNBody
  | millerShortRangeHardSphereControl
  | portegiesZwartBoekholtNewtonianThreeBody
  | untestedLargeNBodyExtrapolation
deriving DecidableEq, Repr

inductive PhysicalPredictabilityState where
  | lorenzNearbyReferenceConvectionState
  | lorenzNearbyComparisonConvectionState
  | lorenzSeparatedReferenceConvectionState
  | lorenzSeparatedComparisonConvectionState
  | millerParallelReferenceStellarState
  | millerParallelPerturbedStellarState
  | millerSeparatedReferenceStellarState
  | millerSeparatedComparisonStellarState
  | brutusConvergedThreeBodyReferenceState
  | hermiteApproximateThreeBodyInitialState
  | brutusConvergedThreeBodyFinalState
  | hermiteDivergedThreeBodyFinalState
deriving DecidableEq, Repr

inductive PhysicalPredictabilitySource where
  | lorenz1963DissipativeConvectionInstability
  | miller1964ControlledParallelStellarExperiment
  | portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble
deriving DecidableEq, Repr

inductive PhysicalPredictabilitySourceBridge where
  | lorenzDeterministicDissipativeFinitePhaseSpace
  | lorenzThreeModeConvectionTruncation
  | lorenzCentralNonperiodicTrajectoryInstability
  | lorenzFiniteMemoryNumericalRunEventuallyPeriodic
  | lorenzReturnMapIsFiniteNumericalEvidenceNotProof
  | lorenzAtmosphericForecastTransferIsQualified
  | millerMicroscopicTimeReversalInvariantDynamics
  | millerParallelRunsUseSameIntegrationStep
  | millerInitialPerturbationDominatesMachineRoundoff
  | millerFirstIntegralsRemainApproximatelyConserved
  | millerInverseSquareCloseEncountersAmplifySeparation
  | millerShortRangeForceDoesNotShowSameCollectiveEffect
  | millerEnsembleAverageValidityExplicitlyUnresolved
  | pzbArbitraryPrecisionBrutusReferenceConverged
  | pzbThreeDecimalCriterionIsOneThousandth
  | pzbHermiteAndReferenceShareExactInitialRealization
  | pzbApproximateIndividualOutcomesCanDiverge
  | pzbFourEnsemblesContainTenThousandRealizationsEach
  | pzbSelectedEnsembleStatisticsRemainIndistinguishable
  | pzbEnergyErrorBelowOneTenthIsApplicabilityCondition
  | pzbLargeNAndUntestedIntegratorTransferIsConjectural
deriving DecidableEq, Repr

inductive PhysicalPredictabilityInterpretiveClaim where
  | lorenzExactAtmosphericForecastHorizon
  | lorenzNumericalSegmentMathematicallyProvesAperiodicity
  | millerEveryStellarEnsembleAverageIsReliable
  | millerMicroscopicDynamicsIsOnticallyIndeterministic
  | pzbAllNBodyMethodsAndParticleNumbersAreValidated
  | pzbTestedThreeBodyEnsembleAgreementIsEstablished
deriving DecidableEq, Repr

def physicalPredictabilitySourceBridges :
    PhysicalPredictabilitySource → List PhysicalPredictabilitySourceBridge
  | .lorenz1963DissipativeConvectionInstability =>
      [.lorenzDeterministicDissipativeFinitePhaseSpace,
        .lorenzThreeModeConvectionTruncation,
        .lorenzCentralNonperiodicTrajectoryInstability,
        .lorenzFiniteMemoryNumericalRunEventuallyPeriodic,
        .lorenzReturnMapIsFiniteNumericalEvidenceNotProof,
        .lorenzAtmosphericForecastTransferIsQualified]
  | .miller1964ControlledParallelStellarExperiment =>
      [.millerMicroscopicTimeReversalInvariantDynamics,
        .millerParallelRunsUseSameIntegrationStep,
        .millerInitialPerturbationDominatesMachineRoundoff,
        .millerFirstIntegralsRemainApproximatelyConserved,
        .millerInverseSquareCloseEncountersAmplifySeparation,
        .millerShortRangeForceDoesNotShowSameCollectiveEffect,
        .millerEnsembleAverageValidityExplicitlyUnresolved]
  | .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble =>
      [.pzbArbitraryPrecisionBrutusReferenceConverged,
        .pzbThreeDecimalCriterionIsOneThousandth,
        .pzbHermiteAndReferenceShareExactInitialRealization,
        .pzbApproximateIndividualOutcomesCanDiverge,
        .pzbFourEnsemblesContainTenThousandRealizationsEach,
        .pzbSelectedEnsembleStatisticsRemainIndistinguishable,
        .pzbEnergyErrorBelowOneTenthIsApplicabilityCondition,
        .pzbLargeNAndUntestedIntegratorTransferIsConjectural]

def physicalPredictabilitySourceBridgeAt
    (source : PhysicalPredictabilitySource)
    (bridge : PhysicalPredictabilitySourceBridge) : Prop :=
  bridge ∈ physicalPredictabilitySourceBridges source

def physicalPredictabilitySourceSystemAt :
    PhysicalPredictabilitySource → PhysicalPredictabilitySystem
  | .lorenz1963DissipativeConvectionInstability =>
      .lorenzDissipativeThreeModeConvection
  | .miller1964ControlledParallelStellarExperiment =>
      .millerInverseSquareStellarNBody
  | .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble =>
      .portegiesZwartBoekholtNewtonianThreeBody

def physicalPredictabilitySourceParticleCountAt :
    PhysicalPredictabilitySource → Nat
  | .lorenz1963DissipativeConvectionInstability => 0
  | .miller1964ControlledParallelStellarExperiment => 32
  | .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble => 3

def physicalPredictabilitySourceEnsembleCountAt :
    PhysicalPredictabilitySource → Nat
  | .lorenz1963DissipativeConvectionInstability => 0
  | .miller1964ControlledParallelStellarExperiment => 0
  | .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble => 10000

def physicalPredictabilityInterpretationPossibility :
    PossibilityStatusContext
      PhysicalPredictabilityInterpretiveClaim PhysicalPredictabilitySource
    where
  consideredPossibleAt := fun claim source =>
    (claim = .lorenzExactAtmosphericForecastHorizon ∧
        source = .lorenz1963DissipativeConvectionInstability) ∨
      (claim = .lorenzNumericalSegmentMathematicallyProvesAperiodicity ∧
        source = .lorenz1963DissipativeConvectionInstability) ∨
        (claim = .millerEveryStellarEnsembleAverageIsReliable ∧
          source = .miller1964ControlledParallelStellarExperiment) ∨
          (claim = .millerMicroscopicDynamicsIsOnticallyIndeterministic ∧
            source = .miller1964ControlledParallelStellarExperiment) ∨
            (claim = .pzbAllNBodyMethodsAndParticleNumbersAreValidated ∧
              source =
                .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble)

def physicalPredictabilityInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalPredictabilityInterpretiveClaim PhysicalPredictabilitySource
    where
  establishedAt := fun claim source =>
    claim = .pzbTestedThreeBodyEnsembleAgreementIsEstablished ∧
      source = .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble

noncomputable def physicalLorenzConvectionBoundary :
    FinitePrecisionTrajectoryBoundaryReadout PhysicalPredictabilityState where
  referenceInitialState := .lorenzNearbyReferenceConvectionState
  comparisonInitialState := .lorenzNearbyComparisonConvectionState
  referenceFinalState := .lorenzSeparatedReferenceConvectionState
  comparisonFinalState := .lorenzSeparatedComparisonConvectionState
  initialStateDistance := 1 / 10000
  inputResolution := 1 / 1000
  finalStateDistance := 1 / 5
  predictionResolution := 1 / 10
  referenceSuccessorCount := 1
  firstReferenceSuccessorState := .lorenzSeparatedReferenceConvectionState
  secondReferenceSuccessorState := .lorenzSeparatedReferenceConvectionState
  ensembleRealizationCount := 0
  referenceEnsembleFraction := 0
  approximateEnsembleFraction := 0
  statisticalTolerance := 1 / 100

noncomputable def physicalMillerParallelStellarBoundary :
    FinitePrecisionTrajectoryBoundaryReadout PhysicalPredictabilityState where
  referenceInitialState := .millerParallelReferenceStellarState
  comparisonInitialState := .millerParallelPerturbedStellarState
  referenceFinalState := .millerSeparatedReferenceStellarState
  comparisonFinalState := .millerSeparatedComparisonStellarState
  initialStateDistance := 1 / 100000
  inputResolution := 1 / 10000
  finalStateDistance := 1 / 4
  predictionResolution := 1 / 10
  referenceSuccessorCount := 1
  firstReferenceSuccessorState := .millerSeparatedReferenceStellarState
  secondReferenceSuccessorState := .millerSeparatedReferenceStellarState
  ensembleRealizationCount := 0
  referenceEnsembleFraction := 0
  approximateEnsembleFraction := 0
  statisticalTolerance := 1 / 100

noncomputable def physicalPortegiesZwartBoekholtThreeBodyBoundary :
    FinitePrecisionTrajectoryBoundaryReadout PhysicalPredictabilityState where
  referenceInitialState := .brutusConvergedThreeBodyReferenceState
  comparisonInitialState := .hermiteApproximateThreeBodyInitialState
  referenceFinalState := .brutusConvergedThreeBodyFinalState
  comparisonFinalState := .hermiteDivergedThreeBodyFinalState
  initialStateDistance := 1 / 10000
  inputResolution := 1 / 1000
  finalStateDistance := 1 / 5
  predictionResolution := 1 / 10
  referenceSuccessorCount := 1
  firstReferenceSuccessorState := .brutusConvergedThreeBodyFinalState
  secondReferenceSuccessorState := .brutusConvergedThreeBodyFinalState
  ensembleRealizationCount := 10000
  referenceEnsembleFraction := 4 / 5
  approximateEnsembleFraction := 4 / 5
  statisticalTolerance := 1 / 100

noncomputable def physicalLorenzWithoutNearbyInitialPair :=
  { physicalLorenzConvectionBoundary with
      comparisonInitialState :=
        PhysicalPredictabilityState.lorenzNearbyReferenceConvectionState }

noncomputable def physicalMillerWithoutSeparatedTrajectories :=
  { physicalMillerParallelStellarBoundary with
      finalStateDistance := 1 / 100 }

noncomputable def physicalMillerOnticBranchingSubstitution :=
  { physicalMillerParallelStellarBoundary with
      referenceSuccessorCount := 2,
      secondReferenceSuccessorState :=
        PhysicalPredictabilityState.millerSeparatedComparisonStellarState }

noncomputable def physicalPZBWithoutConvergedReference :=
  { physicalPortegiesZwartBoekholtThreeBodyBoundary with
      referenceSuccessorCount := 0 }

noncomputable def physicalPZBWithoutTestedEnsemble :=
  { physicalPortegiesZwartBoekholtThreeBodyBoundary with
      ensembleRealizationCount := 0 }

noncomputable def physicalPZBOutsideStatisticalTolerance :=
  { physicalPortegiesZwartBoekholtThreeBodyBoundary with
      approximateEnsembleFraction := 1 / 2 }

def PhysicalSourcePredictabilityBoundaryAt
    (source : PhysicalPredictabilitySource)
    (readout :
      FinitePrecisionTrajectoryBoundaryReadout PhysicalPredictabilityState) :
    Prop :=
  readout.HasFiniteResolutionDivergenceAt ∧
    readout.HasUniqueReferenceEvolutionAt ∧
      ((source = .lorenz1963DissipativeConvectionInstability ∧
          readout.referenceInitialState =
            .lorenzNearbyReferenceConvectionState ∧
          readout.referenceFinalState =
            .lorenzSeparatedReferenceConvectionState) ∨
        (source = .miller1964ControlledParallelStellarExperiment ∧
          readout.referenceInitialState =
            .millerParallelReferenceStellarState ∧
          readout.referenceFinalState =
            .millerSeparatedReferenceStellarState) ∨
          (source =
              .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble ∧
            readout.referenceInitialState =
              .brutusConvergedThreeBodyReferenceState ∧
            readout.referenceFinalState =
              .brutusConvergedThreeBodyFinalState ∧
            readout.HasTestedEnsembleAgreementAt))

theorem physical_lorenz_convection_boundary_is_deterministic_and_nonvacuous :
    PhysicalSourcePredictabilityBoundaryAt
      .lorenz1963DissipativeConvectionInstability
        physicalLorenzConvectionBoundary ∧
      ¬physicalLorenzConvectionBoundary.HasOnticIndeterminismAt ∧
        ¬physicalLorenzConvectionBoundary.HasTestedEnsembleAgreementAt := by
  norm_num [PhysicalSourcePredictabilityBoundaryAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasFiniteResolutionDivergenceAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasUniqueReferenceEvolutionAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasOnticIndeterminismAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasTestedEnsembleAgreementAt,
    physicalLorenzConvectionBoundary]
  simp

theorem physical_miller_stellar_boundary_is_deterministic_without_ensemble_claim :
    PhysicalSourcePredictabilityBoundaryAt
      .miller1964ControlledParallelStellarExperiment
        physicalMillerParallelStellarBoundary ∧
      ¬physicalMillerParallelStellarBoundary.HasOnticIndeterminismAt ∧
        ¬physicalMillerParallelStellarBoundary.HasTestedEnsembleAgreementAt := by
  norm_num [PhysicalSourcePredictabilityBoundaryAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasFiniteResolutionDivergenceAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasUniqueReferenceEvolutionAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasOnticIndeterminismAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasTestedEnsembleAgreementAt,
    physicalMillerParallelStellarBoundary]
  simp

theorem physical_converged_three_body_boundary_retains_tested_ensemble_agreement :
    PhysicalSourcePredictabilityBoundaryAt
      .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble
        physicalPortegiesZwartBoekholtThreeBodyBoundary ∧
      physicalPortegiesZwartBoekholtThreeBodyBoundary.HasTestedEnsembleAgreementAt ∧
        ¬physicalPortegiesZwartBoekholtThreeBodyBoundary.HasOnticIndeterminismAt := by
  norm_num [PhysicalSourcePredictabilityBoundaryAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasFiniteResolutionDivergenceAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasUniqueReferenceEvolutionAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasOnticIndeterminismAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasTestedEnsembleAgreementAt,
    physicalPortegiesZwartBoekholtThreeBodyBoundary, abs_of_nonneg]
  simp

theorem deterministic_chaos_source_limitations_remain_epistemically_open :
    physicalPredictabilityInterpretationPossibility.TentativeAt
          physicalPredictabilityInterpretationEstablishment
            .lorenzExactAtmosphericForecastHorizon
              .lorenz1963DissipativeConvectionInstability ∧
      physicalPredictabilityInterpretationPossibility.TentativeAt
          physicalPredictabilityInterpretationEstablishment
            .lorenzNumericalSegmentMathematicallyProvesAperiodicity
              .lorenz1963DissipativeConvectionInstability ∧
        physicalPredictabilityInterpretationPossibility.TentativeAt
            physicalPredictabilityInterpretationEstablishment
              .millerEveryStellarEnsembleAverageIsReliable
                .miller1964ControlledParallelStellarExperiment ∧
          physicalPredictabilityInterpretationPossibility.TentativeAt
              physicalPredictabilityInterpretationEstablishment
                .pzbAllNBodyMethodsAndParticleNumbersAreValidated
                  .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalPredictabilityInterpretationPossibility,
    physicalPredictabilityInterpretationEstablishment]

theorem deterministic_predictability_distinguishes_convection_stellar_encounters_three_body_convergence_and_ensemble_scope :
    physicalPredictabilitySourceSystemAt
          .lorenz1963DissipativeConvectionInstability ≠
        physicalPredictabilitySourceSystemAt
          .miller1964ControlledParallelStellarExperiment ∧
      physicalPredictabilitySourceSystemAt
            .miller1964ControlledParallelStellarExperiment ≠
          physicalPredictabilitySourceSystemAt
            .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble ∧
        physicalPredictabilitySourceParticleCountAt
              .miller1964ControlledParallelStellarExperiment = 32 ∧
          physicalPredictabilitySourceParticleCountAt
                .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble = 3 ∧
            physicalPredictabilitySourceEnsembleCountAt
                  .miller1964ControlledParallelStellarExperiment = 0 ∧
              physicalPredictabilitySourceEnsembleCountAt
                    .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble =
                  10000 ∧
                physicalPredictabilitySourceBridgeAt
                    .lorenz1963DissipativeConvectionInstability
                      .lorenzThreeModeConvectionTruncation ∧
                  ¬physicalPredictabilitySourceBridgeAt
                      .lorenz1963DissipativeConvectionInstability
                        .pzbArbitraryPrecisionBrutusReferenceConverged ∧
                    physicalPredictabilitySourceBridgeAt
                        .miller1964ControlledParallelStellarExperiment
                          .millerInverseSquareCloseEncountersAmplifySeparation ∧
                      ¬physicalPredictabilitySourceBridgeAt
                          .miller1964ControlledParallelStellarExperiment
                            .pzbSelectedEnsembleStatisticsRemainIndistinguishable ∧
                        physicalPredictabilitySourceBridgeAt
                            .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble
                              .pzbArbitraryPrecisionBrutusReferenceConverged ∧
                          physicalPredictabilitySourceBridgeAt
                              .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble
                                .pzbFourEnsemblesContainTenThousandRealizationsEach ∧
                            ¬physicalPredictabilitySourceBridgeAt
                                .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble
                                  .millerEnsembleAverageValidityExplicitlyUnresolved ∧
                              ¬PhysicalSourcePredictabilityBoundaryAt
                                  .lorenz1963DissipativeConvectionInstability
                                    physicalLorenzWithoutNearbyInitialPair ∧
                                ¬PhysicalSourcePredictabilityBoundaryAt
                                    .miller1964ControlledParallelStellarExperiment
                                      physicalMillerWithoutSeparatedTrajectories ∧
                                  ¬PhysicalSourcePredictabilityBoundaryAt
                                      .miller1964ControlledParallelStellarExperiment
                                        physicalMillerOnticBranchingSubstitution ∧
                                    ¬PhysicalSourcePredictabilityBoundaryAt
                                        .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble
                                          physicalPZBWithoutConvergedReference ∧
                                      ¬PhysicalSourcePredictabilityBoundaryAt
                                          .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble
                                            physicalPZBWithoutTestedEnsemble ∧
                                        ¬PhysicalSourcePredictabilityBoundaryAt
                                            .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble
                                              physicalPZBOutsideStatisticalTolerance ∧
                                          PhysicalSourcePredictabilityBoundaryAt
                                              .lorenz1963DissipativeConvectionInstability
                                                physicalLorenzConvectionBoundary ∧
                                            PhysicalSourcePredictabilityBoundaryAt
                                                .miller1964ControlledParallelStellarExperiment
                                                  physicalMillerParallelStellarBoundary ∧
                                              PhysicalSourcePredictabilityBoundaryAt
                                                  .portegiesZwartBoekholt2014ConvergedThreeBodyEnsemble
                                                    physicalPortegiesZwartBoekholtThreeBodyBoundary := by
  norm_num [physicalPredictabilitySourceSystemAt,
    physicalPredictabilitySourceParticleCountAt,
    physicalPredictabilitySourceEnsembleCountAt,
    physicalPredictabilitySourceBridgeAt,
    physicalPredictabilitySourceBridges,
    PhysicalSourcePredictabilityBoundaryAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasFiniteResolutionDivergenceAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasUniqueReferenceEvolutionAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasTestedEnsembleAgreementAt,
    physicalLorenzConvectionBoundary,
    physicalMillerParallelStellarBoundary,
    physicalPortegiesZwartBoekholtThreeBodyBoundary,
    physicalLorenzWithoutNearbyInitialPair,
    physicalMillerWithoutSeparatedTrajectories,
    physicalMillerOnticBranchingSubstitution,
    physicalPZBWithoutConvergedReference,
    physicalPZBWithoutTestedEnsemble,
    physicalPZBOutsideStatisticalTolerance, abs_of_nonneg]
  simp_all

end Countermodels

end FinitePrecisionTrajectoryContext

end PhysicsLogic.Framework
