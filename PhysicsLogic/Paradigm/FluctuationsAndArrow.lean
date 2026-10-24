/-!
# Production Fluctuations and Nonequilibrium Work Bounds

Directed forward-reverse production pairing is distinct from involutive
reversal, and ensemble inequalities do not become pathwise prohibitions.
Exact exponential-work identities reach average bounds only through an
explicit convexity bridge. Evans-Cohen-Morriss 1993 and Gallavotti-Cohen
1995 independently realize selected, reversible statistical direction without
turning it into microscopic irreversibility or universal entropy increase.
Initial/final-boundary arrows and practical work qualifications remain
paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.FluctuationsAndArrow

universe
  uTrajectory uProduction uProcess uEnsemble
  uSystem uDynamics uObservation uWeight uSelection uRegime

/--
A statistical time direction is an inhabited relation between reversible laws,
a selected physical preparation, paired observations, represented weights,
and a separately established directional preference. None of these
proposition-valued relations supplies proof of itself.
-/
structure TemporalAsymmetryContext
    (System : Type uSystem) (Dynamics : Type uDynamics)
    (Observation : Type uObservation) (Weight : Type uWeight)
    (Selection : Type uSelection) (Regime : Type uRegime) where
  reversingDynamicsAt : Dynamics → System → Regime → Prop
  selectedPreparationAt : Selection → System → Regime → Prop
  observationsReversalPairedAt :
    Observation → Observation → Dynamics → System → Regime → Prop
  weightRepresentsObservationAt :
    Selection → Weight → Observation → System → Regime → Prop
  directionallyPreferredAt :
    Weight → Weight → Selection → System → Regime → Prop

namespace TemporalAsymmetryContext

variable
  {System : Type uSystem} {Dynamics : Type uDynamics}
  {Observation : Type uObservation} {Weight : Type uWeight}
  {Selection : Type uSelection} {Regime : Type uRegime}

/-- Reversible law plus a physically selected, probability-represented pair. -/
def PreparedReversalPairAt
    (context :
      TemporalAsymmetryContext
        System Dynamics Observation Weight Selection Regime)
    (system : System) (dynamics : Dynamics) (selection : Selection)
    (forward reverse : Observation) (forwardWeight reverseWeight : Weight)
    (regime : Regime) : Prop :=
  context.reversingDynamicsAt dynamics system regime ∧
    context.selectedPreparationAt selection system regime ∧
      context.observationsReversalPairedAt
          forward reverse dynamics system regime ∧
        context.weightRepresentsObservationAt
            selection forwardWeight forward system regime ∧
          context.weightRepresentsObservationAt
            selection reverseWeight reverse system regime

/--
Directional statistical asymmetry is conditional on the actual selected pair;
it does not assert irreversible microscopic dynamics, an exact fluctuation
identity, universal entropy increase, or pathwise positivity.
-/
def DirectedTemporalAsymmetryAt
    (context :
      TemporalAsymmetryContext
        System Dynamics Observation Weight Selection Regime)
    (system : System) (dynamics : Dynamics) (selection : Selection)
    (forward reverse : Observation) (forwardWeight reverseWeight : Weight)
    (regime : Regime) : Prop :=
  context.PreparedReversalPairAt
      system dynamics selection forward reverse forwardWeight reverseWeight
        regime ∧
    context.directionallyPreferredAt
      forwardWeight reverseWeight selection system regime

/--
A selected directional preference distinguishes its two weights only if the
paper supplies an antisymmetry bridge for that physical comparison.
-/
def DirectionalPreferenceAsymmetricAt
    (context :
      TemporalAsymmetryContext
        System Dynamics Observation Weight Selection Regime)
    (system : System) (selection : Selection) (regime : Regime) : Prop :=
  ∀ forward reverse,
    context.directionallyPreferredAt
        forward reverse selection system regime →
      ¬context.directionallyPreferredAt
        reverse forward selection system regime

theorem reversible_prepared_pair_and_preference_establish_temporal_asymmetry
    (context :
      TemporalAsymmetryContext
        System Dynamics Observation Weight Selection Regime)
    (system : System) (dynamics : Dynamics) (selection : Selection)
    (forward reverse : Observation) (forwardWeight reverseWeight : Weight)
    (regime : Regime)
    (pair :
      context.PreparedReversalPairAt
        system dynamics selection forward reverse forwardWeight reverseWeight
          regime)
    (preference :
      context.directionallyPreferredAt
        forwardWeight reverseWeight selection system regime) :
    context.DirectedTemporalAsymmetryAt
      system dynamics selection forward reverse forwardWeight reverseWeight
        regime :=
  ⟨pair, preference⟩

theorem temporal_asymmetry_preserves_reversible_dynamics
    (context :
      TemporalAsymmetryContext
        System Dynamics Observation Weight Selection Regime)
    (system : System) (dynamics : Dynamics) (selection : Selection)
    (forward reverse : Observation) (forwardWeight reverseWeight : Weight)
    (regime : Regime)
    (arrow :
      context.DirectedTemporalAsymmetryAt
        system dynamics selection forward reverse forwardWeight reverseWeight
          regime) :
    context.reversingDynamicsAt dynamics system regime :=
  arrow.1.1

theorem asymmetric_directional_preference_distinguishes_weight_values
    (context :
      TemporalAsymmetryContext
        System Dynamics Observation Weight Selection Regime)
    (system : System) (dynamics : Dynamics) (selection : Selection)
    (forward reverse : Observation) (forwardWeight reverseWeight : Weight)
    (regime : Regime)
    (arrow :
      context.DirectedTemporalAsymmetryAt
        system dynamics selection forward reverse forwardWeight reverseWeight
          regime)
    (asymmetric :
      context.DirectionalPreferenceAsymmetricAt system selection regime) :
    forwardWeight ≠ reverseWeight := by
  intro equal
  exact asymmetric forwardWeight reverseWeight arrow.2 (equal ▸ arrow.2)

end TemporalAsymmetryContext

structure ProductionFluctuationContext
    (Trajectory : Type uTrajectory) (Production : Type uProduction)
    (Process : Type uProcess) (Ensemble : Type uEnsemble) where
  reverseTrajectory : Trajectory → Trajectory
  forwardAdmissible : Process → Trajectory → Prop
  reverseAdmissible : Process → Trajectory → Prop
  production : Trajectory → Production
  oppositeProduction : Production → Production → Prop
  nonnegativeProduction : Production → Prop
  negativeProduction : Production → Prop
  forwardReverseRelated : Process → Trajectory → Trajectory → Prop
  forwardEnsemble : Process → Ensemble
  member : Trajectory → Ensemble → Prop
  ensembleProductionNonnegative : Ensemble → Prop

variable
  {Trajectory : Type uTrajectory} {Production : Type uProduction}
  {Process : Type uProcess} {Ensemble : Type uEnsemble}

namespace ProductionFluctuationContext

def ForwardReverseProductionPairing
    (context :
      ProductionFluctuationContext Trajectory Production Process Ensemble)
    (process : Process) : Prop :=
  ∀ trajectory,
    context.forwardAdmissible process trajectory →
      context.reverseAdmissible process
          (context.reverseTrajectory trajectory) ∧
        context.forwardReverseRelated process trajectory
          (context.reverseTrajectory trajectory) ∧
        context.oppositeProduction
          (context.production trajectory)
          (context.production (context.reverseTrajectory trajectory))

def ReversalInvolutive
    (context :
      ProductionFluctuationContext Trajectory Production Process Ensemble) :
    Prop :=
  ∀ trajectory,
    context.reverseTrajectory (context.reverseTrajectory trajectory) =
      trajectory

def EnsembleSecondLaw
    (context :
      ProductionFluctuationContext Trajectory Production Process Ensemble)
    (process : Process) : Prop :=
  context.ensembleProductionNonnegative (context.forwardEnsemble process)

def PathwiseSecondLaw
    (context :
      ProductionFluctuationContext Trajectory Production Process Ensemble)
    (process : Process) : Prop :=
  ∀ trajectory,
    context.member trajectory (context.forwardEnsemble process) →
      context.nonnegativeProduction (context.production trajectory)

def ContainsNegativeFluctuation
    (context :
      ProductionFluctuationContext Trajectory Production Process Ensemble)
    (process : Process) : Prop :=
  ∃ trajectory,
    context.member trajectory (context.forwardEnsemble process) ∧
      context.negativeProduction (context.production trajectory)

def ProductionSignsSeparated
    (context :
      ProductionFluctuationContext Trajectory Production Process Ensemble) :
    Prop :=
  ∀ production,
    context.negativeProduction production →
      ¬context.nonnegativeProduction production

theorem negative_fluctuation_refutes_pathwise_second_law
    (context :
      ProductionFluctuationContext Trajectory Production Process Ensemble)
    (process : Process)
    (separated : context.ProductionSignsSeparated)
    (fluctuation : context.ContainsNegativeFluctuation process) :
    ¬context.PathwiseSecondLaw process := by
  intro pathwise
  rcases fluctuation with ⟨trajectory, member, negative⟩
  exact
    separated (context.production trajectory) negative
      (pathwise trajectory member)

theorem ensemble_second_law_with_negative_fluctuation_is_not_pathwise
    (context :
      ProductionFluctuationContext Trajectory Production Process Ensemble)
    (process : Process)
    (separated : context.ProductionSignsSeparated)
    (ensembleLaw : context.EnsembleSecondLaw process)
    (fluctuation : context.ContainsNegativeFluctuation process) :
    context.EnsembleSecondLaw process ∧
      context.ContainsNegativeFluctuation process ∧
        ¬context.PathwiseSecondLaw process :=
  ⟨ensembleLaw, fluctuation,
    context.negative_fluctuation_refutes_pathwise_second_law
      process separated fluctuation⟩

end ProductionFluctuationContext

theorem forward_trajectory_has_admissible_reverse_partner
    (context :
      ProductionFluctuationContext Trajectory Production Process Ensemble)
    (process : Process) (trajectory : Trajectory)
    (pairing : context.ForwardReverseProductionPairing process)
    (admissible : context.forwardAdmissible process trajectory) :
    context.reverseAdmissible process
        (context.reverseTrajectory trajectory) ∧
      context.forwardReverseRelated process trajectory
        (context.reverseTrajectory trajectory) ∧
      context.oppositeProduction
        (context.production trajectory)
        (context.production (context.reverseTrajectory trajectory)) :=
  pairing trajectory admissible

theorem negative_fluctuation_refutes_pathwise_second_law
    (context :
      ProductionFluctuationContext Trajectory Production Process Ensemble)
    (process : Process)
    (separated : context.ProductionSignsSeparated)
    (fluctuation : context.ContainsNegativeFluctuation process) :
    ¬context.PathwiseSecondLaw process :=
  context.negative_fluctuation_refutes_pathwise_second_law
    process separated fluctuation

theorem ensemble_second_law_with_negative_fluctuation_is_not_pathwise
    (context :
      ProductionFluctuationContext Trajectory Production Process Ensemble)
    (process : Process)
    (separated : context.ProductionSignsSeparated)
    (ensembleLaw : context.EnsembleSecondLaw process)
    (fluctuation : context.ContainsNegativeFluctuation process) :
    context.EnsembleSecondLaw process ∧
      context.ContainsNegativeFluctuation process ∧
        ¬context.PathwiseSecondLaw process :=
  context.ensemble_second_law_with_negative_fluctuation_is_not_pathwise
    process separated ensembleLaw fluctuation

universe uWorkProcess

/-- Exact identity and average-bound outputs for one process family. -/
structure NonequilibriumWorkContext (WorkProcess : Type uWorkProcess) where
  exactExponentialIdentity : WorkProcess → Prop
  averageWorkBound : WorkProcess → Prop

variable {WorkProcess : Type uWorkProcess}

def NonequilibriumWorkContext.ConvexityTransfersIdentityToAverageBound
    (context : NonequilibriumWorkContext WorkProcess) : Prop :=
  ∀ process,
    context.exactExponentialIdentity process →
      context.averageWorkBound process

theorem exact_ensemble_identity_yields_average_bound_through_convexity
    (context : NonequilibriumWorkContext WorkProcess)
    (process : WorkProcess)
    (identity : context.exactExponentialIdentity process)
    (convexity : context.ConvexityTransfersIdentityToAverageBound) :
    context.averageWorkBound process :=
  convexity process identity

namespace Countermodels

inductive TemporalSystem where
  | selected
  | control
  | excluded
deriving DecidableEq

inductive TemporalDynamics where
  | reversible
  | irreversible
  | control
deriving DecidableEq

inductive TemporalObservation where
  | forward
  | reverse
  | control
deriving DecidableEq

inductive TemporalWeight where
  | favored
  | suppressed
  | equal
  | control
deriving DecidableEq

inductive TemporalSelection where
  | selected
  | unselected
  | control
deriving DecidableEq

inductive TemporalRegime where
  | selected
  | control
deriving DecidableEq

def temporalPhysicalContext :
    TemporalAsymmetryContext
      TemporalSystem TemporalDynamics TemporalObservation TemporalWeight
        TemporalSelection TemporalRegime where
  reversingDynamicsAt
    | .reversible, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  selectedPreparationAt
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  observationsReversalPairedAt
    | .forward, .reverse, .reversible, .selected, .selected => True
    | .control, .control, .control, .control, .control => True
    | _, _, _, _, _ => False
  weightRepresentsObservationAt
    | .selected, .favored, .forward, .selected, .selected => True
    | .selected, .suppressed, .reverse, .selected, .selected => True
    | .control, .control, .control, .control, .control => True
    | _, _, _, _, _ => False
  directionallyPreferredAt
    | .favored, .suppressed, .selected, .selected, .selected => True
    | .control, .control, .control, .control, .control => True
    | _, _, _, _, _ => False

def reversibleUnbiasedTemporalContext :
    TemporalAsymmetryContext
      TemporalSystem TemporalDynamics TemporalObservation TemporalWeight
        TemporalSelection TemporalRegime :=
  { temporalPhysicalContext with
    directionallyPreferredAt
      | .control, .control, .control, .control, .control => True
      | _, _, _, _, _ => False }

theorem reversible_prepared_pair_does_not_supply_directional_preference :
    reversibleUnbiasedTemporalContext.PreparedReversalPairAt
        .selected .reversible .selected .forward .reverse
          .favored .suppressed .selected ∧
      ¬reversibleUnbiasedTemporalContext.DirectedTemporalAsymmetryAt
        .selected .reversible .selected .forward .reverse
          .favored .suppressed .selected := by
  refine ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, ?_⟩
  exact fun arrow => arrow.2

def unselectedBiasedTemporalContext :
    TemporalAsymmetryContext
      TemporalSystem TemporalDynamics TemporalObservation TemporalWeight
        TemporalSelection TemporalRegime :=
  { temporalPhysicalContext with
    selectedPreparationAt
      | .control, .control, .control => True
      | _, _, _ => False }

theorem directional_preference_without_selected_preparation_is_not_arrow :
    unselectedBiasedTemporalContext.directionallyPreferredAt
        .favored .suppressed .selected .selected .selected ∧
      ¬unselectedBiasedTemporalContext.DirectedTemporalAsymmetryAt
        .selected .reversible .selected .forward .reverse
          .favored .suppressed .selected := by
  refine ⟨trivial, ?_⟩
  exact fun arrow => arrow.1.2.1

def irreversibleBiasedTemporalContext :
    TemporalAsymmetryContext
      TemporalSystem TemporalDynamics TemporalObservation TemporalWeight
        TemporalSelection TemporalRegime :=
  { temporalPhysicalContext with
    reversingDynamicsAt
      | .control, .control, .control => True
      | _, _, _ => False }

theorem selected_directional_preference_does_not_supply_reversible_pair :
    irreversibleBiasedTemporalContext.selectedPreparationAt
        .selected .selected .selected ∧
      irreversibleBiasedTemporalContext.directionallyPreferredAt
        .favored .suppressed .selected .selected .selected ∧
        ¬irreversibleBiasedTemporalContext.DirectedTemporalAsymmetryAt
          .selected .reversible .selected .forward .reverse
            .favored .suppressed .selected := by
  exact ⟨trivial, trivial, fun arrow => arrow.1.1⟩

def unpairedBiasedTemporalContext :
    TemporalAsymmetryContext
      TemporalSystem TemporalDynamics TemporalObservation TemporalWeight
        TemporalSelection TemporalRegime :=
  { temporalPhysicalContext with
    observationsReversalPairedAt
      | .control, .control, .control, .control, .control => True
      | _, _, _, _, _ => False }

theorem selected_preference_without_paired_observations_is_not_arrow :
    unpairedBiasedTemporalContext.reversingDynamicsAt
        .reversible .selected .selected ∧
      unpairedBiasedTemporalContext.selectedPreparationAt
          .selected .selected .selected ∧
        unpairedBiasedTemporalContext.directionallyPreferredAt
          .favored .suppressed .selected .selected .selected ∧
          ¬unpairedBiasedTemporalContext.DirectedTemporalAsymmetryAt
            .selected .reversible .selected .forward .reverse
              .favored .suppressed .selected := by
  exact ⟨trivial, trivial, trivial, fun arrow => arrow.1.2.2.1⟩

def unrepresentedBiasedTemporalContext :
    TemporalAsymmetryContext
      TemporalSystem TemporalDynamics TemporalObservation TemporalWeight
        TemporalSelection TemporalRegime :=
  { temporalPhysicalContext with
    weightRepresentsObservationAt
      | .selected, .favored, .forward, .selected, .selected => True
      | .control, .control, .control, .control, .control => True
      | _, _, _, _, _ => False
    directionallyPreferredAt
      | .favored, .favored, .selected, .selected, .selected => True
      | .control, .control, .control, .control, .control => True
      | _, _, _, _, _ => False }

theorem paired_direction_without_represented_reverse_weight_is_not_arrow :
    unrepresentedBiasedTemporalContext.reversingDynamicsAt
        .reversible .selected .selected ∧
      unrepresentedBiasedTemporalContext.selectedPreparationAt
          .selected .selected .selected ∧
        unrepresentedBiasedTemporalContext.observationsReversalPairedAt
            .forward .reverse .reversible .selected .selected ∧
          unrepresentedBiasedTemporalContext.directionallyPreferredAt
              .favored .favored .selected .selected .selected ∧
            ¬unrepresentedBiasedTemporalContext.DirectedTemporalAsymmetryAt
              .selected .reversible .selected .forward .reverse
                .favored .favored .selected := by
  refine ⟨trivial, trivial, trivial, trivial, ?_⟩
  intro arrow
  exact arrow.1.2.2.2.2

def nonseparatingDirectedTemporalContext :
    TemporalAsymmetryContext
      TemporalSystem TemporalDynamics TemporalObservation TemporalWeight
        TemporalSelection TemporalRegime :=
  { temporalPhysicalContext with
    weightRepresentsObservationAt
      | .selected, .equal, .forward, .selected, .selected => True
      | .selected, .equal, .reverse, .selected, .selected => True
      | .control, .control, .control, .control, .control => True
      | _, _, _, _, _ => False
    directionallyPreferredAt
      | .equal, .equal, .selected, .selected, .selected => True
      | .control, .control, .control, .control, .control => True
      | _, _, _, _, _ => False }

theorem directional_preference_without_asymmetry_bridge_allows_equal_weights :
    nonseparatingDirectedTemporalContext.DirectedTemporalAsymmetryAt
        .selected .reversible .selected .forward .reverse
          .equal .equal .selected ∧
      ¬nonseparatingDirectedTemporalContext.DirectionalPreferenceAsymmetricAt
        .selected .selected .selected := by
  refine ⟨⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩, ?_⟩
  intro asymmetric
  exact asymmetric .equal .equal trivial trivial

def reversibleDirectedTemporalContext :
    TemporalAsymmetryContext
      TemporalSystem TemporalDynamics TemporalObservation TemporalWeight
        TemporalSelection TemporalRegime :=
  temporalPhysicalContext

theorem reversible_dynamics_admit_selected_directional_asymmetry :
    reversibleDirectedTemporalContext.reversingDynamicsAt
        .reversible .selected .selected ∧
      reversibleDirectedTemporalContext.DirectedTemporalAsymmetryAt
        .selected .reversible .selected .forward .reverse
          .favored .suppressed .selected := by
  exact ⟨trivial, ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩⟩

theorem temporal_roles_distinguish_dynamics_preparations_observations_weights_and_controls :
    temporalPhysicalContext.reversingDynamicsAt
        .reversible .selected .selected ∧
      ¬temporalPhysicalContext.reversingDynamicsAt
        .irreversible .selected .selected ∧
        temporalPhysicalContext.selectedPreparationAt
            .selected .selected .selected ∧
          ¬temporalPhysicalContext.selectedPreparationAt
            .unselected .selected .selected ∧
            temporalPhysicalContext.observationsReversalPairedAt
                .forward .reverse .reversible .selected .selected ∧
              ¬temporalPhysicalContext.observationsReversalPairedAt
                .reverse .forward .reversible .selected .selected ∧
                temporalPhysicalContext.weightRepresentsObservationAt
                    .selected .favored .forward .selected .selected ∧
                  ¬temporalPhysicalContext.weightRepresentsObservationAt
                    .selected .suppressed .forward .selected .selected ∧
                    reversibleDirectedTemporalContext.DirectedTemporalAsymmetryAt
                        .selected .reversible .selected .forward .reverse
                          .favored .suppressed .selected ∧
                      reversibleUnbiasedTemporalContext.DirectedTemporalAsymmetryAt
                          .control .control .control .control .control
                            .control .control .control ∧
                        unselectedBiasedTemporalContext.DirectedTemporalAsymmetryAt
                            .control .control .control .control .control
                              .control .control .control ∧
                          irreversibleBiasedTemporalContext.DirectedTemporalAsymmetryAt
                              .control .control .control .control .control
                                .control .control .control ∧
                            unpairedBiasedTemporalContext.DirectedTemporalAsymmetryAt
                                .control .control .control .control .control
                                  .control .control .control ∧
                              unrepresentedBiasedTemporalContext.DirectedTemporalAsymmetryAt
                                  .control .control .control .control .control
                                    .control .control .control ∧
                                nonseparatingDirectedTemporalContext.DirectedTemporalAsymmetryAt
                                  .control .control .control .control .control
                                    .control .control .control := by
  simp [TemporalAsymmetryContext.DirectedTemporalAsymmetryAt,
    TemporalAsymmetryContext.PreparedReversalPairAt,
    temporalPhysicalContext, reversibleDirectedTemporalContext,
    reversibleUnbiasedTemporalContext, unselectedBiasedTemporalContext,
    irreversibleBiasedTemporalContext, unpairedBiasedTemporalContext,
    unrepresentedBiasedTemporalContext, nonseparatingDirectedTemporalContext]

inductive TestTrajectory where
  | positive
  | negative
deriving DecidableEq

inductive TestProduction where
  | positive
  | negative
deriving DecidableEq

def fluctuationModel :
    ProductionFluctuationContext
      TestTrajectory TestProduction Unit Unit where
  reverseTrajectory
    | .positive => .negative
    | .negative => .positive
  forwardAdmissible := fun _ _ => True
  reverseAdmissible := fun _ _ => True
  production
    | .positive => .positive
    | .negative => .negative
  oppositeProduction
    | .positive, .negative => True
    | .negative, .positive => True
    | _, _ => False
  nonnegativeProduction := fun production => production = .positive
  negativeProduction := fun production => production = .negative
  forwardReverseRelated := fun _ _ _ => True
  forwardEnsemble := fun _ => ()
  member := fun _ _ => True
  ensembleProductionNonnegative := fun _ => True

theorem fluctuation_model_has_forward_reverse_production_pairing :
    fluctuationModel.ForwardReverseProductionPairing () := by
  intro trajectory admissible
  cases trajectory <;> exact ⟨trivial, trivial, trivial⟩

theorem fluctuation_model_reversal_is_involutive :
    fluctuationModel.ReversalInvolutive := by
  intro trajectory
  cases trajectory <;> rfl

theorem ensemble_second_law_holds :
    fluctuationModel.EnsembleSecondLaw () :=
  trivial

theorem ensemble_contains_negative_production_trajectory :
    fluctuationModel.ContainsNegativeFluctuation () :=
  ⟨.negative, trivial, rfl⟩

theorem fluctuation_model_has_separated_production_signs :
    fluctuationModel.ProductionSignsSeparated := by
  intro production negative nonnegative
  cases production <;> cases negative <;> cases nonnegative

theorem ensemble_second_law_does_not_imply_pathwise_second_law :
    fluctuationModel.EnsembleSecondLaw () ∧
      ¬fluctuationModel.PathwiseSecondLaw () := by
  constructor
  · exact ensemble_second_law_holds
  · exact
      negative_fluctuation_refutes_pathwise_second_law
        fluctuationModel () fluctuation_model_has_separated_production_signs
          ensemble_contains_negative_production_trajectory

theorem forward_reverse_production_pairing_allows_negative_fluctuations :
    fluctuationModel.ForwardReverseProductionPairing () ∧
      fluctuationModel.ContainsNegativeFluctuation () :=
  ⟨fluctuation_model_has_forward_reverse_production_pairing,
    ensemble_contains_negative_production_trajectory⟩

def directedPairingModel :
    ProductionFluctuationContext
      TestTrajectory TestProduction Unit Unit where
  reverseTrajectory
    | .positive => .negative
    | .negative => .negative
  forwardAdmissible := fun _ trajectory => trajectory = .positive
  reverseAdmissible := fun _ trajectory => trajectory = .negative
  production
    | .positive => .positive
    | .negative => .negative
  oppositeProduction := fun forward reverse =>
    forward = .positive ∧ reverse = .negative
  nonnegativeProduction := fun production => production = .positive
  negativeProduction := fun production => production = .negative
  forwardReverseRelated := fun _ forward reverse =>
    forward = .positive ∧ reverse = .negative
  forwardEnsemble := fun _ => ()
  member := fun _ _ => False
  ensembleProductionNonnegative := fun _ => False

theorem directed_model_has_forward_reverse_production_pairing :
    directedPairingModel.ForwardReverseProductionPairing () := by
  intro trajectory admissible
  cases trajectory <;> simp_all [directedPairingModel]

theorem forward_reverse_production_pairing_does_not_imply_involution :
    directedPairingModel.ForwardReverseProductionPairing () ∧
      ¬directedPairingModel.ReversalInvolutive := by
  refine ⟨directed_model_has_forward_reverse_production_pairing, ?_⟩
  intro involutive
  have impossible := involutive .positive
  cases impossible

def identityWithoutAverageBound : NonequilibriumWorkContext Unit where
  exactExponentialIdentity := fun _ => True
  averageWorkBound := fun _ => False

theorem exact_identity_does_not_supply_average_bound :
    identityWithoutAverageBound.exactExponentialIdentity () ∧
      ¬identityWithoutAverageBound.averageWorkBound () :=
  ⟨trivial, id⟩

def averageBoundWithoutIdentity : NonequilibriumWorkContext Unit where
  exactExponentialIdentity := fun _ => False
  averageWorkBound := fun _ => True

theorem average_bound_does_not_supply_exact_identity :
    averageBoundWithoutIdentity.averageWorkBound () ∧
      ¬averageBoundWithoutIdentity.exactExponentialIdentity () :=
  ⟨trivial, id⟩

end Countermodels

/-!
Actual weights of a selected reversal pair. The reversal operation acts on
observations or trajectory events; identifying it with a symmetry of physical
dynamics remains a separate paper-local input.
-/
structure WeightedReversalContext
    (Observation : Type uObservation) (Weight : Type uWeight) where
  admissible : Observation -> Prop
  reverse : Observation -> Observation
  weight : Observation -> Weight

namespace WeightedReversalContext

variable {Observation : Type uObservation} {Weight : Type uWeight}

def ClosedPairAt (context : WeightedReversalContext Observation Weight)
    (observation : Observation) : Prop :=
  context.admissible observation ∧ context.admissible (context.reverse observation) ∧
    context.reverse (context.reverse observation) = observation

def StatisticalAsymmetryAt (context : WeightedReversalContext Observation Weight)
    (observation : Observation) : Prop :=
  context.ClosedPairAt observation ∧
    context.weight observation ≠ context.weight (context.reverse observation)

def WeightInvariantOnSupport (context : WeightedReversalContext Observation Weight) : Prop :=
  ∀ observation, context.admissible observation ->
    context.weight observation = context.weight (context.reverse observation)

theorem a_closed_pair_has_a_closed_reverse
    (context : WeightedReversalContext Observation Weight) (observation : Observation)
    (pair : context.ClosedPairAt observation) :
    context.ClosedPairAt (context.reverse observation) := by
  refine ⟨pair.2.1, ?_, congrArg context.reverse pair.2.2⟩
  rw [pair.2.2]
  exact pair.1

theorem asymmetric_weights_distinguish_the_reversed_observations
    (context : WeightedReversalContext Observation Weight) (observation : Observation)
    (asymmetry : context.StatisticalAsymmetryAt observation) :
    observation ≠ context.reverse observation := by
  intro equal
  exact asymmetry.2 (congrArg context.weight equal)

theorem statistical_asymmetry_retains_the_reverse_pair
    (context : WeightedReversalContext Observation Weight) (observation : Observation)
    (asymmetry : context.StatisticalAsymmetryAt observation) :
    context.StatisticalAsymmetryAt (context.reverse observation) := by
  refine ⟨context.a_closed_pair_has_a_closed_reverse observation asymmetry.1, ?_⟩
  rw [asymmetry.1.2.2]
  exact Ne.symm asymmetry.2

theorem invariant_weights_exclude_statistical_asymmetry
    (context : WeightedReversalContext Observation Weight)
    (invariant : context.WeightInvariantOnSupport) (observation : Observation) :
    ¬context.StatisticalAsymmetryAt observation := by
  intro asymmetry
  exact asymmetry.2 (invariant observation asymmetry.1.1)

end WeightedReversalContext

end PhysicsLogic.Paradigm.FluctuationsAndArrow
