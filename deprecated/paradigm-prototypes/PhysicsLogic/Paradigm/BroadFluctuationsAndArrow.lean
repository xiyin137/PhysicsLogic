/-!
# Deprecated Broad Fluctuation and Arrow Contexts

This executable archive preserves the former boundary-arrow extension and the
five-field nonequilibrium-work union. The active module retains only the exact
contracts independently exercised by primary-paper clients.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.FluctuationsAndArrow

universe uTrajectory uProduction uProcess uEnsemble uBoundary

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

structure FluctuationContext
    (Trajectory : Type uTrajectory) (Production : Type uProduction)
    (Process : Type uProcess) (Ensemble : Type uEnsemble)
    (Boundary : Type uBoundary) extends
      ProductionFluctuationContext Trajectory Production Process Ensemble where
  lawTimeReversalInvariant : Process → Prop
  initialBoundary : Process → Boundary
  finalBoundary : Process → Boundary
  boundaryAsymmetric : Boundary → Boundary → Prop
  macroscopicArrow : Process → Prop

variable
  {Trajectory : Type uTrajectory} {Production : Type uProduction}
  {Process : Type uProcess} {Ensemble : Type uEnsemble}
  {Boundary : Type uBoundary}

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

/-- Applying the represented trajectory reversal twice returns the trajectory. -/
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

/--
The sign predicates used by a production-fluctuation model are physically
disjoint. This bridge is required before a negative-production trajectory can
refute a pathwise nonnegative-production law.
-/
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

def FluctuationContext.ForwardReverseProductionPairing
    (context :
      FluctuationContext Trajectory Production Process Ensemble Boundary)
    (process : Process) : Prop :=
  context.toProductionFluctuationContext.ForwardReverseProductionPairing process

def FluctuationContext.ReversalInvolutive
    (context :
      FluctuationContext Trajectory Production Process Ensemble Boundary) :
    Prop :=
  context.toProductionFluctuationContext.ReversalInvolutive

def FluctuationContext.EnsembleSecondLaw
    (context :
      FluctuationContext Trajectory Production Process Ensemble Boundary)
    (process : Process) : Prop :=
  context.toProductionFluctuationContext.EnsembleSecondLaw process

def FluctuationContext.PathwiseSecondLaw
    (context :
      FluctuationContext Trajectory Production Process Ensemble Boundary)
    (process : Process) : Prop :=
  context.toProductionFluctuationContext.PathwiseSecondLaw process

def FluctuationContext.ContainsNegativeFluctuation
    (context :
      FluctuationContext Trajectory Production Process Ensemble Boundary)
    (process : Process) : Prop :=
  context.toProductionFluctuationContext.ContainsNegativeFluctuation process

/-- The production-sign bridge inherited by the arrow-of-time extension. -/
def FluctuationContext.ProductionSignsSeparated
    (context :
      FluctuationContext Trajectory Production Process Ensemble Boundary) :
    Prop :=
  context.toProductionFluctuationContext.ProductionSignsSeparated

def FluctuationContext.BoundaryAsymmetryGeneratesArrow
    (context :
      FluctuationContext Trajectory Production Process Ensemble Boundary) :
    Prop :=
  ∀ process,
    context.lawTimeReversalInvariant process →
      context.boundaryAsymmetric
          (context.initialBoundary process) (context.finalBoundary process) →
        context.macroscopicArrow process

def FluctuationContext.LawAloneSelectsArrow
    (context :
      FluctuationContext Trajectory Production Process Ensemble Boundary) :
    Prop :=
  ∀ process,
    context.lawTimeReversalInvariant process →
      context.macroscopicArrow process

theorem forward_trajectory_has_admissible_reverse_partner
    (context :
      FluctuationContext Trajectory Production Process Ensemble Boundary)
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
      FluctuationContext Trajectory Production Process Ensemble Boundary)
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
      FluctuationContext Trajectory Production Process Ensemble Boundary)
    (process : Process)
    (separated : context.ProductionSignsSeparated)
    (ensembleLaw : context.EnsembleSecondLaw process)
    (fluctuation : context.ContainsNegativeFluctuation process) :
    context.EnsembleSecondLaw process ∧
      context.ContainsNegativeFluctuation process ∧
        ¬context.PathwiseSecondLaw process :=
  ⟨ensembleLaw, fluctuation,
    negative_fluctuation_refutes_pathwise_second_law
      context process separated fluctuation⟩

theorem time_symmetric_law_and_asymmetric_boundary_yield_arrow_through_bridge
    (context :
      FluctuationContext Trajectory Production Process Ensemble Boundary)
    (process : Process)
    (law : context.lawTimeReversalInvariant process)
    (boundary :
      context.boundaryAsymmetric
        (context.initialBoundary process) (context.finalBoundary process))
    (bridge : context.BoundaryAsymmetryGeneratesArrow) :
    context.macroscopicArrow process :=
  bridge process law boundary

universe uWorkProcess

structure NonequilibriumWorkContext (WorkProcess : Type uWorkProcess) where
  exactExponentialIdentity : WorkProcess → Prop
  averageWorkBound : WorkProcess → Prop
  everyTrajectorySatisfiesBound : WorkProcess → Prop
  finiteSamplingReliable : WorkProcess → Prop
  weakCouplingRegime : WorkProcess → Prop

variable {WorkProcess : Type uWorkProcess}

def NonequilibriumWorkContext.ConvexityTransfersIdentityToAverageBound
    (context : NonequilibriumWorkContext WorkProcess) : Prop :=
  ∀ process,
    context.exactExponentialIdentity process →
      context.averageWorkBound process

def NonequilibriumWorkContext.IdentityValidInDeclaredRegime
    (context : NonequilibriumWorkContext WorkProcess) : Prop :=
  ∀ process,
    context.weakCouplingRegime process →
      context.exactExponentialIdentity process

theorem exact_ensemble_identity_yields_average_bound_through_convexity
    (context : NonequilibriumWorkContext WorkProcess)
    (process : WorkProcess)
    (identity : context.exactExponentialIdentity process)
    (convexity : context.ConvexityTransfersIdentityToAverageBound) :
    context.averageWorkBound process :=
  convexity process identity

namespace Countermodels

inductive TestTrajectory where
  | positive
  | negative
deriving DecidableEq

inductive TestProduction where
  | positive
  | negative
deriving DecidableEq

inductive TestBoundary where
  | lowEntropy
  | highEntropy
deriving DecidableEq

def fluctuationModel :
    FluctuationContext
      TestTrajectory TestProduction Unit Unit TestBoundary where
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
  lawTimeReversalInvariant := fun _ => True
  initialBoundary := fun _ => .lowEntropy
  finalBoundary := fun _ => .highEntropy
  boundaryAsymmetric := fun initial final => initial ≠ final
  macroscopicArrow := fun _ => False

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

/-- A directed partner assignment need not be an involutive time reversal. -/
def directedPairingModel :
    FluctuationContext
      TestTrajectory TestProduction Unit Unit TestBoundary where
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
  lawTimeReversalInvariant := fun _ => False
  initialBoundary := fun _ => .lowEntropy
  finalBoundary := fun _ => .highEntropy
  boundaryAsymmetric := fun initial final => initial ≠ final
  macroscopicArrow := fun _ => False

theorem directed_model_has_forward_reverse_production_pairing :
    directedPairingModel.ForwardReverseProductionPairing () := by
  intro trajectory admissible
  cases trajectory <;> simp_all [directedPairingModel]

theorem forward_reverse_production_pairing_does_not_imply_involution_or_law_symmetry :
    directedPairingModel.ForwardReverseProductionPairing () ∧
      ¬directedPairingModel.ReversalInvolutive ∧
        ¬directedPairingModel.lawTimeReversalInvariant () := by
  refine
    ⟨directed_model_has_forward_reverse_production_pairing, ?_, by
      simp [directedPairingModel]⟩
  intro involutive
  have impossible := involutive .positive
  cases impossible

theorem time_symmetric_law_does_not_select_an_arrow_by_itself :
    fluctuationModel.lawTimeReversalInvariant () ∧
      ¬fluctuationModel.LawAloneSelectsArrow := by
  constructor
  · trivial
  · intro selects
    exact selects () trivial

def boundarySelectedArrowModel :
    FluctuationContext
      TestTrajectory TestProduction Unit Unit TestBoundary :=
  { fluctuationModel with
    macroscopicArrow := fun _ => True }

theorem boundary_asymmetry_can_select_arrow_with_explicit_bridge :
    boundarySelectedArrowModel.BoundaryAsymmetryGeneratesArrow ∧
      boundarySelectedArrowModel.macroscopicArrow () := by
  constructor
  · intro process law boundary
    trivial
  · trivial

def workModel : NonequilibriumWorkContext Unit where
  exactExponentialIdentity := fun _ => True
  averageWorkBound := fun _ => True
  everyTrajectorySatisfiesBound := fun _ => False
  finiteSamplingReliable := fun _ => False
  weakCouplingRegime := fun _ => True

theorem work_identity_transfers_to_average_bound :
    workModel.ConvexityTransfersIdentityToAverageBound := by
  intro process identity
  trivial

theorem exact_identity_and_average_bound_do_not_imply_pathwise_or_practical_bound :
    workModel.exactExponentialIdentity () ∧
      workModel.averageWorkBound () ∧
      ¬workModel.everyTrajectorySatisfiesBound () ∧
      ¬workModel.finiteSamplingReliable () :=
  ⟨trivial, trivial, id, id⟩

end Countermodels

end PhysicsLogic.Paradigm.FluctuationsAndArrow
