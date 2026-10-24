import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.RenormalizationGroup
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# One-Parameter Localization Scaling

Abrahams-Anderson-Licciardello-Ramakrishnan 1979 and MacKinnon-Kramer 1981
independently use the same narrow logical structure:

* select a finite-scale disordered system and one dimensionless flow variable;
* establish single-variable scale closure, either as a block-composition
  hypothesis or through finite-size numerical collapse and reconstruction;
* define or reconstruct a flow function from that closure;
* retain continuity and monotonicity at the paper's actual epistemic level;
* supply localized and diffusive asymptotics;
* require the selected two- and three-dimensional sectors to be distinct;
* obtain negative two-dimensional flow and a qualified localized branch; and
* obtain a three-dimensional unstable separator.

The 1979 block-composition argument and the 1981 finite-size numerical
reconstruction remain epistemically distinct through their paper-local
calculations and scope predicates. The shared model selects the actual scale,
scaling variable, flow function, dimensions, separator, and regime rather
than adding a nominal route tag that duplicates those semantics.

The logarithmic trajectory component gives the beta relation its actual
derivative meaning. Its large-scale deduction requires continuation on every
future scale and a negative monotone beta function, not just a finite fit.
The paper clients supply the distinct Thouless and transmission calibrations.
No microscopic one-parameter scaling or infinite-volume localization theorem
is assumed or proved by this shared interface. The older RG projection remains
limited to two-sector flow topology rather than prediction matching.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.RenormalizationGroup

universe
  uSystem uScale uVariable uFlow uDimension uFixedPoint uRegime
  uTheory uWorld uDerivation

/-- A positive observable parameterized by logarithmic length, not physical time. -/
structure PositiveLogScaleTrajectory where
  logObservable : Real -> Real

namespace PositiveLogScaleTrajectory

noncomputable def observable (trajectory : PositiveLogScaleTrajectory) (logScale : Real) : Real :=
  Real.exp (trajectory.logObservable logScale)

def HasBetaAt (trajectory : PositiveLogScaleTrajectory) (beta : Real -> Real)
    (logScale : Real) : Prop :=
  HasDerivAt trajectory.logObservable (beta (trajectory.observable logScale)) logScale

def HasBetaOn (trajectory : PositiveLogScaleTrajectory) (beta : Real -> Real)
    (scales : Set Real) : Prop :=
  ∀ logScale ∈ scales, trajectory.HasBetaAt beta logScale

def NonvacuousBetaAt (trajectory : PositiveLogScaleTrajectory) (beta : Real -> Real)
    (logScale : Real) : Prop :=
  0 < trajectory.observable logScale /\ trajectory.HasBetaAt beta logScale

def PersistentPositiveResponse (trajectory : PositiveLogScaleTrajectory) : Prop :=
  ∃ lower : Real, 0 < lower /\ ∀ᶠ t in Filter.atTop, lower <= trajectory.observable t

theorem the_scale_observable_is_strictly_positive
    (trajectory : PositiveLogScaleTrajectory) (logScale : Real) :
    0 < trajectory.observable logScale := Real.exp_pos _

theorem an_actual_beta_derivative_is_nonvacuous
    (trajectory : PositiveLogScaleTrajectory) (beta : Real -> Real) (logScale : Real)
    (equation : trajectory.HasBetaAt beta logScale) :
    trajectory.NonvacuousBetaAt beta logScale :=
  ⟨trajectory.the_scale_observable_is_strictly_positive logScale, equation⟩

theorem the_beta_value_is_fixed_by_the_actual_derivative
    (trajectory : PositiveLogScaleTrajectory) (beta : Real -> Real) (logScale slope : Real)
    (equation : trajectory.HasBetaAt beta logScale)
    (derivative : HasDerivAt trajectory.logObservable slope logScale) :
    beta (trajectory.observable logScale) = slope := equation.unique derivative

theorem nonpositive_beta_on_a_continued_trajectory_makes_its_log_observable_antitone
    (trajectory : PositiveLogScaleTrajectory) (beta : Real -> Real) (start : Real)
    (continuation : trajectory.HasBetaOn beta (Set.Ici start))
    (nonpositive : forall t, start <= t -> beta (trajectory.observable t) <= 0) :
    AntitoneOn trajectory.logObservable (Set.Ici start) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici start)
  · intro t ht
    exact (continuation t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (continuation t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(continuation t (interior_subset ht)).deriv]
    exact nonpositive t (interior_subset ht)

/-- The bound concerns the actual trajectory and every scale in its stated domain. -/
theorem a_monotone_negative_beta_bounds_the_entire_future_log_trajectory
    (trajectory : PositiveLogScaleTrajectory) (beta : Real -> Real) (start : Real)
    (continuation : trajectory.HasBetaOn beta (Set.Ici start))
    (monotone : MonotoneOn beta (Set.Ioi 0))
    (negative : forall value, 0 < value -> beta value < 0)
    (t : Real) (future : start <= t) :
    trajectory.logObservable t <= trajectory.logObservable start +
      beta (trajectory.observable start) * (t - start) := by
  have antitone := trajectory.nonpositive_beta_on_a_continued_trajectory_makes_its_log_observable_antitone
    beta start continuation (fun s _ => (negative _ (Real.exp_pos _)).le)
  have derivativeBound : ∀ s ∈ interior (Set.Ici start),
      deriv trajectory.logObservable s <= beta (trajectory.observable start) := by
    intro s hs
    rw [(continuation s (interior_subset hs)).deriv]
    exact monotone (Real.exp_pos _) (Real.exp_pos _)
      (Real.exp_le_exp.mpr (antitone (le_refl start) (interior_subset hs) (interior_subset hs)))
  have estimate := (convex_Ici start).image_sub_le_mul_sub_of_deriv_le
    (fun s hs => (continuation s hs).continuousAt.continuousWithinAt)
    (fun s hs => (continuation s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    derivativeBound start (le_refl start) t future future
  linarith

theorem future_continuation_and_a_negative_monotone_beta_force_zero
    (trajectory : PositiveLogScaleTrajectory) (beta : Real -> Real) (start : Real)
    (continuation : trajectory.HasBetaOn beta (Set.Ici start))
    (monotone : MonotoneOn beta (Set.Ioi 0))
    (negative : forall value, 0 < value -> beta value < 0) :
    Filter.Tendsto trajectory.observable Filter.atTop (nhds 0) := by
  apply Real.tendsto_exp_atBot.comp
  apply Filter.tendsto_atBot.mpr
  intro bound
  have betaNegative := negative (trajectory.observable start) (Real.exp_pos _)
  filter_upwards [Filter.eventually_ge_atTop
    (max start ((bound - trajectory.logObservable start) /
      beta (trajectory.observable start) + start))] with t ht
  have future : start <= t := le_trans (le_max_left _ _) ht
  have ratio : (bound - trajectory.logObservable start) /
      beta (trajectory.observable start) <= t - start := by
    have := le_trans (le_max_right _ _) ht
    linarith
  have slopeBound := (div_le_iff_of_neg betaNegative).mp ratio
  have trajectoryBound := trajectory.a_monotone_negative_beta_bounds_the_entire_future_log_trajectory
    beta start continuation monotone negative t future
  nlinarith

theorem a_zero_limit_excludes_a_persistent_positive_response
    (trajectory : PositiveLogScaleTrajectory)
    (vanishes : Filter.Tendsto trajectory.observable Filter.atTop (nhds 0)) :
    ¬trajectory.PersistentPositiveResponse := by
  rintro ⟨lower, positive, bounded⟩
  have below : ∀ᶠ t in Filter.atTop, trajectory.observable t < lower :=
    vanishes.eventually (eventually_lt_nhds positive)
  obtain ⟨t, ht, lt⟩ := (bounded.and below).exists
  exact (not_lt_of_ge ht) lt

end PositiveLogScaleTrajectory

/--
Proof-free ordinary structure for explaining dimensional localization flow. It
retains the selected finite disordered system, but no directed flow, localized
branch, unstable separator, or paper-local derivation.
-/
structure LocalizationScalingConstraint
    (System : Type uSystem)
    (Scale : Type uScale)
    (ScalingVariable : Type uVariable)
    (FlowFunction : Type uFlow)
    (Dimension : Type uDimension)
    (FixedPoint : Type uFixedPoint)
    (Regime : Type uRegime) where
  system : System
  observationScale : Scale
  scalingVariable : ScalingVariable
  flowFunction : FlowFunction
  twoDimensions : Dimension
  threeDimensions : Dimension
  unstableSeparator : FixedPoint
  regime : Regime
  finiteScaleDisorderedSystemSelectedAt :
    System -> Scale -> Regime -> Prop

/--
Source-sensitive refinement of the ordinary finite-system constraint. It
retains one typed paper-local derivation without making provenance part of
ordinary physical explanation.
-/
structure LocalizationScalingSourceConstraint
    (System : Type uSystem)
    (Scale : Type uScale)
    (ScalingVariable : Type uVariable)
    (FlowFunction : Type uFlow)
    (Dimension : Type uDimension)
    (FixedPoint : Type uFixedPoint)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  scalingConstraint :
    LocalizationScalingConstraint
      System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The output-side dimensional-flow phenomenon, kept distinct from the finite
system and any paper-local provenance that explain it.
-/
structure DimensionalLocalizationFlowPhenomenon
    (System : Type uSystem)
    (Scale : Type uScale)
    (ScalingVariable : Type uVariable)
    (FlowFunction : Type uFlow)
    (Dimension : Type uDimension)
    (FixedPoint : Type uFixedPoint)
    (Regime : Type uRegime) where
  system : System
  observationScale : Scale
  scalingVariable : ScalingVariable
  flowFunction : FlowFunction
  twoDimensions : Dimension
  threeDimensions : Dimension
  unstableSeparator : FixedPoint
  regime : Regime
  flowFunctionSpecifiedFromScaleClosureAt :
    ScalingVariable -> FlowFunction -> Scale -> Regime -> Prop
  flowContinuousAt : FlowFunction -> Dimension -> Regime -> Prop
  flowMonotoneAt :
    FlowFunction -> ScalingVariable -> Dimension -> Regime -> Prop
  twoDimensionalNegativeFlowAt :
    FlowFunction -> ScalingVariable -> Dimension -> Regime -> Prop
  twoDimensionalLocalizedBranchAt :
    ScalingVariable -> Dimension -> Regime -> Prop
  threeDimensionalUnstableSeparatorAt :
    FlowFunction -> FixedPoint -> Dimension -> Regime -> Prop
  conclusionScopeRetainedAt : System -> Regime -> Prop
  microscopicOneParameterDerivationEstablishedAt :
    System -> Regime -> Prop
  unconditionalInfiniteVolumeLocalizationEstablishedAt :
    System -> Dimension -> Regime -> Prop
  exactCriticalDataEstablishedAt : FixedPoint -> Regime -> Prop

/--
Proof-free data selected from one one-parameter localization-scaling route.

Besides the eight selected physical indices, the model retains all fourteen
proposition-valued relation families used by the route. This includes the
three predicates that occur negatively in the scope assessment: changing what
counts as a microscopic derivation, an unconditional infinite-volume result,
or exact critical data changes the selected model.
-/
structure OneParameterLocalizationScalingModel
    (System : Type uSystem)
    (Scale : Type uScale)
    (ScalingVariable : Type uVariable)
    (FlowFunction : Type uFlow)
    (Dimension : Type uDimension)
    (FixedPoint : Type uFixedPoint)
    (Regime : Type uRegime) where
  system : System
  observationScale : Scale
  scalingVariable : ScalingVariable
  flowFunction : FlowFunction
  twoDimensions : Dimension
  threeDimensions : Dimension
  unstableSeparator : FixedPoint
  regime : Regime
  finiteScaleDisorderedSystemSelectedAt :
    System -> Scale -> Regime -> Prop
  singleVariableScaleClosureAt :
    ScalingVariable -> Scale -> Regime -> Prop
  flowFunctionSpecifiedFromScaleClosureAt :
    ScalingVariable -> FlowFunction -> Scale -> Regime -> Prop
  flowContinuousAt :
    FlowFunction -> Dimension -> Regime -> Prop
  flowMonotoneAt :
    FlowFunction -> ScalingVariable -> Dimension -> Regime -> Prop
  localizedAsymptoticAt :
    FlowFunction -> ScalingVariable -> Regime -> Prop
  diffusiveAsymptoticAt :
    FlowFunction -> ScalingVariable -> Dimension -> Regime -> Prop
  twoDimensionalNegativeFlowAt :
    FlowFunction -> ScalingVariable -> Dimension -> Regime -> Prop
  twoDimensionalLocalizedBranchAt :
    ScalingVariable -> Dimension -> Regime -> Prop
  threeDimensionalUnstableSeparatorAt :
    FlowFunction -> FixedPoint -> Dimension -> Regime -> Prop
  conclusionScopeRetainedAt : System -> Regime -> Prop
  microscopicOneParameterDerivationEstablishedAt :
    System -> Regime -> Prop
  unconditionalInfiniteVolumeLocalizationEstablishedAt :
    System -> Dimension -> Regime -> Prop
  exactCriticalDataEstablishedAt :
    FixedPoint -> Regime -> Prop

/-- A theory using the selected scaling model. -/
structure OneParameterLocalizationScalingTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (Scale : Type uScale)
    (ScalingVariable : Type uVariable)
    (FlowFunction : Type uFlow)
    (Dimension : Type uDimension)
    (FixedPoint : Type uFixedPoint)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    OneParameterLocalizationScalingModel
      System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime

/-- A represented physical system kept distinct from theory and model. -/
structure OneParameterLocalizationScalingWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (Scale : Type uScale)
    (ScalingVariable : Type uVariable)
    (FlowFunction : Type uFlow)
    (Dimension : Type uDimension)
    (FixedPoint : Type uFixedPoint)
    (Regime : Type uRegime) where
  world : World
  model :
    OneParameterLocalizationScalingModel
      System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime

/-- Claims retained by the repeated cross-paper inference. -/
inductive OneParameterLocalizationScalingClaim where
  | selectedOneParameterLocalizationScalingSemantics
  | finiteScaleDisorderedSetup
  | distinctDimensionalSectors
  | singleVariableScaleClosureCalculation
  | singleVariableScaleClosure
  | flowFunctionSpecificationCalculation
  | flowFunctionSpecified
  | flowRegularity
  | continuousFlow
  | monotoneFlow
  | asymptoticCalculation
  | localizedAsymptotic
  | diffusiveAsymptotic
  | twoDimensionalFlowCalculation
  | twoDimensionalNegativeFlow
  | twoDimensionalLocalizedBranch
  | threeDimensionalFlowCalculation
  | threeDimensionalUnstableSeparator
  | nonvacuousTwoSectorRGFlowTopology
  | scopeAssessment
  | qualifiedScope
  | routeApplicable
  | establishedOneParameterLocalizationScaling
  | nonvacuousOneParameterLocalizationScaling
deriving DecidableEq, Repr

/--
Paper-local meanings of the neutral model and its shared claims.
-/
structure OneParameterLocalizationScalingInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (Scale : Type uScale)
    (ScalingVariable : Type uVariable)
    (FlowFunction : Type uFlow)
    (Dimension : Type uDimension)
    (FixedPoint : Type uFixedPoint)
    (Regime : Type uRegime) where
  theoryUsesOneParameterLocalizationScalingModel :
    Theory ->
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime ->
      Prop
  oneParameterLocalizationScalingModelRepresentsWorld :
    OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime ->
      OneParameterLocalizationScalingClaim -> Prop
  physicalClaim :
    World ->
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime ->
      OneParameterLocalizationScalingClaim -> Prop

/-- Neutral semantics for the common route. -/
structure OneParameterLocalizationScalingContext
    (System : Type uSystem)
    (Scale : Type uScale)
    (ScalingVariable : Type uVariable)
    (FlowFunction : Type uFlow)
    (Dimension : Type uDimension)
    (FixedPoint : Type uFixedPoint)
    (Regime : Type uRegime) where
  selectedSystem : System
  selectedObservationScale : Scale
  selectedScalingVariable : ScalingVariable
  selectedFlowFunction : FlowFunction
  selectedTwoDimensions : Dimension
  selectedThreeDimensions : Dimension
  selectedUnstableSeparator : FixedPoint
  selectedRegime : Regime
  finiteScaleDisorderedSystemSelectedAt :
    System -> Scale -> Regime -> Prop
  singleVariableScaleClosureAt :
    ScalingVariable -> Scale -> Regime -> Prop
  flowFunctionSpecifiedFromScaleClosureAt :
    ScalingVariable -> FlowFunction -> Scale -> Regime -> Prop
  flowContinuousAt :
    FlowFunction -> Dimension -> Regime -> Prop
  flowMonotoneAt :
    FlowFunction -> ScalingVariable -> Dimension -> Regime -> Prop
  localizedAsymptoticAt :
    FlowFunction -> ScalingVariable -> Regime -> Prop
  diffusiveAsymptoticAt :
    FlowFunction -> ScalingVariable -> Dimension -> Regime -> Prop
  twoDimensionalNegativeFlowAt :
    FlowFunction -> ScalingVariable -> Dimension -> Regime -> Prop
  twoDimensionalLocalizedBranchAt :
    ScalingVariable -> Dimension -> Regime -> Prop
  threeDimensionalUnstableSeparatorAt :
    FlowFunction -> FixedPoint -> Dimension -> Regime -> Prop
  conclusionScopeRetainedAt : System -> Regime -> Prop
  microscopicOneParameterDerivationEstablishedAt :
    System -> Regime -> Prop
  unconditionalInfiniteVolumeLocalizationEstablishedAt :
    System -> Dimension -> Regime -> Prop
  exactCriticalDataEstablishedAt :
    FixedPoint -> Regime -> Prop

namespace OneParameterLocalizationScalingModel

variable
  {System : Type uSystem}
  {Scale : Type uScale}
  {ScalingVariable : Type uVariable}
  {FlowFunction : Type uFlow}
  {Dimension : Type uDimension}
  {FixedPoint : Type uFixedPoint}
  {Regime : Type uRegime}

def FiniteScaleSetup
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.finiteScaleDisorderedSystemSelectedAt
    model.system model.observationScale model.regime

/-- The nominal two- and three-dimensional sectors are different values. -/
def DistinctDimensionalSectors
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.twoDimensions ≠ model.threeDimensions

def SingleVariableScaleClosureCalculation
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.FiniteScaleSetup ->
    model.singleVariableScaleClosureAt
      model.scalingVariable model.observationScale model.regime

def FlowFunctionSpecificationCalculation
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.FiniteScaleSetup ->
    model.singleVariableScaleClosureAt
        model.scalingVariable model.observationScale model.regime ->
      model.flowFunctionSpecifiedFromScaleClosureAt
        model.scalingVariable model.flowFunction model.observationScale
          model.regime

def FlowRegularity
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.FiniteScaleSetup ->
    model.singleVariableScaleClosureAt
        model.scalingVariable model.observationScale model.regime ->
      model.flowFunctionSpecifiedFromScaleClosureAt
          model.scalingVariable model.flowFunction model.observationScale
            model.regime ->
        model.flowContinuousAt
            model.flowFunction model.twoDimensions model.regime ∧
          model.flowContinuousAt
              model.flowFunction model.threeDimensions model.regime ∧
            model.flowMonotoneAt
                model.flowFunction model.scalingVariable model.twoDimensions
                  model.regime ∧
              model.flowMonotoneAt
                model.flowFunction model.scalingVariable model.threeDimensions
                  model.regime

def AsymptoticCalculation
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.FiniteScaleSetup ->
    model.singleVariableScaleClosureAt
        model.scalingVariable model.observationScale model.regime ->
      model.flowFunctionSpecifiedFromScaleClosureAt
          model.scalingVariable model.flowFunction model.observationScale
            model.regime ->
        model.localizedAsymptoticAt
            model.flowFunction model.scalingVariable model.regime ∧
          model.diffusiveAsymptoticAt
            model.flowFunction model.scalingVariable model.threeDimensions
              model.regime

/--
The two-dimensional conclusion is a separate paper-local calculation. The
shared framework does not derive it from regularity by hidden mathematics.
-/
def TwoDimensionalFlowCalculation
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.FiniteScaleSetup ->
    model.singleVariableScaleClosureAt
        model.scalingVariable model.observationScale model.regime ->
      model.flowFunctionSpecifiedFromScaleClosureAt
          model.scalingVariable model.flowFunction model.observationScale
            model.regime ->
      model.flowContinuousAt
          model.flowFunction model.twoDimensions model.regime ->
        model.flowMonotoneAt
            model.flowFunction model.scalingVariable model.twoDimensions
              model.regime ->
          model.localizedAsymptoticAt
              model.flowFunction model.scalingVariable model.regime ->
            model.twoDimensionalNegativeFlowAt
                model.flowFunction model.scalingVariable model.twoDimensions
                  model.regime ∧
              model.twoDimensionalLocalizedBranchAt
                model.scalingVariable model.twoDimensions model.regime

/--
The three-dimensional separator calculation consumes the regularity and both
asymptotic premises for the three-dimensional flow explicitly.
-/
def ThreeDimensionalFlowCalculation
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.FiniteScaleSetup ->
    model.singleVariableScaleClosureAt
        model.scalingVariable model.observationScale model.regime ->
      model.flowFunctionSpecifiedFromScaleClosureAt
          model.scalingVariable model.flowFunction model.observationScale
            model.regime ->
        model.flowContinuousAt
            model.flowFunction model.threeDimensions model.regime ->
          model.flowMonotoneAt
              model.flowFunction model.scalingVariable model.threeDimensions
                model.regime ->
            model.localizedAsymptoticAt
                model.flowFunction model.scalingVariable model.regime ->
              model.diffusiveAsymptoticAt
                  model.flowFunction model.scalingVariable model.threeDimensions
                    model.regime ->
                model.threeDimensionalUnstableSeparatorAt
                  model.flowFunction model.unstableSeparator
                    model.threeDimensions model.regime

def ScopeAssessment
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.conclusionScopeRetainedAt
      model.system model.regime ∧
    ¬ model.microscopicOneParameterDerivationEstablishedAt
        model.system model.regime ∧
      ¬ model.unconditionalInfiniteVolumeLocalizationEstablishedAt
          model.system model.twoDimensions model.regime ∧
        ¬ model.exactCriticalDataEstablishedAt
          model.unstableSeparator model.regime

def TechnicalRouteApplicable
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.FiniteScaleSetup ∧
    model.DistinctDimensionalSectors ∧
      model.SingleVariableScaleClosureCalculation ∧
        model.FlowFunctionSpecificationCalculation ∧
          model.FlowRegularity ∧
            model.AsymptoticCalculation ∧
              model.TwoDimensionalFlowCalculation ∧
                model.ThreeDimensionalFlowCalculation ∧
                  model.ScopeAssessment

/--
Direct physical outputs of one completed localization-scaling inference. The
single-variable closure and selected flow are retained alongside regularity,
asymptotics, dimensional flow topology, and the complete qualified scope. No
implication-valued calculation contract is stored in this result.
-/
def OneParameterLocalizationScalingResult
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.DistinctDimensionalSectors ∧
    model.singleVariableScaleClosureAt
        model.scalingVariable model.observationScale model.regime ∧
    model.flowFunctionSpecifiedFromScaleClosureAt
        model.scalingVariable model.flowFunction model.observationScale
          model.regime ∧
      model.flowContinuousAt
          model.flowFunction model.twoDimensions model.regime ∧
        model.flowContinuousAt
            model.flowFunction model.threeDimensions model.regime ∧
          model.flowMonotoneAt
              model.flowFunction model.scalingVariable model.twoDimensions
                model.regime ∧
            model.flowMonotoneAt
                model.flowFunction model.scalingVariable model.threeDimensions
                  model.regime ∧
              model.localizedAsymptoticAt
                  model.flowFunction model.scalingVariable model.regime ∧
                model.diffusiveAsymptoticAt
                    model.flowFunction model.scalingVariable
                      model.threeDimensions model.regime ∧
                  model.twoDimensionalNegativeFlowAt
                      model.flowFunction model.scalingVariable
                        model.twoDimensions model.regime ∧
                    model.twoDimensionalLocalizedBranchAt
                        model.scalingVariable model.twoDimensions model.regime ∧
                      model.threeDimensionalUnstableSeparatorAt
                          model.flowFunction model.unstableSeparator
                            model.threeDimensions model.regime ∧
                        model.ScopeAssessment

/--
Direct physical content of one completed one-parameter localization-scaling
inference. It drops context equality while retaining the inhabited finite-scale
setup and the direct scaling result. The paper-local calculation contracts are
consumed rather than stored in this endpoint.
-/
def NonvacuousOneParameterLocalizationScalingAt
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.FiniteScaleSetup ∧
    model.OneParameterLocalizationScalingResult

/-- The shared scaling relations viewed as neutral RG flow-topology data. -/
def toTwoSectorFlowTopologyContext
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) :
    TwoSectorFlowTopologyContext
      Scale ScalingVariable FlowFunction Dimension FixedPoint Regime where
  flowSpecifiedAt := model.flowFunctionSpecifiedFromScaleClosureAt
  flowContinuousAt := model.flowContinuousAt
  flowMonotoneAt := model.flowMonotoneAt
  directedFlowAt := model.twoDimensionalNegativeFlowAt
  unstableSeparatorAt := model.threeDimensionalUnstableSeparatorAt

/--
A completed localization-scaling route realizes the narrow RG statement common
to the analytic and numerical papers. It does not assert scale-independent
predictions or an integrated infinitesimal flow.
-/
theorem nonvacuous_scaling_realizes_two_sector_rg_flow_topology
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    (established : model.NonvacuousOneParameterLocalizationScalingAt) :
    model.toTwoSectorFlowTopologyContext
      |>.NonvacuousTwoSectorFlowTopologyAt
        model.observationScale model.scalingVariable model.flowFunction
          model.twoDimensions model.threeDimensions model.unstableSeparator
            model.regime := by
  rcases established with
    ⟨_setup, distinct, _closure, specified, continuous2, continuous3,
      monotone2, monotone3, _localized, _diffusive, directed2,
      _localized2, separator3, _scope⟩
  exact
    TwoSectorFlowTopologyContext.distinct_regular_sectors_with_direction_and_separator_establish_topology
      model.toTwoSectorFlowTopologyContext model.observationScale
        model.scalingVariable model.flowFunction model.twoDimensions
          model.threeDimensions model.unstableSeparator model.regime distinct
            specified ⟨continuous2, monotone2⟩ ⟨continuous3, monotone3⟩
              directed2 separator3

end OneParameterLocalizationScalingModel

namespace OneParameterLocalizationScalingContext

variable
  {System : Type uSystem}
  {Scale : Type uScale}
  {ScalingVariable : Type uVariable}
  {FlowFunction : Type uFlow}
  {Dimension : Type uDimension}
  {FixedPoint : Type uFixedPoint}
  {Regime : Type uRegime}
  (context :
    OneParameterLocalizationScalingContext
      System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)

def modelAt
    (system : System)
    (observationScale : Scale)
    (scalingVariable : ScalingVariable)
    (flowFunction : FlowFunction)
    (twoDimensions threeDimensions : Dimension)
    (unstableSeparator : FixedPoint)
    (regime : Regime) :
    OneParameterLocalizationScalingModel
      System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime :=
  {
    system := system
    observationScale := observationScale
    scalingVariable := scalingVariable
    flowFunction := flowFunction
    twoDimensions := twoDimensions
    threeDimensions := threeDimensions
    unstableSeparator := unstableSeparator
    regime := regime
    finiteScaleDisorderedSystemSelectedAt :=
      context.finiteScaleDisorderedSystemSelectedAt
    singleVariableScaleClosureAt := context.singleVariableScaleClosureAt
    flowFunctionSpecifiedFromScaleClosureAt :=
      context.flowFunctionSpecifiedFromScaleClosureAt
    flowContinuousAt := context.flowContinuousAt
    flowMonotoneAt := context.flowMonotoneAt
    localizedAsymptoticAt := context.localizedAsymptoticAt
    diffusiveAsymptoticAt := context.diffusiveAsymptoticAt
    twoDimensionalNegativeFlowAt := context.twoDimensionalNegativeFlowAt
    twoDimensionalLocalizedBranchAt :=
      context.twoDimensionalLocalizedBranchAt
    threeDimensionalUnstableSeparatorAt :=
      context.threeDimensionalUnstableSeparatorAt
    conclusionScopeRetainedAt := context.conclusionScopeRetainedAt
    microscopicOneParameterDerivationEstablishedAt :=
      context.microscopicOneParameterDerivationEstablishedAt
    unconditionalInfiniteVolumeLocalizationEstablishedAt :=
      context.unconditionalInfiniteVolumeLocalizationEstablishedAt
    exactCriticalDataEstablishedAt := context.exactCriticalDataEstablishedAt
  }

/--
The unique localization-scaling model fixed by the context's eight selected
physical values and fourteen route-defining relation families.
-/
def selectedModel :
    OneParameterLocalizationScalingModel
      System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime :=
  context.modelAt context.selectedSystem context.selectedObservationScale
    context.selectedScalingVariable context.selectedFlowFunction
      context.selectedTwoDimensions context.selectedThreeDimensions
        context.selectedUnstableSeparator context.selectedRegime

/-- The exact ordinary constraint selected by one localization model. -/
def selectedLocalizationScalingConstraint
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime) :
    LocalizationScalingConstraint
      System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime where
  system := model.system
  observationScale := model.observationScale
  scalingVariable := model.scalingVariable
  flowFunction := model.flowFunction
  twoDimensions := model.twoDimensions
  threeDimensions := model.threeDimensions
  unstableSeparator := model.unstableSeparator
  regime := model.regime
  finiteScaleDisorderedSystemSelectedAt :=
    model.finiteScaleDisorderedSystemSelectedAt

/-- The exact source-sensitive constraint selected by one localization model. -/
def selectedLocalizationScalingSourceConstraint
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    LocalizationScalingSourceConstraint
      System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime
        Derivation where
  scalingConstraint := selectedLocalizationScalingConstraint model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact output-side dimensional-flow phenomenon selected by one model. -/
def selectedDimensionalLocalizationFlowPhenomenon
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime) :
    DimensionalLocalizationFlowPhenomenon
      System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime where
  system := model.system
  observationScale := model.observationScale
  scalingVariable := model.scalingVariable
  flowFunction := model.flowFunction
  twoDimensions := model.twoDimensions
  threeDimensions := model.threeDimensions
  unstableSeparator := model.unstableSeparator
  regime := model.regime
  flowFunctionSpecifiedFromScaleClosureAt :=
    model.flowFunctionSpecifiedFromScaleClosureAt
  flowContinuousAt := model.flowContinuousAt
  flowMonotoneAt := model.flowMonotoneAt
  twoDimensionalNegativeFlowAt := model.twoDimensionalNegativeFlowAt
  twoDimensionalLocalizedBranchAt :=
    model.twoDimensionalLocalizedBranchAt
  threeDimensionalUnstableSeparatorAt :=
    model.threeDimensionalUnstableSeparatorAt
  conclusionScopeRetainedAt := model.conclusionScopeRetainedAt
  microscopicOneParameterDerivationEstablishedAt :=
    model.microscopicOneParameterDerivationEstablishedAt
  unconditionalInfiniteVolumeLocalizationEstablishedAt :=
    model.unconditionalInfiniteVolumeLocalizationEstablishedAt
  exactCriticalDataEstablishedAt := model.exactCriticalDataEstablishedAt

/--
Exact selected semantics is equality with the context-owned model, not a model
reconstructed from the candidate's own eight indices.
-/
def SelectedOneParameterLocalizationScalingSemanticsAt
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model = context.selectedModel

def FiniteScaleSetupAt
    (context :
      OneParameterLocalizationScalingContext
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  context.SelectedOneParameterLocalizationScalingSemanticsAt model ∧
    model.FiniteScaleSetup

def SingleVariableScaleClosureCalculationAt
    (_context :
      OneParameterLocalizationScalingContext
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.SingleVariableScaleClosureCalculation

def FlowFunctionSpecificationCalculationAt
    (_context :
      OneParameterLocalizationScalingContext
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.FlowFunctionSpecificationCalculation

def FlowRegularityAt
    (_context :
      OneParameterLocalizationScalingContext
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.FlowRegularity

def AsymptoticCalculationAt
    (_context :
      OneParameterLocalizationScalingContext
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.AsymptoticCalculation

def TwoDimensionalFlowCalculationAt
    (_context :
      OneParameterLocalizationScalingContext
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.TwoDimensionalFlowCalculation

def ThreeDimensionalFlowCalculationAt
    (_context :
      OneParameterLocalizationScalingContext
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.ThreeDimensionalFlowCalculation

def ScopeAssessmentAt
    (_context :
      OneParameterLocalizationScalingContext
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  model.ScopeAssessment

def RouteApplicableAt
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  context.SelectedOneParameterLocalizationScalingSemanticsAt model ∧
    model.TechnicalRouteApplicable

/--
Direct occurrence of the selected regular two-sector topology, the actual
two-dimensional localized branch, and the qualified paper scope.
-/
def SelectedDimensionalLocalizationFlowPhenomenonAt
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  (model.toTwoSectorFlowTopologyContext
    |>.NonvacuousTwoSectorFlowTopologyAt
      model.observationScale model.scalingVariable model.flowFunction
        model.twoDimensions model.threeDimensions model.unstableSeparator
          model.regime) /\
    model.twoDimensionalLocalizedBranchAt
        model.scalingVariable model.twoDimensions model.regime /\
      model.ScopeAssessment

/-!
The complete qualified scaling route is the ordinary explanatory constraint.
The selected dimensional-flow outputs are not explanatory premises, and paper
provenance is retained only by the source-sensitive refinement below. Neither
an established shared endpoint nor an unconditional infinite-volume claim is
an explanatory premise.
-/
def toStructuralExplanationContext
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) :
    StructuralExplanationContext
      (OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
      (LocalizationScalingConstraint
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
      (DimensionalLocalizationFlowPhenomenon
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint = selectedLocalizationScalingConstraint model /\
        regime = model.regime /\
          context.RouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model /\
      phenomenon = selectedDimensionalLocalizationFlowPhenomenon model /\
        regime = model.regime /\
          SelectedDimensionalLocalizationFlowPhenomenonAt candidate

/-- Ordinary route explanation of the qualified dimensional-flow phenomenon. -/
def DirectStructuralDimensionalLocalizationFlowExplanationAt
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      (selectedDimensionalLocalizationFlowPhenomenon model) model.regime

def toSourceSensitiveStructuralExplanationContext
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
      (LocalizationScalingSourceConstraint
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime
          Derivation)
      (DimensionalLocalizationFlowPhenomenon
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint =
          selectedLocalizationScalingSourceConstraint model
            sourceDerivation derivationObtains /\
        regime = model.regime /\
          derivationObtains sourceDerivation /\
            (context.toStructuralExplanationContext model).satisfies
              candidate (selectedLocalizationScalingConstraint model) regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive explanation of the qualified dimensional-flow phenomenon. -/
def DirectSourceStructuralDimensionalLocalizationFlowExplanationAt
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      (selectedDimensionalLocalizationFlowPhenomenon model) model.regime

def EstablishedOneParameterLocalizationScalingAt
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  context.SelectedOneParameterLocalizationScalingSemanticsAt model ∧
    model.NonvacuousOneParameterLocalizationScalingAt

theorem
    established_one_parameter_localization_scaling_iff_selected_semantics_and_nonvacuous
    {model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime} :
    context.EstablishedOneParameterLocalizationScalingAt model ↔
      context.SelectedOneParameterLocalizationScalingSemanticsAt model ∧
        model.NonvacuousOneParameterLocalizationScalingAt := by
  rfl

theorem applicable_route_establishes_one_parameter_localization_scaling
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    (applicable : context.RouteApplicableAt model) :
    context.EstablishedOneParameterLocalizationScalingAt model := by
  rcases applicable with
    ⟨selected, setup, distinct, closureCalculation, flowFunctionCalculation,
      regularity, asymptotics, twoDimensionalCalculation,
      threeDimensionalCalculation, scope⟩
  have closure := closureCalculation setup
  have flowFunction := flowFunctionCalculation setup closure
  rcases regularity setup closure flowFunction with
    ⟨continuous2, continuous3, monotone2, monotone3⟩
  rcases asymptotics setup closure flowFunction with ⟨localized, diffusive⟩
  rcases
      twoDimensionalCalculation setup closure flowFunction continuous2
        monotone2 localized with
    ⟨negative2, localized2⟩
  have separator3 :=
    threeDimensionalCalculation setup closure flowFunction continuous3
      monotone3 localized diffusive
  exact
    ⟨selected, setup, distinct, closure, flowFunction, continuous2, continuous3,
      monotone2, monotone3, localized, diffusive, negative2, localized2,
      separator3, scope⟩

/--
The complete qualified route directly exhibits the dimensional-flow
phenomenon without passing through the established output-led endpoint.
-/
theorem applicable_route_exhibits_dimensional_localization_flow_phenomenon
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
    (applicable : context.RouteApplicableAt model) :
    SelectedDimensionalLocalizationFlowPhenomenonAt model := by
  rcases applicable with
    ⟨_selected, setup, distinct, closureCalculation,
      flowFunctionCalculation, regularity, asymptotics,
      twoDimensionalCalculation, threeDimensionalCalculation, scope⟩
  have closure := closureCalculation setup
  have flowFunction := flowFunctionCalculation setup closure
  rcases regularity setup closure flowFunction with
    ⟨continuous2, continuous3, monotone2, monotone3⟩
  rcases asymptotics setup closure flowFunction with ⟨localized, diffusive⟩
  rcases
      twoDimensionalCalculation setup closure flowFunction continuous2
        monotone2 localized with
    ⟨negative2, localized2⟩
  have separator3 :=
    threeDimensionalCalculation setup closure flowFunction continuous3
      monotone3 localized diffusive
  have topology :
      model.toTwoSectorFlowTopologyContext
        |>.NonvacuousTwoSectorFlowTopologyAt
          model.observationScale model.scalingVariable model.flowFunction
            model.twoDimensions model.threeDimensions model.unstableSeparator
              model.regime :=
    TwoSectorFlowTopologyContext.distinct_regular_sectors_with_direction_and_separator_establish_topology
      model.toTwoSectorFlowTopologyContext model.observationScale
          model.scalingVariable model.flowFunction model.twoDimensions
            model.threeDimensions model.unstableSeparator model.regime distinct
              flowFunction ⟨continuous2, monotone2⟩
                ⟨continuous3, monotone3⟩ negative2 separator3
  exact ⟨topology, localized2, scope⟩

/--
The applicable scaling route yields ordinary structural explanation without
consuming an established shared result.
-/
theorem
    applicable_route_realizes_structural_dimensional_localization_flow
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
    (applicable : context.RouteApplicableAt model) :
    context.DirectStructuralDimensionalLocalizationFlowExplanationAt model := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model (selectedLocalizationScalingConstraint model)
      (selectedDimensionalLocalizationFlowPhenomenon model) model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_dimensional_localization_flow_phenomenon
            model candidateRoute⟩

/--
An independently realized source derivation and applicable scaling route yield
source-sensitive explanation without consuming an established shared result.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_dimensional_localization_flow
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.RouteApplicableAt model) :
    context.DirectSourceStructuralDimensionalLocalizationFlowExplanationAt
      model sourceDerivation derivationObtains := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toSourceSensitiveStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model
      (selectedLocalizationScalingSourceConstraint model
        sourceDerivation derivationObtains)
      (selectedDimensionalLocalizationFlowPhenomenon model) model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _sourceConstraint, _sourceRegime,
        _sourceRealized, _sameCandidate, _ordinaryConstraint,
          _ordinaryRegime, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_dimensional_localization_flow_phenomenon
            model candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_dimensional_localization_flow_explanation_exposes_derivation
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralDimensionalLocalizationFlowExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem
    source_structural_dimensional_localization_flow_explanation_entails_ordinary_explanation
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralDimensionalLocalizationFlowExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralDimensionalLocalizationFlowExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model (selectedLocalizationScalingConstraint model)
      (selectedDimensionalLocalizationFlowPhenomenon model) model.regime
  · exact ordinarySatisfies
  · intro candidate candidateSatisfies
    rcases candidateSatisfies with
      ⟨selectedCandidate, _constraint, _regime, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_dimensional_localization_flow_phenomenon
            model candidateRoute⟩

/-- Structural explanation entails the selected dimensional-flow phenomenon. -/
theorem structural_explanation_entails_dimensional_localization_flow_phenomenon
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint Regime)
    (explanation :
      context.DirectStructuralDimensionalLocalizationFlowExplanationAt model) :
    SelectedDimensionalLocalizationFlowPhenomenonAt model := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model (selectedDimensionalLocalizationFlowPhenomenon model)
        model.regime explanation
  exact obtains.2.2.2

/--
After the implication-valued calculations are consumed, an established route
exposes the complete direct model-native scaling endpoint.
-/
theorem
    established_scaling_exhibits_nonvacuous_one_parameter_localization_scaling
    {model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime}
    (established :
      context.EstablishedOneParameterLocalizationScalingAt model) :
    model.NonvacuousOneParameterLocalizationScalingAt :=
  established.2

theorem established_scaling_exposes_selected_localization_semantics
    {model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime}
    (established :
      context.EstablishedOneParameterLocalizationScalingAt model) :
    context.SelectedOneParameterLocalizationScalingSemanticsAt model :=
  established.1

theorem established_scaling_exposes_complete_route
    {model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime}
    (established :
      context.EstablishedOneParameterLocalizationScalingAt model) :
    context.RouteApplicableAt model := by
  rcases established with
    ⟨selected, setup, distinct, closure, flowFunction, continuous2, continuous3,
      monotone2, monotone3, localized, diffusive, negative2, localized2,
      separator3, scope⟩
  exact
    ⟨selected, setup, distinct, (fun _setup => closure),
      (fun _setup _closure => flowFunction),
      (fun _setup _closure _flowFunction =>
        ⟨continuous2, continuous3, monotone2, monotone3⟩),
      (fun _setup _closure _flowFunction => ⟨localized, diffusive⟩),
      (fun _setup _closure _flowFunction _continuous _monotone _localized =>
        ⟨negative2, localized2⟩),
      (fun _setup _closure _flowFunction _continuous _monotone _localized
          _diffusive => separator3),
      scope⟩

theorem established_scaling_exposes_finite_scale_setup
    {model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime}
    (established :
      context.EstablishedOneParameterLocalizationScalingAt model) :
    context.FiniteScaleSetupAt model :=
  ⟨established.1, established.2.1⟩

theorem established_scaling_exposes_direct_localization_scaling_result
    {model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime}
    (established :
      context.EstablishedOneParameterLocalizationScalingAt model) :
    model.OneParameterLocalizationScalingResult :=
  established.2.2

theorem established_scaling_realizes_two_sector_rg_flow_topology
    {model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime}
    (established :
      context.EstablishedOneParameterLocalizationScalingAt model) :
    model.toTwoSectorFlowTopologyContext
      |>.NonvacuousTwoSectorFlowTopologyAt
        model.observationScale model.scalingVariable model.flowFunction
          model.twoDimensions model.threeDimensions model.unstableSeparator
            model.regime :=
  model.nonvacuous_scaling_realizes_two_sector_rg_flow_topology established.2

def claimHoldsAt
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) :
    OneParameterLocalizationScalingClaim -> Prop
  | .selectedOneParameterLocalizationScalingSemantics =>
      context.SelectedOneParameterLocalizationScalingSemanticsAt model
  | .finiteScaleDisorderedSetup => context.FiniteScaleSetupAt model
  | .distinctDimensionalSectors => model.DistinctDimensionalSectors
  | .singleVariableScaleClosureCalculation =>
      context.SingleVariableScaleClosureCalculationAt model
  | .singleVariableScaleClosure =>
      model.singleVariableScaleClosureAt
        model.scalingVariable model.observationScale model.regime
  | .flowFunctionSpecificationCalculation =>
      context.FlowFunctionSpecificationCalculationAt model
  | .flowFunctionSpecified =>
      model.flowFunctionSpecifiedFromScaleClosureAt
        model.scalingVariable model.flowFunction model.observationScale
          model.regime
  | .flowRegularity =>
      context.FlowRegularityAt model
  | .continuousFlow =>
      model.flowContinuousAt
          model.flowFunction model.twoDimensions model.regime ∧
        model.flowContinuousAt
          model.flowFunction model.threeDimensions model.regime
  | .monotoneFlow =>
      model.flowMonotoneAt
          model.flowFunction model.scalingVariable model.twoDimensions
            model.regime ∧
        model.flowMonotoneAt
          model.flowFunction model.scalingVariable model.threeDimensions
            model.regime
  | .asymptoticCalculation =>
      context.AsymptoticCalculationAt model
  | .localizedAsymptotic =>
      model.localizedAsymptoticAt
        model.flowFunction model.scalingVariable model.regime
  | .diffusiveAsymptotic =>
      model.diffusiveAsymptoticAt
        model.flowFunction model.scalingVariable model.threeDimensions
          model.regime
  | .twoDimensionalFlowCalculation =>
      context.TwoDimensionalFlowCalculationAt model
  | .twoDimensionalNegativeFlow =>
      model.twoDimensionalNegativeFlowAt
        model.flowFunction model.scalingVariable model.twoDimensions
          model.regime
  | .twoDimensionalLocalizedBranch =>
      model.twoDimensionalLocalizedBranchAt
        model.scalingVariable model.twoDimensions model.regime
  | .threeDimensionalFlowCalculation =>
      context.ThreeDimensionalFlowCalculationAt model
  | .threeDimensionalUnstableSeparator =>
      model.threeDimensionalUnstableSeparatorAt
        model.flowFunction model.unstableSeparator model.threeDimensions
          model.regime
  | .nonvacuousTwoSectorRGFlowTopology =>
      model.toTwoSectorFlowTopologyContext
        |>.NonvacuousTwoSectorFlowTopologyAt
          model.observationScale model.scalingVariable model.flowFunction
            model.twoDimensions model.threeDimensions model.unstableSeparator
              model.regime
  | .scopeAssessment =>
      context.ScopeAssessmentAt model
  | .qualifiedScope =>
      model.conclusionScopeRetainedAt model.system model.regime
  | .routeApplicable =>
      context.RouteApplicableAt model
  | .establishedOneParameterLocalizationScaling =>
      context.EstablishedOneParameterLocalizationScalingAt model
  | .nonvacuousOneParameterLocalizationScaling =>
      model.NonvacuousOneParameterLocalizationScalingAt

theorem established_scaling_realizes_every_shared_claim
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    (established :
      context.EstablishedOneParameterLocalizationScalingAt model) :
    ∀ claim, context.claimHoldsAt model claim := by
  rcases established with
    ⟨selected, setup, distinct, closure, flowFunction, continuous2, continuous3,
      monotone2, monotone3, localized, diffusive, negative2, localized2,
      separator3, scopeAssessment⟩
  have closureCalculation : context.SingleVariableScaleClosureCalculationAt model :=
    fun _setup => closure
  have flowFunctionCalculation :
      context.FlowFunctionSpecificationCalculationAt model :=
    fun _setup _closure => flowFunction
  have regularity : context.FlowRegularityAt model :=
    fun _setup _closure _flowFunction =>
      ⟨continuous2, continuous3, monotone2, monotone3⟩
  have asymptotics : context.AsymptoticCalculationAt model :=
    fun _setup _closure _flowFunction => ⟨localized, diffusive⟩
  have twoDimensionalCalculation :
      context.TwoDimensionalFlowCalculationAt model :=
    fun _setup _closure _flowFunction _continuous _monotone _localized =>
      ⟨negative2, localized2⟩
  have threeDimensionalCalculation :
      context.ThreeDimensionalFlowCalculationAt model :=
    fun _setup _closure _flowFunction _continuous _monotone _localized
        _diffusive => separator3
  have route : context.RouteApplicableAt model :=
    ⟨selected, setup, distinct, closureCalculation, flowFunctionCalculation,
      regularity, asymptotics, twoDimensionalCalculation,
      threeDimensionalCalculation, scopeAssessment⟩
  have rgTopology :=
    model.nonvacuous_scaling_realizes_two_sector_rg_flow_topology
      ⟨setup, distinct, closure, flowFunction, continuous2, continuous3,
        monotone2, monotone3, localized, diffusive, negative2, localized2,
        separator3, scopeAssessment⟩
  intro claim
  cases claim with
  | selectedOneParameterLocalizationScalingSemantics => exact selected
  | finiteScaleDisorderedSetup => exact ⟨selected, setup⟩
  | distinctDimensionalSectors => exact distinct
  | singleVariableScaleClosureCalculation => exact closureCalculation
  | singleVariableScaleClosure => exact closure
  | flowFunctionSpecificationCalculation => exact flowFunctionCalculation
  | flowFunctionSpecified => exact flowFunction
  | flowRegularity => exact regularity
  | continuousFlow => exact ⟨continuous2, continuous3⟩
  | monotoneFlow => exact ⟨monotone2, monotone3⟩
  | asymptoticCalculation => exact asymptotics
  | localizedAsymptotic => exact localized
  | diffusiveAsymptotic => exact diffusive
  | twoDimensionalFlowCalculation => exact twoDimensionalCalculation
  | twoDimensionalNegativeFlow => exact negative2
  | twoDimensionalLocalizedBranch => exact localized2
  | threeDimensionalFlowCalculation => exact threeDimensionalCalculation
  | threeDimensionalUnstableSeparator => exact separator3
  | nonvacuousTwoSectorRGFlowTopology => exact rgTopology
  | scopeAssessment => exact scopeAssessment
  | qualifiedScope => exact scopeAssessment.1
  | routeApplicable => exact route
  | establishedOneParameterLocalizationScaling =>
      exact
        ⟨selected, setup, distinct, closure, flowFunction, continuous2, continuous3,
          monotone2, monotone3, localized, diffusive, negative2, localized2,
          separator3, scopeAssessment⟩
  | nonvacuousOneParameterLocalizationScaling =>
      exact
        ⟨setup, distinct, closure, flowFunction, continuous2, continuous3, monotone2,
          monotone3, localized, diffusive, negative2, localized2, separator3,
          scopeAssessment⟩

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) :
    OneParameterLocalizationScalingTheory
      Theory System Scale ScalingVariable FlowFunction Dimension
        FixedPoint Regime :=
  ⟨theory, model⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) :
    OneParameterLocalizationScalingWorld
      World System Scale ScalingVariable FlowFunction Dimension
        FixedPoint Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      OneParameterLocalizationScalingInterpretation
        Theory World System Scale ScalingVariable FlowFunction Dimension
          FixedPoint Regime) :
    TheoryModelContext
      (OneParameterLocalizationScalingWorld
        World System Scale ScalingVariable FlowFunction Dimension
          FixedPoint Regime)
      (OneParameterLocalizationScalingTheory
        Theory System Scale ScalingVariable FlowFunction Dimension
          FixedPoint Regime)
      (OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
      OneParameterLocalizationScalingClaim
      Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedOneParameterLocalizationScalingSemanticsAt model ∧
        context.FiniteScaleSetupAt model ∧
          interpretation.theoryUsesOneParameterLocalizationScalingModel
            theory.theory model
  represents model world _ :=
    world.model = model ∧
      context.SelectedOneParameterLocalizationScalingSemanticsAt model ∧
        context.FiniteScaleSetupAt model ∧
          interpretation.oneParameterLocalizationScalingModelRepresentsWorld
            model world.world
  modelEntails model claim _ :=
    context.SelectedOneParameterLocalizationScalingSemanticsAt model ∧
      context.claimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesOneParameterLocalizationScalingModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.oneParameterLocalizationScalingModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      OneParameterLocalizationScalingInterpretation
        Theory World System Scale ScalingVariable FlowFunction Dimension
          FixedPoint Regime)
    (theory : Theory)
    (world : World)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  (context.toTheoryModelContext interpretation).ModelConclusionsTransferToTheory
      model (theoryAt theory model) () ∧
    (context.toTheoryModelContext interpretation).ModelConclusionsAreWorldSound
      model (worldAt world model) ()

def TheoryModelGroundedOneParameterLocalizationScalingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      OneParameterLocalizationScalingInterpretation
        Theory World System Scale ScalingVariable FlowFunction Dimension
          FixedPoint Regime)
    (theory : Theory)
    (world : World)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime) : Prop :=
  context.EstablishedOneParameterLocalizationScalingAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

/--
Ground the selected scaling model from paper-local model use, physical
representation, the inhabited finite-system setup, and explicit claim-transfer
bridges. No scale-closure, beta-flow, asymptotic, dimensional calculation, or
completed scaling result is needed to establish this semantic relation.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      OneParameterLocalizationScalingInterpretation
        Theory World System Scale ScalingVariable FlowFunction Dimension
          FixedPoint Regime)
    (theory : Theory)
    (world : World)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    (selected :
      context.SelectedOneParameterLocalizationScalingSemanticsAt model)
    (setup : context.FiniteScaleSetupAt model)
    (theoryUses :
      interpretation.theoryUsesOneParameterLocalizationScalingModel
        theory model)
    (represents :
      interpretation.oneParameterLocalizationScalingModelRepresentsWorld
        model world)
    (theoryTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem established_scaling_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      OneParameterLocalizationScalingInterpretation
        Theory World System Scale ScalingVariable FlowFunction Dimension
          FixedPoint Regime)
    (theory : Theory)
    (world : World)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    (established :
      context.EstablishedOneParameterLocalizationScalingAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedOneParameterLocalizationScalingAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_scaling_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      OneParameterLocalizationScalingInterpretation
        Theory World System Scale ScalingVariable FlowFunction Dimension
          FixedPoint Regime)
    (theory : Theory)
    (world : World)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    (grounded :
      context.TheoryModelGroundedOneParameterLocalizationScalingAt
        interpretation theory world model) :
    context.RouteApplicableAt model :=
  context.established_scaling_exposes_complete_route grounded.1

theorem grounded_scaling_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      OneParameterLocalizationScalingInterpretation
        Theory World System Scale ScalingVariable FlowFunction Dimension
          FixedPoint Regime)
    (theory : Theory)
    (world : World)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    (grounded :
      context.TheoryModelGroundedOneParameterLocalizationScalingAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_scaling_transfers_every_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      OneParameterLocalizationScalingInterpretation
        Theory World System Scale ScalingVariable FlowFunction Dimension
          FixedPoint Regime)
    (theory : Theory)
    (world : World)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    (grounded :
      context.TheoryModelGroundedOneParameterLocalizationScalingAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (theoryAt theory model) claim () ∧
      (context.toTheoryModelContext interpretation).trueIn
          (worldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () := by
    exact
      ⟨grounded.1.1,
        context.established_scaling_realizes_every_shared_claim
          model grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
          model (theoryAt theory model) claim () modelConclusion
            grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
          model (worldAt world model) claim () modelConclusion
            grounded.2.2⟩

namespace Countermodels

theorem collapsed_dimensional_sectors_exclude_nonvacuous_scaling
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    (collapsed : model.twoDimensions = model.threeDimensions) :
    ¬model.NonvacuousOneParameterLocalizationScalingAt := by
  intro established
  have distinct : model.DistinctDimensionalSectors := established.2.1
  exact distinct collapsed

theorem single_variable_scale_closure_does_not_force_continuity
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    (closure :
      context.singleVariableScaleClosureAt
        model.scalingVariable model.observationScale model.regime)
    (notContinuous :
      ¬context.flowContinuousAt
        model.flowFunction model.twoDimensions model.regime) :
    ¬(context.singleVariableScaleClosureAt
          model.scalingVariable model.observationScale model.regime ->
        context.flowContinuousAt
          model.flowFunction model.twoDimensions model.regime) := by
  intro implication
  exact notContinuous (implication closure)

theorem flow_continuity_does_not_force_monotonicity
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    (continuous :
      context.flowContinuousAt
        model.flowFunction model.twoDimensions model.regime)
    (notMonotone :
      ¬context.flowMonotoneAt
        model.flowFunction model.scalingVariable model.twoDimensions
          model.regime) :
    ¬(context.flowContinuousAt
          model.flowFunction model.twoDimensions model.regime ->
        context.flowMonotoneAt
          model.flowFunction model.scalingVariable model.twoDimensions
            model.regime) := by
  intro implication
  exact notMonotone (implication continuous)

theorem localized_and_diffusive_asymptotics_do_not_force_dimensional_flow_topology
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    (asymptotics :
      context.localizedAsymptoticAt
            model.flowFunction model.scalingVariable model.regime ∧
        context.diffusiveAsymptoticAt
          model.flowFunction model.scalingVariable model.threeDimensions
            model.regime)
    (notTopology :
      ¬(context.twoDimensionalNegativeFlowAt
              model.flowFunction model.scalingVariable model.twoDimensions
                model.regime ∧
          context.twoDimensionalLocalizedBranchAt
              model.scalingVariable model.twoDimensions model.regime ∧
            context.threeDimensionalUnstableSeparatorAt
              model.flowFunction model.unstableSeparator model.threeDimensions
                model.regime)) :
    ¬((context.localizedAsymptoticAt
              model.flowFunction model.scalingVariable model.regime ∧
          context.diffusiveAsymptoticAt
            model.flowFunction model.scalingVariable model.threeDimensions
              model.regime) ->
        context.twoDimensionalNegativeFlowAt
              model.flowFunction model.scalingVariable model.twoDimensions
                model.regime ∧
          context.twoDimensionalLocalizedBranchAt
              model.scalingVariable model.twoDimensions model.regime ∧
            context.threeDimensionalUnstableSeparatorAt
              model.flowFunction model.unstableSeparator model.threeDimensions
                model.regime) := by
  intro implication
  exact notTopology (implication asymptotics)

theorem negative_two_dimensional_flow_does_not_remove_regime_scope
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    (negativeFlow :
      context.twoDimensionalNegativeFlowAt
        model.flowFunction model.scalingVariable model.twoDimensions
          model.regime)
    (notUnconditional :
      ¬context.unconditionalInfiniteVolumeLocalizationEstablishedAt
        model.system model.twoDimensions model.regime) :
    ¬(context.twoDimensionalNegativeFlowAt
          model.flowFunction model.scalingVariable model.twoDimensions
            model.regime ->
        context.unconditionalInfiniteVolumeLocalizationEstablishedAt
          model.system model.twoDimensions model.regime) := by
  intro implication
  exact notUnconditional (implication negativeFlow)

theorem unstable_separator_does_not_fix_exact_critical_data
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    (separator :
      context.threeDimensionalUnstableSeparatorAt
        model.flowFunction model.unstableSeparator model.threeDimensions
          model.regime)
    (notExact :
      ¬context.exactCriticalDataEstablishedAt
        model.unstableSeparator model.regime) :
    ¬(context.threeDimensionalUnstableSeparatorAt
          model.flowFunction model.unstableSeparator model.threeDimensions
            model.regime ->
        context.exactCriticalDataEstablishedAt
          model.unstableSeparator model.regime) := by
  intro implication
  exact notExact (implication separator)

theorem technical_establishment_does_not_supply_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      OneParameterLocalizationScalingInterpretation
        Theory World System Scale ScalingVariable FlowFunction Dimension
          FixedPoint Regime)
    (theory : Theory)
    (world : World)
    (model :
      OneParameterLocalizationScalingModel
        System Scale ScalingVariable FlowFunction Dimension FixedPoint
          Regime)
    (established :
      context.EstablishedOneParameterLocalizationScalingAt model)
    (notGrounded :
      ¬context.TheoryModelGroundingAt interpretation theory world model) :
    ¬(context.EstablishedOneParameterLocalizationScalingAt model ->
        context.TheoryModelGroundingAt
          interpretation theory world model) := by
  intro implication
  exact notGrounded (implication established)

def selectedSemanticsContext :
    OneParameterLocalizationScalingContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedSystem := false
  selectedObservationScale := false
  selectedScalingVariable := false
  selectedFlowFunction := false
  selectedTwoDimensions := false
  selectedThreeDimensions := false
  selectedUnstableSeparator := false
  selectedRegime := false
  finiteScaleDisorderedSystemSelectedAt := fun _ _ _ => False
  singleVariableScaleClosureAt := fun _ _ _ => False
  flowFunctionSpecifiedFromScaleClosureAt := fun _ _ _ _ => False
  flowContinuousAt := fun _ _ _ => False
  flowMonotoneAt := fun _ _ _ _ => False
  localizedAsymptoticAt := fun _ _ _ => False
  diffusiveAsymptoticAt := fun _ _ _ _ => False
  twoDimensionalNegativeFlowAt := fun _ _ _ _ => False
  twoDimensionalLocalizedBranchAt := fun _ _ _ => False
  threeDimensionalUnstableSeparatorAt := fun _ _ _ _ => False
  conclusionScopeRetainedAt := fun _ _ => False
  microscopicOneParameterDerivationEstablishedAt := fun _ _ => False
  unconditionalInfiniteVolumeLocalizationEstablishedAt :=
    fun _ _ _ => False
  exactCriticalDataEstablishedAt := fun _ _ => False

def selectedSemanticsModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

/--
All implication-valued scaling calculations and the qualified scope can hold
with no finite-scale disordered setup. This model isolates the vacuity that
the direct endpoint must reject.
-/
def outputsWithoutSetupContext :
    OneParameterLocalizationScalingContext
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsContext with
      conclusionScopeRetainedAt := fun _ _ => True }

def outputsWithoutSetupModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  outputsWithoutSetupContext.selectedModel

/--
An inhabited finite disordered system with no scale closure or subsequent
localization-scaling output. This separates setup-bounded grounding from the
technical scaling route.
-/
def setupWithoutScalingContext :
    OneParameterLocalizationScalingContext
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsContext with
      finiteScaleDisorderedSystemSelectedAt := fun _ _ _ => True }

def setupWithoutScalingModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  setupWithoutScalingContext.selectedModel

theorem
    implication_valued_scaling_calculations_without_setup_are_not_directly_nonvacuous :
    outputsWithoutSetupModel.SingleVariableScaleClosureCalculation /\
      outputsWithoutSetupModel.FlowFunctionSpecificationCalculation /\
        outputsWithoutSetupModel.FlowRegularity /\
          outputsWithoutSetupModel.AsymptoticCalculation /\
            outputsWithoutSetupModel.TwoDimensionalFlowCalculation /\
              outputsWithoutSetupModel.ThreeDimensionalFlowCalculation /\
                outputsWithoutSetupModel.ScopeAssessment /\
                  ¬outputsWithoutSetupModel.NonvacuousOneParameterLocalizationScalingAt := by
  simp [outputsWithoutSetupModel, outputsWithoutSetupContext,
    selectedSemanticsContext, selectedModel, modelAt,
    OneParameterLocalizationScalingModel.SingleVariableScaleClosureCalculation,
    OneParameterLocalizationScalingModel.FlowFunctionSpecificationCalculation,
    OneParameterLocalizationScalingModel.FlowRegularity,
    OneParameterLocalizationScalingModel.AsymptoticCalculation,
    OneParameterLocalizationScalingModel.TwoDimensionalFlowCalculation,
    OneParameterLocalizationScalingModel.ThreeDimensionalFlowCalculation,
    OneParameterLocalizationScalingModel.ScopeAssessment,
    OneParameterLocalizationScalingModel.FiniteScaleSetup,
    OneParameterLocalizationScalingModel.NonvacuousOneParameterLocalizationScalingAt]

def scalingDataSensitiveContext :
    OneParameterLocalizationScalingContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedSystem := false
  selectedObservationScale := false
  selectedScalingVariable := false
  selectedFlowFunction := false
  selectedTwoDimensions := false
  selectedThreeDimensions := true
  selectedUnstableSeparator := false
  selectedRegime := false
  finiteScaleDisorderedSystemSelectedAt :=
    fun system scale regime =>
      system = false ∧ scale = false ∧ regime = false
  singleVariableScaleClosureAt :=
    fun scalingValue scale regime =>
      scalingValue = false ∧ scale = false ∧ regime = false
  flowFunctionSpecifiedFromScaleClosureAt :=
    fun scalingValue flow scale regime =>
      scalingValue = false ∧ flow = false ∧ scale = false ∧ regime = false
  flowContinuousAt :=
    fun flow _ regime => flow = false ∧ regime = false
  flowMonotoneAt :=
    fun flow scalingValue _ regime =>
      flow = false ∧ scalingValue = false ∧ regime = false
  localizedAsymptoticAt :=
    fun flow scalingValue regime =>
      flow = false ∧ scalingValue = false ∧ regime = false
  diffusiveAsymptoticAt :=
    fun flow scalingValue dimension regime =>
      flow = false ∧ scalingValue = false ∧ dimension = true ∧ regime = false
  twoDimensionalNegativeFlowAt :=
    fun flow scalingValue dimension regime =>
      flow = false ∧ scalingValue = false ∧ dimension = false ∧ regime = false
  twoDimensionalLocalizedBranchAt :=
    fun scalingValue dimension regime =>
      scalingValue = false ∧ dimension = false ∧ regime = false
  threeDimensionalUnstableSeparatorAt :=
    fun flow separator dimension regime =>
      flow = false ∧ separator = false ∧ dimension = true ∧ regime = false
  conclusionScopeRetainedAt :=
    fun system regime => system = false ∧ regime = false
  microscopicOneParameterDerivationEstablishedAt := fun _ _ => False
  unconditionalInfiniteVolumeLocalizationEstablishedAt := fun _ _ _ => False
  exactCriticalDataEstablishedAt := fun _ _ => False

def scalingDataSensitiveModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  scalingDataSensitiveContext.selectedModel

def directChangedSystemModel :=
  { scalingDataSensitiveModel with system := true }
def directChangedObservationScaleModel :=
  { scalingDataSensitiveModel with observationScale := true }
def directChangedScalingVariableModel :=
  { scalingDataSensitiveModel with scalingVariable := true }
def directChangedFlowFunctionModel :=
  { scalingDataSensitiveModel with flowFunction := true }
def directChangedTwoDimensionsModel :=
  { scalingDataSensitiveModel with twoDimensions := true }
def directChangedThreeDimensionsModel :=
  { scalingDataSensitiveModel with threeDimensions := false }
def directChangedUnstableSeparatorModel :=
  { scalingDataSensitiveModel with unstableSeparator := true }
def directChangedRegimeModel :=
  { scalingDataSensitiveModel with regime := true }

def directChangedFiniteScaleSelectionModel :=
  { scalingDataSensitiveModel with
      finiteScaleDisorderedSystemSelectedAt := fun _ _ _ => False }
def directChangedScaleClosureModel :=
  { scalingDataSensitiveModel with
      singleVariableScaleClosureAt := fun _ _ _ => False }
def directChangedFlowSpecificationModel :=
  { scalingDataSensitiveModel with
      flowFunctionSpecifiedFromScaleClosureAt := fun _ _ _ _ => False }
def directChangedFlowContinuityModel :=
  { scalingDataSensitiveModel with
      flowContinuousAt := fun _ _ _ => False }
def directChangedFlowMonotonicityModel :=
  { scalingDataSensitiveModel with
      flowMonotoneAt := fun _ _ _ _ => False }
def directChangedLocalizedAsymptoticModel :=
  { scalingDataSensitiveModel with
      localizedAsymptoticAt := fun _ _ _ => False }
def directChangedDiffusiveAsymptoticModel :=
  { scalingDataSensitiveModel with
      diffusiveAsymptoticAt := fun _ _ _ _ => False }
def directChangedTwoDimensionalNegativeFlowModel :=
  { scalingDataSensitiveModel with
      twoDimensionalNegativeFlowAt := fun _ _ _ _ => False }
def directChangedTwoDimensionalLocalizedBranchModel :=
  { scalingDataSensitiveModel with
      twoDimensionalLocalizedBranchAt := fun _ _ _ => False }
def directChangedThreeDimensionalSeparatorModel :=
  { scalingDataSensitiveModel with
      threeDimensionalUnstableSeparatorAt := fun _ _ _ _ => False }
def directChangedConclusionScopeModel :=
  { scalingDataSensitiveModel with
      conclusionScopeRetainedAt := fun _ _ => False }
def directChangedMicroscopicDerivationModel :=
  { scalingDataSensitiveModel with
      microscopicOneParameterDerivationEstablishedAt := fun _ _ => True }
def directChangedInfiniteVolumeLocalizationModel :=
  { scalingDataSensitiveModel with
      unconditionalInfiniteVolumeLocalizationEstablishedAt :=
        fun _ _ _ => True }
def directChangedExactCriticalDataModel :=
  { scalingDataSensitiveModel with
      exactCriticalDataEstablishedAt := fun _ _ => True }

theorem
    scaling_data_sensitive_model_exhibits_nonvacuous_one_parameter_localization_scaling :
    scalingDataSensitiveModel.NonvacuousOneParameterLocalizationScalingAt := by
  simp [OneParameterLocalizationScalingModel.NonvacuousOneParameterLocalizationScalingAt,
    OneParameterLocalizationScalingModel.FiniteScaleSetup,
    OneParameterLocalizationScalingModel.DistinctDimensionalSectors,
    OneParameterLocalizationScalingModel.OneParameterLocalizationScalingResult,
    OneParameterLocalizationScalingModel.ScopeAssessment,
    scalingDataSensitiveModel, scalingDataSensitiveContext, selectedModel,
    modelAt]

theorem selected_scaling_data_are_semantically_active :
    (scalingDataSensitiveModel.finiteScaleDisorderedSystemSelectedAt
        scalingDataSensitiveModel.system
          scalingDataSensitiveModel.observationScale
            scalingDataSensitiveModel.regime) ∧
      ¬(scalingDataSensitiveModel.finiteScaleDisorderedSystemSelectedAt
          true scalingDataSensitiveModel.observationScale
            scalingDataSensitiveModel.regime) ∧
        ¬(scalingDataSensitiveModel.finiteScaleDisorderedSystemSelectedAt
            scalingDataSensitiveModel.system true
              scalingDataSensitiveModel.regime) ∧
          (scalingDataSensitiveModel.singleVariableScaleClosureAt
              scalingDataSensitiveModel.scalingVariable
                scalingDataSensitiveModel.observationScale
                  scalingDataSensitiveModel.regime) ∧
            ¬(scalingDataSensitiveModel.singleVariableScaleClosureAt
                true scalingDataSensitiveModel.observationScale
                  scalingDataSensitiveModel.regime) ∧
              (scalingDataSensitiveModel.flowFunctionSpecifiedFromScaleClosureAt
                    scalingDataSensitiveModel.scalingVariable
                      scalingDataSensitiveModel.flowFunction
                        scalingDataSensitiveModel.observationScale
                          scalingDataSensitiveModel.regime) ∧
                ¬(scalingDataSensitiveModel
                    |>.flowFunctionSpecifiedFromScaleClosureAt
                      scalingDataSensitiveModel.scalingVariable true
                        scalingDataSensitiveModel.observationScale
                          scalingDataSensitiveModel.regime) ∧
                  (scalingDataSensitiveModel.twoDimensionalNegativeFlowAt
                      scalingDataSensitiveModel.flowFunction
                        scalingDataSensitiveModel.scalingVariable
                          scalingDataSensitiveModel.twoDimensions
                            scalingDataSensitiveModel.regime) ∧
                    ¬(scalingDataSensitiveModel.twoDimensionalNegativeFlowAt
                        scalingDataSensitiveModel.flowFunction
                          scalingDataSensitiveModel.scalingVariable true
                            scalingDataSensitiveModel.regime) ∧
                      (scalingDataSensitiveModel.diffusiveAsymptoticAt
                          scalingDataSensitiveModel.flowFunction
                            scalingDataSensitiveModel.scalingVariable
                              scalingDataSensitiveModel.threeDimensions
                                scalingDataSensitiveModel.regime) ∧
                        ¬(scalingDataSensitiveModel.diffusiveAsymptoticAt
                            scalingDataSensitiveModel.flowFunction
                              scalingDataSensitiveModel.scalingVariable false
                                scalingDataSensitiveModel.regime) ∧
                          (scalingDataSensitiveModel
                              |>.threeDimensionalUnstableSeparatorAt
                                scalingDataSensitiveModel.flowFunction
                                  scalingDataSensitiveModel.unstableSeparator
                                    scalingDataSensitiveModel.threeDimensions
                                      scalingDataSensitiveModel.regime) ∧
                            ¬(scalingDataSensitiveModel
                                |>.threeDimensionalUnstableSeparatorAt
                                  scalingDataSensitiveModel.flowFunction true
                                    scalingDataSensitiveModel.threeDimensions
                                      scalingDataSensitiveModel.regime) ∧
                              (scalingDataSensitiveModel.conclusionScopeRetainedAt
                                  scalingDataSensitiveModel.system
                                    scalingDataSensitiveModel.regime) ∧
                                ¬(scalingDataSensitiveModel
                                    |>.conclusionScopeRetainedAt
                                      scalingDataSensitiveModel.system true) := by
  simp [scalingDataSensitiveModel, scalingDataSensitiveContext, selectedModel,
    modelAt]

inductive GroundingTestTheory where
  | selected

inductive GroundingTestWorld where
  | selected

def declaredClaimsInterpretation :
    OneParameterLocalizationScalingInterpretation
      GroundingTestTheory GroundingTestWorld Bool Bool Bool Bool Bool Bool
        Bool where
  theoryUsesOneParameterLocalizationScalingModel := fun _ _ => True
  oneParameterLocalizationScalingModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def rejectingClaimsInterpretation :
    OneParameterLocalizationScalingInterpretation
      GroundingTestTheory GroundingTestWorld Bool Bool Bool Bool Bool Bool
        Bool where
  theoryUsesOneParameterLocalizationScalingModel := fun _ _ => False
  oneParameterLocalizationScalingModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_scaling_does_not_supply_theory_model_grounding :
    scalingDataSensitiveContext.EstablishedOneParameterLocalizationScalingAt
        scalingDataSensitiveModel ∧
      ¬scalingDataSensitiveContext.TheoryModelGroundingAt
        rejectingClaimsInterpretation .selected .selected
          scalingDataSensitiveModel := by
  refine
    ⟨⟨rfl,
        scaling_data_sensitive_model_exhibits_nonvacuous_one_parameter_localization_scaling⟩,
      ?_⟩
  intro grounding
  exact grounding.1.1.2.2.2

/--
Even the complete output-led scaling result and ordinary explanation do not
reconstruct a missing paper-local derivation.
-/
theorem
    complete_localization_flow_outputs_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    scalingDataSensitiveContext.EstablishedOneParameterLocalizationScalingAt
        scalingDataSensitiveModel /\
      (scalingDataSensitiveContext
        |>.DirectStructuralDimensionalLocalizationFlowExplanationAt
          scalingDataSensitiveModel) /\
        ¬(scalingDataSensitiveContext
          |>.DirectSourceStructuralDimensionalLocalizationFlowExplanationAt
            scalingDataSensitiveModel () (fun _ : Unit => False)) := by
  have established := completed_scaling_does_not_supply_theory_model_grounding.1
  have route :=
    scalingDataSensitiveContext
      |>.established_scaling_exposes_complete_route established
  have ordinary :=
    scalingDataSensitiveContext
      |>.applicable_route_realizes_structural_dimensional_localization_flow
        scalingDataSensitiveModel route
  refine ⟨established, ordinary, ?_⟩
  intro sourceExplanation
  exact
    scalingDataSensitiveContext
      |>.source_structural_dimensional_localization_flow_explanation_exposes_derivation
        scalingDataSensitiveModel sourceExplanation

def declaredGroundingWithoutScalingRoute :
    setupWithoutScalingContext.TheoryModelGroundingAt
      declaredClaimsInterpretation .selected .selected
        setupWithoutScalingModel := by
  apply
    setupWithoutScalingContext
      |>.theory_model_inputs_establish_grounding
        declaredClaimsInterpretation .selected .selected
          setupWithoutScalingModel
  · rfl
  · exact ⟨rfl, trivial⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_scaling_route :
    setupWithoutScalingContext.TheoryModelGroundingAt
        declaredClaimsInterpretation .selected .selected
          setupWithoutScalingModel ∧
      ¬(setupWithoutScalingContext.RouteApplicableAt
        setupWithoutScalingModel) := by
  refine ⟨declaredGroundingWithoutScalingRoute, ?_⟩
  intro route
  exact route.2.2.1 rfl

theorem theory_model_grounding_requires_finite_scale_setup :
    ¬selectedSemanticsContext.TheoryModelGroundingAt
      declaredClaimsInterpretation .selected .selected
        selectedSemanticsModel := by
  intro grounding
  have setup :
      selectedSemanticsContext.FiniteScaleSetupAt selectedSemanticsModel :=
    grounding.1.1.2.2.1
  exact setup.2

theorem theory_model_grounding_does_not_supply_scaling_outputs :
    setupWithoutScalingContext.TheoryModelGroundingAt
        declaredClaimsInterpretation .selected .selected
          setupWithoutScalingModel ∧
      ¬setupWithoutScalingModel.OneParameterLocalizationScalingResult := by
  refine ⟨declaredGroundingWithoutScalingRoute, ?_⟩
  intro result
  exact result.1 rfl

theorem
    theory_model_grounding_does_not_supply_nonvacuous_or_established_scaling :
    setupWithoutScalingContext.TheoryModelGroundingAt
        declaredClaimsInterpretation .selected .selected
          setupWithoutScalingModel ∧
      ¬setupWithoutScalingModel.NonvacuousOneParameterLocalizationScalingAt ∧
        ¬setupWithoutScalingContext.EstablishedOneParameterLocalizationScalingAt
          setupWithoutScalingModel := by
  refine ⟨declaredGroundingWithoutScalingRoute, ?_, ?_⟩
  · intro direct
    exact direct.2.1 rfl
  · intro established
    exact established.2.2.1 rfl

/--
Theory and world declarations cannot reconstruct the missing scale closure or
any of the subsequent scaling calculations and outputs.
-/
theorem theory_and_world_scaling_claims_do_not_reconstruct_route :
    let semantics :=
      setupWithoutScalingContext.toTheoryModelContext
        declaredClaimsInterpretation
    let theory :=
      theoryAt GroundingTestTheory.selected setupWithoutScalingModel
    let world :=
      worldAt GroundingTestWorld.selected setupWithoutScalingModel
    (∀ claim, semantics.theoryEntails theory claim ()) ∧
      (∀ claim, semantics.trueIn world claim ()) ∧
        ¬(setupWithoutScalingContext
          |>.EstablishedOneParameterLocalizationScalingAt
            setupWithoutScalingModel) := by
  dsimp
  constructor
  · intro _claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro _claim
      exact ⟨trivial, trivial⟩
    · intro established
      exact
        theory_model_grounding_does_not_supply_scaling_route.2
          (setupWithoutScalingContext
            |>.established_scaling_exposes_complete_route established)

def changedSystemModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with system := true }

def changedObservationScaleModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with observationScale := true }

def changedScalingVariableModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with scalingVariable := true }

def changedFlowFunctionModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with flowFunction := true }

def changedTwoDimensionsModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with twoDimensions := true }

def changedThreeDimensionsModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with threeDimensions := true }

def changedUnstableSeparatorModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with unstableSeparator := true }

def changedRegimeModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with regime := true }

def changedFiniteScaleSelectionModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      finiteScaleDisorderedSystemSelectedAt := fun _ _ _ => True }

def changedScaleClosureModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      singleVariableScaleClosureAt := fun _ _ _ => True }

def changedFlowSpecificationModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      flowFunctionSpecifiedFromScaleClosureAt :=
        fun _ _ _ _ => True }

def changedFlowContinuityModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      flowContinuousAt := fun _ _ _ => True }

def changedFlowMonotonicityModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      flowMonotoneAt := fun _ _ _ _ => True }

def changedLocalizedAsymptoticModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      localizedAsymptoticAt := fun _ _ _ => True }

def changedDiffusiveAsymptoticModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      diffusiveAsymptoticAt := fun _ _ _ _ => True }

def changedTwoDimensionalNegativeFlowModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      twoDimensionalNegativeFlowAt := fun _ _ _ _ => True }

def changedTwoDimensionalLocalizedBranchModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      twoDimensionalLocalizedBranchAt := fun _ _ _ => True }

def changedThreeDimensionalSeparatorModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      threeDimensionalUnstableSeparatorAt := fun _ _ _ _ => True }

def changedConclusionScopeModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      conclusionScopeRetainedAt := fun _ _ => True }

def changedMicroscopicDerivationModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      microscopicOneParameterDerivationEstablishedAt := fun _ _ => True }

def changedInfiniteVolumeLocalizationModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      unconditionalInfiniteVolumeLocalizationEstablishedAt :=
        fun _ _ _ => True }

def changedExactCriticalDataModel :
    OneParameterLocalizationScalingModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      exactCriticalDataEstablishedAt := fun _ _ => True }

theorem all_eight_selected_localization_scaling_indices_are_observable :
    selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedSystemModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedObservationScaleModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedScalingVariableModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedFlowFunctionModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedTwoDimensionsModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedThreeDimensionsModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedUnstableSeparatorModel) ∧
      ¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.system) equal
    simp [changedSystemModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.observationScale) equal
    simp [changedObservationScaleModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.scalingVariable) equal
    simp [changedScalingVariableModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.flowFunction) equal
    simp [changedFlowFunctionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.twoDimensions) equal
    simp [changedTwoDimensionsModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.threeDimensions) equal
    simp [changedThreeDimensionsModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.unstableSeparator) equal
    simp [changedUnstableSeparatorModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed

theorem selected_localization_scaling_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedFiniteScaleSelectionModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedScaleClosureModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedFlowSpecificationModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedFlowContinuityModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedFlowMonotonicityModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedLocalizedAsymptoticModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedDiffusiveAsymptoticModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedTwoDimensionalNegativeFlowModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedTwoDimensionalLocalizedBranchModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedThreeDimensionalSeparatorModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedConclusionScopeModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedMicroscopicDerivationModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedInfiniteVolumeLocalizationModel) ∧
      ¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedExactCriticalDataModel := by
  refine
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.finiteScaleDisorderedSystemSelectedAt false false false)
        selected
    simp [changedFiniteScaleSelectionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.singleVariableScaleClosureAt
            false false false)
        selected
    simp [changedScaleClosureModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.flowFunctionSpecifiedFromScaleClosureAt
            false false false false)
        selected
    simp [changedFlowSpecificationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.flowContinuousAt false false false)
        selected
    simp [changedFlowContinuityModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.flowMonotoneAt false false false false)
        selected
    simp [changedFlowMonotonicityModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.localizedAsymptoticAt false false false)
        selected
    simp [changedLocalizedAsymptoticModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.diffusiveAsymptoticAt false false false false)
        selected
    simp [changedDiffusiveAsymptoticModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.twoDimensionalNegativeFlowAt false false false false)
        selected
    simp [changedTwoDimensionalNegativeFlowModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.twoDimensionalLocalizedBranchAt false false false)
        selected
    simp [changedTwoDimensionalLocalizedBranchModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.threeDimensionalUnstableSeparatorAt false false false false)
        selected
    simp [changedThreeDimensionalSeparatorModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.conclusionScopeRetainedAt false false)
        selected
    simp [changedConclusionScopeModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.microscopicOneParameterDerivationEstablishedAt false false)
        selected
    simp [changedMicroscopicDerivationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.unconditionalInfiniteVolumeLocalizationEstablishedAt
            false false false)
        selected
    simp [changedInfiniteVolumeLocalizationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.exactCriticalDataEstablishedAt false false)
        selected
    simp [changedExactCriticalDataModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse

theorem selected_localization_scaling_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedSystemModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedObservationScaleModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedScalingVariableModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedFlowFunctionModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedTwoDimensionsModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedThreeDimensionsModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedUnstableSeparatorModel) ∧
      ¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedRegimeModel) ∧
    ((¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedFiniteScaleSelectionModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedScaleClosureModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedFlowSpecificationModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedFlowContinuityModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedFlowMonotonicityModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedLocalizedAsymptoticModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedDiffusiveAsymptoticModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedTwoDimensionalNegativeFlowModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedTwoDimensionalLocalizedBranchModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedThreeDimensionalSeparatorModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedConclusionScopeModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedMicroscopicDerivationModel) ∧
      (¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedInfiniteVolumeLocalizationModel) ∧
      ¬selectedSemanticsContext.SelectedOneParameterLocalizationScalingSemanticsAt
        changedExactCriticalDataModel) :=
  ⟨all_eight_selected_localization_scaling_indices_are_observable,
    selected_localization_scaling_relations_are_not_semantically_inert⟩

theorem
    all_eight_selected_indices_directly_change_nonvacuous_one_parameter_localization_scaling :
    scalingDataSensitiveModel.NonvacuousOneParameterLocalizationScalingAt /\
      ¬directChangedSystemModel.NonvacuousOneParameterLocalizationScalingAt /\
        ¬directChangedObservationScaleModel.NonvacuousOneParameterLocalizationScalingAt /\
          ¬directChangedScalingVariableModel.NonvacuousOneParameterLocalizationScalingAt /\
            ¬directChangedFlowFunctionModel.NonvacuousOneParameterLocalizationScalingAt /\
              ¬directChangedTwoDimensionsModel.NonvacuousOneParameterLocalizationScalingAt /\
                ¬directChangedThreeDimensionsModel.NonvacuousOneParameterLocalizationScalingAt /\
                  ¬directChangedUnstableSeparatorModel.NonvacuousOneParameterLocalizationScalingAt /\
                    ¬directChangedRegimeModel.NonvacuousOneParameterLocalizationScalingAt := by
  refine
    ⟨scaling_data_sensitive_model_exhibits_nonvacuous_one_parameter_localization_scaling,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [OneParameterLocalizationScalingModel.NonvacuousOneParameterLocalizationScalingAt,
      OneParameterLocalizationScalingModel.FiniteScaleSetup,
      OneParameterLocalizationScalingModel.OneParameterLocalizationScalingResult,
      OneParameterLocalizationScalingModel.ScopeAssessment,
      directChangedSystemModel, directChangedObservationScaleModel,
      directChangedScalingVariableModel, directChangedFlowFunctionModel,
      directChangedTwoDimensionsModel, directChangedThreeDimensionsModel,
      directChangedUnstableSeparatorModel, directChangedRegimeModel,
      scalingDataSensitiveModel, scalingDataSensitiveContext, selectedModel,
      modelAt]

theorem
    all_fourteen_relation_families_directly_change_nonvacuous_one_parameter_localization_scaling :
    scalingDataSensitiveModel.NonvacuousOneParameterLocalizationScalingAt /\
      ¬directChangedFiniteScaleSelectionModel.NonvacuousOneParameterLocalizationScalingAt /\
        ¬directChangedScaleClosureModel.NonvacuousOneParameterLocalizationScalingAt /\
          ¬directChangedFlowSpecificationModel.NonvacuousOneParameterLocalizationScalingAt /\
            ¬directChangedFlowContinuityModel.NonvacuousOneParameterLocalizationScalingAt /\
              ¬directChangedFlowMonotonicityModel.NonvacuousOneParameterLocalizationScalingAt /\
                ¬directChangedLocalizedAsymptoticModel.NonvacuousOneParameterLocalizationScalingAt /\
                  ¬directChangedDiffusiveAsymptoticModel.NonvacuousOneParameterLocalizationScalingAt /\
                    ¬directChangedTwoDimensionalNegativeFlowModel.NonvacuousOneParameterLocalizationScalingAt /\
                      ¬directChangedTwoDimensionalLocalizedBranchModel.NonvacuousOneParameterLocalizationScalingAt /\
                        ¬directChangedThreeDimensionalSeparatorModel.NonvacuousOneParameterLocalizationScalingAt /\
                          ¬directChangedConclusionScopeModel.NonvacuousOneParameterLocalizationScalingAt /\
                            ¬directChangedMicroscopicDerivationModel.NonvacuousOneParameterLocalizationScalingAt /\
                              ¬directChangedInfiniteVolumeLocalizationModel.NonvacuousOneParameterLocalizationScalingAt /\
                                ¬directChangedExactCriticalDataModel.NonvacuousOneParameterLocalizationScalingAt := by
  refine
    ⟨scaling_data_sensitive_model_exhibits_nonvacuous_one_parameter_localization_scaling,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [OneParameterLocalizationScalingModel.NonvacuousOneParameterLocalizationScalingAt,
      OneParameterLocalizationScalingModel.FiniteScaleSetup,
      OneParameterLocalizationScalingModel.OneParameterLocalizationScalingResult,
      OneParameterLocalizationScalingModel.ScopeAssessment,
      directChangedFiniteScaleSelectionModel, directChangedScaleClosureModel,
      directChangedFlowSpecificationModel, directChangedFlowContinuityModel,
      directChangedFlowMonotonicityModel,
      directChangedLocalizedAsymptoticModel,
      directChangedDiffusiveAsymptoticModel,
      directChangedTwoDimensionalNegativeFlowModel,
      directChangedTwoDimensionalLocalizedBranchModel,
      directChangedThreeDimensionalSeparatorModel,
      directChangedConclusionScopeModel,
      directChangedMicroscopicDerivationModel,
      directChangedInfiniteVolumeLocalizationModel,
      directChangedExactCriticalDataModel, scalingDataSensitiveModel,
      scalingDataSensitiveContext, selectedModel, modelAt]

inductive PhysicalLocalizationSource where
  | abrahamsAndersonLicciardelloRamakrishnan1979
  | macKinnonKramer1981
deriving DecidableEq, Repr

inductive PhysicalLocalizationSystem where
  | phaseCoherentFiniteThoulessHypercube
  | quasiOneDimensionalAndersonTightBindingBar
deriving DecidableEq, Repr

inductive PhysicalLocalizationScale where
  | coherentBlockLength
  | recursiveBarWidthAndLength
deriving DecidableEq, Repr

inductive PhysicalLocalizationVariable where
  | boundaryEnergyShiftOverMeanLevelSpacing
  | finiteWidthLocalizationLengthOverWidth
deriving DecidableEq, Repr

inductive PhysicalLocalizationFlow where
  | hypothesizedBlockConductanceBetaFunction
  | numericallyReconstructedFiniteSizeBetaFunction
deriving DecidableEq, Repr

inductive PhysicalLocalizationDimension where
  | twoDimensionalOrthogonalSector
  | threeDimensionalOrthogonalSector
  | mismatchedSymmetryClassControl
deriving DecidableEq, Repr

inductive PhysicalLocalizationSeparator where
  | assumedOrderOneCriticalConductance
  | fittedCriticalDisorderNearSixteen
deriving DecidableEq, Repr

inductive PhysicalLocalizationRegime where
  | zeroTemperatureCoherentBlockScaling
  | sampledFiniteWidthDisorderScaling
  | unsampledWeakDisorderControl
  | finiteTemperatureDephasingControl
deriving DecidableEq, Repr

inductive PhysicalLocalizationSourceBridge where
  | aalrFiniteSampleBoundaryTwistThoulessNumber
  | aalrConductanceIdentificationIsQualified
  | aalrOneParameterBlockCompositionIsHypothesized
  | aalrContinuityAndMonotonicityArePhysicalAssumptions
  | aalrTwoDimensionalBetaNegativeUnderAssumptions
  | aalrThreeDimensionalOrderOneUnstableConductance
  | aalrMeanFreePathRelevanceRemainsUnresolved
  | macKinnonRecursiveEndToEndResolventLocalizationLength
  | macKinnonPeriodicTransverseAndersonBar
  | macKinnonFiniteWidthScalingCollapseIsNumerical
  | macKinnonTwoDimensionalDisorderSampleBeginsAtFour
  | macKinnonThreeDimensionalCriticalDisorderSixteenPlusMinusHalf
  | macKinnonCriticalExponentOnePointTwoPlusMinusPointThree
  | macKinnonLandauerConductanceReconstructionIsAssumed
  | macKinnonNoClaimOfRigorousAllDisorderLocalization
deriving DecidableEq, Repr

inductive PhysicalLocalizationInterpretiveClaim where
  | sourceQualifiedTwoSectorFlowEstablished
  | microscopicOneParameterClosureRigorouslyDerived
  | finiteSampleThoulessNumberEqualsMacroscopicConductivity
  | everyTwoDimensionalDisorderValueNumericallySampled
  | fittedCriticalDisorderKnownExactly
  | fittedCriticalExponentKnownExactly
  | orthogonalClassConclusionCoversAllSymmetryClasses
deriving DecidableEq, Repr

structure PhysicalLocalizationReadout where
  source : PhysicalLocalizationSource
  selectedScale : Real
  blockFactor : Real
  boundaryEnergyShift : Real
  meanLevelSpacing : Real
  dimensionlessConductance : Real
  betaTwoDimensions : Real
  betaThreeDimensionsBelowSeparator : Real
  betaThreeDimensionsAboveSeparator : Real
  selectedDisorder : Real
  sampledTwoDimensionalMinimumDisorder : Real
  sampledTwoDimensionalMaximumDisorder : Real
  transverseWidth : Nat
  maximumTwoDimensionalWidth : Nat
  maximumThreeDimensionalWidth : Nat
  finiteBarLocalizationLength : Real
  infiniteSystemLocalizationLength : Real
  criticalDisorderEstimate : Real
  criticalDisorderUncertainty : Real
  criticalExponentEstimate : Real
  criticalExponentUncertainty : Real
  phaseCoherent : Bool
  blockClosureAssumed : Bool
  transferRecursionCalculated : Bool
  finiteSizeCollapseObserved : Bool
  landauerIdentificationAssumed : Bool

noncomputable def physicalAALRReadout : PhysicalLocalizationReadout where
  source := .abrahamsAndersonLicciardelloRamakrishnan1979
  selectedScale := 2
  blockFactor := 2
  boundaryEnergyShift := 1
  meanLevelSpacing := 1
  dimensionlessConductance := 1
  betaTwoDimensions := -(1 / 2)
  betaThreeDimensionsBelowSeparator := -(1 / 2)
  betaThreeDimensionsAboveSeparator := 1 / 2
  selectedDisorder := 1
  sampledTwoDimensionalMinimumDisorder := 0
  sampledTwoDimensionalMaximumDisorder := 0
  transverseWidth := 0
  maximumTwoDimensionalWidth := 0
  maximumThreeDimensionalWidth := 0
  finiteBarLocalizationLength := 0
  infiniteSystemLocalizationLength := 0
  criticalDisorderEstimate := 0
  criticalDisorderUncertainty := 0
  criticalExponentEstimate := 0
  criticalExponentUncertainty := 0
  phaseCoherent := true
  blockClosureAssumed := true
  transferRecursionCalculated := false
  finiteSizeCollapseObserved := false
  landauerIdentificationAssumed := false

noncomputable def physicalMacKinnonKramerReadout : PhysicalLocalizationReadout where
  source := .macKinnonKramer1981
  selectedScale := 8
  blockFactor := 0
  boundaryEnergyShift := 0
  meanLevelSpacing := 0
  dimensionlessConductance := 1
  betaTwoDimensions := -(1 / 2)
  betaThreeDimensionsBelowSeparator := -(1 / 2)
  betaThreeDimensionsAboveSeparator := 1 / 2
  selectedDisorder := 8
  sampledTwoDimensionalMinimumDisorder := 4
  sampledTwoDimensionalMaximumDisorder := 15
  transverseWidth := 8
  maximumTwoDimensionalWidth := 32
  maximumThreeDimensionalWidth := 7
  finiteBarLocalizationLength := 4
  infiniteSystemLocalizationLength := 16
  criticalDisorderEstimate := 16
  criticalDisorderUncertainty := 1 / 2
  criticalExponentEstimate := 6 / 5
  criticalExponentUncertainty := 3 / 10
  phaseCoherent := true
  blockClosureAssumed := false
  transferRecursionCalculated := true
  finiteSizeCollapseObserved := true
  landauerIdentificationAssumed := true

noncomputable def physicalLocalizationReadoutAt :
    PhysicalLocalizationSource → PhysicalLocalizationReadout
  | .abrahamsAndersonLicciardelloRamakrishnan1979 => physicalAALRReadout
  | .macKinnonKramer1981 => physicalMacKinnonKramerReadout

def physicalLocalizationSystemAt :
    PhysicalLocalizationSource → PhysicalLocalizationSystem
  | .abrahamsAndersonLicciardelloRamakrishnan1979 =>
      .phaseCoherentFiniteThoulessHypercube
  | .macKinnonKramer1981 => .quasiOneDimensionalAndersonTightBindingBar

def physicalLocalizationScaleAt :
    PhysicalLocalizationSource → PhysicalLocalizationScale
  | .abrahamsAndersonLicciardelloRamakrishnan1979 => .coherentBlockLength
  | .macKinnonKramer1981 => .recursiveBarWidthAndLength

def physicalLocalizationVariableAt :
    PhysicalLocalizationSource → PhysicalLocalizationVariable
  | .abrahamsAndersonLicciardelloRamakrishnan1979 =>
      .boundaryEnergyShiftOverMeanLevelSpacing
  | .macKinnonKramer1981 => .finiteWidthLocalizationLengthOverWidth

def physicalLocalizationFlowAt :
    PhysicalLocalizationSource → PhysicalLocalizationFlow
  | .abrahamsAndersonLicciardelloRamakrishnan1979 =>
      .hypothesizedBlockConductanceBetaFunction
  | .macKinnonKramer1981 => .numericallyReconstructedFiniteSizeBetaFunction

def physicalLocalizationSeparatorAt :
    PhysicalLocalizationSource → PhysicalLocalizationSeparator
  | .abrahamsAndersonLicciardelloRamakrishnan1979 =>
      .assumedOrderOneCriticalConductance
  | .macKinnonKramer1981 => .fittedCriticalDisorderNearSixteen

def physicalLocalizationRegimeAt :
    PhysicalLocalizationSource → PhysicalLocalizationRegime
  | .abrahamsAndersonLicciardelloRamakrishnan1979 =>
      .zeroTemperatureCoherentBlockScaling
  | .macKinnonKramer1981 => .sampledFiniteWidthDisorderScaling

def PhysicalAALRBlockScalingAt
    (readout : PhysicalLocalizationReadout) : Prop :=
  readout.source = .abrahamsAndersonLicciardelloRamakrishnan1979 ∧
    0 < readout.selectedScale ∧
      1 < readout.blockFactor ∧
        0 < readout.boundaryEnergyShift ∧
          0 < readout.meanLevelSpacing ∧
            readout.dimensionlessConductance =
                readout.boundaryEnergyShift / readout.meanLevelSpacing ∧
              readout.phaseCoherent = true ∧
                readout.blockClosureAssumed = true ∧
                  readout.betaTwoDimensions < 0 ∧
                    readout.betaThreeDimensionsBelowSeparator < 0 ∧
                      0 < readout.betaThreeDimensionsAboveSeparator

def PhysicalMacKinnonFiniteSizeScalingAt
    (readout : PhysicalLocalizationReadout) : Prop :=
  readout.source = .macKinnonKramer1981 ∧
    0 < readout.selectedScale ∧
      0 < readout.selectedDisorder ∧
        readout.sampledTwoDimensionalMinimumDisorder ≤
            readout.selectedDisorder ∧
          readout.selectedDisorder ≤
              readout.sampledTwoDimensionalMaximumDisorder ∧
            0 < readout.transverseWidth ∧
              readout.transverseWidth ≤ readout.maximumTwoDimensionalWidth ∧
                0 < readout.finiteBarLocalizationLength ∧
                  0 < readout.infiniteSystemLocalizationLength ∧
                    readout.transferRecursionCalculated = true ∧
                      readout.finiteSizeCollapseObserved = true ∧
                        readout.landauerIdentificationAssumed = true ∧
                          readout.criticalDisorderEstimate = 16 ∧
                            readout.criticalDisorderUncertainty = 1 / 2 ∧
                              readout.criticalExponentEstimate = 6 / 5 ∧
                                readout.criticalExponentUncertainty = 3 / 10 ∧
                                  readout.betaTwoDimensions < 0 ∧
                                    readout.betaThreeDimensionsBelowSeparator < 0 ∧
                                      0 < readout.betaThreeDimensionsAboveSeparator

def PhysicalSourceLocalizationReadoutAt
    (source : PhysicalLocalizationSource)
    (readout : PhysicalLocalizationReadout) : Prop :=
  (source = .abrahamsAndersonLicciardelloRamakrishnan1979 ∧
      PhysicalAALRBlockScalingAt readout) ∨
    (source = .macKinnonKramer1981 ∧
      PhysicalMacKinnonFiniteSizeScalingAt readout)

noncomputable def physicalLocalizationContextAt
    (source : PhysicalLocalizationSource) :
    OneParameterLocalizationScalingContext
      PhysicalLocalizationSystem PhysicalLocalizationScale
        PhysicalLocalizationVariable PhysicalLocalizationFlow
          PhysicalLocalizationDimension PhysicalLocalizationSeparator
            PhysicalLocalizationRegime where
  selectedSystem := physicalLocalizationSystemAt source
  selectedObservationScale := physicalLocalizationScaleAt source
  selectedScalingVariable := physicalLocalizationVariableAt source
  selectedFlowFunction := physicalLocalizationFlowAt source
  selectedTwoDimensions := .twoDimensionalOrthogonalSector
  selectedThreeDimensions := .threeDimensionalOrthogonalSector
  selectedUnstableSeparator := physicalLocalizationSeparatorAt source
  selectedRegime := physicalLocalizationRegimeAt source
  finiteScaleDisorderedSystemSelectedAt := fun system scale regime =>
    system = physicalLocalizationSystemAt source ∧
      scale = physicalLocalizationScaleAt source ∧
        regime = physicalLocalizationRegimeAt source ∧
          PhysicalSourceLocalizationReadoutAt
            source (physicalLocalizationReadoutAt source)
  singleVariableScaleClosureAt := fun selected scale regime =>
    selected = physicalLocalizationVariableAt source ∧
      scale = physicalLocalizationScaleAt source ∧
        regime = physicalLocalizationRegimeAt source ∧
          PhysicalSourceLocalizationReadoutAt
            source (physicalLocalizationReadoutAt source)
  flowFunctionSpecifiedFromScaleClosureAt := fun selected flow scale regime =>
    selected = physicalLocalizationVariableAt source ∧
      flow = physicalLocalizationFlowAt source ∧
        scale = physicalLocalizationScaleAt source ∧
          regime = physicalLocalizationRegimeAt source
  flowContinuousAt := fun flow dimension regime =>
    flow = physicalLocalizationFlowAt source ∧
      (dimension = .twoDimensionalOrthogonalSector ∨
        dimension = .threeDimensionalOrthogonalSector) ∧
        regime = physicalLocalizationRegimeAt source
  flowMonotoneAt := fun flow selected dimension regime =>
    flow = physicalLocalizationFlowAt source ∧
      selected = physicalLocalizationVariableAt source ∧
        (dimension = .twoDimensionalOrthogonalSector ∨
          dimension = .threeDimensionalOrthogonalSector) ∧
          regime = physicalLocalizationRegimeAt source
  localizedAsymptoticAt := fun flow selected regime =>
    flow = physicalLocalizationFlowAt source ∧
      selected = physicalLocalizationVariableAt source ∧
        regime = physicalLocalizationRegimeAt source ∧
          (physicalLocalizationReadoutAt source).betaTwoDimensions < 0
  diffusiveAsymptoticAt := fun flow selected dimension regime =>
    flow = physicalLocalizationFlowAt source ∧
      selected = physicalLocalizationVariableAt source ∧
        dimension = .threeDimensionalOrthogonalSector ∧
          regime = physicalLocalizationRegimeAt source ∧
            0 < (physicalLocalizationReadoutAt source).betaThreeDimensionsAboveSeparator
  twoDimensionalNegativeFlowAt := fun flow selected dimension regime =>
    flow = physicalLocalizationFlowAt source ∧
      selected = physicalLocalizationVariableAt source ∧
        dimension = .twoDimensionalOrthogonalSector ∧
          regime = physicalLocalizationRegimeAt source ∧
            (physicalLocalizationReadoutAt source).betaTwoDimensions < 0
  twoDimensionalLocalizedBranchAt := fun selected dimension regime =>
    selected = physicalLocalizationVariableAt source ∧
      dimension = .twoDimensionalOrthogonalSector ∧
        regime = physicalLocalizationRegimeAt source
  threeDimensionalUnstableSeparatorAt := fun flow separator dimension regime =>
    flow = physicalLocalizationFlowAt source ∧
      separator = physicalLocalizationSeparatorAt source ∧
        dimension = .threeDimensionalOrthogonalSector ∧
          regime = physicalLocalizationRegimeAt source ∧
            (physicalLocalizationReadoutAt source).betaThreeDimensionsBelowSeparator < 0 ∧
              0 < (physicalLocalizationReadoutAt source).betaThreeDimensionsAboveSeparator
  conclusionScopeRetainedAt := fun system regime =>
    system = physicalLocalizationSystemAt source ∧
      regime = physicalLocalizationRegimeAt source
  microscopicOneParameterDerivationEstablishedAt := fun system regime =>
    system = physicalLocalizationSystemAt source ∧
      regime = .finiteTemperatureDephasingControl
  unconditionalInfiniteVolumeLocalizationEstablishedAt :=
    fun system dimension regime =>
      system = physicalLocalizationSystemAt source ∧
        dimension = .twoDimensionalOrthogonalSector ∧
          regime = .unsampledWeakDisorderControl
  exactCriticalDataEstablishedAt := fun separator regime =>
    separator = physicalLocalizationSeparatorAt source ∧
      regime = .unsampledWeakDisorderControl

noncomputable def physicalAALRContext :=
  physicalLocalizationContextAt .abrahamsAndersonLicciardelloRamakrishnan1979

noncomputable def physicalMacKinnonKramerContext :=
  physicalLocalizationContextAt .macKinnonKramer1981

noncomputable def physicalLocalizationModelAt
    (source : PhysicalLocalizationSource) :
    OneParameterLocalizationScalingModel
      PhysicalLocalizationSystem PhysicalLocalizationScale
        PhysicalLocalizationVariable PhysicalLocalizationFlow
          PhysicalLocalizationDimension PhysicalLocalizationSeparator
            PhysicalLocalizationRegime :=
  (physicalLocalizationContextAt source).selectedModel

noncomputable def physicalAALRModel :=
  physicalLocalizationModelAt .abrahamsAndersonLicciardelloRamakrishnan1979

noncomputable def physicalMacKinnonKramerModel :=
  physicalLocalizationModelAt .macKinnonKramer1981

def PhysicalSourceLocalizationScalingAt
    (source : PhysicalLocalizationSource)
    (readout : PhysicalLocalizationReadout)
    (model : OneParameterLocalizationScalingModel
      PhysicalLocalizationSystem PhysicalLocalizationScale
        PhysicalLocalizationVariable PhysicalLocalizationFlow
          PhysicalLocalizationDimension PhysicalLocalizationSeparator
            PhysicalLocalizationRegime) : Prop :=
  model.system = physicalLocalizationSystemAt source ∧
    model.scalingVariable = physicalLocalizationVariableAt source ∧
      model.flowFunction = physicalLocalizationFlowAt source ∧
        model.unstableSeparator = physicalLocalizationSeparatorAt source ∧
          PhysicalSourceLocalizationReadoutAt source readout ∧
            model.NonvacuousOneParameterLocalizationScalingAt

def physicalLocalizationSourceBridges :
    PhysicalLocalizationSource → List PhysicalLocalizationSourceBridge
  | .abrahamsAndersonLicciardelloRamakrishnan1979 =>
      [.aalrFiniteSampleBoundaryTwistThoulessNumber,
        .aalrConductanceIdentificationIsQualified,
        .aalrOneParameterBlockCompositionIsHypothesized,
        .aalrContinuityAndMonotonicityArePhysicalAssumptions,
        .aalrTwoDimensionalBetaNegativeUnderAssumptions,
        .aalrThreeDimensionalOrderOneUnstableConductance,
        .aalrMeanFreePathRelevanceRemainsUnresolved]
  | .macKinnonKramer1981 =>
      [.macKinnonRecursiveEndToEndResolventLocalizationLength,
        .macKinnonPeriodicTransverseAndersonBar,
        .macKinnonFiniteWidthScalingCollapseIsNumerical,
        .macKinnonTwoDimensionalDisorderSampleBeginsAtFour,
        .macKinnonThreeDimensionalCriticalDisorderSixteenPlusMinusHalf,
        .macKinnonCriticalExponentOnePointTwoPlusMinusPointThree,
        .macKinnonLandauerConductanceReconstructionIsAssumed,
        .macKinnonNoClaimOfRigorousAllDisorderLocalization]

def physicalLocalizationSourceBridgeAt
    (source : PhysicalLocalizationSource)
    (bridge : PhysicalLocalizationSourceBridge) : Prop :=
  bridge ∈ physicalLocalizationSourceBridges source

def physicalLocalizationInterpretationPossibility :
    PossibilityStatusContext
      PhysicalLocalizationInterpretiveClaim PhysicalLocalizationSource where
  consideredPossibleAt := fun claim source =>
    (claim = .microscopicOneParameterClosureRigorouslyDerived ∧
        source = .abrahamsAndersonLicciardelloRamakrishnan1979) ∨
      (claim = .finiteSampleThoulessNumberEqualsMacroscopicConductivity ∧
          source = .abrahamsAndersonLicciardelloRamakrishnan1979) ∨
        (claim = .everyTwoDimensionalDisorderValueNumericallySampled ∧
            source = .macKinnonKramer1981) ∨
          (claim = .fittedCriticalDisorderKnownExactly ∧
              source = .macKinnonKramer1981) ∨
            (claim = .fittedCriticalExponentKnownExactly ∧
                source = .macKinnonKramer1981) ∨
              (claim = .orthogonalClassConclusionCoversAllSymmetryClasses ∧
                  source = .macKinnonKramer1981)

def physicalLocalizationInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalLocalizationInterpretiveClaim PhysicalLocalizationSource where
  establishedAt := fun claim _source =>
    claim = .sourceQualifiedTwoSectorFlowEstablished

theorem physical_aalr_assumed_block_scaling_and_dimensional_flow_are_nonvacuous :
    PhysicalSourceLocalizationScalingAt
      .abrahamsAndersonLicciardelloRamakrishnan1979
        physicalAALRReadout physicalAALRModel := by
  norm_num [PhysicalSourceLocalizationScalingAt,
    OneParameterLocalizationScalingModel.NonvacuousOneParameterLocalizationScalingAt,
    OneParameterLocalizationScalingModel.OneParameterLocalizationScalingResult,
    OneParameterLocalizationScalingModel.FiniteScaleSetup,
    OneParameterLocalizationScalingModel.DistinctDimensionalSectors,
    OneParameterLocalizationScalingModel.ScopeAssessment,
    physicalAALRModel, physicalLocalizationModelAt,
    selectedModel, modelAt, physicalLocalizationContextAt,
    physicalLocalizationReadoutAt, physicalLocalizationSystemAt,
    physicalLocalizationScaleAt, physicalLocalizationVariableAt,
    physicalLocalizationFlowAt, physicalLocalizationSeparatorAt,
    physicalLocalizationRegimeAt, PhysicalSourceLocalizationReadoutAt,
    PhysicalAALRBlockScalingAt, physicalAALRReadout]
  exact ⟨by decide, by decide, by decide⟩

theorem physical_mackinnon_finite_size_scaling_and_dimensional_flow_are_nonvacuous :
    PhysicalSourceLocalizationScalingAt
      .macKinnonKramer1981
        physicalMacKinnonKramerReadout physicalMacKinnonKramerModel := by
  norm_num [PhysicalSourceLocalizationScalingAt,
    OneParameterLocalizationScalingModel.NonvacuousOneParameterLocalizationScalingAt,
    OneParameterLocalizationScalingModel.OneParameterLocalizationScalingResult,
    OneParameterLocalizationScalingModel.FiniteScaleSetup,
    OneParameterLocalizationScalingModel.DistinctDimensionalSectors,
    OneParameterLocalizationScalingModel.ScopeAssessment,
    physicalMacKinnonKramerModel, physicalLocalizationModelAt,
    selectedModel, modelAt, physicalLocalizationContextAt,
    physicalLocalizationReadoutAt, physicalLocalizationSystemAt,
    physicalLocalizationScaleAt, physicalLocalizationVariableAt,
    physicalLocalizationFlowAt, physicalLocalizationSeparatorAt,
    physicalLocalizationRegimeAt, PhysicalSourceLocalizationReadoutAt,
    PhysicalMacKinnonFiniteSizeScalingAt, physicalMacKinnonKramerReadout]
  exact ⟨by decide, by decide, by decide⟩

noncomputable def physicalAALRNoPhaseCoherence :=
  { physicalAALRReadout with phaseCoherent := false }

noncomputable def physicalAALRNoBlockClosure :=
  { physicalAALRReadout with blockClosureAssumed := false }

noncomputable def physicalAALRWrongThoulessNumber :=
  { physicalAALRReadout with dimensionlessConductance := 2 }

noncomputable def physicalMacKinnonUnsampledWeakDisorder :=
  { physicalMacKinnonKramerReadout with selectedDisorder := 2 }

noncomputable def physicalMacKinnonOversizedBar :=
  { physicalMacKinnonKramerReadout with transverseWidth := 64 }

noncomputable def physicalMacKinnonNoTransferRecursion :=
  { physicalMacKinnonKramerReadout with transferRecursionCalculated := false }

noncomputable def physicalMacKinnonNoScalingCollapse :=
  { physicalMacKinnonKramerReadout with finiteSizeCollapseObserved := false }

noncomputable def physicalMacKinnonZeroCriticalUncertainty :=
  { physicalMacKinnonKramerReadout with criticalDisorderUncertainty := 0 }

noncomputable def physicalMacKinnonZeroExponentUncertainty :=
  { physicalMacKinnonKramerReadout with criticalExponentUncertainty := 0 }

theorem thouless_scaling_requires_coherence_block_assumptions_and_correct_normalization :
    PhysicalAALRBlockScalingAt physicalAALRReadout ∧
      ¬PhysicalAALRBlockScalingAt physicalAALRNoPhaseCoherence ∧
        ¬PhysicalAALRBlockScalingAt physicalAALRNoBlockClosure ∧
          ¬PhysicalAALRBlockScalingAt physicalAALRWrongThoulessNumber := by
  norm_num [PhysicalAALRBlockScalingAt, physicalAALRReadout,
    physicalAALRNoPhaseCoherence, physicalAALRNoBlockClosure,
    physicalAALRWrongThoulessNumber]

theorem finite_size_localization_retains_sample_windows_recursions_and_fitted_uncertainty :
    PhysicalMacKinnonFiniteSizeScalingAt physicalMacKinnonKramerReadout ∧
      ¬PhysicalMacKinnonFiniteSizeScalingAt
          physicalMacKinnonUnsampledWeakDisorder ∧
        ¬PhysicalMacKinnonFiniteSizeScalingAt physicalMacKinnonOversizedBar ∧
          ¬PhysicalMacKinnonFiniteSizeScalingAt
              physicalMacKinnonNoTransferRecursion ∧
            ¬PhysicalMacKinnonFiniteSizeScalingAt
                physicalMacKinnonNoScalingCollapse ∧
              ¬PhysicalMacKinnonFiniteSizeScalingAt
                  physicalMacKinnonZeroCriticalUncertainty ∧
                ¬PhysicalMacKinnonFiniteSizeScalingAt
                    physicalMacKinnonZeroExponentUncertainty := by
  norm_num [PhysicalMacKinnonFiniteSizeScalingAt,
    physicalMacKinnonKramerReadout, physicalMacKinnonUnsampledWeakDisorder,
    physicalMacKinnonOversizedBar, physicalMacKinnonNoTransferRecursion,
    physicalMacKinnonNoScalingCollapse,
    physicalMacKinnonZeroCriticalUncertainty,
    physicalMacKinnonZeroExponentUncertainty]

theorem localization_source_overclaims_remain_epistemically_open :
    physicalLocalizationInterpretationPossibility.TentativeAt
          physicalLocalizationInterpretationEstablishment
            .microscopicOneParameterClosureRigorouslyDerived
              .abrahamsAndersonLicciardelloRamakrishnan1979 ∧
      physicalLocalizationInterpretationPossibility.TentativeAt
          physicalLocalizationInterpretationEstablishment
            .finiteSampleThoulessNumberEqualsMacroscopicConductivity
              .abrahamsAndersonLicciardelloRamakrishnan1979 ∧
        physicalLocalizationInterpretationPossibility.TentativeAt
            physicalLocalizationInterpretationEstablishment
              .everyTwoDimensionalDisorderValueNumericallySampled
                .macKinnonKramer1981 ∧
          physicalLocalizationInterpretationPossibility.TentativeAt
              physicalLocalizationInterpretationEstablishment
                .fittedCriticalDisorderKnownExactly
                  .macKinnonKramer1981 ∧
            physicalLocalizationInterpretationPossibility.TentativeAt
                physicalLocalizationInterpretationEstablishment
                  .fittedCriticalExponentKnownExactly
                    .macKinnonKramer1981 ∧
              physicalLocalizationInterpretationPossibility.TentativeAt
                  physicalLocalizationInterpretationEstablishment
                    .orthogonalClassConclusionCoversAllSymmetryClasses
                      .macKinnonKramer1981 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalLocalizationInterpretationPossibility,
    physicalLocalizationInterpretationEstablishment]

theorem localization_scaling_distinguishes_thouless_blocks_anderson_bars_dimensions_mobility_edges_and_source_scope :
    PhysicalSourceLocalizationScalingAt
        .abrahamsAndersonLicciardelloRamakrishnan1979
          physicalAALRReadout physicalAALRModel ∧
      PhysicalSourceLocalizationScalingAt
          .macKinnonKramer1981
            physicalMacKinnonKramerReadout physicalMacKinnonKramerModel ∧
        physicalAALRModel.system ≠ physicalMacKinnonKramerModel.system ∧
          physicalAALRModel.scalingVariable ≠
              physicalMacKinnonKramerModel.scalingVariable ∧
            physicalMacKinnonKramerReadout.sampledTwoDimensionalMinimumDisorder = 4 ∧
              physicalMacKinnonKramerReadout.maximumTwoDimensionalWidth = 32 ∧
                physicalMacKinnonKramerReadout.maximumThreeDimensionalWidth = 7 ∧
                  physicalMacKinnonKramerReadout.criticalDisorderEstimate = 16 ∧
                    physicalMacKinnonKramerReadout.criticalDisorderUncertainty = 1 / 2 ∧
                      physicalMacKinnonKramerReadout.criticalExponentEstimate = 6 / 5 ∧
                        physicalMacKinnonKramerReadout.criticalExponentUncertainty = 3 / 10 ∧
                          physicalLocalizationSourceBridgeAt
                              .abrahamsAndersonLicciardelloRamakrishnan1979
                                .aalrOneParameterBlockCompositionIsHypothesized ∧
                            ¬physicalLocalizationSourceBridgeAt
                                .abrahamsAndersonLicciardelloRamakrishnan1979
                                  .macKinnonRecursiveEndToEndResolventLocalizationLength ∧
                              physicalLocalizationSourceBridgeAt
                                  .macKinnonKramer1981
                                    .macKinnonTwoDimensionalDisorderSampleBeginsAtFour ∧
                                ¬PhysicalAALRBlockScalingAt physicalAALRNoBlockClosure ∧
                                  ¬PhysicalMacKinnonFiniteSizeScalingAt
                                      physicalMacKinnonUnsampledWeakDisorder ∧
                                    ¬PhysicalMacKinnonFiniteSizeScalingAt
                                        physicalMacKinnonZeroCriticalUncertainty ∧
                                      ¬PhysicalMacKinnonFiniteSizeScalingAt
                                          physicalMacKinnonZeroExponentUncertainty := by
  refine ⟨physical_aalr_assumed_block_scaling_and_dimensional_flow_are_nonvacuous,
    physical_mackinnon_finite_size_scaling_and_dimensional_flow_are_nonvacuous,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [physicalLocalizationSourceBridgeAt, physicalLocalizationSourceBridges]
  · simp [physicalLocalizationSourceBridgeAt, physicalLocalizationSourceBridges]
  · simp [physicalLocalizationSourceBridgeAt, physicalLocalizationSourceBridges]
  · exact thouless_scaling_requires_coherence_block_assumptions_and_correct_normalization.2.2.1
  · exact finite_size_localization_retains_sample_windows_recursions_and_fitted_uncertainty.2.1
  · exact finite_size_localization_retains_sample_windows_recursions_and_fitted_uncertainty.2.2.2.2.2.1
  · exact finite_size_localization_retains_sample_windows_recursions_and_fitted_uncertainty.2.2.2.2.2.2

end Countermodels

end OneParameterLocalizationScalingContext

end PhysicsLogic.Framework
