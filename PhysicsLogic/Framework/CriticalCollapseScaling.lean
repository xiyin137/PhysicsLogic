import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Critical-Collapse Threshold Scaling

Choptuik 1993 and Evans-Coleman 1994 independently use the same narrow
technical inference. A one-parameter family of gravitational-collapse
evolutions is valid and scale free in a selected regime. A validated
threshold calculation places one selected evolution below the threshold and
one above it. A paper-local outcome calculation identifies dispersal below
and black-hole formation above. A separate mass calculation supplies the
formed hole's mass, a power-law fit, and a positive exponent. Finally, an
explicit limiting bridge turns that fit into the prediction that the black-
hole mass vanishes as the threshold is approached from above.

Choptuik's equation (12), p. 11, and Evans-Coleman's equation (8) and Fig. 3
independently require a positive-gap mass curve. The value-level component
below proves its one-sided limit from a common relative-error bound, and
then uses a separate physical-family realization to obtain arbitrarily small
positive black-hole masses. That quantified continuum control is a sufficient
reconstruction, not an error bound certified by either paper's finite data.

The proof-free model retains the selected family, parameters, evolutions,
mass, exponent, regime, and every relation family used by the route. Its
source-qualified physical witnesses additionally distinguish Choptuik's
scalar-field discrete echoing from Evans and Coleman's continuously
self-similar radiation fluid. They retain finite numerical fits, the scalar
paper's internally inconsistent printed horizon normalization, the fluid's
sonic regularity and non-asymptotically-flat profile, and the limits of the
papers' universality and naked-singularity interpretations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uFamily uParameter uEvolution uMass uExponent uRegime uTheory uWorld
  uDerivation

/-- One selected family's mass as a function of gap from its actual threshold. -/
structure CriticalThresholdMassCurve where
  massAtGap : Real -> Real
  familyCoefficient : Real
  exponent : Real

namespace CriticalThresholdMassCurve

open Filter Topology

noncomputable section

def positiveGapApproach : Filter Real := nhdsWithin 0 (Set.Ioi 0)

def fittedMass (curve : CriticalThresholdMassCurve) (gap : Real) : Real :=
  curve.familyCoefficient * |gap| ^ curve.exponent

def AbsoluteFitOn (curve : CriticalThresholdMassCurve) (gaps : Set Real)
    (tolerance : Real -> Real) : Prop :=
  forall gap, gap ∈ gaps ->
    |curve.massAtGap gap - curve.fittedMass gap| ≤ tolerance gap

/-- A single neighborhood and error factor, not a separate bound for each gap. -/
def ControlledRelativeFit (curve : CriticalThresholdMassCurve) : Prop :=
  exists radius factor : Real, 0 < radius /\ 0 ≤ factor /\
    forall gap, 0 < gap -> gap < radius ->
      |curve.massAtGap gap - curve.fittedMass gap| ≤
        factor * |curve.fittedMass gap|

def VanishesAtThreshold (curve : CriticalThresholdMassCurve) : Prop :=
  Tendsto curve.massAtGap positiveGapApproach (nhds 0)

def HasPositiveMassFloor (curve : CriticalThresholdMassCurve) : Prop :=
  exists floor : Real, 0 < floor /\
    ∀ᶠ gap in positiveGapApproach, floor ≤ curve.massAtGap gap

def ArbitrarilySmallPositiveMass (curve : CriticalThresholdMassCurve) : Prop :=
  forall epsilon : Real, 0 < epsilon ->
    exists gap : Real, 0 < gap /\ 0 < curve.massAtGap gap /\ curve.massAtGap gap < epsilon

theorem positive_gaps_eventually_lie_below_radius
    (radius : Real) (positive : 0 < radius) :
    ∀ᶠ gap in positiveGapApproach, 0 < gap /\ gap < radius := by
  have above : ∀ᶠ gap : Real in positiveGapApproach, 0 < gap :=
    self_mem_nhdsWithin
  have below : ∀ᶠ gap : Real in positiveGapApproach, gap < radius :=
    (eventually_lt_nhds positive).filter_mono nhdsWithin_le_nhds
  exact above.and below

theorem positive_power_profile_tends_to_zero
    (curve : CriticalThresholdMassCurve) (positive : 0 < curve.exponent) :
    Tendsto curve.fittedMass positiveGapApproach (nhds 0) := by
  have power : Tendsto (fun gap : Real => |gap| ^ curve.exponent)
      positiveGapApproach (nhds (|0| ^ curve.exponent)) :=
    ((continuous_abs.rpow_const (fun _ => Or.inr positive.le)).tendsto (0 : Real)).mono_left
      nhdsWithin_le_nhds
  simpa [fittedMass, Real.zero_rpow positive.ne'] using
    power.const_mul curve.familyCoefficient

theorem controlled_relative_fit_forces_zero_threshold_mass
    (curve : CriticalThresholdMassCurve) (positive : 0 < curve.exponent)
    (control : curve.ControlledRelativeFit) : curve.VanishesAtThreshold := by
  rcases control with ⟨radius, factor, radiusPositive, _factorNonnegative, control⟩
  have power := curve.positive_power_profile_tends_to_zero positive
  have upper : Tendsto (fun gap => (factor + 1) * |curve.fittedMass gap|)
      positiveGapApproach (nhds 0) := by
    simpa using power.abs.const_mul (factor + 1)
  apply Metric.tendsto_nhds.mpr
  intro epsilon epsilonPositive
  have small := upper.eventually (gt_mem_nhds epsilonPositive)
  filter_upwards [positive_gaps_eventually_lie_below_radius radius radiusPositive, small]
    with gap domain small
  rw [Real.dist_eq, sub_zero]
  calc
    |curve.massAtGap gap| ≤
        |curve.massAtGap gap - curve.fittedMass gap| + |curve.fittedMass gap| :=
      by simpa only [sub_add_cancel, Real.norm_eq_abs] using
        norm_add_le (curve.massAtGap gap - curve.fittedMass gap) (curve.fittedMass gap)
    _ ≤ factor * |curve.fittedMass gap| + |curve.fittedMass gap| :=
      by linarith [control gap domain.1 domain.2]
    _ = (factor + 1) * |curve.fittedMass gap| := by ring
    _ < epsilon := small

theorem vanishing_mass_excludes_a_positive_mass_floor
    (curve : CriticalThresholdMassCurve) (limit : curve.VanishesAtThreshold) :
    ¬curve.HasPositiveMassFloor := by
  rintro ⟨floor, positive, lower⟩
  have upper := limit.eventually (gt_mem_nhds positive)
  haveI : positiveGapApproach.NeBot := by unfold positiveGapApproach; infer_instance
  obtain ⟨gap, bound⟩ := (lower.and upper).exists
  exact (not_lt_of_ge bound.1) bound.2

theorem vanishing_mass_supplies_small_positive_gaps
    (curve : CriticalThresholdMassCurve) (limit : curve.VanishesAtThreshold)
    (radius epsilon : Real) (radiusPositive : 0 < radius)
    (epsilonPositive : 0 < epsilon) :
    exists gap : Real, 0 < gap /\ gap < radius /\ |curve.massAtGap gap| < epsilon := by
  have small := (Metric.tendsto_nhds.mp limit) epsilon epsilonPositive
  haveI : positiveGapApproach.NeBot := by unfold positiveGapApproach; infer_instance
  obtain ⟨gap, domain, small⟩ :=
    ((positive_gaps_eventually_lie_below_radius radius radiusPositive).and small).exists
  exact ⟨gap, domain.1, domain.2, by simpa [Real.dist_eq] using small⟩

end
end CriticalThresholdMassCurve

/--
Physical identification for one selected family and regime. The ideal
apparent-horizon radius uses G=c=1; it is not a finite polar-slice estimator.
No equation of motion, existence theorem, mass limit, or small hole is stored.
-/
structure CriticalCollapseMassFamily
    (Parameter : Type uParameter) (Evolution : Type uEvolution) (Mass : Type uMass) where
  curve : CriticalThresholdMassCurve
  criticalValue : Real
  parameterValue : Parameter -> Real
  evolutionAt : Evolution -> Parameter -> Prop
  aboveThreshold : Parameter -> Prop
  formsBlackHole : Evolution -> Prop
  blackHoleMassAt : Evolution -> Mass -> Prop
  massValue : Mass -> Real
  apparentHorizonRadius : Evolution -> Real

namespace CriticalCollapseMassFamily

variable {Parameter : Type uParameter} {Evolution : Type uEvolution} {Mass : Type uMass}

def NearThresholdRealization
    (family : CriticalCollapseMassFamily Parameter Evolution Mass) : Prop :=
  exists radius : Real, 0 < radius /\
    forall gap : Real, 0 < gap -> gap < radius ->
      exists parameter : Parameter, exists evolution : Evolution, exists mass : Mass,
        family.parameterValue parameter = family.criticalValue + gap /\
          family.evolutionAt evolution parameter /\
          family.aboveThreshold parameter /\
          family.formsBlackHole evolution /\
          family.blackHoleMassAt evolution mass /\
          family.massValue mass = family.curve.massAtGap gap /\
          2 * family.massValue mass = family.apparentHorizonRadius evolution /\
          0 < family.massValue mass

def ArbitrarilySmallBlackHoles
    (family : CriticalCollapseMassFamily Parameter Evolution Mass) : Prop :=
  forall epsilon : Real, 0 < epsilon ->
    exists parameter : Parameter, exists evolution : Evolution, exists mass : Mass,
      family.criticalValue < family.parameterValue parameter /\
        family.evolutionAt evolution parameter /\
        family.aboveThreshold parameter /\
        family.formsBlackHole evolution /\
        family.blackHoleMassAt evolution mass /\
        2 * family.massValue mass = family.apparentHorizonRadius evolution /\
        0 < family.massValue mass /\ family.massValue mass < epsilon

/-- Actual limit and arbitrarily small positive physical objects, not an unused implication. -/
def NonvacuousThresholdMassScalingAt
    (family : CriticalCollapseMassFamily Parameter Evolution Mass) : Prop :=
  0 < family.curve.familyCoefficient /\ 0 < family.curve.exponent /\
    family.curve.VanishesAtThreshold /\ family.ArbitrarilySmallBlackHoles /\
      ¬family.curve.HasPositiveMassFloor

theorem physical_family_and_mass_limit_give_arbitrarily_small_black_holes
    (family : CriticalCollapseMassFamily Parameter Evolution Mass)
    (realization : family.NearThresholdRealization)
    (limit : family.curve.VanishesAtThreshold) : family.ArbitrarilySmallBlackHoles := by
  rcases realization with ⟨radius, positiveRadius, realization⟩
  intro epsilon positiveEpsilon
  obtain ⟨gap, positiveGap, smallGap, smallMass⟩ :=
    family.curve.vanishing_mass_supplies_small_positive_gaps
      limit radius epsilon positiveRadius positiveEpsilon
  obtain ⟨parameter, evolution, mass, parameterValue, evolves, above,
    forms, massReadout, curveValue, horizon, positiveMass⟩ :=
    realization gap positiveGap smallGap
  refine ⟨parameter, evolution, mass, ?_, evolves, above, forms, massReadout,
    horizon, positiveMass, ?_⟩
  · rw [parameterValue]
    linarith
  · rw [← curveValue, abs_of_pos positiveMass] at smallMass
    exact smallMass

theorem controlled_scaling_and_realization_give_nonvacuous_threshold_masses
    (family : CriticalCollapseMassFamily Parameter Evolution Mass)
    (coefficientPositive : 0 < family.curve.familyCoefficient)
    (exponentPositive : 0 < family.curve.exponent)
    (control : family.curve.ControlledRelativeFit)
    (realization : family.NearThresholdRealization) :
    family.NonvacuousThresholdMassScalingAt := by
  have limit := family.curve.controlled_relative_fit_forces_zero_threshold_mass
    exponentPositive control
  exact ⟨coefficientPositive, exponentPositive, limit,
    family.physical_family_and_mass_limit_give_arbitrarily_small_black_holes realization limit,
    family.curve.vanishing_mass_excludes_a_positive_mass_floor limit⟩

end CriticalCollapseMassFamily

/--
The exact selected data constrained by a critical-collapse scaling route.
This proof-free type contains neither a threshold calculation nor a scaling
output, so selecting its values does not establish the phenomenon.
-/
structure CriticalCollapseScalingStructuralConstraint
    (Family : Type uFamily)
    (Parameter : Type uParameter)
    (Evolution : Type uEvolution)
    (Mass : Type uMass)
    (Exponent : Type uExponent)
    (Regime : Type uRegime) where
  family : Family
  threshold : Parameter
  subcriticalParameter : Parameter
  supercriticalParameter : Parameter
  subcriticalEvolution : Evolution
  supercriticalEvolution : Evolution
  fittedBlackHoleMass : Mass
  exponent : Exponent
  regime : Regime

/--
The selected threshold-separated evolutions and positive mass-scaling result.
The distinct type keeps the explanandum separate from the constraint and
paper-local derivation used to obtain it.
-/
structure SelectedCriticalCollapseScalingPhenomenon
    (Family : Type uFamily)
    (Parameter : Type uParameter)
    (Evolution : Type uEvolution)
    (Mass : Type uMass)
    (Exponent : Type uExponent)
    (Regime : Type uRegime) where
  family : Family
  threshold : Parameter
  subcriticalParameter : Parameter
  supercriticalParameter : Parameter
  subcriticalEvolution : Evolution
  supercriticalEvolution : Evolution
  fittedBlackHoleMass : Mass
  exponent : Exponent
  regime : Regime

/-- Exact proof-free data used by one critical-collapse scaling route. -/
structure CriticalCollapseScalingModel
    (Family : Type uFamily)
    (Parameter : Type uParameter)
    (Evolution : Type uEvolution)
    (Mass : Type uMass)
    (Exponent : Type uExponent)
    (Regime : Type uRegime) where
  family : Family
  threshold : Parameter
  subcriticalParameter : Parameter
  supercriticalParameter : Parameter
  subcriticalEvolution : Evolution
  supercriticalEvolution : Evolution
  fittedBlackHoleMass : Mass
  exponent : Exponent
  regime : Regime
  evolutionAt : Evolution -> Family -> Parameter -> Prop
  validAt : Family -> Regime -> Prop
  scaleFreeAt : Family -> Regime -> Prop
  belowThreshold : Parameter -> Parameter -> Prop
  aboveThreshold : Parameter -> Parameter -> Prop
  dispersesAt : Evolution -> Regime -> Prop
  formsBlackHoleAt : Evolution -> Regime -> Prop
  blackHoleMassAt : Evolution -> Mass -> Regime -> Prop
  thresholdSearchValidatedAt : Family -> Parameter -> Regime -> Prop
  powerLawFitAt : Family -> Parameter -> Exponent -> Regime -> Prop
  positiveExponent : Exponent -> Prop
  vanishingMassAtThreshold : Family -> Parameter -> Regime -> Prop

/--
Proof-free source constraint for one paper-local critical-collapse scaling
derivation. It retains the exact model, a typed derivation token, and a
proposition-valued interpretation of that token, but no proof that the
derivation obtains and no scaling output.
-/
structure CriticalCollapseScalingSourceConstraint
    (Family : Type uFamily)
    (Parameter : Type uParameter)
    (Evolution : Type uEvolution)
    (Mass : Type uMass)
    (Exponent : Type uExponent)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    CriticalCollapseScalingModel
      Family Parameter Evolution Mass Exponent Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

structure CriticalCollapseScalingTheory
    (Theory : Type uTheory)
    (Family : Type uFamily)
    (Parameter : Type uParameter)
    (Evolution : Type uEvolution)
    (Mass : Type uMass)
    (Exponent : Type uExponent)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    CriticalCollapseScalingModel
      Family Parameter Evolution Mass Exponent Regime

structure CriticalCollapseScalingWorld
    (World : Type uWorld)
    (Family : Type uFamily)
    (Parameter : Type uParameter)
    (Evolution : Type uEvolution)
    (Mass : Type uMass)
    (Exponent : Type uExponent)
    (Regime : Type uRegime) where
  world : World
  model :
    CriticalCollapseScalingModel
      Family Parameter Evolution Mass Exponent Regime

inductive CriticalCollapseScalingClaim where
  | selectedCriticalCollapseScalingSemantics
  | selectedRegimeValidity
  | selectedScaleFreeCollapseFamily
  | thresholdSetup
  | thresholdOutcomeCalculation
  | subcriticalDispersal
  | supercriticalBlackHoleFormation
  | massScalingCalculation
  | selectedBlackHoleMass
  | powerLawScaling
  | positiveScalingExponent
  | vanishingMassBridge
  | vanishingMassAtThreshold
  | routeApplicable
  | establishedCriticalCollapseScaling
  | nonvacuousCriticalCollapseScaling
deriving DecidableEq, Repr

structure CriticalCollapseScalingInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Family : Type uFamily)
    (Parameter : Type uParameter)
    (Evolution : Type uEvolution)
    (Mass : Type uMass)
    (Exponent : Type uExponent)
    (Regime : Type uRegime) where
  theoryUsesCriticalCollapseModel :
    Theory ->
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime ->
      Prop
  criticalCollapseModelRepresentsWorld :
    CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      CriticalCollapseScalingModel
          Family Parameter Evolution Mass Exponent Regime ->
        CriticalCollapseScalingClaim -> Prop
  physicalClaim :
    World ->
      CriticalCollapseScalingModel
          Family Parameter Evolution Mass Exponent Regime ->
        CriticalCollapseScalingClaim -> Prop

/--
Paper-local objects and relation families together with one exact selection.
No field supplies a proof of setup, a numerical calculation, or a conclusion.
-/
structure CriticalCollapseScalingContext
    (Family : Type uFamily)
    (Parameter : Type uParameter)
    (Evolution : Type uEvolution)
    (Mass : Type uMass)
    (Exponent : Type uExponent)
    (Regime : Type uRegime) where
  selectedFamily : Family
  selectedThreshold : Parameter
  selectedSubcriticalParameter : Parameter
  selectedSupercriticalParameter : Parameter
  selectedSubcriticalEvolution : Evolution
  selectedSupercriticalEvolution : Evolution
  selectedFittedBlackHoleMass : Mass
  selectedExponent : Exponent
  selectedRegime : Regime
  evolutionAt : Evolution -> Family -> Parameter -> Prop
  validAt : Family -> Regime -> Prop
  scaleFreeAt : Family -> Regime -> Prop
  belowThreshold : Parameter -> Parameter -> Prop
  aboveThreshold : Parameter -> Parameter -> Prop
  dispersesAt : Evolution -> Regime -> Prop
  formsBlackHoleAt : Evolution -> Regime -> Prop
  blackHoleMassAt : Evolution -> Mass -> Regime -> Prop
  thresholdSearchValidatedAt : Family -> Parameter -> Regime -> Prop
  powerLawFitAt : Family -> Parameter -> Exponent -> Regime -> Prop
  positiveExponent : Exponent -> Prop
  vanishingMassAtThreshold : Family -> Parameter -> Regime -> Prop

namespace CriticalCollapseScalingModel

variable
  {Family : Type uFamily}
  {Parameter : Type uParameter}
  {Evolution : Type uEvolution}
  {Mass : Type uMass}
  {Exponent : Type uExponent}
  {Regime : Type uRegime}

/-- The model-native threshold setup, without exact context equality. -/
def ThresholdSetup
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  model.validAt model.family model.regime /\
    model.scaleFreeAt model.family model.regime /\
      model.evolutionAt model.subcriticalEvolution model.family
          model.subcriticalParameter /\
        model.belowThreshold model.subcriticalParameter model.threshold /\
          model.evolutionAt model.supercriticalEvolution model.family
              model.supercriticalParameter /\
            model.aboveThreshold model.supercriticalParameter
                model.threshold /\
              model.thresholdSearchValidatedAt model.family
                model.threshold model.regime

/-- Paper-local threshold-outcome calculation, stated without context equality. -/
def ThresholdOutcomeCalculation
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  model.ThresholdSetup ->
    model.dispersesAt model.subcriticalEvolution model.regime /\
      model.formsBlackHoleAt model.supercriticalEvolution model.regime

/-- Paper-local mass-scaling calculation, stated without context equality. -/
def MassScalingCalculation
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  model.ThresholdSetup ->
    model.blackHoleMassAt model.supercriticalEvolution
        model.fittedBlackHoleMass model.regime /\
      model.powerLawFitAt model.family model.threshold model.exponent
          model.regime /\
        model.positiveExponent model.exponent

/-- Explicit physical bridge from a positive fit to vanishing threshold mass. -/
def VanishingMassBridge
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  model.powerLawFitAt model.family model.threshold model.exponent
      model.regime ->
    model.positiveExponent model.exponent ->
      model.vanishingMassAtThreshold model.family model.threshold
        model.regime

def TechnicalRouteApplicable
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  model.ThresholdSetup /\
    model.ThresholdOutcomeCalculation /\
      model.MassScalingCalculation /\
        model.VanishingMassBridge

def CriticalCollapseScalingResult
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  model.dispersesAt model.subcriticalEvolution model.regime /\
    model.formsBlackHoleAt model.supercriticalEvolution model.regime /\
      model.blackHoleMassAt model.supercriticalEvolution
          model.fittedBlackHoleMass model.regime /\
        model.powerLawFitAt model.family model.threshold model.exponent
            model.regime /\
          model.positiveExponent model.exponent /\
            model.vanishingMassAtThreshold model.family model.threshold
              model.regime

def selectedCriticalCollapseScalingStructuralConstraint
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) :
    CriticalCollapseScalingStructuralConstraint
      Family Parameter Evolution Mass Exponent Regime where
  family := model.family
  threshold := model.threshold
  subcriticalParameter := model.subcriticalParameter
  supercriticalParameter := model.supercriticalParameter
  subcriticalEvolution := model.subcriticalEvolution
  supercriticalEvolution := model.supercriticalEvolution
  fittedBlackHoleMass := model.fittedBlackHoleMass
  exponent := model.exponent
  regime := model.regime

/-- Exact proof-free source constraint selected by a model and derivation. -/
def selectedCriticalCollapseScalingSourceConstraint
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    CriticalCollapseScalingSourceConstraint
      Family Parameter Evolution Mass Exponent Regime Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedCriticalCollapseScalingPhenomenon
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) :
    SelectedCriticalCollapseScalingPhenomenon
      Family Parameter Evolution Mass Exponent Regime where
  family := model.family
  threshold := model.threshold
  subcriticalParameter := model.subcriticalParameter
  supercriticalParameter := model.supercriticalParameter
  subcriticalEvolution := model.subcriticalEvolution
  supercriticalEvolution := model.supercriticalEvolution
  fittedBlackHoleMass := model.fittedBlackHoleMass
  exponent := model.exponent
  regime := model.regime

/-- Exact physical outputs explained by the selected scaling route. -/
def SelectedCriticalCollapseScalingPhenomenonAt
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  model.CriticalCollapseScalingResult

/--
Direct physical content of one completed critical-collapse scaling argument.
Unlike exact selected-record semantics, this proposition drops model equality
while retaining the actual threshold setup and all six realized physical
outputs at one model. It does not store the implication-valued calculations
or limiting bridge used to obtain those outputs.
-/
def NonvacuousCriticalCollapseScalingAt
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  model.ThresholdSetup /\
    model.CriticalCollapseScalingResult

end CriticalCollapseScalingModel

namespace CriticalCollapseScalingContext

variable
  {Family : Type uFamily}
  {Parameter : Type uParameter}
  {Evolution : Type uEvolution}
  {Mass : Type uMass}
  {Exponent : Type uExponent}
  {Regime : Type uRegime}
  (context :
    CriticalCollapseScalingContext
      Family Parameter Evolution Mass Exponent Regime)

/-- The one exact data-only model selected by a paper-local context. -/
def modelAt :
    CriticalCollapseScalingModel
      Family Parameter Evolution Mass Exponent Regime where
  family := context.selectedFamily
  threshold := context.selectedThreshold
  subcriticalParameter := context.selectedSubcriticalParameter
  supercriticalParameter := context.selectedSupercriticalParameter
  subcriticalEvolution := context.selectedSubcriticalEvolution
  supercriticalEvolution := context.selectedSupercriticalEvolution
  fittedBlackHoleMass := context.selectedFittedBlackHoleMass
  exponent := context.selectedExponent
  regime := context.selectedRegime
  evolutionAt := context.evolutionAt
  validAt := context.validAt
  scaleFreeAt := context.scaleFreeAt
  belowThreshold := context.belowThreshold
  aboveThreshold := context.aboveThreshold
  dispersesAt := context.dispersesAt
  formsBlackHoleAt := context.formsBlackHoleAt
  blackHoleMassAt := context.blackHoleMassAt
  thresholdSearchValidatedAt := context.thresholdSearchValidatedAt
  powerLawFitAt := context.powerLawFitAt
  positiveExponent := context.positiveExponent
  vanishingMassAtThreshold := context.vanishingMassAtThreshold

def SelectedCriticalCollapseScalingSemanticsAt
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  model = context.modelAt

def toValidityContext : ValidityContext Family Regime where
  validAt := context.validAt

def ThresholdSetupAt
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  context.SelectedCriticalCollapseScalingSemanticsAt model /\
    model.ThresholdSetup

def ThresholdOutcomeCalculationAt
    (_context :
      CriticalCollapseScalingContext
        Family Parameter Evolution Mass Exponent Regime)
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  model.ThresholdOutcomeCalculation

def MassScalingCalculationAt
    (_context :
      CriticalCollapseScalingContext
        Family Parameter Evolution Mass Exponent Regime)
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  model.MassScalingCalculation

def VanishingMassBridgeAt
    (_context :
      CriticalCollapseScalingContext
        Family Parameter Evolution Mass Exponent Regime)
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  model.VanishingMassBridge

def CriticalCollapseScalingRouteApplicableAt
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  context.ThresholdSetupAt model /\
    context.ThresholdOutcomeCalculationAt model /\
      context.MassScalingCalculationAt model /\
        context.VanishingMassBridgeAt model

/-!
This structural projection is deliberately route-bounded. Satisfaction
requires the exact context-selected model and complete threshold, outcome,
mass-fit, and limiting route. It does not claim a causal mechanism, universal
critical solution, or exact matter-independent exponent.
-/
def toStructuralExplanationContext
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) :
    StructuralExplanationContext
      (CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime)
      (CriticalCollapseScalingStructuralConstraint
        Family Parameter Evolution Mass Exponent Regime)
      (SelectedCriticalCollapseScalingPhenomenon
        Family Parameter Evolution Mass Exponent Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint =
          model.selectedCriticalCollapseScalingStructuralConstraint /\
        regime = model.regime /\
          context.CriticalCollapseScalingRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model /\
      phenomenon = model.selectedCriticalCollapseScalingPhenomenon /\
        regime = model.regime /\
          candidate.SelectedCriticalCollapseScalingPhenomenonAt

/-!
The source-sensitive projection additionally requires one realized typed
paper derivation. The technical route and physical phenomenon remain exactly
those of the ordinary structural projection.
-/
def toSourceStructuralExplanationContext
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime)
      (CriticalCollapseScalingSourceConstraint
        Family Parameter Evolution Mass Exponent Regime Derivation)
      (SelectedCriticalCollapseScalingPhenomenon
        Family Parameter Evolution Mass Exponent Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint =
          model.selectedCriticalCollapseScalingSourceConstraint
            sourceDerivation derivationObtains /\
        regime = model.regime /\
          derivationObtains sourceDerivation /\
            (context.toStructuralExplanationContext model).satisfies
              candidate
                model.selectedCriticalCollapseScalingStructuralConstraint
                  regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Structural explanation by the complete shared technical route. -/
def RouteStructuralCriticalCollapseScalingExplanationAt
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedCriticalCollapseScalingPhenomenon model.regime

/-- Source-sensitive explanation by one typed paper-local derivation. -/
def SourceStructuralCriticalCollapseScalingExplanationAt
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedCriticalCollapseScalingPhenomenon model.regime

def EstablishedCriticalCollapseScalingAt
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  context.SelectedCriticalCollapseScalingSemanticsAt model /\
    model.NonvacuousCriticalCollapseScalingAt

theorem established_critical_collapse_scaling_iff_selected_semantics_and_nonvacuous
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime} :
    context.EstablishedCriticalCollapseScalingAt model ↔
      context.SelectedCriticalCollapseScalingSemanticsAt model /\
        model.NonvacuousCriticalCollapseScalingAt := by
  rfl

def ClaimHoldsAt
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) :
    CriticalCollapseScalingClaim -> Prop
  | .selectedCriticalCollapseScalingSemantics =>
      context.SelectedCriticalCollapseScalingSemanticsAt model
  | .selectedRegimeValidity =>
      model.validAt model.family model.regime
  | .selectedScaleFreeCollapseFamily =>
      model.scaleFreeAt model.family model.regime
  | .thresholdSetup => context.ThresholdSetupAt model
  | .thresholdOutcomeCalculation =>
      context.ThresholdOutcomeCalculationAt model
  | .subcriticalDispersal =>
      model.dispersesAt model.subcriticalEvolution model.regime
  | .supercriticalBlackHoleFormation =>
      model.formsBlackHoleAt model.supercriticalEvolution model.regime
  | .massScalingCalculation => context.MassScalingCalculationAt model
  | .selectedBlackHoleMass =>
      model.blackHoleMassAt model.supercriticalEvolution
        model.fittedBlackHoleMass model.regime
  | .powerLawScaling =>
      model.powerLawFitAt model.family model.threshold model.exponent
        model.regime
  | .positiveScalingExponent => model.positiveExponent model.exponent
  | .vanishingMassBridge => context.VanishingMassBridgeAt model
  | .vanishingMassAtThreshold =>
      model.vanishingMassAtThreshold model.family model.threshold model.regime
  | .routeApplicable =>
      context.CriticalCollapseScalingRouteApplicableAt model
  | .establishedCriticalCollapseScaling =>
      context.EstablishedCriticalCollapseScalingAt model
  | .nonvacuousCriticalCollapseScaling =>
      model.NonvacuousCriticalCollapseScalingAt

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CriticalCollapseScalingInterpretation
        Theory World Family Parameter Evolution Mass Exponent Regime) :
    TheoryModelContext
      (CriticalCollapseScalingWorld
        World Family Parameter Evolution Mass Exponent Regime)
      (CriticalCollapseScalingTheory
        Theory Family Parameter Evolution Mass Exponent Regime)
      (CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime)
      CriticalCollapseScalingClaim Unit where
  modelOf model theory :=
    model = theory.model /\
      context.SelectedCriticalCollapseScalingSemanticsAt model /\
        context.ThresholdSetupAt model /\
          interpretation.theoryUsesCriticalCollapseModel theory.theory model
  represents model world _scope :=
    model = world.model /\
      context.SelectedCriticalCollapseScalingSemanticsAt model /\
        context.ThresholdSetupAt model /\
          interpretation.criticalCollapseModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedCriticalCollapseScalingSemanticsAt model /\
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesCriticalCollapseModel
        theory.theory theory.model /\
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.criticalCollapseModelRepresentsWorld
        world.model world.world /\
      interpretation.physicalClaim world.world world.model claim

def criticalCollapseTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) :
    CriticalCollapseScalingTheory
      Theory Family Parameter Evolution Mass Exponent Regime :=
  { theory := theory, model := model }

def criticalCollapseWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) :
    CriticalCollapseScalingWorld
      World Family Parameter Evolution Mass Exponent Regime :=
  { world := world, model := model }

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CriticalCollapseScalingInterpretation
        Theory World Family Parameter Evolution Mass Exponent Regime)
    (theory : Theory)
    (world : World)
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (criticalCollapseTheoryAt theory model) () /\
    semantics.ModelConclusionsAreWorldSound
      model (criticalCollapseWorldAt world model) ()

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CriticalCollapseScalingInterpretation
        Theory World Family Parameter Evolution Mass Exponent Regime)
    {theory : Theory}
    {world : World}
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (selected : context.SelectedCriticalCollapseScalingSemanticsAt model)
    (setup : context.ThresholdSetupAt model)
    (theoryUse :
      interpretation.theoryUsesCriticalCollapseModel theory model)
    (worldRepresentation :
      interpretation.criticalCollapseModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.ClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      forall claim,
        context.ClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (criticalCollapseTheoryAt theory model) () /\
      semantics.ModelConclusionsAreWorldSound
        model (criticalCollapseWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

def TheoryModelGroundedCriticalCollapseScalingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CriticalCollapseScalingInterpretation
        Theory World Family Parameter Evolution Mass Exponent Regime)
    (theory : Theory)
    (world : World)
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) : Prop :=
  context.EstablishedCriticalCollapseScalingAt model /\
    context.TheoryModelGroundingAt interpretation theory world model

theorem inputs_make_critical_collapse_scaling_route_applicable
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (setup : context.ThresholdSetupAt model)
    (outcomes : context.ThresholdOutcomeCalculationAt model)
    (scaling : context.MassScalingCalculationAt model)
    (limitBridge : context.VanishingMassBridgeAt model) :
    context.CriticalCollapseScalingRouteApplicableAt model :=
  ⟨setup, outcomes, scaling, limitBridge⟩

theorem applicable_route_establishes_critical_collapse_scaling
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (route : context.CriticalCollapseScalingRouteApplicableAt model) :
    context.EstablishedCriticalCollapseScalingAt model := by
  obtain ⟨setup, outcomeCalculation, scalingCalculation, limitBridge⟩ := route
  have outcomes := outcomeCalculation setup.2
  have scaling := scalingCalculation setup.2
  have vanishing := limitBridge scaling.2.1 scaling.2.2
  exact
    ⟨setup.1, setup.2, outcomes.1, outcomes.2, scaling.1,
      scaling.2.1, scaling.2.2, vanishing⟩

/--
The selected route constraint necessitates the exact threshold-scaling
phenomenon. The proof executes the route rather than consuming an established
or nonvacuous endpoint.
-/
theorem selected_critical_collapse_scaling_constraint_necessitates_phenomenon
    (model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime) :
    (context.toStructuralExplanationContext model).ConstraintNecessitates
      model.selectedCriticalCollapseScalingStructuralConstraint
        model.selectedCriticalCollapseScalingPhenomenon model.regime := by
  intro candidate satisfied
  rcases satisfied with
    ⟨candidateEq, _constraintEq, _regimeEq, route⟩
  subst candidate
  rcases route with
    ⟨setup, outcomeCalculation, scalingCalculation, limitBridge⟩
  have outcomes := outcomeCalculation setup.2
  have scaling := scalingCalculation setup.2
  have vanishing := limitBridge scaling.2.1 scaling.2.2
  refine ⟨rfl, rfl, rfl, ?_⟩
  show model.SelectedCriticalCollapseScalingPhenomenonAt
  exact
    ⟨outcomes.1, outcomes.2, scaling.1, scaling.2.1, scaling.2.2,
      vanishing⟩

/-- The raw applicable route structurally explains its selected outputs. -/
theorem applicable_route_realizes_structural_critical_collapse_scaling_explanation
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (route : context.CriticalCollapseScalingRouteApplicableAt model) :
    context.RouteStructuralCriticalCollapseScalingExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedCriticalCollapseScalingStructuralConstraint
        model.selectedCriticalCollapseScalingPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, route⟩
  · exact
      context
        |>.selected_critical_collapse_scaling_constraint_necessitates_phenomenon
          model

/--
A realized paper derivation and the raw applicable route explain the selected
critical-collapse scaling without consuming a terminal shared result.
-/
theorem
    source_derivation_and_applicable_route_realize_structural_critical_collapse_scaling_explanation
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.CriticalCollapseScalingRouteApplicableAt model) :
    context.SourceStructuralCriticalCollapseScalingExplanationAt model
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedCriticalCollapseScalingSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedCriticalCollapseScalingPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized, ⟨rfl, rfl, rfl, route⟩⟩
  · intro candidate satisfied
    exact
      context
        |>.selected_critical_collapse_scaling_constraint_necessitates_phenomenon
          model candidate satisfied.2.2.2.2

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_critical_collapse_scaling_explanation_exposes_derivation
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralCriticalCollapseScalingExplanationAt model
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary selected
critical-collapse scaling explanation.
-/
theorem
    source_structural_critical_collapse_scaling_explanation_entails_ordinary_explanation
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralCriticalCollapseScalingExplanationAt model
        sourceDerivation derivationObtains) :
    context.RouteStructuralCriticalCollapseScalingExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  have ordinarySatisfies := satisfied.2.2.2.2
  exact
    context.applicable_route_realizes_structural_critical_collapse_scaling_explanation
      ordinarySatisfies.2.2.2

/-- Route explanation entails the exact selected scaling outputs. -/
theorem structural_critical_collapse_scaling_explanation_entails_phenomenon
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (explanation :
      context.RouteStructuralCriticalCollapseScalingExplanationAt model) :
    model.SelectedCriticalCollapseScalingPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedCriticalCollapseScalingPhenomenon model.regime
          explanation
  exact obtains.2.2.2

/-- Source-sensitive explanation entails the exact selected outputs. -/
theorem
    source_structural_critical_collapse_scaling_explanation_entails_phenomenon
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralCriticalCollapseScalingExplanationAt model
        sourceDerivation derivationObtains) :
    model.SelectedCriticalCollapseScalingPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedCriticalCollapseScalingPhenomenon model.regime
        explanation
  exact obtains.2.2.2

/--
After the implication-valued calculations and limiting bridge are consumed,
established scaling exposes the complete direct model-native route.
-/
theorem
    established_scaling_exhibits_nonvacuous_critical_collapse_scaling
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (established : context.EstablishedCriticalCollapseScalingAt model) :
    model.NonvacuousCriticalCollapseScalingAt :=
  established.2

theorem positive_power_law_with_bridge_predicts_vanishing_threshold_mass
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (powerLaw :
      model.powerLawFitAt model.family model.threshold model.exponent
        model.regime)
    (positive : model.positiveExponent model.exponent)
    (bridge : context.VanishingMassBridgeAt model) :
    model.vanishingMassAtThreshold model.family model.threshold
      model.regime :=
  bridge powerLaw positive

theorem established_scaling_realizes_every_shared_claim
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (established : context.EstablishedCriticalCollapseScalingAt model) :
    forall claim, context.ClaimHoldsAt model claim := by
  have setup : context.ThresholdSetupAt model :=
    ⟨established.1, established.2.1⟩
  have outcomes : context.ThresholdOutcomeCalculationAt model :=
    fun _setup => ⟨established.2.2.1, established.2.2.2.1⟩
  have scaling : context.MassScalingCalculationAt model :=
    fun _setup =>
      ⟨established.2.2.2.2.1, established.2.2.2.2.2.1,
        established.2.2.2.2.2.2.1⟩
  have limitBridge : context.VanishingMassBridgeAt model :=
    fun _powerLaw _positive => established.2.2.2.2.2.2.2
  have route : context.CriticalCollapseScalingRouteApplicableAt model :=
    ⟨setup, outcomes, scaling, limitBridge⟩
  intro claim
  cases claim with
  | selectedCriticalCollapseScalingSemantics => exact established.1
  | selectedRegimeValidity => exact established.2.1.1
  | selectedScaleFreeCollapseFamily => exact established.2.1.2.1
  | thresholdSetup => exact setup
  | thresholdOutcomeCalculation => exact outcomes
  | subcriticalDispersal => exact established.2.2.1
  | supercriticalBlackHoleFormation => exact established.2.2.2.1
  | massScalingCalculation => exact scaling
  | selectedBlackHoleMass => exact established.2.2.2.2.1
  | powerLawScaling => exact established.2.2.2.2.2.1
  | positiveScalingExponent => exact established.2.2.2.2.2.2.1
  | vanishingMassBridge => exact limitBridge
  | vanishingMassAtThreshold => exact established.2.2.2.2.2.2.2
  | routeApplicable => exact route
  | establishedCriticalCollapseScaling => exact established
  | nonvacuousCriticalCollapseScaling => exact established.2

theorem established_scaling_exposes_selected_semantics
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (established : context.EstablishedCriticalCollapseScalingAt model) :
    context.SelectedCriticalCollapseScalingSemanticsAt model :=
  established.1

theorem established_scaling_exposes_complete_route
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (established : context.EstablishedCriticalCollapseScalingAt model) :
    context.CriticalCollapseScalingRouteApplicableAt model := by
  exact
    ⟨⟨established.1, established.2.1⟩,
      fun _setup => ⟨established.2.2.1, established.2.2.2.1⟩,
      fun _setup =>
        ⟨established.2.2.2.2.1, established.2.2.2.2.2.1,
          established.2.2.2.2.2.2.1⟩,
      fun _powerLaw _positive => established.2.2.2.2.2.2.2⟩

theorem established_scaling_exposes_threshold_setup
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (established : context.EstablishedCriticalCollapseScalingAt model) :
    context.ThresholdSetupAt model :=
  ⟨established.1, established.2.1⟩

theorem established_scaling_exposes_threshold_outcome_calculation
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (established : context.EstablishedCriticalCollapseScalingAt model) :
    context.ThresholdOutcomeCalculationAt model :=
  fun _setup => ⟨established.2.2.1, established.2.2.2.1⟩

theorem established_scaling_exposes_mass_scaling_calculation
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (established : context.EstablishedCriticalCollapseScalingAt model) :
    context.MassScalingCalculationAt model :=
  fun _setup =>
    ⟨established.2.2.2.2.1, established.2.2.2.2.2.1,
      established.2.2.2.2.2.2.1⟩

theorem established_scaling_exposes_vanishing_mass_bridge
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (established : context.EstablishedCriticalCollapseScalingAt model) :
    context.VanishingMassBridgeAt model :=
  fun _powerLaw _positive => established.2.2.2.2.2.2.2

theorem established_scaling_exposes_threshold_outcomes
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (established : context.EstablishedCriticalCollapseScalingAt model) :
    model.dispersesAt model.subcriticalEvolution model.regime /\
      model.formsBlackHoleAt model.supercriticalEvolution model.regime :=
  ⟨established.2.2.1, established.2.2.2.1⟩

theorem established_scaling_exposes_mass_fit_and_positive_exponent
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (established : context.EstablishedCriticalCollapseScalingAt model) :
    model.blackHoleMassAt model.supercriticalEvolution
        model.fittedBlackHoleMass model.regime /\
      model.powerLawFitAt model.family model.threshold model.exponent
          model.regime /\
        model.positiveExponent model.exponent :=
  ⟨established.2.2.2.2.1,
    established.2.2.2.2.2.1,
    established.2.2.2.2.2.2.1⟩

theorem established_scaling_exposes_vanishing_mass_prediction
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (established : context.EstablishedCriticalCollapseScalingAt model) :
    model.vanishingMassAtThreshold model.family model.threshold
      model.regime :=
  established.2.2.2.2.2.2.2

theorem established_scaling_exposes_regime_validity
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (established : context.EstablishedCriticalCollapseScalingAt model) :
    context.toValidityContext.validAt model.family model.regime :=
  by
    have valid := established.2.1.1
    rw [established.1] at valid ⊢
    exact valid

theorem established_scaling_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CriticalCollapseScalingInterpretation
        Theory World Family Parameter Evolution Mass Exponent Regime}
    {theory : Theory}
    {world : World}
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (established : context.EstablishedCriticalCollapseScalingAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedCriticalCollapseScalingAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_scaling_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CriticalCollapseScalingInterpretation
        Theory World Family Parameter Evolution Mass Exponent Regime}
    {theory : Theory}
    {world : World}
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (grounded :
      context.TheoryModelGroundedCriticalCollapseScalingAt
        interpretation theory world model) :
    context.CriticalCollapseScalingRouteApplicableAt model :=
  context.established_scaling_exposes_complete_route grounded.1

theorem grounded_scaling_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CriticalCollapseScalingInterpretation
        Theory World Family Parameter Evolution Mass Exponent Regime}
    {theory : Theory}
    {world : World}
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (grounded :
      context.TheoryModelGroundedCriticalCollapseScalingAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_scaling_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CriticalCollapseScalingInterpretation
        Theory World Family Parameter Evolution Mass Exponent Regime}
    {theory : Theory}
    {world : World}
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (grounded :
      context.TheoryModelGroundedCriticalCollapseScalingAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (criticalCollapseTheoryAt theory model) claim ()) /\
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (criticalCollapseWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_scaling_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (criticalCollapseTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (criticalCollapseWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

theorem grounded_result_transfers_established_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CriticalCollapseScalingInterpretation
        Theory World Family Parameter Evolution Mass Exponent Regime}
    {theory : Theory}
    {world : World}
    {model :
      CriticalCollapseScalingModel
        Family Parameter Evolution Mass Exponent Regime}
    (grounded :
      context.TheoryModelGroundedCriticalCollapseScalingAt
        interpretation theory world model) :
    interpretation.theoryClaim
        theory model .establishedCriticalCollapseScaling /\
      interpretation.physicalClaim
        world model .establishedCriticalCollapseScaling := by
  have transferred :=
    context.grounded_scaling_transfers_all_claims_to_theory_and_world
      grounded .establishedCriticalCollapseScaling
  exact ⟨transferred.1.2, transferred.2.2⟩

end CriticalCollapseScalingContext

namespace CriticalCollapseScalingCountermodels

def emptySetupContext :
    CriticalCollapseScalingContext Unit Unit Unit Unit Unit Unit where
  selectedFamily := ()
  selectedThreshold := ()
  selectedSubcriticalParameter := ()
  selectedSupercriticalParameter := ()
  selectedSubcriticalEvolution := ()
  selectedSupercriticalEvolution := ()
  selectedFittedBlackHoleMass := ()
  selectedExponent := ()
  selectedRegime := ()
  evolutionAt := fun _ _ _ => True
  validAt := fun _ _ => False
  scaleFreeAt := fun _ _ => True
  belowThreshold := fun _ _ => True
  aboveThreshold := fun _ _ => True
  dispersesAt := fun _ _ => True
  formsBlackHoleAt := fun _ _ => True
  blackHoleMassAt := fun _ _ _ => True
  thresholdSearchValidatedAt := fun _ _ _ => True
  powerLawFitAt := fun _ _ _ _ => True
  positiveExponent := fun _ => True
  vanishingMassAtThreshold := fun _ _ _ => True

def emptySetupModel := emptySetupContext.modelAt

theorem implication_valued_calculations_without_setup_are_not_applicable :
    emptySetupContext.ThresholdOutcomeCalculationAt emptySetupModel /\
      emptySetupContext.MassScalingCalculationAt emptySetupModel /\
        emptySetupContext.VanishingMassBridgeAt emptySetupModel /\
          ¬emptySetupContext.CriticalCollapseScalingRouteApplicableAt
            emptySetupModel := by
  constructor
  · intro impossible
    exact False.elim impossible.1
  constructor
  · intro impossible
    exact False.elim impossible.1
  constructor
  · intro _ _
    trivial
  · intro route
    exact route.1.2.1

/--
The paper calculations and limiting bridge are implication-valued contracts.
They can all hold while threshold setup is false, but the direct model-native
scaling result still fails because it separately requires that setup.
-/
theorem
    implication_valued_calculations_without_setup_are_not_directly_nonvacuous :
    emptySetupModel.ThresholdOutcomeCalculation /\
      emptySetupModel.MassScalingCalculation /\
        emptySetupModel.VanishingMassBridge /\
          ¬emptySetupModel.NonvacuousCriticalCollapseScalingAt := by
  constructor
  · intro setup
    exact False.elim setup.1
  constructor
  · intro setup
    exact False.elim setup.1
  constructor
  · intro _powerLaw _positive
    trivial
  · intro direct
    exact direct.1.1

def completeRouteContext :
    CriticalCollapseScalingContext Unit Unit Unit Unit Unit Unit where
  selectedFamily := ()
  selectedThreshold := ()
  selectedSubcriticalParameter := ()
  selectedSupercriticalParameter := ()
  selectedSubcriticalEvolution := ()
  selectedSupercriticalEvolution := ()
  selectedFittedBlackHoleMass := ()
  selectedExponent := ()
  selectedRegime := ()
  evolutionAt := fun _ _ _ => True
  validAt := fun _ _ => True
  scaleFreeAt := fun _ _ => True
  belowThreshold := fun _ _ => True
  aboveThreshold := fun _ _ => True
  dispersesAt := fun _ _ => True
  formsBlackHoleAt := fun _ _ => True
  blackHoleMassAt := fun _ _ _ => True
  thresholdSearchValidatedAt := fun _ _ _ => True
  powerLawFitAt := fun _ _ _ _ => True
  positiveExponent := fun _ => True
  vanishingMassAtThreshold := fun _ _ _ => True

def completeRouteModel := completeRouteContext.modelAt

theorem complete_route_context_has_applicable_route :
    completeRouteContext.CriticalCollapseScalingRouteApplicableAt
      completeRouteModel := by
  apply completeRouteContext
    |>.inputs_make_critical_collapse_scaling_route_applicable
  · simp [completeRouteModel, completeRouteContext,
      CriticalCollapseScalingContext.ThresholdSetupAt,
      CriticalCollapseScalingModel.ThresholdSetup,
      CriticalCollapseScalingContext.SelectedCriticalCollapseScalingSemanticsAt,
      CriticalCollapseScalingContext.modelAt]
  · intro _setup
    exact ⟨trivial, trivial⟩
  · intro _setup
    exact ⟨trivial, trivial, trivial⟩
  · intro _powerLaw _positive
    trivial

theorem complete_route_context_establishes_critical_collapse_scaling :
    completeRouteContext.EstablishedCriticalCollapseScalingAt
      completeRouteModel := by
  apply completeRouteContext
    |>.applicable_route_establishes_critical_collapse_scaling
  exact complete_route_context_has_applicable_route

theorem
    complete_route_context_exhibits_nonvacuous_critical_collapse_scaling :
    completeRouteModel.NonvacuousCriticalCollapseScalingAt :=
  completeRouteContext
    |>.established_scaling_exhibits_nonvacuous_critical_collapse_scaling
      complete_route_context_establishes_critical_collapse_scaling

inductive CollapseFamily where
  | scalarField
  | radiationFluid
  | excluded

inductive CollapseParameter where
  | subcritical
  | threshold
  | supercritical
  | controlBelow
  | controlThreshold
  | controlAbove

inductive CollapseEvolution where
  | dispersal
  | blackHoleFormation
  | controlDispersal
  | controlBlackHole

inductive CollapseMass where
  | positive
  | controlPositive
  | zeroThreshold

inductive CollapseExponent where
  | scalarCritical
  | fluidCritical
  | invalid

inductive CollapseRegime where
  | nearCritical
  | control

def physicalCriticalCollapseContext :
    CriticalCollapseScalingContext
      CollapseFamily CollapseParameter CollapseEvolution CollapseMass
        CollapseExponent CollapseRegime where
  selectedFamily := .scalarField
  selectedThreshold := .threshold
  selectedSubcriticalParameter := .subcritical
  selectedSupercriticalParameter := .supercritical
  selectedSubcriticalEvolution := .dispersal
  selectedSupercriticalEvolution := .blackHoleFormation
  selectedFittedBlackHoleMass := .positive
  selectedExponent := .scalarCritical
  selectedRegime := .nearCritical
  evolutionAt
    | .dispersal, .scalarField, .subcritical => True
    | .blackHoleFormation, .scalarField, .supercritical => True
    | .controlDispersal, .radiationFluid, .controlBelow => True
    | .controlBlackHole, .radiationFluid, .controlAbove => True
    | _, _, _ => False
  validAt
    | .scalarField, .nearCritical => True
    | .radiationFluid, .control => True
    | _, _ => False
  scaleFreeAt
    | .scalarField, .nearCritical => True
    | .radiationFluid, .control => True
    | _, _ => False
  belowThreshold
    | .subcritical, .threshold => True
    | .controlBelow, .controlThreshold => True
    | _, _ => False
  aboveThreshold
    | .supercritical, .threshold => True
    | .controlAbove, .controlThreshold => True
    | _, _ => False
  dispersesAt
    | .dispersal, .nearCritical => True
    | .controlDispersal, .control => True
    | _, _ => False
  formsBlackHoleAt
    | .blackHoleFormation, .nearCritical => True
    | .controlBlackHole, .control => True
    | _, _ => False
  blackHoleMassAt
    | .blackHoleFormation, .positive, .nearCritical => True
    | .controlBlackHole, .controlPositive, .control => True
    | _, _, _ => False
  thresholdSearchValidatedAt
    | .scalarField, .threshold, .nearCritical => True
    | .radiationFluid, .controlThreshold, .control => True
    | _, _, _ => False
  powerLawFitAt
    | .scalarField, .threshold, .scalarCritical, .nearCritical => True
    | .radiationFluid, .controlThreshold, .fluidCritical, .control => True
    | _, _, _, _ => False
  positiveExponent
    | .scalarCritical => True
    | .fluidCritical => True
    | .invalid => False
  vanishingMassAtThreshold
    | .scalarField, .threshold, .nearCritical => True
    | .radiationFluid, .controlThreshold, .control => True
    | _, _, _ => False

def physicalCriticalCollapseModel :=
  physicalCriticalCollapseContext.modelAt

def physicalOutcomesWithoutScalingContext :=
  { physicalCriticalCollapseContext with
      blackHoleMassAt :=
        fun
          | .controlBlackHole, .controlPositive, .control => True
          | _, _, _ => False
      powerLawFitAt :=
        fun
          | .radiationFluid, .controlThreshold, .fluidCritical, .control => True
          | _, _, _, _ => False
      vanishingMassAtThreshold :=
        fun
          | .radiationFluid, .controlThreshold, .control => True
          | _, _, _ => False }

def physicalOutcomesWithoutScalingModel :=
  physicalOutcomesWithoutScalingContext.modelAt

def radiationFluidCollapseControlContext :
    CriticalCollapseScalingContext
      CollapseFamily CollapseParameter CollapseEvolution CollapseMass
        CollapseExponent CollapseRegime :=
  { physicalCriticalCollapseContext with
      selectedFamily := .radiationFluid
      selectedThreshold := .controlThreshold
      selectedSubcriticalParameter := .controlBelow
      selectedSupercriticalParameter := .controlAbove
      selectedSubcriticalEvolution := .controlDispersal
      selectedSupercriticalEvolution := .controlBlackHole
      selectedFittedBlackHoleMass := .controlPositive
      selectedExponent := .fluidCritical
      selectedRegime := .control }

def radiationFluidCollapseControlModel :=
  radiationFluidCollapseControlContext.modelAt

theorem critical_collapse_distinguishes_threshold_sides_evolutions_families_and_controls :
    physicalCriticalCollapseModel.subcriticalParameter ≠
        physicalCriticalCollapseModel.threshold ∧
      physicalCriticalCollapseModel.threshold ≠
          physicalCriticalCollapseModel.supercriticalParameter ∧
        physicalCriticalCollapseModel.subcriticalEvolution ≠
            physicalCriticalCollapseModel.supercriticalEvolution ∧
          physicalCriticalCollapseModel.dispersesAt
              .dispersal .nearCritical ∧
            ¬physicalCriticalCollapseModel.formsBlackHoleAt
                .dispersal .nearCritical ∧
              physicalCriticalCollapseModel.formsBlackHoleAt
                  .blackHoleFormation .nearCritical ∧
                ¬physicalCriticalCollapseModel.dispersesAt
                    .blackHoleFormation .nearCritical ∧
                  physicalOutcomesWithoutScalingContext.ThresholdSetupAt
                      physicalOutcomesWithoutScalingModel ∧
                    physicalOutcomesWithoutScalingContext.ThresholdOutcomeCalculationAt
                          physicalOutcomesWithoutScalingModel ∧
                      ¬physicalOutcomesWithoutScalingContext.MassScalingCalculationAt
                          physicalOutcomesWithoutScalingModel ∧
                        physicalCriticalCollapseContext.EstablishedCriticalCollapseScalingAt
                              physicalCriticalCollapseModel ∧
                          radiationFluidCollapseControlContext.EstablishedCriticalCollapseScalingAt
                                radiationFluidCollapseControlModel := by
  simp [physicalCriticalCollapseModel, physicalCriticalCollapseContext,
    physicalOutcomesWithoutScalingModel, physicalOutcomesWithoutScalingContext,
    radiationFluidCollapseControlModel, radiationFluidCollapseControlContext,
    CriticalCollapseScalingContext.ThresholdSetupAt,
    CriticalCollapseScalingContext.ThresholdOutcomeCalculationAt,
    CriticalCollapseScalingContext.MassScalingCalculationAt,
    CriticalCollapseScalingContext.EstablishedCriticalCollapseScalingAt,
    CriticalCollapseScalingContext.SelectedCriticalCollapseScalingSemanticsAt,
    CriticalCollapseScalingModel.ThresholdSetup,
    CriticalCollapseScalingModel.ThresholdOutcomeCalculation,
    CriticalCollapseScalingModel.MassScalingCalculation,
    CriticalCollapseScalingModel.CriticalCollapseScalingResult,
    CriticalCollapseScalingModel.NonvacuousCriticalCollapseScalingAt,
    CriticalCollapseScalingContext.modelAt]

/--
A completed threshold-scaling result and its full shared route do not
manufacture a paper-local derivation. Thus output-equivalent scalar-field and
radiation-fluid calculations remain source-distinct.
-/
theorem
    completed_scaling_and_route_without_source_derivation_have_no_source_structural_explanation :
    completeRouteContext.EstablishedCriticalCollapseScalingAt
        completeRouteModel /\
      completeRouteContext.CriticalCollapseScalingRouteApplicableAt
          completeRouteModel /\
        ((completeRouteContext.toSourceStructuralExplanationContext
            completeRouteModel () (fun _ : Unit => False))
          |>.phenomenonObtains completeRouteModel
            completeRouteModel.selectedCriticalCollapseScalingPhenomenon
              completeRouteModel.regime) /\
          ¬(completeRouteContext
            |>.SourceStructuralCriticalCollapseScalingExplanationAt
              completeRouteModel () (fun _ : Unit => False)) := by
  have phenomenon :
      (completeRouteContext.toSourceStructuralExplanationContext
          completeRouteModel () (fun _ : Unit => False))
        |>.phenomenonObtains completeRouteModel
          completeRouteModel.selectedCriticalCollapseScalingPhenomenon
            completeRouteModel.regime :=
    ⟨rfl, rfl, rfl,
      complete_route_context_establishes_critical_collapse_scaling.2.2⟩
  refine
    ⟨complete_route_context_establishes_critical_collapse_scaling,
      complete_route_context_has_applicable_route, phenomenon, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

def outcomesWithoutScalingContext :=
  { completeRouteContext with
      blackHoleMassAt := fun _ _ _ => False
      powerLawFitAt := fun _ _ _ _ => False
      positiveExponent := fun _ => False
      vanishingMassAtThreshold := fun _ _ _ => False }

def outcomesWithoutScalingModel := outcomesWithoutScalingContext.modelAt

theorem threshold_separation_does_not_supply_mass_scaling :
    outcomesWithoutScalingContext.ThresholdSetupAt
        outcomesWithoutScalingModel /\
      outcomesWithoutScalingContext.ThresholdOutcomeCalculationAt
          outcomesWithoutScalingModel /\
        outcomesWithoutScalingModel.dispersesAt
            outcomesWithoutScalingModel.subcriticalEvolution
            outcomesWithoutScalingModel.regime /\
          outcomesWithoutScalingModel.formsBlackHoleAt
              outcomesWithoutScalingModel.supercriticalEvolution
              outcomesWithoutScalingModel.regime /\
            ¬outcomesWithoutScalingContext.MassScalingCalculationAt
                outcomesWithoutScalingModel /\
              ¬(outcomesWithoutScalingContext
                |>.CriticalCollapseScalingRouteApplicableAt
                  outcomesWithoutScalingModel) /\
                ¬(outcomesWithoutScalingContext
                  |>.EstablishedCriticalCollapseScalingAt
                    outcomesWithoutScalingModel) := by
  have setup :
      outcomesWithoutScalingContext.ThresholdSetupAt
        outcomesWithoutScalingModel := by
    simp [outcomesWithoutScalingContext, outcomesWithoutScalingModel,
      completeRouteContext, CriticalCollapseScalingContext.ThresholdSetupAt,
      CriticalCollapseScalingModel.ThresholdSetup,
      CriticalCollapseScalingContext.SelectedCriticalCollapseScalingSemanticsAt,
      CriticalCollapseScalingContext.modelAt]
  have outcomes :
      outcomesWithoutScalingContext.ThresholdOutcomeCalculationAt
        outcomesWithoutScalingModel := by
    intro _setup
    exact ⟨trivial, trivial⟩
  have noScaling :
      ¬outcomesWithoutScalingContext.MassScalingCalculationAt
        outcomesWithoutScalingModel := by
    intro scaling
    exact (scaling setup.2).1
  have noRoute :
      ¬outcomesWithoutScalingContext.CriticalCollapseScalingRouteApplicableAt
        outcomesWithoutScalingModel := by
    intro route
    exact noScaling route.2.2.1
  refine ⟨setup, outcomes, trivial, trivial, noScaling, noRoute, ?_⟩
  intro established
  exact established.2.2.2.2.1

def scalingWithoutLimitBridgeContext :=
  { completeRouteContext with
      vanishingMassAtThreshold := fun _ _ _ => False }

def scalingWithoutLimitBridgeModel :=
  scalingWithoutLimitBridgeContext.modelAt

theorem a_positive_power_law_does_not_supply_its_physical_limit_bridge :
    scalingWithoutLimitBridgeContext.ThresholdSetupAt
        scalingWithoutLimitBridgeModel /\
      scalingWithoutLimitBridgeContext.MassScalingCalculationAt
          scalingWithoutLimitBridgeModel /\
        scalingWithoutLimitBridgeModel.powerLawFitAt
            scalingWithoutLimitBridgeModel.family
            scalingWithoutLimitBridgeModel.threshold
            scalingWithoutLimitBridgeModel.exponent
            scalingWithoutLimitBridgeModel.regime /\
          scalingWithoutLimitBridgeModel.positiveExponent
              scalingWithoutLimitBridgeModel.exponent /\
            ¬scalingWithoutLimitBridgeContext.VanishingMassBridgeAt
                scalingWithoutLimitBridgeModel /\
              ¬(scalingWithoutLimitBridgeContext
                |>.CriticalCollapseScalingRouteApplicableAt
                  scalingWithoutLimitBridgeModel) /\
                ¬(scalingWithoutLimitBridgeContext
                  |>.EstablishedCriticalCollapseScalingAt
                    scalingWithoutLimitBridgeModel) := by
  have setup :
      scalingWithoutLimitBridgeContext.ThresholdSetupAt
        scalingWithoutLimitBridgeModel := by
    simp [scalingWithoutLimitBridgeContext,
      scalingWithoutLimitBridgeModel, completeRouteContext,
      CriticalCollapseScalingContext.ThresholdSetupAt,
      CriticalCollapseScalingModel.ThresholdSetup,
      CriticalCollapseScalingContext.SelectedCriticalCollapseScalingSemanticsAt,
      CriticalCollapseScalingContext.modelAt]
  have scaling :
      scalingWithoutLimitBridgeContext.MassScalingCalculationAt
        scalingWithoutLimitBridgeModel := by
    intro _setup
    exact ⟨trivial, trivial, trivial⟩
  have noBridge :
      ¬scalingWithoutLimitBridgeContext.VanishingMassBridgeAt
        scalingWithoutLimitBridgeModel := by
    intro bridge
    exact bridge trivial trivial
  have noRoute :
      ¬(scalingWithoutLimitBridgeContext
        |>.CriticalCollapseScalingRouteApplicableAt
          scalingWithoutLimitBridgeModel) := by
    intro route
    exact noBridge route.2.2.2
  refine ⟨setup, scaling, trivial, trivial, noBridge, noRoute, ?_⟩
  intro established
  exact established.2.2.2.2.2.2.2

theorem completed_scaling_outputs_without_setup_do_not_reconstruct_route :
    emptySetupModel.dispersesAt
        emptySetupModel.subcriticalEvolution emptySetupModel.regime /\
      emptySetupModel.formsBlackHoleAt
          emptySetupModel.supercriticalEvolution emptySetupModel.regime /\
        emptySetupModel.blackHoleMassAt
            emptySetupModel.supercriticalEvolution
            emptySetupModel.fittedBlackHoleMass emptySetupModel.regime /\
          emptySetupModel.powerLawFitAt
              emptySetupModel.family emptySetupModel.threshold
              emptySetupModel.exponent emptySetupModel.regime /\
            emptySetupModel.positiveExponent emptySetupModel.exponent /\
              emptySetupModel.vanishingMassAtThreshold
                  emptySetupModel.family emptySetupModel.threshold
                  emptySetupModel.regime /\
                ¬emptySetupContext.CriticalCollapseScalingRouteApplicableAt
                    emptySetupModel /\
                  ¬emptySetupContext.EstablishedCriticalCollapseScalingAt
                    emptySetupModel := by
  have noRoute :
      ¬emptySetupContext.CriticalCollapseScalingRouteApplicableAt
        emptySetupModel := by
    intro route
    exact route.1.2.1
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, noRoute, ?_⟩
  intro established
  exact established.2.1.1

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def declaredCriticalCollapseInterpretation :
    CriticalCollapseScalingInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit where
  theoryUsesCriticalCollapseModel := fun _ _ => True
  criticalCollapseModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def rejectingCriticalCollapseInterpretation :
    CriticalCollapseScalingInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit where
  theoryUsesCriticalCollapseModel := fun _ _ => False
  criticalCollapseModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_critical_collapse_scaling_does_not_supply_grounding :
    completeRouteContext.EstablishedCriticalCollapseScalingAt
        completeRouteModel /\
      ¬completeRouteContext.TheoryModelGroundingAt
        rejectingCriticalCollapseInterpretation
          TestTheory.selected TestWorld.selected completeRouteModel := by
  refine ⟨complete_route_context_establishes_critical_collapse_scaling, ?_⟩
  intro grounding
  exact grounding.1.1.2.2.2

def selectedGroundingWithoutTechnicalRoute :
    outcomesWithoutScalingContext.TheoryModelGroundingAt
      declaredCriticalCollapseInterpretation
      .selected .selected outcomesWithoutScalingModel := by
  apply
    outcomesWithoutScalingContext.theory_model_inputs_establish_grounding
      declaredCriticalCollapseInterpretation
  · rfl
  · exact threshold_separation_does_not_supply_mass_scaling.1
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_requires_threshold_setup :
    ¬emptySetupContext.TheoryModelGroundingAt
      declaredCriticalCollapseInterpretation
      .selected .selected emptySetupModel := by
  intro grounding
  have setup : emptySetupContext.ThresholdSetupAt emptySetupModel :=
    grounding.1.1.2.2.1
  exact setup.2.1

theorem theory_model_grounding_does_not_supply_scaling_outputs :
    outcomesWithoutScalingContext.TheoryModelGroundingAt
        declaredCriticalCollapseInterpretation
        .selected .selected outcomesWithoutScalingModel /\
      ¬outcomesWithoutScalingModel.CriticalCollapseScalingResult := by
  refine ⟨selectedGroundingWithoutTechnicalRoute, ?_⟩
  intro result
  exact result.2.2.1

theorem theory_model_grounding_does_not_supply_critical_collapse_route :
    outcomesWithoutScalingContext.TheoryModelGroundingAt
        declaredCriticalCollapseInterpretation
        .selected .selected outcomesWithoutScalingModel /\
      ¬outcomesWithoutScalingContext.CriticalCollapseScalingRouteApplicableAt
        outcomesWithoutScalingModel := by
  refine ⟨selectedGroundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact (route.2.2.1 route.1.2).1

theorem
    theory_model_grounding_does_not_supply_nonvacuous_or_established_scaling :
    outcomesWithoutScalingContext.TheoryModelGroundingAt
        declaredCriticalCollapseInterpretation
        .selected .selected outcomesWithoutScalingModel /\
      ¬outcomesWithoutScalingModel.NonvacuousCriticalCollapseScalingAt /\
        ¬outcomesWithoutScalingContext.EstablishedCriticalCollapseScalingAt
          outcomesWithoutScalingModel := by
  refine ⟨selectedGroundingWithoutTechnicalRoute, ?_, ?_⟩
  · intro direct
    exact direct.2.2.2.1
  · intro established
    exact established.2.2.2.2.1

theorem theory_and_world_scaling_claims_do_not_reconstruct_route :
    let semantics :=
      emptySetupContext.toTheoryModelContext
        declaredCriticalCollapseInterpretation
    (forall claim,
      semantics.theoryEntails
          (CriticalCollapseScalingContext.criticalCollapseTheoryAt
            TestTheory.selected emptySetupModel)
          claim () /\
        semantics.trueIn
          (CriticalCollapseScalingContext.criticalCollapseWorldAt
            TestWorld.selected emptySetupModel)
          claim ()) /\
      ¬emptySetupContext.CriticalCollapseScalingRouteApplicableAt
        emptySetupModel := by
  dsimp
  constructor
  · intro _claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro route
    exact route.1.2.1

/-- A fully distinguishable context for auditing every retained component. -/
def selectedSemanticsContext :
    CriticalCollapseScalingContext Bool Bool Bool Bool Bool Bool where
  selectedFamily := false
  selectedThreshold := false
  selectedSubcriticalParameter := false
  selectedSupercriticalParameter := true
  selectedSubcriticalEvolution := false
  selectedSupercriticalEvolution := true
  selectedFittedBlackHoleMass := false
  selectedExponent := false
  selectedRegime := false
  evolutionAt := fun evolution family parameter =>
    (evolution = false /\ family = false /\ parameter = false) \/
      (evolution = true /\ family = false /\ parameter = true)
  validAt := fun family regime => family = false /\ regime = false
  scaleFreeAt := fun family regime => family = false /\ regime = false
  belowThreshold := fun parameter threshold =>
    parameter = false /\ threshold = false
  aboveThreshold := fun parameter threshold =>
    parameter = true /\ threshold = false
  dispersesAt := fun evolution regime =>
    evolution = false /\ regime = false
  formsBlackHoleAt := fun evolution regime =>
    evolution = true /\ regime = false
  blackHoleMassAt := fun evolution mass regime =>
    evolution = true /\ mass = false /\ regime = false
  thresholdSearchValidatedAt := fun family threshold regime =>
    family = false /\ threshold = false /\ regime = false
  powerLawFitAt := fun family threshold exponent regime =>
    family = false /\ threshold = false /\ exponent = false /\
      regime = false
  positiveExponent := fun exponent => exponent = false
  vanishingMassAtThreshold := fun family threshold regime =>
    family = false /\ threshold = false /\ regime = false

def selectedSemanticsModel := selectedSemanticsContext.modelAt

def changedFamilyModel :=
  { selectedSemanticsModel with family := true }
def changedThresholdModel :=
  { selectedSemanticsModel with threshold := true }
def changedSubcriticalParameterModel :=
  { selectedSemanticsModel with subcriticalParameter := true }
def changedSupercriticalParameterModel :=
  { selectedSemanticsModel with supercriticalParameter := false }
def changedSubcriticalEvolutionModel :=
  { selectedSemanticsModel with subcriticalEvolution := true }
def changedSupercriticalEvolutionModel :=
  { selectedSemanticsModel with supercriticalEvolution := false }
def changedFittedMassModel :=
  { selectedSemanticsModel with fittedBlackHoleMass := true }
def changedExponentModel :=
  { selectedSemanticsModel with exponent := true }
def changedRegimeModel :=
  { selectedSemanticsModel with regime := true }

def changedEvolutionAtModel :=
  { selectedSemanticsModel with evolutionAt := fun _ _ _ => True }
def changedValidAtModel :=
  { selectedSemanticsModel with validAt := fun _ _ => True }
def changedScaleFreeAtModel :=
  { selectedSemanticsModel with scaleFreeAt := fun _ _ => True }
def changedBelowThresholdModel :=
  { selectedSemanticsModel with belowThreshold := fun _ _ => True }
def changedAboveThresholdModel :=
  { selectedSemanticsModel with aboveThreshold := fun _ _ => True }
def changedDispersesAtModel :=
  { selectedSemanticsModel with dispersesAt := fun _ _ => True }
def changedFormsBlackHoleAtModel :=
  { selectedSemanticsModel with formsBlackHoleAt := fun _ _ => True }
def changedBlackHoleMassAtModel :=
  { selectedSemanticsModel with blackHoleMassAt := fun _ _ _ => True }
def changedThresholdSearchModel :=
  { selectedSemanticsModel with
      thresholdSearchValidatedAt := fun _ _ _ => True }
def changedPowerLawFitModel :=
  { selectedSemanticsModel with powerLawFitAt := fun _ _ _ _ => True }
def changedPositiveExponentModel :=
  { selectedSemanticsModel with positiveExponent := fun _ => True }
def changedVanishingMassModel :=
  { selectedSemanticsModel with
      vanishingMassAtThreshold := fun _ _ _ => True }

def directChangedEvolutionAtModel :=
  { selectedSemanticsModel with evolutionAt := fun _ _ _ => False }
def directChangedValidAtModel :=
  { selectedSemanticsModel with validAt := fun _ _ => False }
def directChangedScaleFreeAtModel :=
  { selectedSemanticsModel with scaleFreeAt := fun _ _ => False }
def directChangedBelowThresholdModel :=
  { selectedSemanticsModel with belowThreshold := fun _ _ => False }
def directChangedAboveThresholdModel :=
  { selectedSemanticsModel with aboveThreshold := fun _ _ => False }
def directChangedDispersesAtModel :=
  { selectedSemanticsModel with dispersesAt := fun _ _ => False }
def directChangedFormsBlackHoleAtModel :=
  { selectedSemanticsModel with formsBlackHoleAt := fun _ _ => False }
def directChangedBlackHoleMassAtModel :=
  { selectedSemanticsModel with blackHoleMassAt := fun _ _ _ => False }
def directChangedThresholdSearchModel :=
  { selectedSemanticsModel with
      thresholdSearchValidatedAt := fun _ _ _ => False }
def directChangedPowerLawFitModel :=
  { selectedSemanticsModel with powerLawFitAt := fun _ _ _ _ => False }
def directChangedPositiveExponentModel :=
  { selectedSemanticsModel with positiveExponent := fun _ => False }
def directChangedVanishingMassModel :=
  { selectedSemanticsModel with
      vanishingMassAtThreshold := fun _ _ _ => False }

theorem selected_critical_collapse_indices_are_distinct :
    selectedSemanticsModel ≠ changedFamilyModel /\
      selectedSemanticsModel ≠ changedThresholdModel /\
        selectedSemanticsModel ≠ changedSubcriticalParameterModel /\
          selectedSemanticsModel ≠ changedSupercriticalParameterModel /\
            selectedSemanticsModel ≠ changedSubcriticalEvolutionModel /\
              selectedSemanticsModel ≠ changedSupercriticalEvolutionModel /\
                selectedSemanticsModel ≠ changedFittedMassModel /\
                  selectedSemanticsModel ≠ changedExponentModel /\
                    selectedSemanticsModel ≠ changedRegimeModel := by
  have distinct
      (projection :
        CriticalCollapseScalingModel Bool Bool Bool Bool Bool Bool -> Bool)
      (changed :
        CriticalCollapseScalingModel Bool Bool Bool Bool Bool Bool)
      (witness :
        projection selectedSemanticsModel ≠ projection changed) :
      selectedSemanticsModel ≠ changed := by
    intro equality
    exact witness (congrArg projection equality)
  exact
    ⟨distinct (fun model => model.family) changedFamilyModel (by decide),
      distinct (fun model => model.threshold) changedThresholdModel
        (by decide),
      distinct (fun model => model.subcriticalParameter)
        changedSubcriticalParameterModel (by decide),
      distinct (fun model => model.supercriticalParameter)
        changedSupercriticalParameterModel (by decide),
      distinct (fun model => model.subcriticalEvolution)
        changedSubcriticalEvolutionModel (by decide),
      distinct (fun model => model.supercriticalEvolution)
        changedSupercriticalEvolutionModel (by decide),
      distinct (fun model => model.fittedBlackHoleMass)
        changedFittedMassModel (by decide),
      distinct (fun model => model.exponent) changedExponentModel
        (by decide),
      distinct (fun model => model.regime) changedRegimeModel
        (by decide)⟩

private theorem changed_relation_is_not_selected
    (changed :
      CriticalCollapseScalingModel Bool Bool Bool Bool Bool Bool)
    (observe :
      CriticalCollapseScalingModel Bool Bool Bool Bool Bool Bool -> Prop)
    (changedTrue : observe changed)
    (selectedFalse : ¬observe selectedSemanticsModel) :
    ¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
      changed := by
  intro selected
  have observed := congrArg observe selected
  exact selectedFalse (Eq.mp observed changedTrue)

theorem selected_critical_collapse_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
        changedEvolutionAtModel) /\
      (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
        changedValidAtModel) /\
      (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
        changedScaleFreeAtModel) /\
      (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
        changedBelowThresholdModel) /\
      (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
        changedAboveThresholdModel) /\
      (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
        changedDispersesAtModel) /\
      (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
        changedFormsBlackHoleAtModel) /\
      (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
        changedBlackHoleMassAtModel) /\
      (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
        changedThresholdSearchModel) /\
      (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
        changedPowerLawFitModel) /\
      (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
        changedPositiveExponentModel) /\
      (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
        changedVanishingMassModel) := by
  exact
    ⟨changed_relation_is_not_selected changedEvolutionAtModel
        (fun model => model.evolutionAt true true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          CriticalCollapseScalingContext.modelAt]),
      changed_relation_is_not_selected changedValidAtModel
        (fun model => model.validAt true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          CriticalCollapseScalingContext.modelAt]),
      changed_relation_is_not_selected changedScaleFreeAtModel
        (fun model => model.scaleFreeAt true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          CriticalCollapseScalingContext.modelAt]),
      changed_relation_is_not_selected changedBelowThresholdModel
        (fun model => model.belowThreshold true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          CriticalCollapseScalingContext.modelAt]),
      changed_relation_is_not_selected changedAboveThresholdModel
        (fun model => model.aboveThreshold true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          CriticalCollapseScalingContext.modelAt]),
      changed_relation_is_not_selected changedDispersesAtModel
        (fun model => model.dispersesAt true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          CriticalCollapseScalingContext.modelAt]),
      changed_relation_is_not_selected changedFormsBlackHoleAtModel
        (fun model => model.formsBlackHoleAt true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          CriticalCollapseScalingContext.modelAt]),
      changed_relation_is_not_selected changedBlackHoleMassAtModel
        (fun model => model.blackHoleMassAt true true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          CriticalCollapseScalingContext.modelAt]),
      changed_relation_is_not_selected changedThresholdSearchModel
        (fun model => model.thresholdSearchValidatedAt true true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          CriticalCollapseScalingContext.modelAt]),
      changed_relation_is_not_selected changedPowerLawFitModel
        (fun model => model.powerLawFitAt true true true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          CriticalCollapseScalingContext.modelAt]),
      changed_relation_is_not_selected changedPositiveExponentModel
        (fun model => model.positiveExponent true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          CriticalCollapseScalingContext.modelAt]),
      changed_relation_is_not_selected changedVanishingMassModel
        (fun model => model.vanishingMassAtThreshold true true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          CriticalCollapseScalingContext.modelAt])⟩

theorem selected_critical_collapse_model_retains_every_component :
    (selectedSemanticsModel ≠ changedFamilyModel /\
      selectedSemanticsModel ≠ changedThresholdModel /\
        selectedSemanticsModel ≠ changedSubcriticalParameterModel /\
          selectedSemanticsModel ≠ changedSupercriticalParameterModel /\
            selectedSemanticsModel ≠ changedSubcriticalEvolutionModel /\
              selectedSemanticsModel ≠ changedSupercriticalEvolutionModel /\
                selectedSemanticsModel ≠ changedFittedMassModel /\
                  selectedSemanticsModel ≠ changedExponentModel /\
                    selectedSemanticsModel ≠ changedRegimeModel) /\
      ((¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
          changedEvolutionAtModel) /\
        (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
          changedValidAtModel) /\
        (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
          changedScaleFreeAtModel) /\
        (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
          changedBelowThresholdModel) /\
        (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
          changedAboveThresholdModel) /\
        (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
          changedDispersesAtModel) /\
        (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
          changedFormsBlackHoleAtModel) /\
        (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
          changedBlackHoleMassAtModel) /\
        (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
          changedThresholdSearchModel) /\
        (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
          changedPowerLawFitModel) /\
        (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
          changedPositiveExponentModel) /\
        (¬selectedSemanticsContext.SelectedCriticalCollapseScalingSemanticsAt
          changedVanishingMassModel)) :=
  ⟨selected_critical_collapse_indices_are_distinct,
    selected_critical_collapse_relations_are_not_semantically_inert⟩

/--
The retained finite model is a completed threshold-scaling route with
distinct selected subcritical and supercritical branches, not merely a record
used for exact-equality mutation checks.
-/
theorem
    selected_semantics_model_exhibits_nonvacuous_critical_collapse_scaling :
    selectedSemanticsModel.NonvacuousCriticalCollapseScalingAt := by
  simp [CriticalCollapseScalingModel.NonvacuousCriticalCollapseScalingAt,
    CriticalCollapseScalingModel.ThresholdSetup,
    CriticalCollapseScalingModel.CriticalCollapseScalingResult,
    selectedSemanticsModel, selectedSemanticsContext,
    CriticalCollapseScalingContext.modelAt]

/--
Every selected physical datum is consumed by completed threshold scaling, not
merely retained by equality with the context-owned record.
-/
theorem
    all_nine_selected_indices_directly_change_nonvacuous_critical_collapse_scaling :
    selectedSemanticsModel.NonvacuousCriticalCollapseScalingAt /\
      ¬changedFamilyModel.NonvacuousCriticalCollapseScalingAt /\
        ¬changedThresholdModel.NonvacuousCriticalCollapseScalingAt /\
          ¬changedSubcriticalParameterModel.NonvacuousCriticalCollapseScalingAt /\
            ¬changedSupercriticalParameterModel.NonvacuousCriticalCollapseScalingAt /\
              ¬changedSubcriticalEvolutionModel.NonvacuousCriticalCollapseScalingAt /\
                ¬changedSupercriticalEvolutionModel.NonvacuousCriticalCollapseScalingAt /\
                  ¬changedFittedMassModel.NonvacuousCriticalCollapseScalingAt /\
                    ¬changedExponentModel.NonvacuousCriticalCollapseScalingAt /\
                      ¬changedRegimeModel.NonvacuousCriticalCollapseScalingAt := by
  refine
    ⟨selected_semantics_model_exhibits_nonvacuous_critical_collapse_scaling,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [CriticalCollapseScalingModel.NonvacuousCriticalCollapseScalingAt,
      CriticalCollapseScalingModel.ThresholdSetup,
      CriticalCollapseScalingModel.CriticalCollapseScalingResult,
      changedFamilyModel, changedThresholdModel,
      changedSubcriticalParameterModel, changedSupercriticalParameterModel,
      changedSubcriticalEvolutionModel, changedSupercriticalEvolutionModel,
      changedFittedMassModel, changedExponentModel, changedRegimeModel,
      selectedSemanticsModel, selectedSemanticsContext,
      CriticalCollapseScalingContext.modelAt]

/--
Every route-used relation family is also consumed by completed threshold
scaling. Replacing any one family by a false relation destroys the direct
model-native result.
-/
theorem
    all_twelve_relation_families_directly_change_nonvacuous_critical_collapse_scaling :
    selectedSemanticsModel.NonvacuousCriticalCollapseScalingAt /\
      ¬directChangedEvolutionAtModel.NonvacuousCriticalCollapseScalingAt /\
        ¬directChangedValidAtModel.NonvacuousCriticalCollapseScalingAt /\
          ¬directChangedScaleFreeAtModel.NonvacuousCriticalCollapseScalingAt /\
            ¬directChangedBelowThresholdModel.NonvacuousCriticalCollapseScalingAt /\
              ¬directChangedAboveThresholdModel.NonvacuousCriticalCollapseScalingAt /\
                ¬directChangedDispersesAtModel.NonvacuousCriticalCollapseScalingAt /\
                  ¬directChangedFormsBlackHoleAtModel.NonvacuousCriticalCollapseScalingAt /\
                    ¬directChangedBlackHoleMassAtModel.NonvacuousCriticalCollapseScalingAt /\
                      ¬directChangedThresholdSearchModel.NonvacuousCriticalCollapseScalingAt /\
                        ¬directChangedPowerLawFitModel.NonvacuousCriticalCollapseScalingAt /\
                          ¬directChangedPositiveExponentModel.NonvacuousCriticalCollapseScalingAt /\
                            ¬directChangedVanishingMassModel.NonvacuousCriticalCollapseScalingAt := by
  refine
    ⟨selected_semantics_model_exhibits_nonvacuous_critical_collapse_scaling,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [CriticalCollapseScalingModel.NonvacuousCriticalCollapseScalingAt,
      CriticalCollapseScalingModel.ThresholdSetup,
      CriticalCollapseScalingModel.CriticalCollapseScalingResult,
      directChangedEvolutionAtModel, directChangedValidAtModel,
      directChangedScaleFreeAtModel, directChangedBelowThresholdModel,
      directChangedAboveThresholdModel, directChangedDispersesAtModel,
      directChangedFormsBlackHoleAtModel, directChangedBlackHoleMassAtModel,
      directChangedThresholdSearchModel, directChangedPowerLawFitModel,
      directChangedPositiveExponentModel, directChangedVanishingMassModel,
      selectedSemanticsModel, selectedSemanticsContext,
      CriticalCollapseScalingContext.modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalCriticalCollapseSource where
  | choptuik1993AdaptiveMasslessScalar
  | evansColeman1994SelfSimilarRadiationFluid
deriving DecidableEq, Repr

inductive PhysicalCriticalMatterModel where
  | masslessScalarField
  | radiationPerfectFluid
  | hypotheticalOtherMatter
deriving DecidableEq, Repr

inductive PhysicalCriticalSimilarityClass where
  | discretelySelfSimilarEcho
  | continuouslySelfSimilarHomothety
  | noCriticalSimilarity
deriving DecidableEq, Repr

inductive PhysicalCriticalDerivation where
  | adaptiveScalarBinaryThresholdAndFiniteEchoFit
  | radiationSonicBoundaryValueAndFiniteMassFit
deriving DecidableEq, Repr

inductive PhysicalCriticalHorizonNormalization where
  | apparentHorizonTwoMassEqualsRadius
  | sourcePrintedMassEqualsTwiceRadius
  | physicallyCorrectMassEqualsHalfRadius
deriving DecidableEq, Repr

inductive PhysicalCriticalEvidenceRole where
  | adaptiveFiniteDifferenceRun
  | sevenScalarLeastSquaresExponentFits
  | radialTemporalEchoComparison
  | twoResolutionRadiationMassFit
  | radiationSonicRegularityCalculation
  | qualifiedNakedSingularitySuggestion
deriving DecidableEq, Repr

inductive PhysicalCriticalScopeClaim where
  | scalarThresholdAndFiniteMassFit
  | scalarDiscreteEchoEvidence
  | scalarFourFamilyApproximateAgreement
  | printedHorizonFormulaInternallyConflicts
  | radiationEquationOfStateAndStrengthParameter
  | radiationContinuousLocalSimilarity
  | radiationThreePointRegularityEigenvalue
  | radiationNonflatAsymptoticProfile
  | radiationRarefactionAndIntermediateScope
  | radiationFiniteResolutionMassFit
  | radiationQualifiedNakednessSuggestion
  | exactUniversalScalarExponentEstablished
  | scalarExponentEqualsInverseEulerNumber
  | scalarAndRadiationShareIdenticalExponent
  | discreteAndContinuousSimilarityIdentified
  | printedHorizonFormulaPhysicallyCorrect
  | radiationSelfSimilarSolutionGloballyAsymptoticallyFlat
  | radiationLinearStabilityExponentDerived
  | genericCosmicCensorshipViolationEstablished
  | radiationNakedSingularityVisibleAtInfinity
  | finiteFitsProveExactMassScaling
deriving DecidableEq, Repr

structure PhysicalSourceCriticalCollapseReadout where
  source : PhysicalCriticalCollapseSource
  matter : PhysicalCriticalMatterModel
  comparisonMatter : PhysicalCriticalMatterModel
  similarity : PhysicalCriticalSimilarityClass
  comparisonSimilarity : PhysicalCriticalSimilarityClass
  derivation : PhysicalCriticalDerivation
  model :
    CriticalCollapseScalingModel CollapseFamily CollapseParameter
      CollapseEvolution CollapseMass CollapseExponent CollapseRegime
  horizonNormalization : PhysicalCriticalHorizonNormalization
  sourcePrintedHorizonNormalization : PhysicalCriticalHorizonNormalization
  selectedEvidence : PhysicalCriticalEvidenceRole
  comparisonEvidence : PhysicalCriticalEvidenceRole
  spatialDimensionValue : Nat
  scalarInitialFamilyCount : Nat
  scalarExponentFitRowCount : Nat
  thresholdParameterValue : Real
  subcriticalParameterValue : Real
  supercriticalParameterValue : Real
  parameterGapValue : Real
  initialLengthScaleValue : Real
  initialTotalMassValue : Real
  dimensionlessStrengthValue : Real
  radiationPressureValue : Real
  radiationDensityValue : Real
  radiationAdiabaticIndexValue : Real
  apparentHorizonRadiusValue : Real
  physicalHorizonMassValue : Real
  sourcePrintedHorizonMassValue : Real
  familyDependentScalarMassCoefficientValue : Real
  comparisonFamilyScalarMassCoefficientValue : Real
  selectedBlackHoleMassValue : Real
  selectedMassFitPredictionValue : Real
  selectedMassFitResidualValue : Real
  selectedMassFitToleranceValue : Real
  scalarRepresentativeExponentValue : Real
  scalarMinimumExponentValue : Real
  scalarMaximumExponentValue : Real
  scalarExponentEstimateValues : List Real
  scalarExponentSpreadValue : Real
  radialEchoPeriodValue : Real
  temporalEchoPeriodValue : Real
  echoPeriodDifferenceValue : Real
  echoRescalingFactorValue : Real
  observedProfileCycleFractionValue : Real
  minimumFullCycleFractionValue : Real
  adaptiveThresholdRelativePrecisionValue : Real
  radiationCriticalStrengthValue : Real
  radiationMassFitCoefficientValue : Real
  radiationExponentValue : Real
  radiationSimilarityExponentValue : Real
  radiationReportedLapseExponentValue : Real
  radiationExactLapseExponentValue : Real
  radiationLapseExponentToleranceValue : Real
  radiationSonicSimilarityCoordinateValue : Real
  radiationCenterSimilarityCoordinateValue : Real
  radiationOuterMetricValue : Real
  radiationFlatExteriorMetricValue : Real
  radiationOuterMassRadiusRatioValue : Real
  radiationOuterDensityProfileValue : Real
  radiationMinimumBlackHoleMassFractionValue : Real
  radiationMassScalingOrderCount : Nat
  radiationCoarseGridScaleValue : Real
  radiationFineGridScaleValue : Real
  intermediateInnerScaleValue : Real
  intermediateOuterScaleValue : Real
  radiationCurvaturePowerValue : Nat
  radiationCurvatureCoefficientValue : Real
  sphericalSymmetryRetained : Bool
  scaleFreeEinsteinMatterModelRetained : Bool
  adaptiveMeshRefinementRetained : Bool
  binaryThresholdSearchRetained : Bool
  subcriticalDispersalRetained : Bool
  supercriticalBlackHoleFormationRetained : Bool
  apparentHorizonConditionRetained : Bool
  printedHorizonMassFormulaRetained : Bool
  printedHorizonFormulaPhysicallyCorrect : Bool
  physicalHorizonNormalizationRetained : Bool
  finiteNumericalMassFitRetained : Bool
  exactMassLawMathematicallyProved : Bool
  scalarDiscreteSelfSimilarityEvidenceRetained : Bool
  exactDiscreteEchoingMathematicallyProved : Bool
  scalarCrossFamilyProfileComparisonRetained : Bool
  allSevenExponentFitsIdentical : Bool
  exactUniversalScalarExponentEstablished : Bool
  scalarExponentExactlyInverseEulerNumber : Bool
  differentFamiliesRequireScaleRenormalization : Bool
  familyDependentMassCoefficientRetained : Bool
  radiationEquationOfStateRetained : Bool
  radiationDimensionlessStrengthRetained : Bool
  continuousHomotheticSimilarityRetained : Bool
  discreteEchoingClaimedForRadiation : Bool
  centerRegularityRetained : Bool
  outerSimilarityRegularityRetained : Bool
  sonicRegularityRetained : Bool
  similarityExponentSelectedByRegularity : Bool
  ingoingRarefactionWaveRetained : Bool
  innerCollapsingOuterExpandingRegionsRetained : Bool
  intermediateScaleSeparationRetained : Bool
  exactSimilarityPersistsAwayFromThreshold : Bool
  selfSimilarProfileAsymptoticallyFlat : Bool
  asymptoticallyFlatMatchingRequired : Bool
  finiteResolutionComparisonRetained : Bool
  allMatterModelsShareExactExponent : Bool
  linearStabilityExponentDerived : Bool
  nakedSingularitySuggested : Bool
  nakedSingularityMathematicallyEstablished : Bool
  preciselyCriticalInitialDataMeasureZeroAssumed : Bool
  nakedSingularityVisibleAtInfinity : Bool
  genericCosmicCensorshipViolationEstablished : Bool
  infiniteRedshiftQualificationRetained : Bool

noncomputable section

def physicalChoptuik1993ScalarCollapseReadout :
    PhysicalSourceCriticalCollapseReadout where
  source := .choptuik1993AdaptiveMasslessScalar
  matter := .masslessScalarField
  comparisonMatter := .radiationPerfectFluid
  similarity := .discretelySelfSimilarEcho
  comparisonSimilarity := .continuouslySelfSimilarHomothety
  derivation := .adaptiveScalarBinaryThresholdAndFiniteEchoFit
  model := physicalCriticalCollapseModel
  horizonNormalization := .apparentHorizonTwoMassEqualsRadius
  sourcePrintedHorizonNormalization := .sourcePrintedMassEqualsTwiceRadius
  selectedEvidence := .sevenScalarLeastSquaresExponentFits
  comparisonEvidence := .radialTemporalEchoComparison
  spatialDimensionValue := 3
  scalarInitialFamilyCount := 4
  scalarExponentFitRowCount := 7
  thresholdParameterValue := 1
  subcriticalParameterValue := 99 / 100
  supercriticalParameterValue := 101 / 100
  parameterGapValue := 1 / 100
  initialLengthScaleValue := 2
  initialTotalMassValue := 101 / 100
  dimensionlessStrengthValue := 101 / 100
  radiationPressureValue := 1
  radiationDensityValue := 3
  radiationAdiabaticIndexValue := 4 / 3
  apparentHorizonRadiusValue := 2
  physicalHorizonMassValue := 1
  sourcePrintedHorizonMassValue := 4
  familyDependentScalarMassCoefficientValue := 1
  comparisonFamilyScalarMassCoefficientValue := 2
  selectedBlackHoleMassValue := 251 / 1000
  selectedMassFitPredictionValue := 1 / 4
  selectedMassFitResidualValue := 1 / 1000
  selectedMassFitToleranceValue := 1 / 100
  scalarRepresentativeExponentValue := 37 / 100
  scalarMinimumExponentValue := 183 / 500
  scalarMaximumExponentValue := 19 / 50
  scalarExponentEstimateValues :=
    [47 / 125, 93 / 250, 93 / 250, 379 / 1000,
      93 / 250, 183 / 500, 19 / 50]
  scalarExponentSpreadValue := 7 / 500
  radialEchoPeriodValue := 86 / 25
  temporalEchoPeriodValue := 343 / 100
  echoPeriodDifferenceValue := 1 / 100
  echoRescalingFactorValue := 30
  observedProfileCycleFractionValue := 3 / 4
  minimumFullCycleFractionValue := 1
  adaptiveThresholdRelativePrecisionValue := 1 / 1000000000000000
  radiationCriticalStrengthValue := 509414117 / 500000000
  radiationMassFitCoefficientValue := 327 / 100
  radiationExponentValue := 9 / 25
  radiationSimilarityExponentValue := 2297 / 2000
  radiationReportedLapseExponentValue := 129 / 1000
  radiationExactLapseExponentValue := 297 / 2297
  radiationLapseExponentToleranceValue := 1 / 1000
  radiationSonicSimilarityCoordinateValue := 1
  radiationCenterSimilarityCoordinateValue := 0
  radiationOuterMetricValue := 107 / 100
  radiationFlatExteriorMetricValue := 1
  radiationOuterMassRadiusRatioValue := 149 / 2500
  radiationOuterDensityProfileValue := 239 / 25000
  radiationMinimumBlackHoleMassFractionValue := 1 / 1000
  radiationMassScalingOrderCount := 2
  radiationCoarseGridScaleValue := 33 / 10000
  radiationFineGridScaleValue := 1 / 1000
  intermediateInnerScaleValue := 1 / 100
  intermediateOuterScaleValue := 1
  radiationCurvaturePowerValue := 4
  radiationCurvatureCoefficientValue := 256 / 3
  sphericalSymmetryRetained := true
  scaleFreeEinsteinMatterModelRetained := true
  adaptiveMeshRefinementRetained := true
  binaryThresholdSearchRetained := true
  subcriticalDispersalRetained := true
  supercriticalBlackHoleFormationRetained := true
  apparentHorizonConditionRetained := true
  printedHorizonMassFormulaRetained := true
  printedHorizonFormulaPhysicallyCorrect := false
  physicalHorizonNormalizationRetained := true
  finiteNumericalMassFitRetained := true
  exactMassLawMathematicallyProved := false
  scalarDiscreteSelfSimilarityEvidenceRetained := true
  exactDiscreteEchoingMathematicallyProved := false
  scalarCrossFamilyProfileComparisonRetained := true
  allSevenExponentFitsIdentical := false
  exactUniversalScalarExponentEstablished := false
  scalarExponentExactlyInverseEulerNumber := false
  differentFamiliesRequireScaleRenormalization := true
  familyDependentMassCoefficientRetained := true
  radiationEquationOfStateRetained := true
  radiationDimensionlessStrengthRetained := true
  continuousHomotheticSimilarityRetained := true
  discreteEchoingClaimedForRadiation := false
  centerRegularityRetained := true
  outerSimilarityRegularityRetained := true
  sonicRegularityRetained := true
  similarityExponentSelectedByRegularity := true
  ingoingRarefactionWaveRetained := true
  innerCollapsingOuterExpandingRegionsRetained := true
  intermediateScaleSeparationRetained := true
  exactSimilarityPersistsAwayFromThreshold := false
  selfSimilarProfileAsymptoticallyFlat := false
  asymptoticallyFlatMatchingRequired := true
  finiteResolutionComparisonRetained := true
  allMatterModelsShareExactExponent := false
  linearStabilityExponentDerived := false
  nakedSingularitySuggested := true
  nakedSingularityMathematicallyEstablished := false
  preciselyCriticalInitialDataMeasureZeroAssumed := true
  nakedSingularityVisibleAtInfinity := false
  genericCosmicCensorshipViolationEstablished := false
  infiniteRedshiftQualificationRetained := true

def physicalEvansColeman1994RadiationCollapseReadout :
    PhysicalSourceCriticalCollapseReadout :=
  { physicalChoptuik1993ScalarCollapseReadout with
      source := .evansColeman1994SelfSimilarRadiationFluid
      matter := .radiationPerfectFluid
      comparisonMatter := .masslessScalarField
      similarity := .continuouslySelfSimilarHomothety
      comparisonSimilarity := .discretelySelfSimilarEcho
      derivation := .radiationSonicBoundaryValueAndFiniteMassFit
      model := radiationFluidCollapseControlModel
      horizonNormalization := .physicallyCorrectMassEqualsHalfRadius
      sourcePrintedHorizonNormalization :=
        .physicallyCorrectMassEqualsHalfRadius
      selectedEvidence := .twoResolutionRadiationMassFit
      comparisonEvidence := .radiationSonicRegularityCalculation
      thresholdParameterValue := 509414117 / 500000000
      subcriticalParameterValue := 504414117 / 500000000
      supercriticalParameterValue := 514414117 / 500000000
      initialTotalMassValue := 514414117 / 500000000
      dimensionlessStrengthValue := 514414117 / 500000000
      adaptiveMeshRefinementRetained := false
      printedHorizonMassFormulaRetained := false
      scalarDiscreteSelfSimilarityEvidenceRetained := false
      scalarCrossFamilyProfileComparisonRetained := false }

def PhysicalCriticalThresholdAndFiniteMassFitAt
    (readout : PhysicalSourceCriticalCollapseReadout) : Prop :=
  readout.model.NonvacuousCriticalCollapseScalingAt ∧
    readout.spatialDimensionValue = 3 ∧
      readout.sphericalSymmetryRetained = true ∧
        readout.scaleFreeEinsteinMatterModelRetained = true ∧
          readout.binaryThresholdSearchRetained = true ∧
            readout.subcriticalDispersalRetained = true ∧
              readout.supercriticalBlackHoleFormationRetained = true ∧
                readout.subcriticalParameterValue <
                    readout.thresholdParameterValue ∧
                  readout.thresholdParameterValue <
                      readout.supercriticalParameterValue ∧
                    readout.parameterGapValue =
                        readout.supercriticalParameterValue -
                          readout.thresholdParameterValue ∧
                      0 < readout.parameterGapValue ∧
                        0 < readout.initialLengthScaleValue ∧
                          0 < readout.selectedBlackHoleMassValue ∧
                            0 < readout.selectedMassFitPredictionValue ∧
                              readout.selectedMassFitResidualValue =
                                  readout.selectedBlackHoleMassValue -
                                    readout.selectedMassFitPredictionValue ∧
                                0 < readout.selectedMassFitResidualValue ∧
                                  readout.selectedMassFitResidualValue ≤
                                      readout.selectedMassFitToleranceValue ∧
                                    readout.finiteNumericalMassFitRetained = true ∧
                                      readout.exactMassLawMathematicallyProved = false

def PhysicalChoptuikScalarDssEvidenceAt
    (readout : PhysicalSourceCriticalCollapseReadout) : Prop :=
  PhysicalCriticalThresholdAndFiniteMassFitAt readout ∧
    readout.source = .choptuik1993AdaptiveMasslessScalar ∧
      readout.matter = .masslessScalarField ∧
        readout.comparisonMatter = .radiationPerfectFluid ∧
          readout.model = physicalCriticalCollapseModel ∧
            readout.similarity = .discretelySelfSimilarEcho ∧
              readout.comparisonSimilarity =
                  .continuouslySelfSimilarHomothety ∧
                readout.derivation =
                    .adaptiveScalarBinaryThresholdAndFiniteEchoFit ∧
                  readout.selectedEvidence =
                      .sevenScalarLeastSquaresExponentFits ∧
                    readout.comparisonEvidence =
                        .radialTemporalEchoComparison ∧
                      readout.adaptiveMeshRefinementRetained = true ∧
                        readout.scalarInitialFamilyCount = 4 ∧
                          readout.scalarExponentFitRowCount = 7 ∧
                            readout.scalarExponentEstimateValues.length =
                                readout.scalarExponentFitRowCount ∧
                              readout.scalarExponentEstimateValues =
                                  [47 / 125, 93 / 250, 93 / 250, 379 / 1000,
                                    93 / 250, 183 / 500, 19 / 50] ∧
                                readout.scalarMinimumExponentValue = 183 / 500 ∧
                                  readout.scalarMaximumExponentValue = 19 / 50 ∧
                                    readout.scalarMinimumExponentValue <
                                        readout.scalarMaximumExponentValue ∧
                                      readout.scalarExponentSpreadValue =
                                          readout.scalarMaximumExponentValue -
                                            readout.scalarMinimumExponentValue ∧
                                        readout.scalarMinimumExponentValue ≤
                                            readout.scalarRepresentativeExponentValue ∧
                                          readout.scalarRepresentativeExponentValue ≤
                                              readout.scalarMaximumExponentValue ∧
                                            readout.allSevenExponentFitsIdentical = false ∧
                                              readout.radialEchoPeriodValue ≠
                                                  readout.temporalEchoPeriodValue ∧
                                                readout.echoPeriodDifferenceValue =
                                                    readout.radialEchoPeriodValue -
                                                      readout.temporalEchoPeriodValue ∧
                                                  0 < readout.echoPeriodDifferenceValue ∧
                                                    readout.echoRescalingFactorValue = 30 ∧
                                                      readout.observedProfileCycleFractionValue <
                                                          readout.minimumFullCycleFractionValue ∧
                                                        readout.scalarDiscreteSelfSimilarityEvidenceRetained = true ∧
                                                          readout.exactDiscreteEchoingMathematicallyProved = false

def PhysicalChoptuikHorizonPrintAndUniversalityScopeAt
    (readout : PhysicalSourceCriticalCollapseReadout) : Prop :=
  PhysicalChoptuikScalarDssEvidenceAt readout ∧
    readout.horizonNormalization = .apparentHorizonTwoMassEqualsRadius ∧
      readout.sourcePrintedHorizonNormalization =
          .sourcePrintedMassEqualsTwiceRadius ∧
        0 < readout.apparentHorizonRadiusValue ∧
          2 * readout.physicalHorizonMassValue =
              readout.apparentHorizonRadiusValue ∧
            readout.sourcePrintedHorizonMassValue =
                2 * readout.apparentHorizonRadiusValue ∧
              readout.physicalHorizonMassValue ≠
                  readout.sourcePrintedHorizonMassValue ∧
                readout.apparentHorizonConditionRetained = true ∧
                  readout.printedHorizonMassFormulaRetained = true ∧
                    readout.printedHorizonFormulaPhysicallyCorrect = false ∧
                      readout.physicalHorizonNormalizationRetained = true ∧
                        readout.scalarCrossFamilyProfileComparisonRetained = true ∧
                          readout.differentFamiliesRequireScaleRenormalization = true ∧
                            readout.familyDependentMassCoefficientRetained = true ∧
                              readout.familyDependentScalarMassCoefficientValue ≠
                                  readout.comparisonFamilyScalarMassCoefficientValue ∧
                                readout.exactUniversalScalarExponentEstablished = false ∧
                                  readout.scalarExponentExactlyInverseEulerNumber = false

def PhysicalEvansRadiationEquationAndSimilarityAt
    (readout : PhysicalSourceCriticalCollapseReadout) : Prop :=
  PhysicalCriticalThresholdAndFiniteMassFitAt readout ∧
    readout.source = .evansColeman1994SelfSimilarRadiationFluid ∧
      readout.matter = .radiationPerfectFluid ∧
        readout.comparisonMatter = .masslessScalarField ∧
          readout.model = radiationFluidCollapseControlModel ∧
            readout.similarity = .continuouslySelfSimilarHomothety ∧
              readout.comparisonSimilarity = .discretelySelfSimilarEcho ∧
                readout.derivation =
                    .radiationSonicBoundaryValueAndFiniteMassFit ∧
                  readout.selectedEvidence = .twoResolutionRadiationMassFit ∧
                    readout.comparisonEvidence =
                        .radiationSonicRegularityCalculation ∧
                      readout.radiationEquationOfStateRetained = true ∧
                        readout.radiationPressureValue =
                            readout.radiationDensityValue / 3 ∧
                          readout.radiationAdiabaticIndexValue = 4 / 3 ∧
                            readout.radiationDimensionlessStrengthRetained = true ∧
                              readout.dimensionlessStrengthValue =
                                  2 * readout.initialTotalMassValue /
                                    readout.initialLengthScaleValue ∧
                                readout.thresholdParameterValue =
                                    readout.radiationCriticalStrengthValue ∧
                                  readout.radiationCriticalStrengthValue =
                                      509414117 / 500000000 ∧
                                    readout.continuousHomotheticSimilarityRetained = true ∧
                                      readout.discreteEchoingClaimedForRadiation = false

def PhysicalEvansSonicRegularityAndLocalProfileAt
    (readout : PhysicalSourceCriticalCollapseReadout) : Prop :=
  PhysicalEvansRadiationEquationAndSimilarityAt readout ∧
    readout.radiationCenterSimilarityCoordinateValue = 0 ∧
      readout.radiationSonicSimilarityCoordinateValue = 1 ∧
        readout.radiationCenterSimilarityCoordinateValue ≠
            readout.radiationSonicSimilarityCoordinateValue ∧
          readout.centerRegularityRetained = true ∧
            readout.outerSimilarityRegularityRetained = true ∧
              readout.sonicRegularityRetained = true ∧
                readout.similarityExponentSelectedByRegularity = true ∧
                  readout.radiationSimilarityExponentValue = 2297 / 2000 ∧
                    readout.radiationExactLapseExponentValue =
                        1 - 1 / readout.radiationSimilarityExponentValue ∧
                      readout.radiationReportedLapseExponentValue ≠
                          readout.radiationExactLapseExponentValue ∧
                        |readout.radiationReportedLapseExponentValue -
                            readout.radiationExactLapseExponentValue| ≤
                              readout.radiationLapseExponentToleranceValue ∧
                          readout.radiationOuterMetricValue = 107 / 100 ∧
                            readout.radiationFlatExteriorMetricValue = 1 ∧
                              readout.radiationFlatExteriorMetricValue <
                                  readout.radiationOuterMetricValue ∧
                                readout.radiationOuterMassRadiusRatioValue =
                                    149 / 2500 ∧
                                  0 < readout.radiationOuterMassRadiusRatioValue ∧
                                    readout.radiationOuterDensityProfileValue =
                                        239 / 25000 ∧
                                      0 < readout.radiationOuterDensityProfileValue ∧
                                        readout.selfSimilarProfileAsymptoticallyFlat = false ∧
                                          readout.asymptoticallyFlatMatchingRequired = true ∧
                                            readout.radiationCurvaturePowerValue = 4 ∧
                                              readout.radiationCurvatureCoefficientValue = 256 / 3

def PhysicalEvansIntermediateFitAndNakednessScopeAt
    (readout : PhysicalSourceCriticalCollapseReadout) : Prop :=
  PhysicalEvansSonicRegularityAndLocalProfileAt readout ∧
    0 < readout.intermediateInnerScaleValue ∧
      readout.intermediateInnerScaleValue <
          readout.intermediateOuterScaleValue ∧
        readout.ingoingRarefactionWaveRetained = true ∧
          readout.innerCollapsingOuterExpandingRegionsRetained = true ∧
            readout.intermediateScaleSeparationRetained = true ∧
              readout.exactSimilarityPersistsAwayFromThreshold = false ∧
                readout.finiteResolutionComparisonRetained = true ∧
                  0 < readout.radiationFineGridScaleValue ∧
                    readout.radiationFineGridScaleValue <
                        readout.radiationCoarseGridScaleValue ∧
                      readout.radiationMassScalingOrderCount = 2 ∧
                        readout.radiationMinimumBlackHoleMassFractionValue =
                            1 / 1000 ∧
                          readout.radiationMassFitCoefficientValue = 327 / 100 ∧
                            readout.radiationExponentValue = 9 / 25 ∧
                              readout.scalarRepresentativeExponentValue = 37 / 100 ∧
                                readout.radiationExponentValue ≠
                                    readout.scalarRepresentativeExponentValue ∧
                                  readout.allMatterModelsShareExactExponent = false ∧
                                    readout.linearStabilityExponentDerived = false ∧
                                      readout.nakedSingularitySuggested = true ∧
                                        readout.nakedSingularityMathematicallyEstablished = false ∧
                                          readout.preciselyCriticalInitialDataMeasureZeroAssumed = true ∧
                                            readout.nakedSingularityVisibleAtInfinity = false ∧
                                              readout.genericCosmicCensorshipViolationEstablished = false ∧
                                                readout.infiniteRedshiftQualificationRetained = true

def physicalScalarThresholdCollapsedControl :=
  { physicalChoptuik1993ScalarCollapseReadout with
      subcriticalParameterValue := 1 }

def physicalScalarAdaptiveRefinementErasedControl :=
  { physicalChoptuik1993ScalarCollapseReadout with
      adaptiveMeshRefinementRetained := false }

def physicalScalarBinaryThresholdSearchErasedControl :=
  { physicalChoptuik1993ScalarCollapseReadout with
      binaryThresholdSearchRetained := false }

def physicalScalarExactMassFitClaimedControl :=
  { physicalChoptuik1993ScalarCollapseReadout with
      exactMassLawMathematicallyProved := true }

def physicalScalarMassResidualErasedControl :=
  { physicalChoptuik1993ScalarCollapseReadout with
      selectedMassFitResidualValue := 0 }

def physicalScalarHorizonNormalizationReversedControl :=
  { physicalChoptuik1993ScalarCollapseReadout with
      physicalHorizonMassValue := 4 }

def physicalScalarPrintedHorizonIdentifiedWithPhysicalControl :=
  { physicalChoptuik1993ScalarCollapseReadout with
      sourcePrintedHorizonMassValue := 1 }

def physicalScalarPrintedHorizonClaimedCorrectControl :=
  { physicalChoptuik1993ScalarCollapseReadout with
      printedHorizonFormulaPhysicallyCorrect := true }

def physicalScalarSevenFitRowsCollapsedControl :=
  { physicalChoptuik1993ScalarCollapseReadout with
      scalarExponentFitRowCount := 4 }

def physicalScalarAllExponentFitsIdenticalClaimedControl :=
  { physicalChoptuik1993ScalarCollapseReadout with
      allSevenExponentFitsIdentical := true }

def physicalScalarExactUniversalExponentClaimedControl :=
  { physicalChoptuik1993ScalarCollapseReadout with
      exactUniversalScalarExponentEstablished := true }

def physicalScalarInverseEulerExponentClaimedControl :=
  { physicalChoptuik1993ScalarCollapseReadout with
      scalarExponentExactlyInverseEulerNumber := true }

def physicalScalarEchoMeasurementsIdentifiedControl :=
  { physicalChoptuik1993ScalarCollapseReadout with
      temporalEchoPeriodValue := 86 / 25 }

def physicalScalarPartialCycleClaimedFullControl :=
  { physicalChoptuik1993ScalarCollapseReadout with
      observedProfileCycleFractionValue := 1 }

def physicalScalarFamilyMassCoefficientsIdentifiedControl :=
  { physicalChoptuik1993ScalarCollapseReadout with
      comparisonFamilyScalarMassCoefficientValue := 1 }

def physicalRadiationMatterIdentifiedWithScalarControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      matter := .masslessScalarField }

def physicalRadiationDiscreteEchoClaimedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      similarity := .discretelySelfSimilarEcho
      discreteEchoingClaimedForRadiation := true }

def physicalRadiationEquationOfStateCollapsedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      radiationPressureValue := 2 }

def physicalRadiationStrengthNormalizationCollapsedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      dimensionlessStrengthValue := 1 }

def physicalRadiationThresholdValueCollapsedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      radiationCriticalStrengthValue := 1 }

def physicalRadiationCenterRegularityErasedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      centerRegularityRetained := false }

def physicalRadiationOuterRegularityErasedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      outerSimilarityRegularityRetained := false }

def physicalRadiationSonicRegularityErasedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      sonicRegularityRetained := false }

def physicalRadiationSimilarityExponentCollapsedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      radiationSimilarityExponentValue := 1 }

def physicalRadiationRoundedLapseClaimedExactControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      radiationExactLapseExponentValue := 129 / 1000 }

def physicalRadiationOuterProfileClaimedFlatControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      radiationOuterMetricValue := 1
      selfSimilarProfileAsymptoticallyFlat := true }

def physicalRadiationAsymptoticMatchingErasedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      asymptoticallyFlatMatchingRequired := false }

def physicalRadiationRarefactionErasedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      ingoingRarefactionWaveRetained := false }

def physicalRadiationIntermediateScaleCollapsedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      intermediateInnerScaleValue := 1 }

def physicalRadiationExactSimilarityAwayFromThresholdClaimedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      exactSimilarityPersistsAwayFromThreshold := true }

def physicalRadiationFiniteGridScalesIdentifiedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      radiationFineGridScaleValue := 33 / 10000 }

def physicalRadiationMassScalingRangeInflatedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      radiationMassScalingOrderCount := 3 }

def physicalRadiationScalarExponentIdentifiedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      radiationExponentValue := 37 / 100 }

def physicalRadiationAllMatterUniversalExponentClaimedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      allMatterModelsShareExactExponent := true }

def physicalRadiationLinearStabilityCalculationClaimedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      linearStabilityExponentDerived := true }

def physicalRadiationNakedSingularityClaimedProvedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      nakedSingularityMathematicallyEstablished := true }

def physicalRadiationNakedSingularityClaimedVisibleControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      nakedSingularityVisibleAtInfinity := true }

def physicalRadiationGenericCensorshipViolationClaimedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      genericCosmicCensorshipViolationEstablished := true }

def physicalRadiationInfiniteRedshiftQualificationErasedControl :=
  { physicalEvansColeman1994RadiationCollapseReadout with
      infiniteRedshiftQualificationRetained := false }

def physicalCriticalCollapsePossibility :
    PossibilityStatusContext
      PhysicalCriticalScopeClaim PhysicalCriticalCollapseSource where
  consideredPossibleAt claim source :=
    match claim, source with
    | .exactUniversalScalarExponentEstablished,
        .choptuik1993AdaptiveMasslessScalar => True
    | .scalarExponentEqualsInverseEulerNumber,
        .choptuik1993AdaptiveMasslessScalar => True
    | .finiteFitsProveExactMassScaling,
        .choptuik1993AdaptiveMasslessScalar => True
    | .scalarAndRadiationShareIdenticalExponent,
        .evansColeman1994SelfSimilarRadiationFluid => True
    | .radiationLinearStabilityExponentDerived,
        .evansColeman1994SelfSimilarRadiationFluid => True
    | .genericCosmicCensorshipViolationEstablished,
        .evansColeman1994SelfSimilarRadiationFluid => True
    | .radiationNakedSingularityVisibleAtInfinity,
        .evansColeman1994SelfSimilarRadiationFluid => True
    | _, _ => False

def physicalCriticalCollapseEstablishment :
    EstablishmentStatusContext
      PhysicalCriticalScopeClaim PhysicalCriticalCollapseSource where
  establishedAt claim source :=
    match claim, source with
    | .scalarThresholdAndFiniteMassFit,
        .choptuik1993AdaptiveMasslessScalar => True
    | .scalarDiscreteEchoEvidence,
        .choptuik1993AdaptiveMasslessScalar => True
    | .scalarFourFamilyApproximateAgreement,
        .choptuik1993AdaptiveMasslessScalar => True
    | .printedHorizonFormulaInternallyConflicts,
        .choptuik1993AdaptiveMasslessScalar => True
    | .radiationEquationOfStateAndStrengthParameter,
        .evansColeman1994SelfSimilarRadiationFluid => True
    | .radiationContinuousLocalSimilarity,
        .evansColeman1994SelfSimilarRadiationFluid => True
    | .radiationThreePointRegularityEigenvalue,
        .evansColeman1994SelfSimilarRadiationFluid => True
    | .radiationNonflatAsymptoticProfile,
        .evansColeman1994SelfSimilarRadiationFluid => True
    | .radiationRarefactionAndIntermediateScope,
        .evansColeman1994SelfSimilarRadiationFluid => True
    | .radiationFiniteResolutionMassFit,
        .evansColeman1994SelfSimilarRadiationFluid => True
    | .radiationQualifiedNakednessSuggestion,
        .evansColeman1994SelfSimilarRadiationFluid => True
    | _, _ => False

def physicalCriticalCollapseEvidence :
    EvidentialStatusContext PhysicalCriticalEvidenceRole
      PhysicalCriticalScopeClaim PhysicalCriticalCollapseSource where
  supportsAt evidence claim source :=
    match evidence, claim, source with
    | .sevenScalarLeastSquaresExponentFits,
        .scalarFourFamilyApproximateAgreement,
        .choptuik1993AdaptiveMasslessScalar => True
    | .radialTemporalEchoComparison, .scalarDiscreteEchoEvidence,
        .choptuik1993AdaptiveMasslessScalar => True
    | .twoResolutionRadiationMassFit, .radiationFiniteResolutionMassFit,
        .evansColeman1994SelfSimilarRadiationFluid => True
    | .radiationSonicRegularityCalculation,
        .radiationThreePointRegularityEigenvalue,
        .evansColeman1994SelfSimilarRadiationFluid => True
    | .qualifiedNakedSingularitySuggestion,
        .radiationQualifiedNakednessSuggestion,
        .evansColeman1994SelfSimilarRadiationFluid => True
    | _, _, _ => False

theorem physical_choptuik_scalar_threshold_and_finite_mass_fit_are_nonvacuous :
    PhysicalCriticalThresholdAndFiniteMassFitAt
        physicalChoptuik1993ScalarCollapseReadout ∧
      physicalChoptuik1993ScalarCollapseReadout.selectedMassFitResidualValue =
        (1 / 1000 : Real) := by
  obtain ⟨_below, _above, _evolutions, _dispersal, _noBlackHole,
      _blackHole, _noDispersal, _setup, _outcomes, _noScaling,
      scalarEstablished, _radiationEstablished⟩ :=
    critical_collapse_distinguishes_threshold_sides_evolutions_families_and_controls
  have nonvacuous :=
    physicalCriticalCollapseContext
      |>.established_scaling_exhibits_nonvacuous_critical_collapse_scaling
        scalarEstablished
  refine ⟨⟨nonvacuous, ?_⟩, ?_⟩
  · norm_num [physicalChoptuik1993ScalarCollapseReadout]
  · norm_num [physicalChoptuik1993ScalarCollapseReadout]

theorem physical_choptuik_scalar_discrete_echo_evidence_is_nonvacuous :
    PhysicalChoptuikScalarDssEvidenceAt
        physicalChoptuik1993ScalarCollapseReadout ∧
      physicalChoptuik1993ScalarCollapseReadout.radialEchoPeriodValue =
        (86 / 25 : Real) := by
  refine
    ⟨⟨physical_choptuik_scalar_threshold_and_finite_mass_fit_are_nonvacuous.1,
      ?_⟩, ?_⟩
  · norm_num [physicalChoptuik1993ScalarCollapseReadout]
  · norm_num [physicalChoptuik1993ScalarCollapseReadout]

theorem physical_choptuik_horizon_print_and_universality_scope_are_nonvacuous :
    PhysicalChoptuikHorizonPrintAndUniversalityScopeAt
        physicalChoptuik1993ScalarCollapseReadout ∧
      physicalChoptuik1993ScalarCollapseReadout.physicalHorizonMassValue =
        (1 : Real) := by
  refine
    ⟨⟨physical_choptuik_scalar_discrete_echo_evidence_is_nonvacuous.1,
      ?_⟩, ?_⟩
  · norm_num [physicalChoptuik1993ScalarCollapseReadout]
  · norm_num [physicalChoptuik1993ScalarCollapseReadout]

theorem physical_evans_radiation_threshold_and_finite_mass_fit_are_nonvacuous :
    PhysicalCriticalThresholdAndFiniteMassFitAt
        physicalEvansColeman1994RadiationCollapseReadout ∧
      physicalEvansColeman1994RadiationCollapseReadout.thresholdParameterValue =
        (509414117 / 500000000 : Real) := by
  obtain ⟨_below, _above, _evolutions, _dispersal, _noBlackHole,
      _blackHole, _noDispersal, _setup, _outcomes, _noScaling,
      _scalarEstablished, radiationEstablished⟩ :=
    critical_collapse_distinguishes_threshold_sides_evolutions_families_and_controls
  have nonvacuous :=
    radiationFluidCollapseControlContext
      |>.established_scaling_exhibits_nonvacuous_critical_collapse_scaling
        radiationEstablished
  refine ⟨⟨nonvacuous, ?_⟩, ?_⟩
  · norm_num [physicalEvansColeman1994RadiationCollapseReadout,
      physicalChoptuik1993ScalarCollapseReadout]
  · norm_num [physicalEvansColeman1994RadiationCollapseReadout,
      physicalChoptuik1993ScalarCollapseReadout]

theorem physical_evans_radiation_equation_and_similarity_are_nonvacuous :
    PhysicalEvansRadiationEquationAndSimilarityAt
        physicalEvansColeman1994RadiationCollapseReadout ∧
      physicalEvansColeman1994RadiationCollapseReadout.radiationAdiabaticIndexValue =
        (4 / 3 : Real) := by
  refine
    ⟨⟨physical_evans_radiation_threshold_and_finite_mass_fit_are_nonvacuous.1,
      ?_⟩, ?_⟩
  · norm_num [physicalEvansColeman1994RadiationCollapseReadout,
      physicalChoptuik1993ScalarCollapseReadout]
  · norm_num [physicalEvansColeman1994RadiationCollapseReadout,
      physicalChoptuik1993ScalarCollapseReadout]

theorem physical_evans_sonic_regularity_and_local_profile_are_nonvacuous :
    PhysicalEvansSonicRegularityAndLocalProfileAt
        physicalEvansColeman1994RadiationCollapseReadout ∧
      physicalEvansColeman1994RadiationCollapseReadout.radiationOuterMetricValue =
        (107 / 100 : Real) := by
  refine
    ⟨⟨physical_evans_radiation_equation_and_similarity_are_nonvacuous.1,
      ?_⟩, ?_⟩
  · norm_num [physicalEvansColeman1994RadiationCollapseReadout,
      physicalChoptuik1993ScalarCollapseReadout, abs_of_neg]
  · norm_num [physicalEvansColeman1994RadiationCollapseReadout,
      physicalChoptuik1993ScalarCollapseReadout]

theorem physical_evans_intermediate_fit_and_nakedness_scope_are_nonvacuous :
    PhysicalEvansIntermediateFitAndNakednessScopeAt
        physicalEvansColeman1994RadiationCollapseReadout ∧
      physicalEvansColeman1994RadiationCollapseReadout.radiationExponentValue =
        (9 / 25 : Real) := by
  refine
    ⟨⟨physical_evans_sonic_regularity_and_local_profile_are_nonvacuous.1,
      ?_⟩, ?_⟩
  · norm_num [physicalEvansColeman1994RadiationCollapseReadout,
      physicalChoptuik1993ScalarCollapseReadout]
  · norm_num [physicalEvansColeman1994RadiationCollapseReadout,
      physicalChoptuik1993ScalarCollapseReadout]

theorem scalar_threshold_requires_binary_search_and_adaptive_refinement :
    ¬PhysicalCriticalThresholdAndFiniteMassFitAt
          physicalScalarThresholdCollapsedControl ∧
      ¬PhysicalCriticalThresholdAndFiniteMassFitAt
          physicalScalarBinaryThresholdSearchErasedControl ∧
        ¬PhysicalChoptuikScalarDssEvidenceAt
          physicalScalarAdaptiveRefinementErasedControl := by
  norm_num [PhysicalCriticalThresholdAndFiniteMassFitAt,
    PhysicalChoptuikScalarDssEvidenceAt,
    physicalScalarThresholdCollapsedControl,
    physicalScalarBinaryThresholdSearchErasedControl,
    physicalScalarAdaptiveRefinementErasedControl,
    physicalChoptuik1993ScalarCollapseReadout]

theorem finite_collapse_mass_fit_retains_residual_without_proving_exact_law :
    ¬PhysicalCriticalThresholdAndFiniteMassFitAt
          physicalScalarExactMassFitClaimedControl ∧
      ¬PhysicalCriticalThresholdAndFiniteMassFitAt
        physicalScalarMassResidualErasedControl := by
  norm_num [PhysicalCriticalThresholdAndFiniteMassFitAt,
    physicalScalarExactMassFitClaimedControl,
    physicalScalarMassResidualErasedControl,
    physicalChoptuik1993ScalarCollapseReadout]

theorem scalar_apparent_horizon_requires_half_radius_and_exposes_print_error :
    physicalChoptuik1993ScalarCollapseReadout.physicalHorizonMassValue =
          physicalChoptuik1993ScalarCollapseReadout.apparentHorizonRadiusValue / 2 ∧
      physicalChoptuik1993ScalarCollapseReadout.sourcePrintedHorizonMassValue =
          2 * physicalChoptuik1993ScalarCollapseReadout.apparentHorizonRadiusValue ∧
        ¬PhysicalChoptuikHorizonPrintAndUniversalityScopeAt
          physicalScalarHorizonNormalizationReversedControl := by
  norm_num [PhysicalChoptuikHorizonPrintAndUniversalityScopeAt,
    physicalScalarHorizonNormalizationReversedControl,
    physicalChoptuik1993ScalarCollapseReadout]

theorem scalar_printed_horizon_formula_cannot_be_identified_with_physical_mass :
    ¬PhysicalChoptuikHorizonPrintAndUniversalityScopeAt
          physicalScalarPrintedHorizonIdentifiedWithPhysicalControl ∧
      ¬PhysicalChoptuikHorizonPrintAndUniversalityScopeAt
        physicalScalarPrintedHorizonClaimedCorrectControl := by
  norm_num [PhysicalChoptuikHorizonPrintAndUniversalityScopeAt,
    physicalScalarPrintedHorizonIdentifiedWithPhysicalControl,
    physicalScalarPrintedHorizonClaimedCorrectControl,
    physicalChoptuik1993ScalarCollapseReadout]

theorem scalar_exponent_evidence_retains_seven_fits_and_nonzero_spread :
    physicalChoptuik1993ScalarCollapseReadout.scalarInitialFamilyCount = 4 ∧
      physicalChoptuik1993ScalarCollapseReadout.scalarExponentFitRowCount = 7 ∧
        physicalChoptuik1993ScalarCollapseReadout.scalarExponentSpreadValue =
            (7 / 500 : Real) ∧
          ¬PhysicalChoptuikScalarDssEvidenceAt
              physicalScalarSevenFitRowsCollapsedControl ∧
            ¬PhysicalChoptuikScalarDssEvidenceAt
              physicalScalarAllExponentFitsIdenticalClaimedControl := by
  norm_num [PhysicalChoptuikScalarDssEvidenceAt,
    physicalScalarSevenFitRowsCollapsedControl,
    physicalScalarAllExponentFitsIdenticalClaimedControl,
    physicalChoptuik1993ScalarCollapseReadout]

theorem scalar_exponent_fits_do_not_establish_exact_universality_or_inverse_euler :
    ¬PhysicalChoptuikHorizonPrintAndUniversalityScopeAt
          physicalScalarExactUniversalExponentClaimedControl ∧
      ¬PhysicalChoptuikHorizonPrintAndUniversalityScopeAt
        physicalScalarInverseEulerExponentClaimedControl := by
  norm_num [PhysicalChoptuikHorizonPrintAndUniversalityScopeAt,
    physicalScalarExactUniversalExponentClaimedControl,
    physicalScalarInverseEulerExponentClaimedControl,
    physicalChoptuik1993ScalarCollapseReadout]

theorem scalar_radial_and_temporal_echo_measurements_are_distinct :
    physicalChoptuik1993ScalarCollapseReadout.radialEchoPeriodValue =
          (86 / 25 : Real) ∧
      physicalChoptuik1993ScalarCollapseReadout.temporalEchoPeriodValue =
          (343 / 100 : Real) ∧
        ¬PhysicalChoptuikScalarDssEvidenceAt
          physicalScalarEchoMeasurementsIdentifiedControl := by
  norm_num [PhysicalChoptuikScalarDssEvidenceAt,
    physicalScalarEchoMeasurementsIdentifiedControl,
    physicalChoptuik1993ScalarCollapseReadout]

theorem scalar_partial_profile_cycle_does_not_establish_complete_echo_period :
    physicalChoptuik1993ScalarCollapseReadout.observedProfileCycleFractionValue =
          (3 / 4 : Real) ∧
      ¬PhysicalChoptuikScalarDssEvidenceAt
        physicalScalarPartialCycleClaimedFullControl := by
  norm_num [PhysicalChoptuikScalarDssEvidenceAt,
    physicalScalarPartialCycleClaimedFullControl,
    physicalChoptuik1993ScalarCollapseReadout]

theorem scalar_cross_family_mass_coefficients_remain_family_dependent :
    ¬PhysicalChoptuikHorizonPrintAndUniversalityScopeAt
      physicalScalarFamilyMassCoefficientsIdentifiedControl := by
  norm_num [PhysicalChoptuikHorizonPrintAndUniversalityScopeAt,
    physicalScalarFamilyMassCoefficientsIdentifiedControl,
    physicalChoptuik1993ScalarCollapseReadout]

theorem radiation_collapse_requires_distinct_matter_and_continuous_homothety :
    ¬PhysicalEvansRadiationEquationAndSimilarityAt
          physicalRadiationMatterIdentifiedWithScalarControl ∧
      ¬PhysicalEvansRadiationEquationAndSimilarityAt
        physicalRadiationDiscreteEchoClaimedControl := by
  simp [PhysicalEvansRadiationEquationAndSimilarityAt,
    physicalRadiationMatterIdentifiedWithScalarControl,
    physicalRadiationDiscreteEchoClaimedControl,
    physicalEvansColeman1994RadiationCollapseReadout,
    physicalChoptuik1993ScalarCollapseReadout]

theorem radiation_fluid_requires_equation_of_state_and_strength_normalization :
    ¬PhysicalEvansRadiationEquationAndSimilarityAt
          physicalRadiationEquationOfStateCollapsedControl ∧
      ¬PhysicalEvansRadiationEquationAndSimilarityAt
        physicalRadiationStrengthNormalizationCollapsedControl := by
  norm_num [PhysicalEvansRadiationEquationAndSimilarityAt,
    physicalRadiationEquationOfStateCollapsedControl,
    physicalRadiationStrengthNormalizationCollapsedControl,
    physicalEvansColeman1994RadiationCollapseReadout,
    physicalChoptuik1993ScalarCollapseReadout]

theorem radiation_threshold_retains_measured_critical_strength :
    ¬PhysicalEvansRadiationEquationAndSimilarityAt
      physicalRadiationThresholdValueCollapsedControl := by
  norm_num [PhysicalEvansRadiationEquationAndSimilarityAt,
    physicalRadiationThresholdValueCollapsedControl,
    physicalEvansColeman1994RadiationCollapseReadout,
    physicalChoptuik1993ScalarCollapseReadout]

theorem radiation_similarity_requires_center_outer_and_sonic_regularity :
    ¬PhysicalEvansSonicRegularityAndLocalProfileAt
          physicalRadiationCenterRegularityErasedControl ∧
      ¬PhysicalEvansSonicRegularityAndLocalProfileAt
          physicalRadiationOuterRegularityErasedControl ∧
        ¬PhysicalEvansSonicRegularityAndLocalProfileAt
          physicalRadiationSonicRegularityErasedControl := by
  norm_num [PhysicalEvansSonicRegularityAndLocalProfileAt,
    physicalRadiationCenterRegularityErasedControl,
    physicalRadiationOuterRegularityErasedControl,
    physicalRadiationSonicRegularityErasedControl,
    physicalEvansColeman1994RadiationCollapseReadout,
    physicalChoptuik1993ScalarCollapseReadout]

theorem radiation_homothetic_eigenvalue_requires_nonlinear_regularity :
    physicalEvansColeman1994RadiationCollapseReadout.radiationSimilarityExponentValue =
          (2297 / 2000 : Real) ∧
      ¬PhysicalEvansSonicRegularityAndLocalProfileAt
        physicalRadiationSimilarityExponentCollapsedControl := by
  norm_num [PhysicalEvansSonicRegularityAndLocalProfileAt,
    physicalRadiationSimilarityExponentCollapsedControl,
    physicalEvansColeman1994RadiationCollapseReadout,
    physicalChoptuik1993ScalarCollapseReadout]

theorem radiation_rounded_lapse_exponent_is_approximate_not_exact :
    physicalEvansColeman1994RadiationCollapseReadout.radiationExactLapseExponentValue =
          (297 / 2297 : Real) ∧
      physicalEvansColeman1994RadiationCollapseReadout.radiationReportedLapseExponentValue =
          (129 / 1000 : Real) ∧
        ¬PhysicalEvansSonicRegularityAndLocalProfileAt
          physicalRadiationRoundedLapseClaimedExactControl := by
  norm_num [PhysicalEvansSonicRegularityAndLocalProfileAt,
    physicalRadiationRoundedLapseClaimedExactControl,
    physicalEvansColeman1994RadiationCollapseReadout,
    physicalChoptuik1993ScalarCollapseReadout]

theorem radiation_self_similar_profile_is_not_asymptotically_flat :
    physicalEvansColeman1994RadiationCollapseReadout.radiationOuterMetricValue =
          (107 / 100 : Real) ∧
      physicalEvansColeman1994RadiationCollapseReadout.radiationOuterMassRadiusRatioValue =
          (149 / 2500 : Real) ∧
        ¬PhysicalEvansSonicRegularityAndLocalProfileAt
          physicalRadiationOuterProfileClaimedFlatControl := by
  norm_num [PhysicalEvansSonicRegularityAndLocalProfileAt,
    physicalRadiationOuterProfileClaimedFlatControl,
    physicalEvansColeman1994RadiationCollapseReadout,
    physicalChoptuik1993ScalarCollapseReadout]

theorem radiation_asymptotic_flatness_requires_external_matching :
    ¬PhysicalEvansSonicRegularityAndLocalProfileAt
      physicalRadiationAsymptoticMatchingErasedControl := by
  norm_num [PhysicalEvansSonicRegularityAndLocalProfileAt,
    physicalRadiationAsymptoticMatchingErasedControl,
    physicalEvansColeman1994RadiationCollapseReadout,
    physicalChoptuik1993ScalarCollapseReadout]

theorem radiation_critical_region_requires_rarefaction_and_scale_separation :
    ¬PhysicalEvansIntermediateFitAndNakednessScopeAt
          physicalRadiationRarefactionErasedControl ∧
      ¬PhysicalEvansIntermediateFitAndNakednessScopeAt
        physicalRadiationIntermediateScaleCollapsedControl := by
  norm_num [PhysicalEvansIntermediateFitAndNakednessScopeAt,
    physicalRadiationRarefactionErasedControl,
    physicalRadiationIntermediateScaleCollapsedControl,
    physicalEvansColeman1994RadiationCollapseReadout,
    physicalChoptuik1993ScalarCollapseReadout]

theorem radiation_exact_similarity_does_not_persist_away_from_threshold :
    ¬PhysicalEvansIntermediateFitAndNakednessScopeAt
      physicalRadiationExactSimilarityAwayFromThresholdClaimedControl := by
  norm_num [PhysicalEvansIntermediateFitAndNakednessScopeAt,
    physicalRadiationExactSimilarityAwayFromThresholdClaimedControl,
    physicalEvansColeman1994RadiationCollapseReadout,
    physicalChoptuik1993ScalarCollapseReadout]

theorem radiation_mass_fit_retains_two_resolutions_and_finite_range :
    physicalEvansColeman1994RadiationCollapseReadout.radiationFineGridScaleValue =
          (1 / 1000 : Real) ∧
      physicalEvansColeman1994RadiationCollapseReadout.radiationCoarseGridScaleValue =
          (33 / 10000 : Real) ∧
        ¬PhysicalEvansIntermediateFitAndNakednessScopeAt
            physicalRadiationFiniteGridScalesIdentifiedControl ∧
          ¬PhysicalEvansIntermediateFitAndNakednessScopeAt
            physicalRadiationMassScalingRangeInflatedControl := by
  norm_num [PhysicalEvansIntermediateFitAndNakednessScopeAt,
    physicalRadiationFiniteGridScalesIdentifiedControl,
    physicalRadiationMassScalingRangeInflatedControl,
    physicalEvansColeman1994RadiationCollapseReadout,
    physicalChoptuik1993ScalarCollapseReadout]

theorem radiation_and_scalar_mass_exponents_are_similar_but_not_identical :
    physicalEvansColeman1994RadiationCollapseReadout.radiationExponentValue =
          (9 / 25 : Real) ∧
      physicalChoptuik1993ScalarCollapseReadout.scalarRepresentativeExponentValue =
          (37 / 100 : Real) ∧
        ¬PhysicalEvansIntermediateFitAndNakednessScopeAt
            physicalRadiationScalarExponentIdentifiedControl ∧
          ¬PhysicalEvansIntermediateFitAndNakednessScopeAt
            physicalRadiationAllMatterUniversalExponentClaimedControl := by
  norm_num [PhysicalEvansIntermediateFitAndNakednessScopeAt,
    physicalRadiationScalarExponentIdentifiedControl,
    physicalRadiationAllMatterUniversalExponentClaimedControl,
    physicalEvansColeman1994RadiationCollapseReadout,
    physicalChoptuik1993ScalarCollapseReadout]

theorem radiation_source_defers_linear_stability_exponent_derivation :
    ¬PhysicalEvansIntermediateFitAndNakednessScopeAt
      physicalRadiationLinearStabilityCalculationClaimedControl := by
  norm_num [PhysicalEvansIntermediateFitAndNakednessScopeAt,
    physicalRadiationLinearStabilityCalculationClaimedControl,
    physicalEvansColeman1994RadiationCollapseReadout,
    physicalChoptuik1993ScalarCollapseReadout]

theorem radiation_nakedness_suggestion_does_not_prove_generic_or_visible_claim :
    ¬PhysicalEvansIntermediateFitAndNakednessScopeAt
          physicalRadiationNakedSingularityClaimedProvedControl ∧
      ¬PhysicalEvansIntermediateFitAndNakednessScopeAt
          physicalRadiationNakedSingularityClaimedVisibleControl ∧
        ¬PhysicalEvansIntermediateFitAndNakednessScopeAt
          physicalRadiationGenericCensorshipViolationClaimedControl := by
  norm_num [PhysicalEvansIntermediateFitAndNakednessScopeAt,
    physicalRadiationNakedSingularityClaimedProvedControl,
    physicalRadiationNakedSingularityClaimedVisibleControl,
    physicalRadiationGenericCensorshipViolationClaimedControl,
    physicalEvansColeman1994RadiationCollapseReadout,
    physicalChoptuik1993ScalarCollapseReadout]

theorem radiation_nakedness_requires_infinite_redshift_qualification :
    ¬PhysicalEvansIntermediateFitAndNakednessScopeAt
      physicalRadiationInfiniteRedshiftQualificationErasedControl := by
  norm_num [PhysicalEvansIntermediateFitAndNakednessScopeAt,
    physicalRadiationInfiniteRedshiftQualificationErasedControl,
    physicalEvansColeman1994RadiationCollapseReadout,
    physicalChoptuik1993ScalarCollapseReadout]

theorem critical_collapse_source_overclaims_remain_epistemically_open :
    physicalCriticalCollapsePossibility.TentativeAt
        physicalCriticalCollapseEstablishment
          .exactUniversalScalarExponentEstablished
            .choptuik1993AdaptiveMasslessScalar ∧
      physicalCriticalCollapsePossibility.TentativeAt
          physicalCriticalCollapseEstablishment
            .scalarExponentEqualsInverseEulerNumber
              .choptuik1993AdaptiveMasslessScalar ∧
        physicalCriticalCollapsePossibility.TentativeAt
            physicalCriticalCollapseEstablishment
              .finiteFitsProveExactMassScaling
                .choptuik1993AdaptiveMasslessScalar ∧
          physicalCriticalCollapsePossibility.TentativeAt
              physicalCriticalCollapseEstablishment
                .scalarAndRadiationShareIdenticalExponent
                  .evansColeman1994SelfSimilarRadiationFluid ∧
            physicalCriticalCollapsePossibility.TentativeAt
                physicalCriticalCollapseEstablishment
                  .radiationLinearStabilityExponentDerived
                    .evansColeman1994SelfSimilarRadiationFluid ∧
              physicalCriticalCollapsePossibility.TentativeAt
                  physicalCriticalCollapseEstablishment
                    .genericCosmicCensorshipViolationEstablished
                      .evansColeman1994SelfSimilarRadiationFluid ∧
                physicalCriticalCollapsePossibility.TentativeAt
                    physicalCriticalCollapseEstablishment
                      .radiationNakedSingularityVisibleAtInfinity
                        .evansColeman1994SelfSimilarRadiationFluid := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalCriticalCollapsePossibility, physicalCriticalCollapseEstablishment]

theorem critical_collapse_numerical_support_does_not_establish_source_overclaims :
    physicalCriticalCollapseEvidence.supportsAt
          .sevenScalarLeastSquaresExponentFits
            .scalarFourFamilyApproximateAgreement
              .choptuik1993AdaptiveMasslessScalar ∧
      ¬physicalCriticalCollapseEvidence.supportsAt
          .sevenScalarLeastSquaresExponentFits
            .exactUniversalScalarExponentEstablished
              .choptuik1993AdaptiveMasslessScalar ∧
        physicalCriticalCollapseEvidence.supportsAt
            .radiationSonicRegularityCalculation
              .radiationThreePointRegularityEigenvalue
                .evansColeman1994SelfSimilarRadiationFluid ∧
          ¬physicalCriticalCollapseEvidence.supportsAt
              .radiationSonicRegularityCalculation
                .radiationLinearStabilityExponentDerived
                  .evansColeman1994SelfSimilarRadiationFluid := by
  simp [physicalCriticalCollapseEvidence]

theorem
    critical_collapse_sources_distinguish_scalar_echoes_radiation_homothety_horizon_normalization_and_scope :
    PhysicalChoptuikHorizonPrintAndUniversalityScopeAt
        physicalChoptuik1993ScalarCollapseReadout ∧
      PhysicalEvansIntermediateFitAndNakednessScopeAt
          physicalEvansColeman1994RadiationCollapseReadout ∧
        physicalChoptuik1993ScalarCollapseReadout.source ≠
            physicalEvansColeman1994RadiationCollapseReadout.source ∧
          physicalChoptuik1993ScalarCollapseReadout.matter ≠
              physicalEvansColeman1994RadiationCollapseReadout.matter ∧
            physicalChoptuik1993ScalarCollapseReadout.similarity ≠
                physicalEvansColeman1994RadiationCollapseReadout.similarity ∧
              physicalChoptuik1993ScalarCollapseReadout.physicalHorizonMassValue ≠
                  physicalChoptuik1993ScalarCollapseReadout.sourcePrintedHorizonMassValue ∧
                physicalChoptuik1993ScalarCollapseReadout.scalarRepresentativeExponentValue ≠
                    physicalEvansColeman1994RadiationCollapseReadout.radiationExponentValue ∧
                  physicalEvansColeman1994RadiationCollapseReadout.radiationOuterMetricValue ≠
                      physicalEvansColeman1994RadiationCollapseReadout.radiationFlatExteriorMetricValue ∧
                    ¬physicalCriticalCollapseEstablishment.establishedAt
                        .genericCosmicCensorshipViolationEstablished
                          .evansColeman1994SelfSimilarRadiationFluid := by
  refine
    ⟨physical_choptuik_horizon_print_and_universality_scope_are_nonvacuous.1,
      physical_evans_intermediate_fit_and_nakedness_scope_are_nonvacuous.1,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [physicalChoptuik1993ScalarCollapseReadout,
      physicalEvansColeman1994RadiationCollapseReadout,
      physicalCriticalCollapseEstablishment]
    <;> norm_num

end

end CriticalCollapseScalingCountermodels

end PhysicsLogic.Framework
