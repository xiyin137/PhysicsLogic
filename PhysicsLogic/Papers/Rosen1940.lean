import PhysicsLogic.Framework.MetricConnectionCurvature
import PhysicsLogic.Paradigm.SpacetimeAndBackground
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Rosen 1940, Parts I and II

This module parses Nathan Rosen's paired papers *General Relativity and Flat
Space. I-II*, Physical Review 57 (1940), 147-153.

Part I introduces a flat metric beside the usual gravitational metric as a
formal device. Part II makes the separate interpretive move of assigning that
flat metric physical geometrical significance. The formalization therefore
keeps tensor calculations, physical reinterpretation, motion calculations,
scoped empirical agreement, discriminating predictions, cosmological claims,
and open foundational obligations in separate proposition-valued routes.

Tensor algebra and differential-equation calculations remain explicit theorem
hypotheses. No result follows merely from naming either metric.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Rosen1940

open PhysicsLogic.Paradigm.SpacetimeAndBackground
open PhysicsLogic.Philosophy.Covariance

universe u

structure Rosen1940Types where
  Metric : Type u
  Model : Type u
  Description : Type u
  Reexpression : Type u
  Tensor : Type u
  Condition : Type u
  Solution : Type u
  Particle : Type u
  Mass : Type u
  Prediction : Type u
  Interpretation : Type u
  Regime : Type u

/-- The Part I source route, before any Part II physical reinterpretation. -/
inductive Rosen1940MetricCurvatureDerivation where
  | formalFlatDifferenceAndRewrittenRicci
deriving DecidableEq, Repr

/--
Rosen Part I, pp. 147-148, equations (7)-(10), read as a selected
four-coordinate component package. The operations are imported paper-local
tensor calculus: Lean retains the printed connection-difference, curvature,
and determinant-ratio formulas without pretending to derive differential
geometry.
-/
structure PartITensorFormulaReadout (Metric Tensor : Type u) where
  selectedGravitationalMetric : Metric
  selectedFlatMetric : Metric
  selectedConnectionDifference : Tensor
  selectedRewrittenCurvature : Tensor
  gravitationalChristoffelValueAt : Fin 4 -> Fin 4 -> Fin 4 -> Real
  flatChristoffelValueAt : Fin 4 -> Fin 4 -> Fin 4 -> Real
  connectionDifferenceValueAt : Fin 4 -> Fin 4 -> Fin 4 -> Real
  inverseGravitationalMetricValueAt : Fin 4 -> Fin 4 -> Real
  gravitationalMetricDerivativeValueAt : Fin 4 -> Fin 4 -> Fin 4 -> Real
  connectionDifferenceDerivativeValueAt :
    Fin 4 -> Fin 4 -> Fin 4 -> Fin 4 -> Real
  ricciValueAt : Fin 4 -> Fin 4 -> Real
  gravitationalDeterminantValue : Real
  flatDeterminantValue : Real
  kappaValue : Real

namespace PartITensorFormulaReadout

variable {Metric Tensor : Type u}

/--
Both metrics must be nondegenerate: equation (8) uses the inverse of the
gravitational metric, while equation (10) divides by the flat determinant.
The determinant ratio is nonnegative, but neither Lorentzian determinant is
required to be individually positive.
-/
def FormulaDomainAt
    (readout : PartITensorFormulaReadout Metric Tensor) : Prop :=
  readout.gravitationalDeterminantValue ≠ 0 /\
    readout.flatDeterminantValue ≠ 0 /\
      0 <=
        readout.gravitationalDeterminantValue /
          readout.flatDeterminantValue

/--
Part I, p. 147, equation (7):
`{lambda}_{mu nu} = Gamma^lambda_{mu nu} + Delta^lambda_{mu nu}`.
-/
def EquationSevenAt
    (readout : PartITensorFormulaReadout Metric Tensor) : Prop :=
  forall lambda mu nu : Fin 4,
    readout.gravitationalChristoffelValueAt lambda mu nu =
      readout.flatChristoffelValueAt lambda mu nu +
        readout.connectionDifferenceValueAt lambda mu nu

/--
Part I, p. 147, equation (8): the connection difference is the finite-index
metric-derivative expression
`Delta^lambda_{mu nu} = (1/2) g^(lambda alpha)
  (g_(mu alpha,nu) + g_(nu alpha,mu) - g_(mu nu,alpha))`.
-/
def EquationEightAt
    (readout : PartITensorFormulaReadout Metric Tensor) : Prop :=
  forall lambda mu nu : Fin 4,
    readout.connectionDifferenceValueAt lambda mu nu =
      (1 / 2 : Real) *
        Finset.univ.sum fun alpha =>
          readout.inverseGravitationalMetricValueAt lambda alpha *
            (readout.gravitationalMetricDerivativeValueAt mu alpha nu +
              readout.gravitationalMetricDerivativeValueAt nu alpha mu -
                readout.gravitationalMetricDerivativeValueAt mu nu alpha)

/--
Part I, p. 148, equation (9): Ricci curvature is rewritten from the
connection-difference tensor and its flat-metric covariant derivatives.
-/
def EquationNineAt
    (readout : PartITensorFormulaReadout Metric Tensor) : Prop :=
  forall mu nu : Fin 4,
    readout.ricciValueAt mu nu =
      -(Finset.univ.sum fun alpha =>
          readout.connectionDifferenceDerivativeValueAt
            alpha mu nu alpha) +
        Finset.univ.sum (fun alpha =>
          readout.connectionDifferenceDerivativeValueAt
            alpha alpha mu nu) -
        Finset.univ.sum (fun alpha =>
          Finset.univ.sum fun beta =>
            readout.connectionDifferenceValueAt alpha alpha beta *
              readout.connectionDifferenceValueAt beta mu nu) +
          Finset.univ.sum (fun alpha =>
            Finset.univ.sum fun beta =>
              readout.connectionDifferenceValueAt alpha beta mu *
                readout.connectionDifferenceValueAt beta alpha nu)

/--
Part I, p. 148, equation (10):
`kappa = sqrt (g / gamma)`.
-/
def EquationTenAt
    (readout : PartITensorFormulaReadout Metric Tensor) : Prop :=
  readout.kappaValue =
    Real.sqrt
      (readout.gravitationalDeterminantValue /
        readout.flatDeterminantValue)

def SourceFormulaAt
    (readout : PartITensorFormulaReadout Metric Tensor) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationSevenAt /\
      readout.EquationEightAt /\
        readout.EquationNineAt /\
          readout.EquationTenAt

/-- The selected source package retains all four printed Part I formulas. -/
theorem source_formula_retains_equations_seven_through_ten
    (readout : PartITensorFormulaReadout Metric Tensor)
    (formula : readout.SourceFormulaAt) :
    readout.EquationSevenAt /\
      readout.EquationEightAt /\
        readout.EquationNineAt /\
          readout.EquationTenAt :=
  formula.2

/-- Equation (10) keeps Rosen's selected kappa value nonnegative. -/
theorem kappa_is_nonnegative
    (readout : PartITensorFormulaReadout Metric Tensor)
    (formula : readout.SourceFormulaAt) :
    0 <= readout.kappaValue := by
  rw [formula.2.2.2.2]
  exact Real.sqrt_nonneg _

/-- Nondegenerate gravitational and flat metrics make Rosen's determinant
ratio, and therefore the original equation-(10) factor, strictly positive. -/
theorem kappa_is_positive_for_nondegenerate_metrics
    (readout : PartITensorFormulaReadout Metric Tensor)
    (formula : readout.SourceFormulaAt) :
    0 < readout.kappaValue := by
  have nonzeroRatio :
      readout.gravitationalDeterminantValue /
          readout.flatDeterminantValue ≠ 0 :=
    div_ne_zero formula.1.1 formula.1.2.1
  have positiveRatio :
      0 < readout.gravitationalDeterminantValue /
          readout.flatDeterminantValue :=
    lt_of_le_of_ne formula.1.2.2 (Ne.symm nonzeroRatio)
  rw [formula.2.2.2.2]
  exact Real.sqrt_pos.2 positiveRatio

namespace Countermodels

def wrongNamedPartITensorFormula :
    PartITensorFormulaReadout Unit Unit where
  selectedGravitationalMetric := ()
  selectedFlatMetric := ()
  selectedConnectionDifference := ()
  selectedRewrittenCurvature := ()
  gravitationalChristoffelValueAt := fun _ _ _ => 1
  flatChristoffelValueAt := fun _ _ _ => 0
  connectionDifferenceValueAt := fun _ _ _ => 0
  inverseGravitationalMetricValueAt := fun _ _ => 0
  gravitationalMetricDerivativeValueAt := fun _ _ _ => 0
  connectionDifferenceDerivativeValueAt := fun _ _ _ _ => 0
  ricciValueAt := fun _ _ => 0
  gravitationalDeterminantValue := 1
  flatDeterminantValue := 1
  kappaValue := 1

def NamedTensorReformulationAt
    (readout : PartITensorFormulaReadout Unit Unit) : Prop :=
  readout.FormulaDomainAt

/--
A physical determinant domain does not supply Rosen's printed equations:
this readout retains the determinant setup while falsifying equation (7).
-/
theorem named_tensor_reformulation_does_not_supply_part_i_equations_seven_through_ten :
    NamedTensorReformulationAt wrongNamedPartITensorFormula /\
      Not wrongNamedPartITensorFormula.SourceFormulaAt := by
  constructor
  · norm_num [NamedTensorReformulationAt, FormulaDomainAt,
      wrongNamedPartITensorFormula]
  · intro formula
    have equationSeven := formula.2.1
    have atZero := equationSeven 0 0 0
    norm_num [wrongNamedPartITensorFormula] at atZero

/-- A zero gravitational determinant still has a well-defined nonnegative
square-root ratio, but cannot represent the inverse metric used in (8). -/
def degenerateGravitationalMetricReadout :
    PartITensorFormulaReadout Unit Unit where
  selectedGravitationalMetric := ()
  selectedFlatMetric := ()
  selectedConnectionDifference := ()
  selectedRewrittenCurvature := ()
  gravitationalChristoffelValueAt := fun _ _ _ => 0
  flatChristoffelValueAt := fun _ _ _ => 0
  connectionDifferenceValueAt := fun _ _ _ => 0
  inverseGravitationalMetricValueAt := fun _ _ => 0
  gravitationalMetricDerivativeValueAt := fun _ _ _ => 0
  connectionDifferenceDerivativeValueAt := fun _ _ _ _ => 0
  ricciValueAt := fun _ _ => 0
  gravitationalDeterminantValue := 0
  flatDeterminantValue := -1
  kappaValue := 0

def HasOnlySquareRootDeterminantDomain
    (readout : PartITensorFormulaReadout Unit Unit) : Prop :=
  readout.flatDeterminantValue ≠ 0 /\
    0 <=
      readout.gravitationalDeterminantValue /
        readout.flatDeterminantValue

theorem square_root_domain_does_not_supply_nondegenerate_gravitational_metric :
    HasOnlySquareRootDeterminantDomain
        degenerateGravitationalMetricReadout /\
      degenerateGravitationalMetricReadout.EquationSevenAt /\
        degenerateGravitationalMetricReadout.EquationEightAt /\
          degenerateGravitationalMetricReadout.EquationNineAt /\
            degenerateGravitationalMetricReadout.EquationTenAt /\
              Not degenerateGravitationalMetricReadout.FormulaDomainAt := by
  simp [HasOnlySquareRootDeterminantDomain,
    degenerateGravitationalMetricReadout, EquationSevenAt,
    EquationEightAt, EquationNineAt, EquationTenAt, FormulaDomainAt]

end Countermodels

end PartITensorFormulaReadout

/--
Part II, p. 151, equations (6), (10), (12), and (13). The exact interval and
rest-frame mass laws concern one selected field configuration; the weak-field
formula is a separately qualified approximation rather than an exact equality
with the strong-field proper mass.
-/
structure PartIIMotionFormulaReadout
    (Metric Particle Mass : Type u) where
  selectedGravitationalMetric : Metric
  selectedFlatMetric : Metric
  selectedParticle : Particle
  selectedVariableMass : Mass
  referenceRestMassValue : Real
  properMassValue : Real
  flatToGravitationalIntervalRatioValue : Real
  gravitationalToFlatIntervalScalarValue : Real
  flatTemporalMetricValue : Real
  gravitationalTemporalMetricValue : Real
  inertialMassValue : Real
  gravitationalMassValue : Real
  weakFieldPotentialValue : Real
  weakFieldFlatTemporalMetricValue : Real
  weakFieldGravitationalTemporalMetricValue : Real
  weakFieldMassApproximationValue : Real

namespace PartIIMotionFormulaReadout

variable {Metric Particle Mass : Type u}

def FormulaDomainAt
    (readout : PartIIMotionFormulaReadout Metric Particle Mass) : Prop :=
  0 < readout.referenceRestMassValue ∧
    0 < readout.flatTemporalMetricValue ∧
      0 < readout.gravitationalTemporalMetricValue ∧
        0 < readout.flatToGravitationalIntervalRatioValue ∧
          0 < readout.gravitationalToFlatIntervalScalarValue ∧
            readout.flatToGravitationalIntervalRatioValue *
                readout.gravitationalToFlatIntervalScalarValue = 1 ∧
              readout.flatToGravitationalIntervalRatioValue =
                Real.sqrt
                  (readout.flatTemporalMetricValue /
                    readout.gravitationalTemporalMetricValue) ∧
                readout.gravitationalToFlatIntervalScalarValue =
                  Real.sqrt
                    (readout.gravitationalTemporalMetricValue /
                      readout.flatTemporalMetricValue)

/-- Equation (6): `m = m_0 d sigma / ds`. -/
def EquationSixIntervalMassAt
    (readout : PartIIMotionFormulaReadout Metric Particle Mass) : Prop :=
  readout.properMassValue =
    readout.referenceRestMassValue *
      readout.flatToGravitationalIntervalRatioValue

/-- Equation (10): `m = m_0 / w`, with `w = ds / d sigma`. -/
def EquationTenScalarMassAt
    (readout : PartIIMotionFormulaReadout Metric Particle Mass) : Prop :=
  readout.properMassValue =
    readout.referenceRestMassValue /
      readout.gravitationalToFlatIntervalScalarValue

/-- Equation (12): `m = m_0 sqrt(gamma_44 / g_44)` in the rest frame. -/
def EquationTwelveRestFrameMassAt
    (readout : PartIIMotionFormulaReadout Metric Particle Mass) : Prop :=
  readout.properMassValue =
    readout.referenceRestMassValue *
      Real.sqrt
        (readout.flatTemporalMetricValue /
          readout.gravitationalTemporalMetricValue)

/-- Equation (13) is a weak-field approximation, not the exact rest-frame law. -/
def EquationThirteenWeakFieldMassAt
    (readout : PartIIMotionFormulaReadout Metric Particle Mass) : Prop :=
  |readout.weakFieldPotentialValue| < 1 ∧
    0 < readout.weakFieldFlatTemporalMetricValue ∧
      readout.weakFieldGravitationalTemporalMetricValue =
          readout.weakFieldFlatTemporalMetricValue *
            (1 + 2 * readout.weakFieldPotentialValue) ∧
        readout.weakFieldMassApproximationValue =
          readout.referenceRestMassValue *
            (1 - readout.weakFieldPotentialValue)

def EqualInertialAndGravitationalMassAt
    (readout : PartIIMotionFormulaReadout Metric Particle Mass) : Prop :=
  readout.inertialMassValue = readout.properMassValue ∧
    readout.gravitationalMassValue = readout.properMassValue

def SourceFormulaAt
    (readout : PartIIMotionFormulaReadout Metric Particle Mass) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationSixIntervalMassAt ∧
      readout.EquationTenScalarMassAt ∧
        readout.EquationTwelveRestFrameMassAt ∧
          readout.EquationThirteenWeakFieldMassAt ∧
            readout.EqualInertialAndGravitationalMassAt

theorem exact_interval_mass_law_agrees_with_rest_frame_formula
    (readout : PartIIMotionFormulaReadout Metric Particle Mass)
    (formula : readout.SourceFormulaAt) :
    readout.referenceRestMassValue *
          readout.flatToGravitationalIntervalRatioValue =
      readout.referenceRestMassValue *
        Real.sqrt
          (readout.flatTemporalMetricValue /
            readout.gravitationalTemporalMetricValue) := by
  rw [formula.1.2.2.2.2.2.2.1]

end PartIIMotionFormulaReadout

/-!
Paper-local objects and relation families. The structure stores no proofs of
the paper's calculations, interpretations, or conclusions.
-/
structure RosenFramework (T : Rosen1940Types) where
  gravitationalMetric : T.Metric
  flatMetric : T.Metric
  selectedModel : T.Model
  firstDescription : T.Description
  secondDescription : T.Description
  selectedReexpression : T.Reexpression
  connectionDifference : T.Tensor
  rewrittenCurvature : T.Tensor
  gravitationalEnergyDensity : T.Tensor
  selectedCovariantCondition : T.Condition
  selectedSolution : T.Solution
  selectedParticle : T.Particle
  selectedVariableMass : T.Mass
  crucialTestPrediction : T.Prediction
  redshiftPrediction : T.Prediction
  absoluteFramePrediction : T.Prediction
  flatSpaceInterpretation : T.Interpretation
  einsteinInterpretation : T.Interpretation
  cosmologicalInterpretation : T.Interpretation
  selectedRegime : T.Regime
  partITensorFormulaReadout : PartITensorFormulaReadout T.Metric T.Tensor
  partIIMotionFormulaReadout :
    PartIIMotionFormulaReadout T.Metric T.Particle T.Mass
  rewrittenCurvatureComponentValueAt :
    T.Tensor -> Fin 4 -> Fin 4 -> Real
  temporalMetricComponentValueAt : T.Metric → Real
  selectedMassValueRepresentsAt : Real → T.Mass → Prop
  particleInertialMassValueAt : T.Particle → Real
  particleGravitationalMassValueAt : T.Particle → Real

  gravitationalChristoffelComponentsRepresentAt :
    (Fin 4 -> Fin 4 -> Fin 4 -> Real) -> T.Metric -> Prop
  flatChristoffelComponentsRepresentAt :
    (Fin 4 -> Fin 4 -> Fin 4 -> Real) -> T.Metric -> Prop
  connectionDifferenceComponentsRepresentAt :
    (Fin 4 -> Fin 4 -> Fin 4 -> Real) -> T.Tensor -> Prop
  inverseMetricComponentsRepresentAt :
    (Fin 4 -> Fin 4 -> Real) -> T.Metric -> Prop
  metricFlatDerivativeComponentsRepresentAt :
    (Fin 4 -> Fin 4 -> Fin 4 -> Real) -> T.Metric -> T.Metric -> Prop
  connectionDifferenceFlatDerivativeComponentsRepresentAt :
    (Fin 4 -> Fin 4 -> Fin 4 -> Fin 4 -> Real) ->
      T.Tensor -> T.Metric -> Prop
  ricciComponentsRepresentAt :
    (Fin 4 -> Fin 4 -> Real) -> T.Tensor -> Prop
  metricDeterminantValueRepresentsAt : Real -> T.Metric -> Prop
  kappaValueRepresentsAt : Real -> T.Metric -> T.Metric -> Prop

  admissibleReexpression : T.Reexpression → Prop
  reexpresses :
    T.Reexpression → T.Description → T.Description → Prop
  lawSatisfied : T.Description → Prop

  physicalMetric : T.Metric → Prop
  dynamicallyRelevantMetric : T.Metric → Prop
  metricFixedIndependentlyOfSource : T.Metric → Prop
  metricGovernedByFieldEquation : T.Metric → T.Model → Prop

  metricsDistinct : T.Metric → T.Metric → Prop
  metricsCoexistAtEachPoint : T.Metric → T.Metric → Prop
  flatMetricHasVanishingCurvature : T.Metric → Prop
  gravitationalMetricDefinesInvariantInterval : T.Metric → Prop
  gravitationalMetricDeterminedByFieldLaw : T.Metric → T.Model → Prop
  flatMetricIntroducedAsFormalAuxiliary : T.Metric → Prop
  flatMetricAddsNoPhysicalPostulateInPartI : T.Metric → Prop

  connectionDifferenceIsTensor :
    T.Tensor → T.Metric → T.Metric → Prop
  curvatureRewrittenFromTensorDifference :
    T.Tensor → T.Tensor → T.Metric → T.Metric → Prop
  gravitationalEnergyDensityIsTensor :
    T.Tensor → T.Metric → T.Metric → Prop
  totalEnergyConservationRewrittenCovariantly :
    T.Tensor → T.Model → Prop

  gravitationalMetricApproachesFlatMetricWithoutField :
    T.Metric → T.Metric → Prop
  exactAdditionalConditionCovariant :
    T.Condition → T.Metric → T.Metric → Prop
  conditionRestrictsCoordinateAmbiguity :
    T.Condition → T.Solution → Prop
  solutionSatisfiesAdditionalCondition :
    T.Solution → T.Condition → Prop
  alternativeFieldEquationsBecomeAvailable : T.Metric → Prop
  alternativeFieldEquationInvestigationDeferred : T.Metric → Prop

  flatMetricAssignedPhysicalGeometryInPartII :
    T.Metric → T.Interpretation → Prop
  gravitationalMetricRepresentsFieldNotGeometryInPartII :
    T.Metric → T.Interpretation → Prop
  einsteinFieldEquationsRetainedProvisionally : T.Model → Prop
  interpretationsDistinctAt :
    T.Interpretation → T.Interpretation → T.Regime → Prop

  geodesicEquationRewrittenUsingFlatInterval :
    T.Particle → T.Metric → T.Metric → Prop
  variableMassLawCalculated :
    T.Mass → T.Particle → T.Metric → T.Metric → Prop
  inertialAndGravitationalMassRemainEqual : T.Particle → Prop
  properMassDependsOnGravitationalField : T.Mass → T.Metric → Prop
  particleStreamMotionConsistentWithFieldEquations :
    T.Particle → T.Model → Prop

  interpretationsAgreeOnPredictionAt :
    T.Interpretation → T.Interpretation → T.Prediction → T.Regime → Prop
  threeCrucialTestsIncluded : T.Prediction → Prop
  gravitationalRedshiftIncluded : T.Prediction → Prop
  equivalenceValidForCoordinatesNotIntervals : T.Regime → Prop
  interpretationsPhysicallyEquivalentAt :
    T.Interpretation → T.Interpretation → T.Regime → Prop

  flatInterpretationPredictsAbsoluteFrame :
    T.Interpretation → T.Prediction → Prop
  einsteinInterpretationExcludesEtherDrift :
    T.Interpretation → T.Prediction → Prop
  millerResultExplanationSuggested : T.Prediction → Prop
  millerResultAnalysisDeferred : T.Prediction → Prop

  cosmologicalTermIncompatibleWithFlatAsymptotics :
    T.Interpretation → Prop
  cosmicExpansionReinterpretedAsMatterMotionInFlatSpace :
    T.Interpretation → Prop
  cosmologicalHomogeneityNotRequired : T.Interpretation → Prop
  geometrizationOfGravityAbandoned : T.Interpretation → Prop

  independentPostulatesNotYetSupplied : T.Interpretation → Prop
  independentConstructionDeferred : T.Interpretation → Prop

namespace RosenFramework

variable {T : Rosen1940Types}

/-- Part II's numerical mass and metric components belong to the selected motion. -/
def PartIIMotionReadoutRepresentsSelectedPhysicsAt
    (framework : RosenFramework T) : Prop :=
  let readout := framework.partIIMotionFormulaReadout
  readout.selectedGravitationalMetric = framework.gravitationalMetric ∧
    readout.selectedFlatMetric = framework.flatMetric ∧
      readout.selectedParticle = framework.selectedParticle ∧
        readout.selectedVariableMass = framework.selectedVariableMass ∧
          framework.selectedMassValueRepresentsAt
              readout.properMassValue framework.selectedVariableMass ∧
            readout.flatTemporalMetricValue =
                framework.temporalMetricComponentValueAt framework.flatMetric ∧
              readout.gravitationalTemporalMetricValue =
                  framework.temporalMetricComponentValueAt
                    framework.gravitationalMetric ∧
                readout.inertialMassValue =
                    framework.particleInertialMassValueAt
                      framework.selectedParticle ∧
                  readout.gravitationalMassValue =
                    framework.particleGravitationalMassValueAt
                      framework.selectedParticle

def SelectedPartIIMotionFormulaAt
    (framework : RosenFramework T) : Prop :=
  framework.PartIIMotionReadoutRepresentsSelectedPhysicsAt ∧
    framework.partIIMotionFormulaReadout.SourceFormulaAt

/--
The scalar component readout is attached to Rosen's selected metrics and
tensors. These paper-local representation predicates import the component
dictionary without allowing an unrelated real identity to count as equations
(7)-(10).
-/
def FormulaReadoutRepresentsSelectedPhysicsAt
    (framework : RosenFramework T) : Prop :=
  let readout := framework.partITensorFormulaReadout
  readout.selectedGravitationalMetric = framework.gravitationalMetric /\
    readout.selectedFlatMetric = framework.flatMetric /\
      readout.selectedConnectionDifference = framework.connectionDifference /\
        readout.selectedRewrittenCurvature = framework.rewrittenCurvature /\
          framework.gravitationalChristoffelComponentsRepresentAt
              readout.gravitationalChristoffelValueAt
              framework.gravitationalMetric /\
            framework.flatChristoffelComponentsRepresentAt
                readout.flatChristoffelValueAt framework.flatMetric /\
              framework.connectionDifferenceComponentsRepresentAt
                  readout.connectionDifferenceValueAt
                  framework.connectionDifference /\
                framework.inverseMetricComponentsRepresentAt
                    readout.inverseGravitationalMetricValueAt
                    framework.gravitationalMetric /\
                  framework.metricFlatDerivativeComponentsRepresentAt
                      readout.gravitationalMetricDerivativeValueAt
                      framework.gravitationalMetric framework.flatMetric /\
                    framework.connectionDifferenceFlatDerivativeComponentsRepresentAt
                        readout.connectionDifferenceDerivativeValueAt
                        framework.connectionDifference framework.flatMetric /\
                      framework.ricciComponentsRepresentAt
                          readout.ricciValueAt framework.rewrittenCurvature /\
                        framework.metricDeterminantValueRepresentsAt
                            readout.gravitationalDeterminantValue
                            framework.gravitationalMetric /\
                          framework.metricDeterminantValueRepresentsAt
                              readout.flatDeterminantValue
                              framework.flatMetric /\
                            framework.kappaValueRepresentsAt
                                readout.kappaValue
                                framework.gravitationalMetric
                                framework.flatMetric /\
                              forall mu nu : Fin 4,
                                framework.rewrittenCurvatureComponentValueAt
                                    framework.rewrittenCurvature mu nu =
                                  readout.ricciValueAt mu nu

/--
The Part I component formulas belong to Rosen's selected gravitational
metric, flat metric, connection-difference tensor, and rewritten curvature.
-/
def SelectedPartITensorFormulaAt
    (framework : RosenFramework T) : Prop :=
  framework.FormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.partITensorFormulaReadout.SourceFormulaAt

def selectedLawCovarianceContext
    (framework : RosenFramework T) :
    LawCovarianceContext T.Description T.Reexpression Unit where
  admissibleReexpression := framework.admissibleReexpression
  reexpresses := framework.reexpresses
  lawSatisfied := fun _ => framework.lawSatisfied

def selectedBackgroundStructureContext
    (framework : RosenFramework T) :
    BackgroundStructureContext T.Metric T.Model where
  physicalStructure := framework.physicalMetric
  dynamicallyRelevant := framework.dynamicallyRelevantMetric
  fixedIndependentlyOfSource :=
    framework.metricFixedIndependentlyOfSource
  governedByFieldEquation := framework.metricGovernedByFieldEquation

def FormalTwoMetricSetup (framework : RosenFramework T) : Prop :=
  framework.metricsDistinct
      framework.gravitationalMetric framework.flatMetric ∧
    framework.metricsCoexistAtEachPoint
        framework.gravitationalMetric framework.flatMetric ∧
      framework.flatMetricHasVanishingCurvature framework.flatMetric ∧
        framework.gravitationalMetricDefinesInvariantInterval
            framework.gravitationalMetric ∧
          framework.gravitationalMetricDeterminedByFieldLaw
              framework.gravitationalMetric framework.selectedModel ∧
            framework.flatMetricIntroducedAsFormalAuxiliary
                framework.flatMetric ∧
              framework.flatMetricAddsNoPhysicalPostulateInPartI
                framework.flatMetric

def CovarianceCalculation (framework : RosenFramework T) : Prop :=
  framework.FormalTwoMetricSetup →
    framework.selectedLawCovarianceContext.LawCovariant ()

def FormalTwoMetricResult (framework : RosenFramework T) : Prop :=
  framework.FormalTwoMetricSetup ∧
    framework.selectedLawCovarianceContext.LawCovariant ()

theorem formal_flat_metric_and_covariance_establish_two_metric_result
    (framework : RosenFramework T)
    (setup : framework.FormalTwoMetricSetup)
    (calculation : framework.CovarianceCalculation) :
    framework.FormalTwoMetricResult :=
  ⟨setup, calculation setup⟩

def TensorReformulationCalculation
    (framework : RosenFramework T) : Prop :=
  framework.FormalTwoMetricResult →
    framework.connectionDifferenceIsTensor
        framework.connectionDifference framework.gravitationalMetric
          framework.flatMetric ∧
      framework.curvatureRewrittenFromTensorDifference
          framework.rewrittenCurvature framework.connectionDifference
            framework.gravitationalMetric framework.flatMetric ∧
        framework.gravitationalEnergyDensityIsTensor
            framework.gravitationalEnergyDensity
              framework.gravitationalMetric framework.flatMetric ∧
          framework.totalEnergyConservationRewrittenCovariantly
            framework.gravitationalEnergyDensity framework.selectedModel ∧
            framework.SelectedPartITensorFormulaAt

def TensorReformulationResult
    (framework : RosenFramework T) : Prop :=
  framework.connectionDifferenceIsTensor
      framework.connectionDifference framework.gravitationalMetric
        framework.flatMetric ∧
    framework.curvatureRewrittenFromTensorDifference
        framework.rewrittenCurvature framework.connectionDifference
          framework.gravitationalMetric framework.flatMetric ∧
      framework.gravitationalEnergyDensityIsTensor
          framework.gravitationalEnergyDensity
            framework.gravitationalMetric framework.flatMetric ∧
        framework.totalEnergyConservationRewrittenCovariantly
          framework.gravitationalEnergyDensity framework.selectedModel ∧
          framework.SelectedPartITensorFormulaAt

/--
The tensor route keeps Rosen's literal equations (7)-(10), not only the
named tensor and conservation outputs.
-/
theorem tensor_calculation_retains_part_i_equations_seven_through_ten
    (framework : RosenFramework T)
    (formal : framework.FormalTwoMetricResult)
    (calculation : framework.TensorReformulationCalculation) :
    framework.SelectedPartITensorFormulaAt :=
  (calculation formal).2.2.2.2

theorem tensor_calculation_yields_covariant_energy_reformulation
    (framework : RosenFramework T)
    (formal : framework.FormalTwoMetricResult)
    (calculation : framework.TensorReformulationCalculation)
    (sourceFormula : framework.SelectedPartITensorFormulaAt) :
    framework.TensorReformulationResult := by
  rcases calculation formal with
    ⟨connection, curvature, energy, conservation, _calculatedFormula⟩
  exact ⟨connection, curvature, energy, conservation, sourceFormula⟩

/-- The right-hand side of original Part I equation (9), with all four
flat-covariant derivative and quadratic-difference terms and their signs. -/
def selectedFlatDifferenceRicciComponentValueAt
    (framework : RosenFramework T)
    (mu nu : Fin 4) : Real :=
  let readout := framework.partITensorFormulaReadout
  (-(Finset.univ.sum fun alpha =>
      readout.connectionDifferenceDerivativeValueAt alpha mu nu alpha) +
    Finset.univ.sum (fun alpha =>
      readout.connectionDifferenceDerivativeValueAt alpha alpha mu nu) -
    Finset.univ.sum (fun alpha =>
      Finset.univ.sum fun beta =>
        readout.connectionDifferenceValueAt alpha alpha beta *
          readout.connectionDifferenceValueAt beta mu nu) +
      Finset.univ.sum (fun alpha =>
        Finset.univ.sum fun beta =>
          readout.connectionDifferenceValueAt alpha beta mu *
            readout.connectionDifferenceValueAt beta alpha nu))

/-- Rosen's adapter is deliberately the formal Part I branch: flat-space
physical geometry and Part II interpretation are not used or inferred. -/
def toMetricConnectionCurvatureContext
    (framework : RosenFramework T)
    (mu nu : Fin 4) :
    PhysicsLogic.Framework.MetricConnectionCurvatureContext
      T.Metric T.Tensor T.Tensor T.Model where
  selectedMetric := framework.gravitationalMetric
  selectedConnection := framework.connectionDifference
  selectedCurvature := framework.rewrittenCurvature
  selectedRegime := framework.selectedModel
  selectedBranch := .formalFlatConnectionDifferenceRicciRewrite
  selectedBackground := .formalFlatAuxiliaryMetric
  selectedMetricNondegeneracyValue :=
    framework.partITensorFormulaReadout.gravitationalDeterminantValue
  validity.validAt := fun metric model =>
    metric = framework.gravitationalMetric ∧
      model = framework.selectedModel ∧
        framework.FormalTwoMetricSetup
  metricConnectionRepresentsAt := fun metric connection model =>
    metric = framework.gravitationalMetric ∧
      connection = framework.connectionDifference ∧
        model = framework.selectedModel ∧
          framework.connectionDifferenceIsTensor
            connection metric framework.flatMetric
  contractedCurvatureRepresentsAt := fun curvature metric model =>
    curvature = framework.rewrittenCurvature ∧
      metric = framework.gravitationalMetric ∧
        model = framework.selectedModel ∧
          framework.curvatureRewrittenFromTensorDifference
            curvature framework.connectionDifference
              metric framework.flatMetric
  sourceBranchSupportsRepresentationAt :=
    fun branch background metric connection curvature model =>
      branch = .formalFlatConnectionDifferenceRicciRewrite ∧
        background = .formalFlatAuxiliaryMetric ∧
          metric = framework.gravitationalMetric ∧
            connection = framework.connectionDifference ∧
              curvature = framework.rewrittenCurvature ∧
                model = framework.selectedModel ∧
                  framework.flatMetricIntroducedAsFormalAuxiliary
                      framework.flatMetric ∧
                    framework.flatMetricAddsNoPhysicalPostulateInPartI
                      framework.flatMetric
  reportedContractedCurvatureValueAt := fun curvature _ =>
    framework.rewrittenCurvatureComponentValueAt curvature mu nu
  calculatedContractedCurvatureValueAt := fun _ _ _ =>
    framework.selectedFlatDifferenceRicciComponentValueAt mu nu
  sourceMetricConnectionCalculatedAt := fun branch metric connection model =>
    branch = .formalFlatConnectionDifferenceRicciRewrite ∧
      metric = framework.gravitationalMetric ∧
        connection = framework.connectionDifference ∧
          model = framework.selectedModel ∧
            framework.connectionDifferenceIsTensor
                connection metric framework.flatMetric ∧
              framework.partITensorFormulaReadout.EquationSevenAt ∧
                framework.partITensorFormulaReadout.EquationEightAt
  sourceContractedCurvatureCalculatedAt :=
    fun branch metric connection curvature model =>
      branch = .formalFlatConnectionDifferenceRicciRewrite ∧
        metric = framework.gravitationalMetric ∧
          connection = framework.connectionDifference ∧
            curvature = framework.rewrittenCurvature ∧
              model = framework.selectedModel ∧
                framework.curvatureRewrittenFromTensorDifference
                    curvature connection metric framework.flatMetric ∧
                  framework.partITensorFormulaReadout.EquationNineAt ∧
                    framework.partITensorFormulaReadout.EquationTenAt

theorem
    formal_flat_tensor_calculation_realizes_nonvacuous_metric_connection_curvature
    (framework : RosenFramework T)
    (mu nu : Fin 4)
    (formal : framework.FormalTwoMetricResult)
    (calculation : framework.TensorReformulationCalculation) :
    (framework.toMetricConnectionCurvatureContext mu nu)
      |>.NonvacuousMetricConnectionCurvatureAt := by
  have calculated := calculation formal
  have represented := calculated.2.2.2.2.1
  have formula := calculated.2.2.2.2.2
  have setup := formal.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨⟨rfl, rfl, setup⟩,
      formula.1.1,
      ⟨rfl, rfl, rfl, calculated.1⟩,
      ⟨rfl, rfl, rfl, calculated.2.1⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        setup.2.2.2.2.2.1, setup.2.2.2.2.2.2⟩⟩
  · have reported := represented.2.2.2.2.2.2.2.2.2.2.2.2.2.2 mu nu
    change framework.rewrittenCurvatureComponentValueAt
        framework.rewrittenCurvature mu nu =
      framework.selectedFlatDifferenceRicciComponentValueAt mu nu
    rw [reported]
    exact formula.2.2.2.1 mu nu
  · exact ⟨rfl, rfl, rfl, rfl, calculated.1,
      formula.2.1, formula.2.2.1⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, calculated.2.1,
      formula.2.2.2.1, formula.2.2.2.2⟩

def rosenMetricCurvatureDerivationObtains
    (framework : RosenFramework T)
    (_setup : framework.FormalTwoMetricSetup)
    (_connection :
      framework.connectionDifferenceIsTensor
        framework.connectionDifference framework.gravitationalMetric
          framework.flatMetric)
    (_curvature :
      framework.curvatureRewrittenFromTensorDifference
        framework.rewrittenCurvature framework.connectionDifference
          framework.gravitationalMetric framework.flatMetric)
    (_formula : framework.SelectedPartITensorFormulaAt)
    (_ : Rosen1940MetricCurvatureDerivation) : Prop :=
  framework.FormalTwoMetricSetup ∧
    framework.connectionDifferenceIsTensor
        framework.connectionDifference framework.gravitationalMetric
          framework.flatMetric ∧
      framework.curvatureRewrittenFromTensorDifference
          framework.rewrittenCurvature framework.connectionDifference
            framework.gravitationalMetric framework.flatMetric ∧
        framework.SelectedPartITensorFormulaAt

theorem formal_flat_source_realizes_source_metric_curvature_explanation
    (framework : RosenFramework T)
    (mu nu : Fin 4)
    (formal : framework.FormalTwoMetricResult)
    (calculation : framework.TensorReformulationCalculation) :
    (framework.toMetricConnectionCurvatureContext mu nu)
      |>.SourceStructuralMetricConnectionCurvatureExplanationAt
        .formalFlatDifferenceAndRewrittenRicci
          (framework.rosenMetricCurvatureDerivationObtains
            formal.1
            (calculation formal).1
            (calculation formal).2.1
            (calculation formal).2.2.2.2) := by
  have calculated := calculation formal
  exact (framework.toMetricConnectionCurvatureContext mu nu)
    |>.source_derivation_and_metric_curvature_realize_source_explanation
      .formalFlatDifferenceAndRewrittenRicci
      (framework.rosenMetricCurvatureDerivationObtains
        formal.1 calculated.1 calculated.2.1 calculated.2.2.2.2)
      ⟨formal.1, calculated.1, calculated.2.1, calculated.2.2.2.2⟩
      (formal_flat_tensor_calculation_realizes_nonvacuous_metric_connection_curvature
        framework mu nu formal calculation)

theorem shared_rosen_metric_curvature_retains_formal_background_and_original_formulas
    (framework : RosenFramework T)
    (mu nu : Fin 4)
    (formal : framework.FormalTwoMetricResult)
    (calculation : framework.TensorReformulationCalculation) :
    framework.flatMetricIntroducedAsFormalAuxiliary framework.flatMetric ∧
      framework.flatMetricAddsNoPhysicalPostulateInPartI framework.flatMetric ∧
        framework.SelectedPartITensorFormulaAt ∧
          ((framework.toMetricConnectionCurvatureContext mu nu)
            |>.NonvacuousMetricConnectionCurvatureAt) := by
  have calculated := calculation formal
  exact ⟨formal.1.2.2.2.2.2.1, formal.1.2.2.2.2.2.2,
    calculated.2.2.2.2,
    formal_flat_tensor_calculation_realizes_nonvacuous_metric_connection_curvature
      framework mu nu formal calculation⟩

def CovariantConditionCalculation
    (framework : RosenFramework T) : Prop :=
  framework.TensorReformulationResult →
    framework.gravitationalMetricApproachesFlatMetricWithoutField
        framework.gravitationalMetric framework.flatMetric ∧
      framework.exactAdditionalConditionCovariant
          framework.selectedCovariantCondition framework.gravitationalMetric
            framework.flatMetric ∧
        framework.conditionRestrictsCoordinateAmbiguity
            framework.selectedCovariantCondition framework.selectedSolution ∧
          framework.solutionSatisfiesAdditionalCondition
            framework.selectedSolution framework.selectedCovariantCondition

def CovariantConditionResult (framework : RosenFramework T) : Prop :=
  framework.gravitationalMetricApproachesFlatMetricWithoutField
      framework.gravitationalMetric framework.flatMetric ∧
    framework.exactAdditionalConditionCovariant
        framework.selectedCovariantCondition framework.gravitationalMetric
          framework.flatMetric ∧
      framework.conditionRestrictsCoordinateAmbiguity
          framework.selectedCovariantCondition framework.selectedSolution ∧
        framework.solutionSatisfiesAdditionalCondition
          framework.selectedSolution framework.selectedCovariantCondition

theorem additional_covariant_conditions_restrict_solution_form
    (framework : RosenFramework T)
    (tensorResult : framework.TensorReformulationResult)
    (calculation : framework.CovariantConditionCalculation) :
    framework.CovariantConditionResult :=
  calculation tensorResult

def PhysicalReinterpretationAssessment
    (framework : RosenFramework T) : Prop :=
  framework.FormalTwoMetricResult →
    framework.flatMetricAssignedPhysicalGeometryInPartII
        framework.flatMetric framework.flatSpaceInterpretation ∧
      framework.gravitationalMetricRepresentsFieldNotGeometryInPartII
          framework.gravitationalMetric framework.flatSpaceInterpretation ∧
        framework.einsteinFieldEquationsRetainedProvisionally
            framework.selectedModel ∧
          framework.physicalMetric framework.flatMetric ∧
            framework.dynamicallyRelevantMetric framework.flatMetric ∧
              framework.metricFixedIndependentlyOfSource
                  framework.flatMetric ∧
                framework.physicalMetric framework.gravitationalMetric ∧
                  framework.dynamicallyRelevantMetric
                      framework.gravitationalMetric ∧
                    framework.metricGovernedByFieldEquation
                        framework.gravitationalMetric framework.selectedModel ∧
                      ¬framework.metricFixedIndependentlyOfSource
                        framework.gravitationalMetric ∧
                      framework.interpretationsDistinctAt
                        framework.flatSpaceInterpretation
                          framework.einsteinInterpretation
                            framework.selectedRegime

def PhysicalReinterpretationResult
    (framework : RosenFramework T) : Prop :=
  framework.flatMetricAssignedPhysicalGeometryInPartII
      framework.flatMetric framework.flatSpaceInterpretation ∧
    framework.gravitationalMetricRepresentsFieldNotGeometryInPartII
        framework.gravitationalMetric framework.flatSpaceInterpretation ∧
      framework.einsteinFieldEquationsRetainedProvisionally
          framework.selectedModel ∧
        framework.physicalMetric framework.flatMetric ∧
          framework.dynamicallyRelevantMetric framework.flatMetric ∧
            framework.metricFixedIndependentlyOfSource framework.flatMetric ∧
              framework.physicalMetric framework.gravitationalMetric ∧
                framework.dynamicallyRelevantMetric
                    framework.gravitationalMetric ∧
                  framework.metricGovernedByFieldEquation
                      framework.gravitationalMetric framework.selectedModel ∧
                    ¬framework.metricFixedIndependentlyOfSource
                      framework.gravitationalMetric ∧
                    framework.interpretationsDistinctAt
                      framework.flatSpaceInterpretation
                        framework.einsteinInterpretation
                          framework.selectedRegime

theorem part_ii_reinterpretation_makes_flat_metric_physical
    (framework : RosenFramework T)
    (formal : framework.FormalTwoMetricResult)
    (assessment : framework.PhysicalReinterpretationAssessment) :
    framework.PhysicalReinterpretationResult :=
  assessment formal

def CovariantFixedBackgroundResult
    (framework : RosenFramework T) : Prop :=
  framework.selectedLawCovarianceContext.LawCovariant () ∧
    framework.selectedBackgroundStructureContext.FixedPhysicalBackground
        framework.flatMetric ∧
      framework.selectedBackgroundStructureContext.DynamicalStructureIn
          framework.gravitationalMetric framework.selectedModel ∧
        ¬framework.selectedBackgroundStructureContext.BackgroundIndependent

theorem physical_flat_metric_and_dynamical_gravitational_metric_realize_covariant_fixed_background
    (framework : RosenFramework T)
    (formal : framework.FormalTwoMetricResult)
    (physical : framework.PhysicalReinterpretationResult) :
    framework.CovariantFixedBackgroundResult := by
  rcases physical with
    ⟨_flatGeometry, _fieldNotGeometry, _equationsRetained,
      flatPhysical, flatRelevant, flatFixed,
      gravitationalPhysical, gravitationalRelevant,
      gravitationalGoverned, gravitationalNotFixed, _distinct⟩
  have fixed :
      framework.selectedBackgroundStructureContext.FixedPhysicalBackground
        framework.flatMetric :=
    ⟨flatPhysical, flatRelevant, flatFixed⟩
  have dynamical :
      framework.selectedBackgroundStructureContext.DynamicalStructureIn
        framework.gravitationalMetric framework.selectedModel :=
    ⟨gravitationalPhysical, gravitationalRelevant,
      gravitationalGoverned, gravitationalNotFixed⟩
  refine ⟨formal.2, fixed, dynamical, ?_⟩
  intro independent
  exact
    (background_independence_excludes_fixed_physical_background
      framework.selectedBackgroundStructureContext independent
        framework.flatMetric)
      fixed

def FlatSpaceMotionCalculation (framework : RosenFramework T) : Prop :=
  framework.PhysicalReinterpretationResult →
    framework.geodesicEquationRewrittenUsingFlatInterval
        framework.selectedParticle framework.gravitationalMetric
          framework.flatMetric ∧
      framework.variableMassLawCalculated
          framework.selectedVariableMass framework.selectedParticle
            framework.gravitationalMetric framework.flatMetric ∧
        framework.inertialAndGravitationalMassRemainEqual
            framework.selectedParticle ∧
          framework.properMassDependsOnGravitationalField
              framework.selectedVariableMass framework.gravitationalMetric ∧
            framework.particleStreamMotionConsistentWithFieldEquations
                framework.selectedParticle framework.selectedModel ∧
              framework.SelectedPartIIMotionFormulaAt

def FlatSpaceMotionResult (framework : RosenFramework T) : Prop :=
  framework.geodesicEquationRewrittenUsingFlatInterval
      framework.selectedParticle framework.gravitationalMetric
        framework.flatMetric ∧
    framework.variableMassLawCalculated
        framework.selectedVariableMass framework.selectedParticle
          framework.gravitationalMetric framework.flatMetric ∧
      framework.inertialAndGravitationalMassRemainEqual
          framework.selectedParticle ∧
        framework.properMassDependsOnGravitationalField
            framework.selectedVariableMass framework.gravitationalMetric ∧
          framework.particleStreamMotionConsistentWithFieldEquations
              framework.selectedParticle framework.selectedModel ∧
            framework.SelectedPartIIMotionFormulaAt

theorem flat_interval_rewrite_yields_variable_mass_motion
    (framework : RosenFramework T)
    (physical : framework.PhysicalReinterpretationResult)
    (calculation : framework.FlatSpaceMotionCalculation) :
    framework.FlatSpaceMotionResult :=
  calculation physical

theorem variable_mass_motion_retains_part_ii_printed_mass_formulas
    (framework : RosenFramework T)
    (motion : framework.FlatSpaceMotionResult) :
    framework.SelectedPartIIMotionFormulaAt :=
  motion.2.2.2.2.2

def ScopedEmpiricalAgreementCalculation
    (framework : RosenFramework T) : Prop :=
  framework.FlatSpaceMotionResult →
    framework.threeCrucialTestsIncluded framework.crucialTestPrediction ∧
      framework.interpretationsAgreeOnPredictionAt
          framework.flatSpaceInterpretation framework.einsteinInterpretation
            framework.crucialTestPrediction framework.selectedRegime ∧
        framework.gravitationalRedshiftIncluded
            framework.redshiftPrediction ∧
          framework.interpretationsAgreeOnPredictionAt
              framework.flatSpaceInterpretation
                framework.einsteinInterpretation framework.redshiftPrediction
                  framework.selectedRegime ∧
            framework.equivalenceValidForCoordinatesNotIntervals
              framework.selectedRegime

def ScopedEmpiricalAgreementResult
    (framework : RosenFramework T) : Prop :=
  framework.threeCrucialTestsIncluded framework.crucialTestPrediction ∧
    framework.interpretationsAgreeOnPredictionAt
        framework.flatSpaceInterpretation framework.einsteinInterpretation
          framework.crucialTestPrediction framework.selectedRegime ∧
      framework.gravitationalRedshiftIncluded framework.redshiftPrediction ∧
        framework.interpretationsAgreeOnPredictionAt
            framework.flatSpaceInterpretation framework.einsteinInterpretation
              framework.redshiftPrediction framework.selectedRegime ∧
          framework.equivalenceValidForCoordinatesNotIntervals
            framework.selectedRegime

theorem shared_motion_equations_give_only_scoped_empirical_agreement
    (framework : RosenFramework T)
    (motion : framework.FlatSpaceMotionResult)
    (calculation : framework.ScopedEmpiricalAgreementCalculation) :
    framework.ScopedEmpiricalAgreementResult :=
  calculation motion

def DiscriminatingPredictionAssessment
    (framework : RosenFramework T) : Prop :=
  framework.ScopedEmpiricalAgreementResult →
    framework.flatInterpretationPredictsAbsoluteFrame
        framework.flatSpaceInterpretation framework.absoluteFramePrediction ∧
      framework.einsteinInterpretationExcludesEtherDrift
          framework.einsteinInterpretation framework.absoluteFramePrediction ∧
        framework.interpretationsDistinctAt
            framework.flatSpaceInterpretation framework.einsteinInterpretation
              framework.selectedRegime ∧
          framework.millerResultExplanationSuggested
              framework.absoluteFramePrediction ∧
            framework.millerResultAnalysisDeferred
              framework.absoluteFramePrediction

def DiscriminatingPredictionResult
    (framework : RosenFramework T) : Prop :=
  framework.flatInterpretationPredictsAbsoluteFrame
      framework.flatSpaceInterpretation framework.absoluteFramePrediction ∧
    framework.einsteinInterpretationExcludesEtherDrift
        framework.einsteinInterpretation framework.absoluteFramePrediction ∧
      framework.interpretationsDistinctAt
          framework.flatSpaceInterpretation framework.einsteinInterpretation
            framework.selectedRegime ∧
        framework.millerResultExplanationSuggested
            framework.absoluteFramePrediction ∧
          framework.millerResultAnalysisDeferred
            framework.absoluteFramePrediction

theorem later_prediction_separates_the_interpretations_but_retains_deferred_test
    (framework : RosenFramework T)
    (agreement : framework.ScopedEmpiricalAgreementResult)
    (assessment : framework.DiscriminatingPredictionAssessment) :
    framework.DiscriminatingPredictionResult :=
  assessment agreement

def CosmologicalAssessment (framework : RosenFramework T) : Prop :=
  framework.PhysicalReinterpretationResult →
    framework.cosmologicalTermIncompatibleWithFlatAsymptotics
        framework.cosmologicalInterpretation ∧
      framework.cosmicExpansionReinterpretedAsMatterMotionInFlatSpace
          framework.cosmologicalInterpretation ∧
        framework.cosmologicalHomogeneityNotRequired
            framework.cosmologicalInterpretation ∧
          framework.geometrizationOfGravityAbandoned
            framework.flatSpaceInterpretation

def CosmologicalResult (framework : RosenFramework T) : Prop :=
  framework.cosmologicalTermIncompatibleWithFlatAsymptotics
      framework.cosmologicalInterpretation ∧
    framework.cosmicExpansionReinterpretedAsMatterMotionInFlatSpace
        framework.cosmologicalInterpretation ∧
      framework.cosmologicalHomogeneityNotRequired
          framework.cosmologicalInterpretation ∧
        framework.geometrizationOfGravityAbandoned
          framework.flatSpaceInterpretation

theorem physical_flat_space_reinterprets_cosmological_scope
    (framework : RosenFramework T)
    (physical : framework.PhysicalReinterpretationResult)
    (assessment : framework.CosmologicalAssessment) :
    framework.CosmologicalResult :=
  assessment physical

def OpenFoundationalResult (framework : RosenFramework T) : Prop :=
  framework.alternativeFieldEquationsBecomeAvailable framework.flatMetric ∧
    framework.alternativeFieldEquationInvestigationDeferred
        framework.flatMetric ∧
      framework.independentPostulatesNotYetSupplied
          framework.flatSpaceInterpretation ∧
        framework.independentConstructionDeferred
          framework.flatSpaceInterpretation

def CompletePaperResult (framework : RosenFramework T) : Prop :=
  framework.FormalTwoMetricResult ∧
    framework.TensorReformulationResult ∧
      framework.CovariantConditionResult ∧
        framework.PhysicalReinterpretationResult ∧
          framework.FlatSpaceMotionResult ∧
            framework.ScopedEmpiricalAgreementResult ∧
              framework.DiscriminatingPredictionResult ∧
                framework.CosmologicalResult ∧
                  framework.OpenFoundationalResult

theorem paper_routes_preserve_formal_physical_empirical_and_open_scopes
    (framework : RosenFramework T)
    (formal : framework.FormalTwoMetricResult)
    (tensorResult : framework.TensorReformulationResult)
    (conditions : framework.CovariantConditionResult)
    (physical : framework.PhysicalReinterpretationResult)
    (motion : framework.FlatSpaceMotionResult)
    (agreement : framework.ScopedEmpiricalAgreementResult)
    (discrimination : framework.DiscriminatingPredictionResult)
    (cosmology : framework.CosmologicalResult)
    (openFoundations : framework.OpenFoundationalResult) :
    framework.CompletePaperResult :=
  ⟨formal, tensorResult, conditions, physical, motion, agreement,
    discrimination, cosmology, openFoundations⟩

namespace Countermodels

noncomputable def sourcePartIIVariableMassFormula :
    PartIIMotionFormulaReadout Unit Unit Unit where
  selectedGravitationalMetric := ()
  selectedFlatMetric := ()
  selectedParticle := ()
  selectedVariableMass := ()
  referenceRestMassValue := 2
  properMassValue := 1
  flatToGravitationalIntervalRatioValue := 1 / 2
  gravitationalToFlatIntervalScalarValue := 2
  flatTemporalMetricValue := 1
  gravitationalTemporalMetricValue := 4
  inertialMassValue := 1
  gravitationalMassValue := 1
  weakFieldPotentialValue := 1 / 4
  weakFieldFlatTemporalMetricValue := 1
  weakFieldGravitationalTemporalMetricValue := 3 / 2
  weakFieldMassApproximationValue := 3 / 2

theorem part_ii_exact_and_weak_field_variable_mass_formulas_are_inhabited :
    sourcePartIIVariableMassFormula.SourceFormulaAt := by
  have squareRootFour : Real.sqrt (4 : Real) = 2 := by
    convert Real.sqrt_sq (by norm_num : (0 : Real) ≤ 2) using 1
    norm_num
  norm_num [PartIIMotionFormulaReadout.SourceFormulaAt,
    PartIIMotionFormulaReadout.FormulaDomainAt,
    PartIIMotionFormulaReadout.EquationSixIntervalMassAt,
    PartIIMotionFormulaReadout.EquationTenScalarMassAt,
    PartIIMotionFormulaReadout.EquationTwelveRestFrameMassAt,
    PartIIMotionFormulaReadout.EquationThirteenWeakFieldMassAt,
    PartIIMotionFormulaReadout.EqualInertialAndGravitationalMassAt,
    sourcePartIIVariableMassFormula, squareRootFour]
  all_goals rfl

inductive TestInterpretation where
  | einstein
  | flatSpace
deriving DecidableEq

structure ReducedSelectedPredictionReadout where
  regimeScaleValue : Real
  perihelionAdvanceValueAt : TestInterpretation → Real
  lightDeflectionValueAt : TestInterpretation → Real
  gravitationalRedshiftValueAt : TestInterpretation → Real

def sameSelectedPredictions
    (left right : TestInterpretation)
    (readout : ReducedSelectedPredictionReadout) : Prop :=
  0 < readout.regimeScaleValue ∧
    readout.perihelionAdvanceValueAt left =
        readout.perihelionAdvanceValueAt right ∧
      readout.lightDeflectionValueAt left =
          readout.lightDeflectionValueAt right ∧
        readout.gravitationalRedshiftValueAt left =
          readout.gravitationalRedshiftValueAt right

def scopedPredictionAgreement : ReducedSelectedPredictionReadout where
  regimeScaleValue := 1
  perihelionAdvanceValueAt := fun _ => 43
  lightDeflectionValueAt := fun _ => 2
  gravitationalRedshiftValueAt := fun _ => 1

def physicallyEquivalent
    (left right : TestInterpretation) : Prop :=
  left = right

theorem scoped_prediction_agreement_does_not_identify_physical_interpretations :
    sameSelectedPredictions .einstein .flatSpace
        scopedPredictionAgreement ∧
      ¬physicallyEquivalent .einstein .flatSpace := by
  refine ⟨?_, ?_⟩
  · norm_num [sameSelectedPredictions, scopedPredictionAgreement]
  intro identification
  cases identification

structure ReducedAuxiliaryMetricReadout where
  auxiliaryMetricCurvatureValue : Real
  selectedPhysicalMetricCurvatureValue : Real
  physicalBackgroundAssignmentCount : Nat

def ReducedAuxiliaryMetricReadout.HasFormalFlatAuxiliaryMetric
    (readout : ReducedAuxiliaryMetricReadout) : Prop :=
  readout.auxiliaryMetricCurvatureValue = 0

def ReducedAuxiliaryMetricReadout.HasAssignedPhysicalFlatGeometry
    (readout : ReducedAuxiliaryMetricReadout) : Prop :=
  0 < readout.physicalBackgroundAssignmentCount ∧
    readout.selectedPhysicalMetricCurvatureValue = 0

noncomputable def formalFlatMetricWithoutPhysicalAssignment :
    ReducedAuxiliaryMetricReadout where
  auxiliaryMetricCurvatureValue := 0
  selectedPhysicalMetricCurvatureValue := 1
  physicalBackgroundAssignmentCount := 0

theorem formal_auxiliary_status_does_not_supply_physical_geometry :
    formalFlatMetricWithoutPhysicalAssignment.HasFormalFlatAuxiliaryMetric ∧
      ¬formalFlatMetricWithoutPhysicalAssignment.HasAssignedPhysicalFlatGeometry := by
  norm_num [ReducedAuxiliaryMetricReadout.HasFormalFlatAuxiliaryMetric,
    ReducedAuxiliaryMetricReadout.HasAssignedPhysicalFlatGeometry,
    formalFlatMetricWithoutPhysicalAssignment]

structure ReducedVariableMassReadout where
  referenceRestMassValue : Real
  flatTemporalMetricValue : Real
  firstGravitationalTemporalMetricValue : Real
  secondGravitationalTemporalMetricValue : Real
  firstProperMassValue : Real
  secondProperMassValue : Real
  firstInertialMassValue : Real
  secondInertialMassValue : Real
  firstGravitationalMassValue : Real
  secondGravitationalMassValue : Real

def ReducedVariableMassReadout.HasRestFrameMassLaw
    (readout : ReducedVariableMassReadout) : Prop :=
  0 < readout.referenceRestMassValue ∧
    0 < readout.flatTemporalMetricValue ∧
      0 < readout.firstGravitationalTemporalMetricValue ∧
        0 < readout.secondGravitationalTemporalMetricValue ∧
          readout.firstProperMassValue =
              readout.referenceRestMassValue *
                Real.sqrt
                  (readout.flatTemporalMetricValue /
                    readout.firstGravitationalTemporalMetricValue) ∧
            readout.secondProperMassValue =
              readout.referenceRestMassValue *
                Real.sqrt
                  (readout.flatTemporalMetricValue /
                    readout.secondGravitationalTemporalMetricValue)

def ReducedVariableMassReadout.HasEqualInertialAndGravitationalMass
    (readout : ReducedVariableMassReadout) : Prop :=
  readout.firstInertialMassValue = readout.firstGravitationalMassValue ∧
    readout.secondInertialMassValue = readout.secondGravitationalMassValue ∧
      readout.firstInertialMassValue = readout.firstProperMassValue ∧
        readout.secondInertialMassValue = readout.secondProperMassValue

def ReducedVariableMassReadout.HasConstantProperMass
    (readout : ReducedVariableMassReadout) : Prop :=
  readout.firstProperMassValue = readout.secondProperMassValue

noncomputable def equalInertialAndGravitationalButVariableMass :
    ReducedVariableMassReadout where
  referenceRestMassValue := 2
  flatTemporalMetricValue := 1
  firstGravitationalTemporalMetricValue := 1
  secondGravitationalTemporalMetricValue := 4
  firstProperMassValue := 2
  secondProperMassValue := 1
  firstInertialMassValue := 2
  secondInertialMassValue := 1
  firstGravitationalMassValue := 2
  secondGravitationalMassValue := 1

theorem equal_inertial_and_gravitational_mass_does_not_imply_constant_mass :
    equalInertialAndGravitationalButVariableMass.HasRestFrameMassLaw ∧
      equalInertialAndGravitationalButVariableMass.HasEqualInertialAndGravitationalMass ∧
        ¬equalInertialAndGravitationalButVariableMass.HasConstantProperMass := by
  have squareRootFour : Real.sqrt (4 : Real) = 2 := by
    convert Real.sqrt_sq (by norm_num : (0 : Real) ≤ 2) using 1
    norm_num
  norm_num [ReducedVariableMassReadout.HasRestFrameMassLaw,
    ReducedVariableMassReadout.HasEqualInertialAndGravitationalMass,
    ReducedVariableMassReadout.HasConstantProperMass,
    equalInertialAndGravitationalButVariableMass, squareRootFour]
  all_goals rfl

noncomputable def equalMassesWithoutPrintedRestFrameFormula :
    ReducedVariableMassReadout :=
  { equalInertialAndGravitationalButVariableMass with
    secondProperMassValue := 2
    secondInertialMassValue := 2
    secondGravitationalMassValue := 2 }

theorem equal_mass_labels_do_not_supply_printed_rest_frame_mass_formula :
    equalMassesWithoutPrintedRestFrameFormula.HasEqualInertialAndGravitationalMass ∧
      ¬equalMassesWithoutPrintedRestFrameFormula.HasRestFrameMassLaw := by
  constructor
  · norm_num [ReducedVariableMassReadout.HasEqualInertialAndGravitationalMass,
      equalMassesWithoutPrintedRestFrameFormula,
      equalInertialAndGravitationalButVariableMass]
  · intro formula
    have secondMassLaw := formula.2.2.2.2.2
    have squareRootFour : Real.sqrt (4 : Real) = 2 := by
      convert Real.sqrt_sq (by norm_num : (0 : Real) ≤ 2) using 1
      norm_num
    change (2 : Real) = 2 * Real.sqrt ((1 : Real) / 4) at secondMassLaw
    simp [squareRootFour] at secondMassLaw

theorem weak_field_mass_approximation_is_not_an_exact_strong_field_mass :
    sourcePartIIVariableMassFormula.SourceFormulaAt ∧
      sourcePartIIVariableMassFormula.weakFieldMassApproximationValue ≠
        sourcePartIIVariableMassFormula.properMassValue := by
  refine ⟨part_ii_exact_and_weak_field_variable_mass_formulas_are_inhabited, ?_⟩
  norm_num [sourcePartIIVariableMassFormula]

structure ReducedPhysicalMetricRoleReadout where
  lawCovarianceResidualValue : Real
  flatMetricCurvatureValue : Real
  gravitationalMetricCurvatureValue : Real
  flatPhysicalGeometryAssignmentValue : Nat
  gravitationalGeometryAssignmentValue : Nat
  flatMetricSourceResponseValue : Real
  gravitationalMetricSourceResponseValue : Real

def ReducedPhysicalMetricRoleReadout.HasCovariantTwoMetricLaw
    (readout : ReducedPhysicalMetricRoleReadout) : Prop :=
  readout.lawCovarianceResidualValue = 0

def ReducedPhysicalMetricRoleReadout.HasFixedPhysicalFlatGeometry
    (readout : ReducedPhysicalMetricRoleReadout) : Prop :=
  readout.flatMetricCurvatureValue = 0 ∧
    readout.flatPhysicalGeometryAssignmentValue = 1 ∧
      readout.flatMetricSourceResponseValue = 0

def ReducedPhysicalMetricRoleReadout.HasDynamicalNongeometricGravitationalField
    (readout : ReducedPhysicalMetricRoleReadout) : Prop :=
  readout.gravitationalMetricSourceResponseValue ≠ 0 ∧
    readout.gravitationalGeometryAssignmentValue = 0

def ReducedPhysicalMetricRoleReadout.HasBackgroundIndependence
    (readout : ReducedPhysicalMetricRoleReadout) : Prop :=
  readout.flatPhysicalGeometryAssignmentValue = 0 ∨
    readout.flatMetricSourceResponseValue ≠ 0

def ReducedPhysicalMetricRoleReadout.HasGeometrizedGravitationalMetric
    (readout : ReducedPhysicalMetricRoleReadout) : Prop :=
  0 < readout.gravitationalGeometryAssignmentValue

def physicalFlatBackgroundWithDynamicalGravitationalField :
    ReducedPhysicalMetricRoleReadout where
  lawCovarianceResidualValue := 0
  flatMetricCurvatureValue := 0
  gravitationalMetricCurvatureValue := 1
  flatPhysicalGeometryAssignmentValue := 1
  gravitationalGeometryAssignmentValue := 0
  flatMetricSourceResponseValue := 0
  gravitationalMetricSourceResponseValue := 1

theorem covariant_dynamical_gravity_does_not_remove_a_fixed_physical_background :
    physicalFlatBackgroundWithDynamicalGravitationalField.HasCovariantTwoMetricLaw ∧
      physicalFlatBackgroundWithDynamicalGravitationalField.HasFixedPhysicalFlatGeometry ∧
        physicalFlatBackgroundWithDynamicalGravitationalField.HasDynamicalNongeometricGravitationalField ∧
          ¬physicalFlatBackgroundWithDynamicalGravitationalField.HasBackgroundIndependence := by
  norm_num [ReducedPhysicalMetricRoleReadout.HasCovariantTwoMetricLaw,
    ReducedPhysicalMetricRoleReadout.HasFixedPhysicalFlatGeometry,
    ReducedPhysicalMetricRoleReadout.HasDynamicalNongeometricGravitationalField,
    ReducedPhysicalMetricRoleReadout.HasBackgroundIndependence,
    physicalFlatBackgroundWithDynamicalGravitationalField]

theorem dynamical_gravitational_metric_does_not_restore_geometrized_gravity :
    physicalFlatBackgroundWithDynamicalGravitationalField.HasDynamicalNongeometricGravitationalField ∧
      ¬physicalFlatBackgroundWithDynamicalGravitationalField.HasGeometrizedGravitationalMetric := by
  norm_num [
    ReducedPhysicalMetricRoleReadout.HasDynamicalNongeometricGravitationalField,
    ReducedPhysicalMetricRoleReadout.HasGeometrizedGravitationalMetric,
    physicalFlatBackgroundWithDynamicalGravitationalField]

structure ReducedIntervalComparisonReadout where
  sharedCoordinateDisplacementValue : Real
  einsteinGravitationalIntervalValue : Real
  physicalFlatIntervalValue : Real

def ReducedIntervalComparisonReadout.HasSharedCoordinateMotion
    (readout : ReducedIntervalComparisonReadout) : Prop :=
  readout.sharedCoordinateDisplacementValue ≠ 0

def ReducedIntervalComparisonReadout.HasIdenticalPhysicalIntervals
    (readout : ReducedIntervalComparisonReadout) : Prop :=
  readout.einsteinGravitationalIntervalValue =
    readout.physicalFlatIntervalValue

def commonCoordinateMotionWithDifferentIntervals :
    ReducedIntervalComparisonReadout where
  sharedCoordinateDisplacementValue := 2
  einsteinGravitationalIntervalValue := 1
  physicalFlatIntervalValue := 2

theorem shared_coordinate_motion_does_not_identify_physical_intervals :
    commonCoordinateMotionWithDifferentIntervals.HasSharedCoordinateMotion ∧
      ¬commonCoordinateMotionWithDifferentIntervals.HasIdenticalPhysicalIntervals := by
  norm_num [ReducedIntervalComparisonReadout.HasSharedCoordinateMotion,
    ReducedIntervalComparisonReadout.HasIdenticalPhysicalIntervals,
    commonCoordinateMotionWithDifferentIntervals]

structure ReducedAbsoluteFrameReadout where
  localGravitationalForceValue : Real
  gravitationalPotentialValue : Real
  refractiveIndexValue : Real
  relativeFrameVelocityValue : Real
  predictedLightDragValue : Real

def ReducedAbsoluteFrameReadout.HasForceFreeNontrivialPotential
    (readout : ReducedAbsoluteFrameReadout) : Prop :=
  readout.localGravitationalForceValue = 0 ∧
    readout.gravitationalPotentialValue ≠ 0

def ReducedAbsoluteFrameReadout.HasAbsoluteFrameLightDrag
    (readout : ReducedAbsoluteFrameReadout) : Prop :=
  readout.refractiveIndexValue ≠ 1 ∧
    readout.relativeFrameVelocityValue ≠ 0 ∧
      readout.predictedLightDragValue ≠ 0

def forceFreePotentialWithAbsoluteFrameLightDrag :
    ReducedAbsoluteFrameReadout where
  localGravitationalForceValue := 0
  gravitationalPotentialValue := 1
  refractiveIndexValue := 2
  relativeFrameVelocityValue := 1
  predictedLightDragValue := 1

theorem vanishing_gravitational_force_does_not_exclude_absolute_frame_light_drag :
    forceFreePotentialWithAbsoluteFrameLightDrag.HasForceFreeNontrivialPotential ∧
      forceFreePotentialWithAbsoluteFrameLightDrag.HasAbsoluteFrameLightDrag := by
  norm_num [ReducedAbsoluteFrameReadout.HasForceFreeNontrivialPotential,
    ReducedAbsoluteFrameReadout.HasAbsoluteFrameLightDrag,
    forceFreePotentialWithAbsoluteFrameLightDrag]

structure ReducedCosmologicalInterpretationReadout where
  physicalGeometryCurvatureValue : Real
  matterDistributionExpansionRateValue : Real
  physicalSpaceExpansionRateValue : Real

def ReducedCosmologicalInterpretationReadout.HasMatterExpansionInFlatSpace
    (readout : ReducedCosmologicalInterpretationReadout) : Prop :=
  readout.physicalGeometryCurvatureValue = 0 ∧
    0 < readout.matterDistributionExpansionRateValue

def ReducedCosmologicalInterpretationReadout.HasExpandingPhysicalSpace
    (readout : ReducedCosmologicalInterpretationReadout) : Prop :=
  0 < readout.physicalSpaceExpansionRateValue

def expandingMatterDistributionInFixedFlatSpace :
    ReducedCosmologicalInterpretationReadout where
  physicalGeometryCurvatureValue := 0
  matterDistributionExpansionRateValue := 1
  physicalSpaceExpansionRateValue := 0

theorem expanding_matter_in_flat_space_does_not_imply_expanding_geometry :
    expandingMatterDistributionInFixedFlatSpace.HasMatterExpansionInFlatSpace ∧
      ¬expandingMatterDistributionInFixedFlatSpace.HasExpandingPhysicalSpace := by
  norm_num [ReducedCosmologicalInterpretationReadout.HasMatterExpansionInFlatSpace,
    ReducedCosmologicalInterpretationReadout.HasExpandingPhysicalSpace,
    expandingMatterDistributionInFixedFlatSpace]

end Countermodels

end RosenFramework

namespace PointwiseGeometry

open PhysicsLogic.Framework.FiniteMetricGeometry

abbrev ComputedTensor :=
  (CoordinateIndex → CoordinateIndex → CoordinateIndex → ℚ) ⊕ MetricComponents

/-- Equations (7)-(10) instantiated by computed metric two-jets. The comma
derivatives are covariant derivatives for the selected auxiliary metric. -/
noncomputable def partIReadout (jet auxiliary : MetricTwoJet) :
    PartITensorFormulaReadout MetricTwoJet ComputedTensor where
  selectedGravitationalMetric := jet
  selectedFlatMetric := auxiliary
  selectedConnectionDifference := .inl (jet.connectionDifference auxiliary)
  selectedRewrittenCurvature := .inr jet.sourceRicci
  gravitationalChristoffelValueAt := fun rho mu nu =>
    (jet.christoffel rho mu nu : Real)
  flatChristoffelValueAt := fun rho mu nu =>
    (auxiliary.christoffel rho mu nu : Real)
  connectionDifferenceValueAt := fun rho mu nu =>
    (jet.connectionDifference auxiliary rho mu nu : Real)
  inverseGravitationalMetricValueAt := fun mu nu =>
    (jet.inverseMetric mu nu : Real)
  gravitationalMetricDerivativeValueAt := fun mu nu d =>
    (jet.auxiliaryCovariantMetricDerivative auxiliary d mu nu : Real)
  connectionDifferenceDerivativeValueAt := fun rho mu nu d =>
    (jet.auxiliaryCovariantDifferenceDerivative auxiliary d rho mu nu : Real)
  ricciValueAt := fun mu nu => (jet.sourceRicci mu nu : Real)
  gravitationalDeterminantValue := (jet.metric.det : Real)
  flatDeterminantValue := (auxiliary.metric.det : Real)
  kappaValue := Real.sqrt ((jet.metric.det : Real) / (auxiliary.metric.det : Real))

theorem computed_metric_values_supply_original_part_i_formulas
    (jet auxiliary : MetricTwoJet)
    (nondegenerate : jet.metric.det ≠ 0)
    (auxiliaryNondegenerate : auxiliary.metric.det ≠ 0)
    (ratio : 0 ≤ jet.metric.det / auxiliary.metric.det)
    (connection : jet.ConnectionDifferenceFormula auxiliary)
    (contraction : jet.FlatDifferenceRicciFormula auxiliary) :
    (partIReadout jet auxiliary).SourceFormulaAt := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · change (jet.metric.det : Real) ≠ 0 ∧
      (auxiliary.metric.det : Real) ≠ 0 ∧
        0 ≤ (jet.metric.det : Real) / (auxiliary.metric.det : Real)
    exact ⟨by exact_mod_cast nondegenerate,
      by exact_mod_cast auxiliaryNondegenerate, by exact_mod_cast ratio⟩
  · intro rho mu nu
    change (jet.christoffel rho mu nu : Real) =
      (auxiliary.christoffel rho mu nu : Real) +
        (jet.connectionDifference auxiliary rho mu nu : Real)
    simp [MetricTwoJet.connectionDifference]
  · intro rho mu nu
    have identity := connection rho mu nu
    simp only [MetricTwoJet.differenceFromMetricDerivative,
      coordinate_sum_eq_finset_sum] at identity
    change (jet.connectionDifference auxiliary rho mu nu : Real) = _
    dsimp only [partIReadout]
    have lifted := congrArg (fun value : ℚ => (value : Real)) identity
    push_cast at lifted
    exact lifted
  · intro mu nu
    have identity := contraction mu nu
    simp only [MetricTwoJet.differenceRicci, coordinate_sum_eq_finset_sum] at identity
    change (jet.sourceRicci mu nu : Real) = _
    dsimp only [partIReadout]
    exact_mod_cast identity

theorem computed_formal_flat_geometry_realizes_paper_and_shared_contract
    (jet auxiliary : MetricTwoJet) (mu nu : CoordinateIndex)
    (coherent : jet.Coherent) (auxiliaryCoherent : auxiliary.Coherent)
    (lorentzian : jet.LorentzianAtPoint)
    (auxiliaryLorentzian : auxiliary.LorentzianAtPoint)
    (nondegenerate : jet.metric.det ≠ 0)
    (auxiliaryNondegenerate : auxiliary.metric.det ≠ 0)
    (ratio : 0 ≤ jet.metric.det / auxiliary.metric.det)
    (flat : auxiliary.FullCurvatureZero)
    (connection : jet.ConnectionDifferenceFormula auxiliary)
    (contraction : jet.FlatDifferenceRicciFormula auxiliary) :
    (partIReadout jet auxiliary).SourceFormulaAt ∧
      (jet.toFormalFlatContext auxiliary mu nu).NonvacuousMetricConnectionCurvatureAt :=
  ⟨computed_metric_values_supply_original_part_i_formulas jet auxiliary
      nondegenerate auxiliaryNondegenerate ratio connection contraction,
    jet.computed_flat_difference_geometry_realizes_shared_contract auxiliary mu nu
      coherent auxiliaryCoherent lorentzian auxiliaryLorentzian
      nondegenerate flat connection contraction⟩

theorem original_spherical_auxiliary_has_nonzero_coordinate_connection :
    (partIReadout sphericalFlatJet sphericalFlatJet).SourceFormulaAt ∧
      sphericalFlatJet.FullCurvatureZero ∧ ¬sphericalFlatJet.ConnectionZero := by
  have determinant : sphericalFlatJet.metric.det = -1 := minkowski_metric_determinant
  have nondegenerate : sphericalFlatJet.metric.det ≠ 0 := by rw [determinant]; norm_num
  have ratio : 0 ≤ sphericalFlatJet.metric.det / sphericalFlatJet.metric.det := by
    rw [determinant]
    norm_num
  exact ⟨computed_metric_values_supply_original_part_i_formulas
      sphericalFlatJet sphericalFlatJet nondegenerate nondegenerate ratio
      spherical_flat_auxiliary_retains_connection_difference_formula.1
      spherical_flat_auxiliary_ricci_rewrite_is_computed,
    spherical_flat_metric_has_zero_full_curvature,
    spherical_flat_metric_has_nonzero_connection.2⟩

theorem original_formal_flat_rewrite_does_not_impose_vacuum
    (mu nu : CoordinateIndex) :
    (partIReadout nonvacuumCurvatureJet cartesianFlatJet).SourceFormulaAt ∧
      ((nonvacuumCurvatureJet.toFormalFlatContext cartesianFlatJet mu nu)
        |>.NonvacuousMetricConnectionCurvatureAt) ∧
          ¬nonvacuumCurvatureJet.ContractedVacuum := by
  have determinant : nonvacuumCurvatureJet.metric.det = -1 := minkowski_metric_determinant
  have auxiliaryDeterminant : cartesianFlatJet.metric.det = -1 := minkowski_metric_determinant
  have nondegenerate : nonvacuumCurvatureJet.metric.det ≠ 0 := by rw [determinant]; norm_num
  have auxiliaryNondegenerate : cartesianFlatJet.metric.det ≠ 0 := by
    rw [auxiliaryDeterminant]
    norm_num
  have ratio : 0 ≤ nonvacuumCurvatureJet.metric.det / cartesianFlatJet.metric.det := by
    rw [determinant, auxiliaryDeterminant]
    norm_num
  have realized := computed_formal_flat_geometry_realizes_paper_and_shared_contract
    nonvacuumCurvatureJet cartesianFlatJet mu nu
    coherent_metric_curvature_construction_does_not_impose_vacuum.1
    cartesian_flat_metric_jet_is_coherent_and_flat.1
    (nonvacuumCurvatureJet.minkowski_normalization_has_lorentzian_signature rfl)
    (cartesianFlatJet.minkowski_normalization_has_lorentzian_signature rfl)
    nondegenerate auxiliaryNondegenerate
    ratio cartesian_flat_metric_jet_is_coherent_and_flat.2
    flat_auxiliary_rewrite_keeps_nonzero_gravitational_ricci.1
    flat_auxiliary_rewrite_keeps_nonzero_gravitational_ricci.2.1
  exact ⟨realized.1, realized.2,
    coherent_metric_curvature_construction_does_not_impose_vacuum.2.2.2⟩

theorem connection_difference_alone_cannot_erase_auxiliary_curvature :
    nonvacuumCurvatureJet.Coherent ∧
      nonvacuumCurvatureJet.ConnectionDifferenceFormula nonvacuumCurvatureJet ∧
        ¬nonvacuumCurvatureJet.FlatDifferenceRicciFormula nonvacuumCurvatureJet :=
  ⟨coherent_metric_curvature_construction_does_not_impose_vacuum.1,
    curved_auxiliary_cannot_drop_its_own_ricci.1,
    curved_auxiliary_cannot_drop_its_own_ricci.2⟩

end PointwiseGeometry

end PhysicsLogic.Papers.Rosen1940
