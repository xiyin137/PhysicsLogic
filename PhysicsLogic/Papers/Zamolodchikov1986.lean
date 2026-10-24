import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import PhysicsLogic.Framework.RGEndpointMonotonicity

/-!
# Formal Logic of Zamolodchikov's 1986 c-Theorem

This module parses the original three-page JETP Letters paper. It separates:

* the two-dimensional renormalizable, positive, local field-theory setup;
* the correlator coefficients `C(g)`, `H_i(g)`, and `G_ij(g)`, and the
  paper's construction `c(g) = C(g) + 4 beta^i H_i - 6 beta^i beta^j G_ij`;
* the stress-tensor and Callan-Symanzik calculation producing
  `beta^i partial_i c = -12 beta^i beta^j G_ij`;
* positivity of the coupling-space metric;
* positivity of the constructed c-function itself;
* the analytic integration step from pointwise decrease to monotonic flow;
* fixed-point stationarity of every coupling-space derivative of c;
* the fixed-point identification of `c(g*)` with the Virasoro central charge.

Correlation-function identities, beta-contraction calculations, and the
integration of the RG differential inequality remain explicit
proposition-valued calculation hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Zamolodchikov1986

open PhysicsLogic.Framework

universe u

structure ZamolodchikovTypes where
  Description : Type u
  Flow : Type u
  FixedPoint : Type u
  Scale : Type u
  CouplingState : Type u
  CouplingDirection : Type u
  Quantity : Type u

/-- Typed source token for the full c-theorem endpoint derivation. -/
inductive ZamolodchikovRGEndpointDerivation where
  | correlatorStressTensorPositivityIntegrationAndFixedPointIdentification
deriving DecidableEq, Repr

/--
Paper-local readout for original pp. 731-732, equations (6a)-(6c) and (9).
The readout does not evaluate Euclidean correlators or beta contractions.
It retains the printed coordinate powers and the exact c-function
combination instead of letting the coefficient names carry those formulas.
-/
structure CorrelatorFormulaReadout
    (CouplingState CouplingDirection : Type u) where
  normalizationPointSquaredValue : Real
  complexCoordinateValue : Complex
  normalizedTTCorrelationValueAt : CouplingState -> Complex
  normalizedTTraceCorrelationValueAt :
    CouplingState -> CouplingDirection -> Complex
  normalizedTraceTraceCorrelationValueAt :
    CouplingState -> CouplingDirection -> CouplingDirection -> Complex
  cCoefficientValueAt : CouplingState -> Real
  hCoefficientValueAt : CouplingState -> CouplingDirection -> Real
  gCoefficientValueAt :
    CouplingState -> CouplingDirection -> CouplingDirection -> Real
  betaComponentValueAt : CouplingState -> CouplingDirection -> Real
  betaHContractionValueAt : CouplingState -> Real
  betaGContractionValueAt : CouplingState -> Real
  cFunctionValueAt : CouplingState -> Real

namespace CorrelatorFormulaReadout

variable {CouplingState CouplingDirection : Type u}

/--
The paper evaluates the correlators at x^2 = x0^2 and then sets x0 = 1.
The complex coordinate still carries the corresponding z * z-bar value.
-/
def FormulaDomainAt
    (readout :
      CorrelatorFormulaReadout CouplingState CouplingDirection) : Prop :=
  readout.normalizationPointSquaredValue = 1 /\
    Complex.ofReal readout.normalizationPointSquaredValue =
      readout.complexCoordinateValue * star readout.complexCoordinateValue

/-- Original p. 731, equation (6a): C(g) = 2 z^4 <T(x)T(0)>. -/
def EquationSixAAt
    (readout :
      CorrelatorFormulaReadout CouplingState CouplingDirection) : Prop :=
  ∀ state,
    Complex.ofReal (readout.cCoefficientValueAt state) =
      2 * readout.complexCoordinateValue ^ 4 *
        readout.normalizedTTCorrelationValueAt state

/-- Original p. 731, equation (6b): H_i(g) = z^2 x^2 <T(x)Phi_i(0)>. -/
def EquationSixBAt
    (readout :
      CorrelatorFormulaReadout CouplingState CouplingDirection) : Prop :=
  ∀ state direction,
    Complex.ofReal (readout.hCoefficientValueAt state direction) =
      readout.complexCoordinateValue ^ 2 *
        Complex.ofReal readout.normalizationPointSquaredValue *
          readout.normalizedTTraceCorrelationValueAt state direction

/-- Original p. 731, equation (6c): G_ij(g) = x^4 <Phi_i(x)Phi_j(0)>. -/
def EquationSixCAt
    (readout :
      CorrelatorFormulaReadout CouplingState CouplingDirection) : Prop :=
  ∀ state first second,
    Complex.ofReal
        (readout.gCoefficientValueAt state first second) =
      Complex.ofReal (readout.normalizationPointSquaredValue ^ 2) *
        readout.normalizedTraceTraceCorrelationValueAt
          state first second

/--
Original p. 732, equation (9):

`c(g) = C(g) + 4 beta^i H_i - 6 beta^i beta^j G_ij`.
-/
def EquationNineAt
    (readout :
      CorrelatorFormulaReadout CouplingState CouplingDirection) : Prop :=
  ∀ state,
    readout.cFunctionValueAt state =
      readout.cCoefficientValueAt state +
        4 * readout.betaHContractionValueAt state -
          6 * readout.betaGContractionValueAt state

/-- The complete selected equations-(6a)-(6c) and (9) formula package. -/
def SourceFormulaAt
    (readout :
      CorrelatorFormulaReadout CouplingState CouplingDirection) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationSixAAt /\
      readout.EquationSixBAt /\
        readout.EquationSixCAt /\
          readout.EquationNineAt

theorem equation_nine_recovers_c_coefficient_when_beta_contractions_vanish
    (readout :
      CorrelatorFormulaReadout CouplingState CouplingDirection)
    (equationNine : readout.EquationNineAt)
    (state : CouplingState)
    (traceContraction : readout.betaHContractionValueAt state = 0)
    (metricContraction : readout.betaGContractionValueAt state = 0) :
    readout.cFunctionValueAt state =
      readout.cCoefficientValueAt state := by
  have formula := equationNine state
  rw [traceContraction, metricContraction] at formula
  linarith

end CorrelatorFormulaReadout

/--
Original p. 732, equations (11)-(12): normal coupling coordinates and the
constant, linear, and quadratic coefficients of the c-function near a
critical fixed point. Cubic and higher-order terms are deliberately left
imported because only the absence of a linear term establishes stationarity.
-/
structure FixedPointPerturbativeFormulaReadout
    (FixedPoint CouplingDirection : Type u) where
  fixedPointCoordinateValueAt : FixedPoint → CouplingDirection → Real
  normalizedCouplingMetricValueAt :
    FixedPoint → CouplingDirection → CouplingDirection → Real
  scalingDimensionValueAt : FixedPoint → CouplingDirection → Real
  epsilonValueAt : FixedPoint → CouplingDirection → Real
  fixedPointCValueAt : FixedPoint → Real
  constantCExpansionCoefficientValueAt : FixedPoint → Real
  linearCExpansionCoefficientValueAt : FixedPoint → CouplingDirection → Real
  quadraticCExpansionCoefficientValueAt : FixedPoint → CouplingDirection → Real
  couplingCGradientValueAt : FixedPoint → CouplingDirection → Real

namespace FixedPointPerturbativeFormulaReadout

variable {FixedPoint CouplingDirection : Type u}

def EquationElevenNormalCoordinatesAt
    (readout : FixedPointPerturbativeFormulaReadout FixedPoint CouplingDirection)
    (fixedPoint : FixedPoint) : Prop :=
  (∀ direction, readout.fixedPointCoordinateValueAt fixedPoint direction = 0) ∧
    (∀ direction,
      readout.normalizedCouplingMetricValueAt fixedPoint direction direction = 1) ∧
      (∀ first second,
        first ≠ second →
          readout.normalizedCouplingMetricValueAt fixedPoint first second = 0)

def ScalingDimensionRelationAt
    (readout : FixedPointPerturbativeFormulaReadout FixedPoint CouplingDirection)
    (fixedPoint : FixedPoint) : Prop :=
  ∀ direction,
    2 * readout.epsilonValueAt fixedPoint direction =
      2 - readout.scalingDimensionValueAt fixedPoint direction

def EquationTwelveExpansionAt
    (readout : FixedPointPerturbativeFormulaReadout FixedPoint CouplingDirection)
    (fixedPoint : FixedPoint) : Prop :=
  readout.constantCExpansionCoefficientValueAt fixedPoint =
      readout.fixedPointCValueAt fixedPoint ∧
    (∀ direction,
      readout.linearCExpansionCoefficientValueAt fixedPoint direction = 0) ∧
      (∀ direction,
        readout.quadraticCExpansionCoefficientValueAt fixedPoint direction =
          -6 * readout.epsilonValueAt fixedPoint direction)

def GradientReadsLinearExpansionCoefficientAt
    (readout : FixedPointPerturbativeFormulaReadout FixedPoint CouplingDirection)
    (fixedPoint : FixedPoint) : Prop :=
  ∀ direction,
    readout.couplingCGradientValueAt fixedPoint direction =
      readout.linearCExpansionCoefficientValueAt fixedPoint direction

def SourceFormulaAt
    (readout : FixedPointPerturbativeFormulaReadout FixedPoint CouplingDirection)
    (fixedPoint : FixedPoint) : Prop :=
  readout.EquationElevenNormalCoordinatesAt fixedPoint ∧
    readout.ScalingDimensionRelationAt fixedPoint ∧
      readout.EquationTwelveExpansionAt fixedPoint ∧
        readout.GradientReadsLinearExpansionCoefficientAt fixedPoint

theorem equation_twelve_makes_every_c_gradient_component_stationary
    (readout : FixedPointPerturbativeFormulaReadout FixedPoint CouplingDirection)
    (fixedPoint : FixedPoint)
    (formula : readout.SourceFormulaAt fixedPoint) :
    ∀ direction, readout.couplingCGradientValueAt fixedPoint direction = 0 := by
  rcases formula with ⟨_normal, _dimensions, expansion, gradient⟩
  intro direction
  rw [gradient direction, expansion.2.1 direction]

end FixedPointPerturbativeFormulaReadout

/--
Paper-local data for the selected two-dimensional RG flow. The numerical
fields store the quantities entering the displayed equations but do not carry
proofs of the c-theorem.
-/
structure CTheoremFramework (T : ZamolodchikovTypes) where
  selectedDescription : T.Description
  selectedFlow : T.Flow
  ultravioletFixedPoint : T.FixedPoint
  infraredFixedPoint : T.FixedPoint
  ultravioletScale : T.Scale
  infraredScale : T.Scale
  selectedCQuantity : T.Quantity
  correlatorFormulaReadout :
    CorrelatorFormulaReadout T.CouplingState T.CouplingDirection
  fixedPointPerturbativeFormulaReadout :
    FixedPointPerturbativeFormulaReadout T.FixedPoint T.CouplingDirection

  stateAtScale : T.Scale → T.CouplingState
  betaComponent :
    T.CouplingState → T.CouplingDirection → Real
  /-- The normalized coefficient `C(g)` from the `TT` correlator (6a). -/
  stressTensorTwoPointCoefficient : T.CouplingState → Real
  /-- The coefficient family `H_i(g)` from the `T Phi_i` correlator (6b). -/
  stressTensorTraceMixingCoefficient :
    T.CouplingState → T.CouplingDirection → Real
  /-- The matrix family `G_ij(g)` from the `Phi_i Phi_j` correlator (6c). -/
  couplingMetricCoefficient :
    T.CouplingState → T.CouplingDirection → T.CouplingDirection → Real
  /--
  The imported component contraction identifying `beta^i H_i(g)`.
  This relation does not assume that the coupling-direction family is finite.
  -/
  traceMixingContraction :
    (T.CouplingDirection → Real) →
      (T.CouplingDirection → Real) → Real → Prop
  /--
  The imported quadratic contraction identifying `beta^i beta^j G_ij(g)`.
  This relation does not replace the paper's positivity calculation.
  -/
  metricQuadraticContraction :
    (T.CouplingDirection → Real) →
      (T.CouplingDirection → T.CouplingDirection → Real) → Real → Prop
  /-- The contraction `beta^i H_i(g)`, with `H_i` from (6b). -/
  betaTraceMixingContraction : T.CouplingState → Real
  /-- The contraction `beta^i beta^j G_ij(g)`, with `G_ij` from (6c). -/
  betaMetricQuadratic : T.CouplingState → Real
  /-- The state function `c(g)` constructed from correlators in (9). -/
  correlatorCAtState : T.CouplingState → Real
  cDirectionalDerivative : T.CouplingState → Real
  cCouplingDerivative : T.CouplingState → T.CouplingDirection → Real
  runningC : T.Scale → Real
  centralCharge : T.FixedPoint → Real

  twoDimensionalEuclideanTheory : T.Description → Prop
  actionIsLocalIntegral : T.Description → Prop
  renormalizableDescription : T.Description → Prop
  positiveTheory : T.Description → Prop
  translationInvariant : T.Description → Prop
  rotationInvariant : T.Description → Prop
  localSymmetricStressTensorExists : T.Description → Prop
  stressTensorIsConserved : T.Description → Prop
  traceExpandsInBetaOperators : T.Description → Prop

  stateLiesOnFlow : T.Flow → T.CouplingState → Prop
  fixedPointAt :
    T.Flow → T.FixedPoint → T.Scale → Prop
  flowsFromTo :
    T.Flow → T.FixedPoint → T.FixedPoint → Prop
  nontrivialFlow : T.Flow → Prop
  scaleAbove : T.Scale → T.Scale → Prop
  betaVanishesAt : T.CouplingState → Prop
  criticalConformalFixedPoint : T.FixedPoint → Prop

namespace CTheoremFramework

variable {T : ZamolodchikovTypes}

def FieldTheorySetup
    (framework : CTheoremFramework T) : Prop :=
  framework.twoDimensionalEuclideanTheory framework.selectedDescription ∧
    framework.actionIsLocalIntegral framework.selectedDescription ∧
      framework.renormalizableDescription framework.selectedDescription ∧
        framework.positiveTheory framework.selectedDescription ∧
          framework.translationInvariant framework.selectedDescription ∧
            framework.rotationInvariant framework.selectedDescription ∧
              framework.localSymmetricStressTensorExists
                  framework.selectedDescription ∧
                framework.stressTensorIsConserved
                    framework.selectedDescription ∧
                  framework.traceExpandsInBetaOperators
                    framework.selectedDescription

def SelectedFlowSetup
    (framework : CTheoremFramework T) : Prop :=
  framework.FieldTheorySetup ∧
    framework.fixedPointAt framework.selectedFlow
        framework.ultravioletFixedPoint framework.ultravioletScale ∧
      framework.fixedPointAt framework.selectedFlow
          framework.infraredFixedPoint framework.infraredScale ∧
        framework.flowsFromTo framework.selectedFlow
            framework.ultravioletFixedPoint framework.infraredFixedPoint ∧
          framework.nontrivialFlow framework.selectedFlow ∧
            framework.scaleAbove
                framework.ultravioletScale framework.infraredScale ∧
              framework.stateLiesOnFlow framework.selectedFlow
                  (framework.stateAtScale framework.ultravioletScale) ∧
                framework.stateLiesOnFlow framework.selectedFlow
                    (framework.stateAtScale framework.infraredScale) ∧
                  framework.betaVanishesAt
                      (framework.stateAtScale framework.ultravioletScale) ∧
                    framework.betaVanishesAt
                        (framework.stateAtScale framework.infraredScale) ∧
                      framework.criticalConformalFixedPoint
                          framework.ultravioletFixedPoint ∧
                      framework.criticalConformalFixedPoint
                          framework.infraredFixedPoint

/--
The equations-(6a)-(6c) and (9) readout is tied to the exact coefficient,
beta, contraction, and c-function families used by the selected paper
framework. The normalized correlator values remain paper-local imported
mathematics rather than free-standing labels.
-/
def CorrelatorFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : CTheoremFramework T) : Prop :=
  framework.correlatorFormulaReadout.cCoefficientValueAt =
      framework.stressTensorTwoPointCoefficient /\
    framework.correlatorFormulaReadout.hCoefficientValueAt =
        framework.stressTensorTraceMixingCoefficient /\
      framework.correlatorFormulaReadout.gCoefficientValueAt =
          framework.couplingMetricCoefficient /\
        framework.correlatorFormulaReadout.betaComponentValueAt =
            framework.betaComponent /\
          framework.correlatorFormulaReadout.betaHContractionValueAt =
              framework.betaTraceMixingContraction /\
            framework.correlatorFormulaReadout.betaGContractionValueAt =
                framework.betaMetricQuadratic /\
              framework.correlatorFormulaReadout.cFunctionValueAt =
                  framework.correlatorCAtState

def SelectedCorrelatorFormulaAt
    (framework : CTheoremFramework T) : Prop :=
  framework.CorrelatorFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.correlatorFormulaReadout.SourceFormulaAt

/--
Equations (6a)-(6c) supply the normalized correlator coefficients, and
equation (9) defines the paper's state function from their beta contractions.
The component sums and correlator evaluation remain imported mathematics, but
the exact numerical combination used downstream is retained here.
-/
def CorrelatorCFunctionConstruction
    (framework : CTheoremFramework T) : Prop :=
  framework.SelectedCorrelatorFormulaAt /\
    ∀ state,
      framework.stateLiesOnFlow framework.selectedFlow state →
        framework.traceMixingContraction
            (framework.betaComponent state)
            (framework.stressTensorTraceMixingCoefficient state)
            (framework.betaTraceMixingContraction state) /\
          framework.metricQuadraticContraction
            (framework.betaComponent state)
            (framework.couplingMetricCoefficient state)
            (framework.betaMetricQuadratic state)

theorem correlator_c_function_construction_retains_source_formulas
    (framework : CTheoremFramework T)
    (construction : framework.CorrelatorCFunctionConstruction) :
    framework.SelectedCorrelatorFormulaAt :=
  construction.1

theorem correlator_c_function_construction_gives_equation_nine
    (framework : CTheoremFramework T)
    (construction : framework.CorrelatorCFunctionConstruction)
    (state : T.CouplingState) :
    framework.correlatorCAtState state =
      framework.stressTensorTwoPointCoefficient state +
        4 * framework.betaTraceMixingContraction state -
          6 * framework.betaMetricQuadratic state := by
  unfold CorrelatorCFunctionConstruction at construction
  rcases construction with ⟨selectedFormula, _contractions⟩
  unfold SelectedCorrelatorFormulaAt at selectedFormula
  rcases selectedFormula with ⟨represents, source⟩
  unfold CorrelatorFormulaReadoutRepresentsSelectedPhysicsAt at represents
  rcases represents with ⟨cCoefficient, _hCoefficient, _gCoefficient,
    _beta, betaH, betaG, cFunction⟩
  unfold CorrelatorFormulaReadout.SourceFormulaAt at source
  rcases source with ⟨_domain, _sixA, _sixB, _sixC, equationNine⟩
  have formula := equationNine state
  rw [cFunction, cCoefficient, betaH, betaG] at formula
  exact formula

/--
The running quantity on the selected RG trajectory is the state function
constructed in equation (9), evaluated at the coupling state at each scale.
-/
def RunningCTracksCorrelatorCFunction
    (framework : CTheoremFramework T) : Prop :=
  ∀ scale,
    framework.runningC scale =
      framework.correlatorCAtState (framework.stateAtScale scale)

/-- Positivity of `G_ij` is not positivity of the c-function itself. -/
def CFunctionPositivityCalculation
    (framework : CTheoremFramework T) : Prop :=
  framework.SelectedFlowSetup →
    framework.CorrelatorCFunctionConstruction →
      ∀ state,
        framework.stateLiesOnFlow framework.selectedFlow state →
          0 < framework.correlatorCAtState state

def PositiveRunningC
    (framework : CTheoremFramework T) : Prop :=
  ∀ scale,
    framework.stateLiesOnFlow framework.selectedFlow
        (framework.stateAtScale scale) →
      0 < framework.runningC scale

theorem c_function_positivity_and_running_identification_give_positive_running_c
    (framework : CTheoremFramework T)
    (setup : framework.SelectedFlowSetup)
    (construction : framework.CorrelatorCFunctionConstruction)
    (tracks : framework.RunningCTracksCorrelatorCFunction)
    (positivity : framework.CFunctionPositivityCalculation) :
    framework.PositiveRunningC := by
  intro scale onFlow
  rw [tracks scale]
  exact positivity setup construction (framework.stateAtScale scale) onFlow

/--
Equations (4)-(10): after the correlator c-function has been constructed,
stress-tensor conservation, the trace identity, and the Callan-Symanzik
equation produce the exact derivative formula.
-/
def StressTensorCorrelationCalculation
    (framework : CTheoremFramework T) : Prop :=
  framework.SelectedFlowSetup →
    framework.CorrelatorCFunctionConstruction →
      ∀ state,
        framework.stateLiesOnFlow framework.selectedFlow state →
          framework.cDirectionalDerivative state =
            -12 * framework.betaMetricQuadratic state

/--
Positivity makes the matrix `G_ij` positive. Its contraction with beta is
nonnegative and is strictly positive away from fixed points.
-/
def CouplingMetricPositivityCalculation
    (framework : CTheoremFramework T) : Prop :=
  framework.SelectedFlowSetup →
    ∀ state,
      framework.stateLiesOnFlow framework.selectedFlow state →
        0 ≤ framework.betaMetricQuadratic state ∧
          (¬framework.betaVanishesAt state →
            0 < framework.betaMetricQuadratic state)

def PointwiseCNonincreasing
    (framework : CTheoremFramework T) : Prop :=
  ∀ state,
    framework.stateLiesOnFlow framework.selectedFlow state →
      framework.cDirectionalDerivative state ≤ 0

def PointwiseCStrictlyDecreasingAwayFromFixedPoints
    (framework : CTheoremFramework T) : Prop :=
  ∀ state,
    framework.stateLiesOnFlow framework.selectedFlow state →
      ¬framework.betaVanishesAt state →
        framework.cDirectionalDerivative state < 0

theorem stress_tensor_identity_and_positivity_give_pointwise_decrease
    (framework : CTheoremFramework T)
    (setup : framework.SelectedFlowSetup)
    (cFunction : framework.CorrelatorCFunctionConstruction)
    (stressTensor : framework.StressTensorCorrelationCalculation)
    (positivity : framework.CouplingMetricPositivityCalculation) :
    framework.PointwiseCNonincreasing ∧
      framework.PointwiseCStrictlyDecreasingAwayFromFixedPoints := by
  constructor
  · intro state onFlow
    have identity := stressTensor setup cFunction state onFlow
    have nonnegative := (positivity setup state onFlow).1
    linarith
  · intro state onFlow notFixed
    have identity := stressTensor setup cFunction state onFlow
    have positive := (positivity setup state onFlow).2 notFixed
    linarith

def RunningCNonincreasing
    (framework : CTheoremFramework T) : Prop :=
  ∀ highScale lowScale,
    framework.scaleAbove highScale lowScale →
      framework.runningC lowScale ≤ framework.runningC highScale

/--
The paper passes from the local differential formula to monotonicity along the
RG trajectory. The required analytic integration is kept explicit.
-/
def RGIntegrationCalculation
    (framework : CTheoremFramework T) : Prop :=
  framework.RunningCTracksCorrelatorCFunction →
    framework.PointwiseCNonincreasing →
      framework.PointwiseCStrictlyDecreasingAwayFromFixedPoints →
        framework.RunningCNonincreasing ∧
          framework.runningC framework.infraredScale <
            framework.runningC framework.ultravioletScale

/--
When beta vanishes, both contractions appearing in equation (9) vanish.
This is kept separate from positivity because it is the algebraic
specialization needed for the endpoint calculation.
-/
def VanishingBetaContractionCalculation
    (framework : CTheoremFramework T) : Prop :=
  ∀ state,
    framework.betaVanishesAt state →
      framework.betaTraceMixingContraction state = 0 ∧
        framework.betaMetricQuadratic state = 0

/-- Equations (11)-(12) describe the actual c-function and its derivatives. -/
def FixedPointPerturbativeReadoutRepresentsSelectedPhysicsAt
    (framework : CTheoremFramework T) : Prop :=
  framework.fixedPointPerturbativeFormulaReadout.fixedPointCValueAt
        framework.ultravioletFixedPoint =
      framework.correlatorCAtState
        (framework.stateAtScale framework.ultravioletScale) ∧
    framework.fixedPointPerturbativeFormulaReadout.fixedPointCValueAt
        framework.infraredFixedPoint =
      framework.correlatorCAtState
        (framework.stateAtScale framework.infraredScale) ∧
    framework.fixedPointPerturbativeFormulaReadout.couplingCGradientValueAt
        framework.ultravioletFixedPoint =
      framework.cCouplingDerivative
        (framework.stateAtScale framework.ultravioletScale) ∧
    framework.fixedPointPerturbativeFormulaReadout.couplingCGradientValueAt
        framework.infraredFixedPoint =
      framework.cCouplingDerivative
        (framework.stateAtScale framework.infraredScale)

def SelectedFixedPointPerturbativeFormulaAt
    (framework : CTheoremFramework T) : Prop :=
  framework.FixedPointPerturbativeReadoutRepresentsSelectedPhysicsAt ∧
    framework.fixedPointPerturbativeFormulaReadout.SourceFormulaAt
        framework.ultravioletFixedPoint ∧
      framework.fixedPointPerturbativeFormulaReadout.SourceFormulaAt
        framework.infraredFixedPoint

def FixedPointPerturbativeExpansionCalculation
    (framework : CTheoremFramework T) : Prop :=
  framework.SelectedFlowSetup →
    framework.SelectedFixedPointPerturbativeFormulaAt

def FixedPointCStationarity
    (framework : CTheoremFramework T) : Prop :=
  (∀ direction,
    framework.cCouplingDerivative
        (framework.stateAtScale framework.ultravioletScale) direction = 0) ∧
    (∀ direction,
      framework.cCouplingDerivative
          (framework.stateAtScale framework.infraredScale) direction = 0)

theorem fixed_point_perturbative_expansion_proves_c_stationarity
    (framework : CTheoremFramework T)
    (setup : framework.SelectedFlowSetup)
    (expansion : framework.FixedPointPerturbativeExpansionCalculation) :
    framework.FixedPointCStationarity := by
  rcases expansion setup with ⟨represents, ultravioletFormula, infraredFormula⟩
  rcases represents with ⟨_ultravioletValue, _infraredValue,
    ultravioletGradient, infraredGradient⟩
  constructor
  · intro direction
    rw [← ultravioletGradient]
    exact framework.fixedPointPerturbativeFormulaReadout
      |>.equation_twelve_makes_every_c_gradient_component_stationary
        framework.ultravioletFixedPoint ultravioletFormula direction
  · intro direction
    rw [← infraredGradient]
    exact framework.fixedPointPerturbativeFormulaReadout
      |>.equation_twelve_makes_every_c_gradient_component_stationary
        framework.infraredFixedPoint infraredFormula direction

/--
At the two selected critical fixed points, equation (6a) is the coefficient
of the stress-tensor two-point function and equals the corresponding Virasoro
central charge.
-/
def FixedPointStressTensorCoefficientCalculation
    (framework : CTheoremFramework T) : Prop :=
  framework.SelectedFlowSetup →
    framework.stressTensorTwoPointCoefficient
        (framework.stateAtScale framework.ultravioletScale) =
        framework.centralCharge framework.ultravioletFixedPoint ∧
      framework.stressTensorTwoPointCoefficient
          (framework.stateAtScale framework.infraredScale) =
          framework.centralCharge framework.infraredFixedPoint

/--
At a critical fixed point the trace vanishes, equation (9) reduces to the
coefficient of the stress-tensor two-point function, and that coefficient is
the Virasoro central charge.
-/
def FixedPointCentralChargeCalculation
    (framework : CTheoremFramework T) : Prop :=
  framework.SelectedFlowSetup →
    framework.runningC framework.ultravioletScale =
        framework.centralCharge framework.ultravioletFixedPoint ∧
      framework.runningC framework.infraredScale =
        framework.centralCharge framework.infraredFixedPoint

/--
Raw source premises for the c-theorem route. The token retains the selected
flow setup, correlator construction, stress-tensor and positivity calculations,
RG integration, and fixed-point identification inputs without storing a shared
endpoint or structural explanation.
-/
def ZamolodchikovRGEndpointDerivationObtains
    (framework : CTheoremFramework T) :
    ZamolodchikovRGEndpointDerivation -> Prop
  | .correlatorStressTensorPositivityIntegrationAndFixedPointIdentification =>
      framework.SelectedFlowSetup ∧
        framework.CorrelatorCFunctionConstruction ∧
          framework.RunningCTracksCorrelatorCFunction ∧
            framework.StressTensorCorrelationCalculation ∧
              framework.CouplingMetricPositivityCalculation ∧
                framework.RGIntegrationCalculation ∧
                  framework.VanishingBetaContractionCalculation ∧
                    framework.FixedPointStressTensorCoefficientCalculation

theorem correlator_c_function_and_fixed_point_data_supply_fixed_point_calculation
    (framework : CTheoremFramework T)
    (cFunction : framework.CorrelatorCFunctionConstruction)
    (runningTracksC : framework.RunningCTracksCorrelatorCFunction)
    (vanishingContractions :
      framework.VanishingBetaContractionCalculation)
    (fixedPointCoefficient :
      framework.FixedPointStressTensorCoefficientCalculation) :
    framework.FixedPointCentralChargeCalculation := by
  intro setup
  rcases setup with
    ⟨fieldTheory, ultravioletFixed, infraredFixed, flow, nontrivial, scales,
      ultravioletOnFlow, infraredOnFlow, ultravioletBeta, infraredBeta,
      ultravioletCFT, infraredCFT⟩
  have reconstructedSetup : framework.SelectedFlowSetup :=
    ⟨fieldTheory, ultravioletFixed, infraredFixed, flow, nontrivial, scales,
      ultravioletOnFlow, infraredOnFlow, ultravioletBeta, infraredBeta,
      ultravioletCFT, infraredCFT⟩
  have ultravioletConstruction :=
    framework.correlator_c_function_construction_gives_equation_nine
      cFunction (framework.stateAtScale framework.ultravioletScale)
  have infraredConstruction :=
    framework.correlator_c_function_construction_gives_equation_nine
      cFunction (framework.stateAtScale framework.infraredScale)
  have ultravioletContractions :=
    vanishingContractions
      (framework.stateAtScale framework.ultravioletScale) ultravioletBeta
  have infraredContractions :=
    vanishingContractions
      (framework.stateAtScale framework.infraredScale) infraredBeta
  rcases fixedPointCoefficient reconstructedSetup with
    ⟨ultravioletCoefficient, infraredCoefficient⟩
  constructor
  · calc
      framework.runningC framework.ultravioletScale =
          framework.correlatorCAtState
            (framework.stateAtScale framework.ultravioletScale) :=
        runningTracksC framework.ultravioletScale
      _ =
          framework.stressTensorTwoPointCoefficient
              (framework.stateAtScale framework.ultravioletScale) +
            4 * framework.betaTraceMixingContraction
              (framework.stateAtScale framework.ultravioletScale) -
            6 * framework.betaMetricQuadratic
              (framework.stateAtScale framework.ultravioletScale) :=
        ultravioletConstruction
      _ = framework.centralCharge framework.ultravioletFixedPoint := by
        rw [ultravioletContractions.1, ultravioletContractions.2,
          ultravioletCoefficient]
        norm_num
  · calc
      framework.runningC framework.infraredScale =
          framework.correlatorCAtState
            (framework.stateAtScale framework.infraredScale) :=
        runningTracksC framework.infraredScale
      _ =
          framework.stressTensorTwoPointCoefficient
              (framework.stateAtScale framework.infraredScale) +
            4 * framework.betaTraceMixingContraction
              (framework.stateAtScale framework.infraredScale) -
            6 * framework.betaMetricQuadratic
              (framework.stateAtScale framework.infraredScale) :=
        infraredConstruction
      _ = framework.centralCharge framework.infraredFixedPoint := by
        rw [infraredContractions.1, infraredContractions.2,
          infraredCoefficient]
        norm_num

def CTheoremConclusion
    (framework : CTheoremFramework T) : Prop :=
  framework.RunningCNonincreasing ∧
    framework.runningC framework.infraredScale <
        framework.runningC framework.ultravioletScale ∧
      framework.centralCharge framework.infraredFixedPoint <
        framework.centralCharge framework.ultravioletFixedPoint

theorem strict_running_order_and_endpoint_identification_establish_central_charge_order
    (framework : CTheoremFramework T)
    (strictRunning :
      framework.runningC framework.infraredScale <
        framework.runningC framework.ultravioletScale)
    (endpointIdentification :
      framework.runningC framework.ultravioletScale =
          framework.centralCharge framework.ultravioletFixedPoint ∧
        framework.runningC framework.infraredScale =
          framework.centralCharge framework.infraredFixedPoint) :
    framework.centralCharge framework.infraredFixedPoint <
      framework.centralCharge framework.ultravioletFixedPoint := by
  rw [← endpointIdentification.1, ← endpointIdentification.2]
  exact strictRunning

theorem selected_nontrivial_flow_obeys_c_theorem
    (framework : CTheoremFramework T)
    (setup : framework.SelectedFlowSetup)
    (cFunction : framework.CorrelatorCFunctionConstruction)
    (runningTracksC : framework.RunningCTracksCorrelatorCFunction)
    (stressTensor : framework.StressTensorCorrelationCalculation)
    (positivity : framework.CouplingMetricPositivityCalculation)
    (integration : framework.RGIntegrationCalculation)
    (vanishingContractions :
      framework.VanishingBetaContractionCalculation)
    (fixedPointCoefficient :
      framework.FixedPointStressTensorCoefficientCalculation) :
    framework.CTheoremConclusion := by
  have fixedPointIdentification :=
    framework
      |>.correlator_c_function_and_fixed_point_data_supply_fixed_point_calculation
        cFunction runningTracksC vanishingContractions fixedPointCoefficient
  rcases
      framework.stress_tensor_identity_and_positivity_give_pointwise_decrease
        setup cFunction stressTensor positivity with
    ⟨nonincreasing, strictAway⟩
  rcases integration runningTracksC nonincreasing strictAway with
    ⟨runningMonotone, strictRunning⟩
  rcases fixedPointIdentification setup with
    ⟨ultravioletIdentification, infraredIdentification⟩
  refine ⟨runningMonotone, strictRunning, ?_⟩
  rw [← ultravioletIdentification, ← infraredIdentification]
  exact strictRunning

/-- The original theorem additionally requires positive c and stationary endpoints. -/
def PositiveStationaryCTheoremConclusion
    (framework : CTheoremFramework T) : Prop :=
  framework.CTheoremConclusion ∧
    framework.PositiveRunningC ∧
      framework.FixedPointCStationarity

theorem selected_nontrivial_flow_obeys_positive_stationary_c_theorem
    (framework : CTheoremFramework T)
    (setup : framework.SelectedFlowSetup)
    (cFunction : framework.CorrelatorCFunctionConstruction)
    (runningTracksC : framework.RunningCTracksCorrelatorCFunction)
    (stressTensor : framework.StressTensorCorrelationCalculation)
    (metricPositivity : framework.CouplingMetricPositivityCalculation)
    (cFunctionPositivity : framework.CFunctionPositivityCalculation)
    (integration : framework.RGIntegrationCalculation)
    (vanishingContractions : framework.VanishingBetaContractionCalculation)
    (fixedPointCoefficient :
      framework.FixedPointStressTensorCoefficientCalculation)
    (fixedPointExpansion :
      framework.FixedPointPerturbativeExpansionCalculation) :
    framework.PositiveStationaryCTheoremConclusion := by
  exact
    ⟨framework.selected_nontrivial_flow_obeys_c_theorem
        setup cFunction runningTracksC stressTensor metricPositivity
          integration vanishingContractions fixedPointCoefficient,
      framework.c_function_positivity_and_running_identification_give_positive_running_c
        setup cFunction runningTracksC cFunctionPositivity,
      framework.fixed_point_perturbative_expansion_proves_c_stationarity
        setup fixedPointExpansion⟩

def toSharedContext
    (framework : CTheoremFramework T) :
    RGEndpointMonotonicityContext
      T.Description T.Flow T.FixedPoint T.Scale T.Quantity Real Unit where
  selectedDescription := framework.selectedDescription
  selectedFlow := framework.selectedFlow
  selectedUltravioletFixedPoint := framework.ultravioletFixedPoint
  selectedInfraredFixedPoint := framework.infraredFixedPoint
  selectedUltravioletScale := framework.ultravioletScale
  selectedInfraredScale := framework.infraredScale
  selectedQuantity := framework.selectedCQuantity
  selectedUltravioletValue :=
    framework.centralCharge framework.ultravioletFixedPoint
  selectedInfraredValue :=
    framework.centralCharge framework.infraredFixedPoint
  selectedRegime := ()
  validity :=
    { validAt := fun description _ =>
        description = framework.selectedDescription }
  admissibleFlowAt := fun description flow _ =>
    description = framework.selectedDescription ∧
      flow = framework.selectedFlow ∧
        framework.FieldTheorySetup
  fixedPointAt := fun flow fixedPoint scale _ =>
    flow = framework.selectedFlow ∧
      framework.fixedPointAt flow fixedPoint scale
  flowsFromToAt := fun flow ultraviolet infrared _ =>
    flow = framework.selectedFlow ∧
      framework.flowsFromTo flow ultraviolet infrared
  nontrivialFlowAt := fun flow _ =>
    flow = framework.selectedFlow ∧ framework.nontrivialFlow flow
  scaleAboveAt := fun high low _ => framework.scaleAbove high low
  runningQuantityValueAt := fun flow quantity scale value _ =>
    flow = framework.selectedFlow ∧
      quantity = framework.selectedCQuantity ∧
        framework.runningC scale = value
  fixedPointQuantityValueAt := fun flow quantity fixedPoint value _ =>
    flow = framework.selectedFlow ∧
      quantity = framework.selectedCQuantity ∧
        framework.centralCharge fixedPoint = value
  noGreaterThan := (· ≤ ·)
  strictlyLessThan := (· < ·)

def sharedModel
    (framework : CTheoremFramework T) :
    RGEndpointMonotonicityModel
      T.Description T.Flow T.FixedPoint T.Scale T.Quantity Real Unit :=
  framework.toSharedContext.selectedModel

theorem shared_rg_endpoint_model_retains_exact_paper_semantics
    (framework : CTheoremFramework T) :
    framework.toSharedContext
      |>.SelectedRGEndpointMonotonicitySemanticsAt framework.sharedModel :=
  rfl

inductive CTheoremTheory where
  | positiveLocalTwoDimensionalQFT
deriving DecidableEq, Repr

inductive CTheoremWorld where
  | selectedNontrivialRGFlow
deriving DecidableEq, Repr

def toRGEndpointMonotonicityInterpretation
    (framework : CTheoremFramework T) :
    RGEndpointMonotonicityInterpretation
      CTheoremTheory CTheoremWorld
        T.Description T.Flow T.FixedPoint T.Scale T.Quantity Real Unit where
  theoryUsesRGModel := fun theory model =>
    theory = .positiveLocalTwoDimensionalQFT ∧
      model = framework.sharedModel ∧
        framework.FieldTheorySetup
  rgModelRepresentsWorld := fun model world =>
    world = .selectedNontrivialRGFlow ∧
      model = framework.sharedModel ∧
        framework.flowsFromTo framework.selectedFlow
            framework.ultravioletFixedPoint framework.infraredFixedPoint ∧
          framework.nontrivialFlow framework.selectedFlow
  theoryClaim := fun _ model claim =>
    framework.toSharedContext
      |>.RGEndpointMonotonicityClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toSharedContext
      |>.RGEndpointMonotonicityClaimHoldsAt model claim

theorem selected_flow_setup_realizes_shared_setup
    (framework : CTheoremFramework T)
    (setup : framework.SelectedFlowSetup) :
    framework.toSharedContext.SelectedFlowSetupAt framework.sharedModel := by
  rcases setup with
    ⟨fieldTheory, ultraviolet, infrared, flow, nontrivial, scales,
      _ultravioletOnFlow, _infraredOnFlow, _ultravioletBeta, _infraredBeta,
      _ultravioletCFT, _infraredCFT⟩
  exact
    ⟨rfl, ⟨rfl, rfl, fieldTheory⟩, ⟨rfl, ultraviolet⟩,
      ⟨rfl, infrared⟩, ⟨rfl, flow⟩, ⟨rfl, nontrivial⟩, scales⟩

/--
The shared route retains the selected field-theory, endpoint, flow, and scale
facts. Replaying them into the paper-local setup keeps the endpoint and
monotonicity calculations dependent on the setup supplied by the shared
route, while retaining the beta-vanishing and CFT facts that are genuinely
local to Zamolodchikov's calculation.
-/
theorem shared_setup_replays_selected_flow_setup
    (framework : CTheoremFramework T)
    (paperSetup : framework.SelectedFlowSetup)
    (sharedSetup :
      framework.toSharedContext.SelectedFlowSetupAt framework.sharedModel) :
    framework.SelectedFlowSetup := by
  rcases sharedSetup with
    ⟨_valid, ⟨_description, _selectedFlow, fieldTheory⟩,
      ⟨_ultravioletFlow, ultraviolet⟩,
      ⟨_infraredFlow, infrared⟩,
      ⟨_endpointFlow, flow⟩,
      ⟨_nontrivialFlow, nontrivial⟩, scales⟩
  rcases paperSetup with
    ⟨_cachedFieldTheory, _cachedUltraviolet, _cachedInfrared,
      _cachedFlow, _cachedNontrivial, _cachedScales, ultravioletOnFlow,
      infraredOnFlow, ultravioletBeta, infraredBeta, ultravioletCFT,
      infraredCFT⟩
  exact
    ⟨fieldTheory, ultraviolet, infrared, flow, nontrivial, scales,
      ultravioletOnFlow, infraredOnFlow, ultravioletBeta, infraredBeta,
      ultravioletCFT, infraredCFT⟩

theorem fixed_point_calculation_realizes_shared_endpoint_bridge
    (framework : CTheoremFramework T)
    (paperSetup : framework.SelectedFlowSetup)
    (fixedPointIdentification :
      framework.FixedPointCentralChargeCalculation) :
    framework.toSharedContext.EndpointIdentificationAt
      framework.sharedModel := by
  intro sharedSetup
  have localSetup :=
    framework.shared_setup_replays_selected_flow_setup paperSetup sharedSetup
  rcases fixedPointIdentification localSetup with
    ⟨ultraviolet, infrared⟩
  exact
    ⟨⟨rfl, rfl, ultraviolet⟩,
      ⟨rfl, rfl, infrared⟩,
      ⟨rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl⟩⟩

theorem c_theorem_realizes_shared_monotonicity_calculation
    (framework : CTheoremFramework T)
    (paperSetup : framework.SelectedFlowSetup)
    (cFunction : framework.CorrelatorCFunctionConstruction)
    (runningTracksC : framework.RunningCTracksCorrelatorCFunction)
    (stressTensor : framework.StressTensorCorrelationCalculation)
    (positivity : framework.CouplingMetricPositivityCalculation)
    (integration : framework.RGIntegrationCalculation)
    (vanishingContractions :
      framework.VanishingBetaContractionCalculation)
    (fixedPointCoefficient :
      framework.FixedPointStressTensorCoefficientCalculation) :
    framework.toSharedContext.RunningMonotonicityCalculationAt
      framework.sharedModel := by
  intro sharedSetup
  have localSetup :=
    framework.shared_setup_replays_selected_flow_setup paperSetup sharedSetup
  have conclusion :=
    framework.selected_nontrivial_flow_obeys_c_theorem
      localSetup cFunction runningTracksC stressTensor positivity integration
        vanishingContractions fixedPointCoefficient
  constructor
  · intro high low highValue lowValue above highAt lowAt
    rcases highAt with ⟨_, _, highValueEq⟩
    rcases lowAt with ⟨_, _, lowValueEq⟩
    rw [← highValueEq, ← lowValueEq]
    exact conclusion.1 high low above
  · exact ⟨conclusion.2.2, ne_of_lt conclusion.2.2⟩

/--
The source-ordered c-theorem inputs construct the shared raw route before an
established endpoint is packaged.
-/
theorem c_theorem_inputs_make_shared_rg_endpoint_route_applicable
    (framework : CTheoremFramework T)
    (setup : framework.SelectedFlowSetup)
    (cFunction : framework.CorrelatorCFunctionConstruction)
    (runningTracksC : framework.RunningCTracksCorrelatorCFunction)
    (stressTensor : framework.StressTensorCorrelationCalculation)
    (positivity : framework.CouplingMetricPositivityCalculation)
    (integration : framework.RGIntegrationCalculation)
    (vanishingContractions :
      framework.VanishingBetaContractionCalculation)
    (fixedPointCoefficient :
      framework.FixedPointStressTensorCoefficientCalculation) :
    framework.toSharedContext.RGEndpointMonotonicityRouteApplicableAt
      framework.sharedModel := by
  have fixedPointIdentification :=
    framework
      |>.correlator_c_function_and_fixed_point_data_supply_fixed_point_calculation
        cFunction runningTracksC vanishingContractions fixedPointCoefficient
  have sharedSetup :=
    framework.selected_flow_setup_realizes_shared_setup setup
  have endpoint :=
    framework.fixed_point_calculation_realizes_shared_endpoint_bridge
      setup fixedPointIdentification
  have calculation :=
    framework.c_theorem_realizes_shared_monotonicity_calculation
      setup cFunction runningTracksC stressTensor positivity integration
        vanishingContractions fixedPointCoefficient
  exact
    ⟨framework.shared_rg_endpoint_model_retains_exact_paper_semantics,
      sharedSetup, endpoint, calculation⟩

theorem c_theorem_inputs_establish_shared_rg_endpoint_monotonicity
    (framework : CTheoremFramework T)
    (setup : framework.SelectedFlowSetup)
    (cFunction : framework.CorrelatorCFunctionConstruction)
    (runningTracksC : framework.RunningCTracksCorrelatorCFunction)
    (stressTensor : framework.StressTensorCorrelationCalculation)
    (positivity : framework.CouplingMetricPositivityCalculation)
    (integration : framework.RGIntegrationCalculation)
    (vanishingContractions :
      framework.VanishingBetaContractionCalculation)
    (fixedPointCoefficient :
      framework.FixedPointStressTensorCoefficientCalculation) :
    framework.toSharedContext.EstablishedRGEndpointMonotonicityAt
      framework.sharedModel := by
  exact
    framework.toSharedContext
      |>.applicable_route_establishes_endpoint_monotonicity
        (framework
          |>.c_theorem_inputs_make_shared_rg_endpoint_route_applicable
            setup cFunction runningTracksC stressTensor positivity integration
              vanishingContractions fixedPointCoefficient)

theorem selected_flow_and_checked_outputs_establish_shared_rg_endpoint_monotonicity
    (framework : CTheoremFramework T)
    (setup : framework.SelectedFlowSetup)
    (running : framework.RunningCNonincreasing)
    (endpointIdentification :
      framework.runningC framework.ultravioletScale =
          framework.centralCharge framework.ultravioletFixedPoint ∧
        framework.runningC framework.infraredScale =
          framework.centralCharge framework.infraredFixedPoint)
    (centralChargeOrder :
      framework.centralCharge framework.infraredFixedPoint <
        framework.centralCharge framework.ultravioletFixedPoint) :
    framework.toSharedContext.EstablishedRGEndpointMonotonicityAt
      framework.sharedModel := by
  have sharedSetup :=
    framework.selected_flow_setup_realizes_shared_setup setup
  have sharedRunning :
      framework.toSharedContext.RunningQuantityNonincreasingAt
        framework.sharedModel := by
    intro highScale lowScale highValue lowValue above highAt lowAt
    rcases highAt with ⟨_flow, _quantity, highValueEq⟩
    rcases lowAt with ⟨_flow, _quantity, lowValueEq⟩
    rw [← highValueEq, ← lowValueEq]
    exact running highScale lowScale above
  exact
    ⟨rfl, sharedSetup, sharedRunning, centralChargeOrder,
      ne_of_lt centralChargeOrder,
      ⟨rfl, rfl, endpointIdentification.1⟩,
      ⟨rfl, rfl, endpointIdentification.2⟩,
      ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/--
The raw c-theorem route structurally explains the selected strict endpoint
decrease without consuming an established shared endpoint.
-/
theorem
    c_theorem_inputs_realize_structural_rg_endpoint_monotonicity_explanation
    (framework : CTheoremFramework T)
    (setup : framework.SelectedFlowSetup)
    (cFunction : framework.CorrelatorCFunctionConstruction)
    (runningTracksC : framework.RunningCTracksCorrelatorCFunction)
    (stressTensor : framework.StressTensorCorrelationCalculation)
    (positivity : framework.CouplingMetricPositivityCalculation)
    (integration : framework.RGIntegrationCalculation)
    (vanishingContractions :
      framework.VanishingBetaContractionCalculation)
    (fixedPointCoefficient :
      framework.FixedPointStressTensorCoefficientCalculation) :
    framework.toSharedContext
      |>.DirectStructuralRGEndpointMonotonicityExplanationAt
        framework.sharedModel :=
  framework.toSharedContext
    |>.applicable_route_realizes_structural_rg_endpoint_monotonicity_explanation
      (framework
        |>.c_theorem_inputs_make_shared_rg_endpoint_route_applicable
          setup cFunction runningTracksC stressTensor positivity integration
            vanishingContractions fixedPointCoefficient)

/--
The typed Zamolodchikov source reconstructs the raw shared route rather than
storing a completed endpoint or ordinary explanation.
-/
theorem
    zamolodchikov_source_derivation_makes_shared_rg_endpoint_route_applicable
    (framework : CTheoremFramework T)
    (source :
      framework.ZamolodchikovRGEndpointDerivationObtains
        .correlatorStressTensorPositivityIntegrationAndFixedPointIdentification) :
    framework.toSharedContext.RGEndpointMonotonicityRouteApplicableAt
      framework.sharedModel := by
  rcases source with
    ⟨setup, cFunction, runningTracksC, stressTensor, positivity, integration,
      vanishingContractions, fixedPointCoefficient⟩
  exact
    framework
      |>.c_theorem_inputs_make_shared_rg_endpoint_route_applicable
        setup cFunction runningTracksC stressTensor positivity integration
          vanishingContractions fixedPointCoefficient

/--
The typed c-theorem derivation realizes the stronger source-sensitive
structural explanation without identifying it with the four-dimensional
dilaton route.
-/
theorem
    zamolodchikov_source_inputs_realize_source_structural_rg_endpoint_monotonicity_explanation
    (framework : CTheoremFramework T)
    (source :
      framework.ZamolodchikovRGEndpointDerivationObtains
        .correlatorStressTensorPositivityIntegrationAndFixedPointIdentification) :
    framework.toSharedContext
      |>.DirectSourceStructuralRGEndpointMonotonicityExplanationAt
        framework.sharedModel
        .correlatorStressTensorPositivityIntegrationAndFixedPointIdentification
        framework.ZamolodchikovRGEndpointDerivationObtains := by
  apply
    framework.toSharedContext
      |>.source_derivation_and_applicable_route_realize_source_structural_rg_endpoint_monotonicity_explanation
        framework.sharedModel
        .correlatorStressTensorPositivityIntegrationAndFixedPointIdentification
        framework.ZamolodchikovRGEndpointDerivationObtains
  · exact source
  · exact
      framework
        |>.zamolodchikov_source_derivation_makes_shared_rg_endpoint_route_applicable
          source

theorem c_theorem_inputs_exhibit_nonvacuous_shared_rg_endpoint_monotonicity
    (framework : CTheoremFramework T)
    (setup : framework.SelectedFlowSetup)
    (cFunction : framework.CorrelatorCFunctionConstruction)
    (runningTracksC : framework.RunningCTracksCorrelatorCFunction)
    (stressTensor : framework.StressTensorCorrelationCalculation)
    (positivity : framework.CouplingMetricPositivityCalculation)
    (integration : framework.RGIntegrationCalculation)
    (vanishingContractions :
      framework.VanishingBetaContractionCalculation)
    (fixedPointCoefficient :
      framework.FixedPointStressTensorCoefficientCalculation) :
    framework.sharedModel.NonvacuousRGEndpointMonotonicityAt :=
  framework.toSharedContext
    |>.established_endpoint_monotonicity_exhibits_nonvacuous_endpoint_monotonicity
      (framework.c_theorem_inputs_establish_shared_rg_endpoint_monotonicity
        setup cFunction runningTracksC stressTensor positivity integration
          vanishingContractions fixedPointCoefficient)

/-- The paper's selected nontrivial flow realizes the complete shared setup. -/
theorem selected_flow_setup_realizes_shared_selected_rg_endpoint_setup
    (framework : CTheoremFramework T)
    (setup : framework.SelectedFlowSetup) :
    framework.toSharedContext.SelectedRGEndpointSetupAt
      framework.sharedModel :=
  ⟨framework.shared_rg_endpoint_model_retains_exact_paper_semantics,
    framework.selected_flow_setup_realizes_shared_setup setup⟩

theorem selected_flow_setup_establishes_theory_model_grounding
    (framework : CTheoremFramework T)
    (setup : framework.SelectedFlowSetup) :
    framework.toSharedContext
      |>.TheoryModelGroundingAt
        framework.toRGEndpointMonotonicityInterpretation
          .positiveLocalTwoDimensionalQFT .selectedNontrivialRGFlow
            framework.sharedModel := by
  apply
    framework.toSharedContext.theory_model_inputs_establish_grounding
      framework.toRGEndpointMonotonicityInterpretation
  · exact
      framework
        |>.selected_flow_setup_realizes_shared_selected_rg_endpoint_setup
          setup
  · exact ⟨rfl, rfl, setup.1⟩
  · exact
      ⟨rfl, rfl, setup.2.2.2.1, setup.2.2.2.2.1⟩
  · intro claim modelConclusion
    exact modelConclusion
  · intro claim modelConclusion
    exact modelConclusion

theorem c_theorem_inputs_establish_grounded_shared_rg_endpoint_monotonicity
    (framework : CTheoremFramework T)
    (setup : framework.SelectedFlowSetup)
    (cFunction : framework.CorrelatorCFunctionConstruction)
    (runningTracksC : framework.RunningCTracksCorrelatorCFunction)
    (stressTensor : framework.StressTensorCorrelationCalculation)
    (positivity : framework.CouplingMetricPositivityCalculation)
    (integration : framework.RGIntegrationCalculation)
    (vanishingContractions :
      framework.VanishingBetaContractionCalculation)
    (fixedPointCoefficient :
      framework.FixedPointStressTensorCoefficientCalculation) :
    framework.toSharedContext
      |>.TheoryModelGroundedRGEndpointMonotonicityAt
        framework.toRGEndpointMonotonicityInterpretation
          .positiveLocalTwoDimensionalQFT .selectedNontrivialRGFlow
            framework.sharedModel := by
  exact
    framework.toSharedContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toRGEndpointMonotonicityInterpretation
        .positiveLocalTwoDimensionalQFT .selectedNontrivialRGFlow
        framework.sharedModel
        (framework.c_theorem_inputs_establish_shared_rg_endpoint_monotonicity
          setup cFunction runningTracksC stressTensor positivity integration
            vanishingContractions fixedPointCoefficient)
        (framework.selected_flow_setup_establishes_theory_model_grounding
          setup)

theorem grounded_c_theorem_transfers_every_shared_claim
    (framework : CTheoremFramework T)
    (grounded :
      framework.toSharedContext
        |>.TheoryModelGroundedRGEndpointMonotonicityAt
          framework.toRGEndpointMonotonicityInterpretation
            .positiveLocalTwoDimensionalQFT .selectedNontrivialRGFlow
              framework.sharedModel) :
    ∀ claim : RGEndpointMonotonicityClaim,
      (framework.toSharedContext
        |>.toTheoryModelContext
          framework.toRGEndpointMonotonicityInterpretation
        |>.theoryEntails
          (RGEndpointMonotonicityContext.rgTheoryAt
            CTheoremTheory.positiveLocalTwoDimensionalQFT
              framework.sharedModel)
          claim ()) ∧
        (framework.toSharedContext
          |>.toTheoryModelContext
            framework.toRGEndpointMonotonicityInterpretation
          |>.trueIn
            (RGEndpointMonotonicityContext.rgWorldAt
              CTheoremWorld.selectedNontrivialRGFlow framework.sharedModel)
            claim ()) :=
  framework.toSharedContext
    |>.grounded_endpoint_monotonicity_transfers_all_claims
      framework.toRGEndpointMonotonicityInterpretation grounded

theorem grounded_c_theorem_transfers_shared_conclusion
    (framework : CTheoremFramework T)
    {Theory : Type u}
    {World : Type u}
    (interpretation :
      RGEndpointMonotonicityInterpretation
        Theory World T.Description T.Flow T.FixedPoint T.Scale
          T.Quantity Real Unit)
    (theory : Theory)
    (world : World)
    (setup : framework.SelectedFlowSetup)
    (cFunction : framework.CorrelatorCFunctionConstruction)
    (runningTracksC : framework.RunningCTracksCorrelatorCFunction)
    (stressTensor : framework.StressTensorCorrelationCalculation)
    (positivity : framework.CouplingMetricPositivityCalculation)
    (integration : framework.RGIntegrationCalculation)
    (vanishingContractions :
      framework.VanishingBetaContractionCalculation)
    (fixedPointCoefficient :
      framework.FixedPointStressTensorCoefficientCalculation)
    (grounding :
      framework.toSharedContext.TheoryModelGroundingAt
        interpretation theory world framework.sharedModel) :
    framework.toSharedContext
      |>.TheoryModelGroundedRGEndpointMonotonicityAt
        interpretation theory world framework.sharedModel := by
  exact
    ⟨framework.c_theorem_inputs_establish_shared_rg_endpoint_monotonicity
        setup cFunction runningTracksC stressTensor positivity integration
          vanishingContractions fixedPointCoefficient,
      grounding⟩

namespace Countermodels

def sourceFixedPointPerturbativeFormula :
    FixedPointPerturbativeFormulaReadout Unit Unit where
  fixedPointCoordinateValueAt := fun _ _ => 0
  normalizedCouplingMetricValueAt := fun _ _ _ => 1
  scalingDimensionValueAt := fun _ _ => 0
  epsilonValueAt := fun _ _ => 1
  fixedPointCValueAt := fun _ => 1
  constantCExpansionCoefficientValueAt := fun _ => 1
  linearCExpansionCoefficientValueAt := fun _ _ => 0
  quadraticCExpansionCoefficientValueAt := fun _ _ => -6
  couplingCGradientValueAt := fun _ _ => 0

theorem equations_eleven_and_twelve_stationary_fixed_point_are_inhabited :
    sourceFixedPointPerturbativeFormula.SourceFormulaAt () := by
  norm_num [FixedPointPerturbativeFormulaReadout.SourceFormulaAt,
    FixedPointPerturbativeFormulaReadout.EquationElevenNormalCoordinatesAt,
    FixedPointPerturbativeFormulaReadout.ScalingDimensionRelationAt,
    FixedPointPerturbativeFormulaReadout.EquationTwelveExpansionAt,
    FixedPointPerturbativeFormulaReadout.GradientReadsLinearExpansionCoefficientAt,
    sourceFixedPointPerturbativeFormula]

structure ReducedFixedPointCReadout where
  cValue : Real
  centralChargeValue : Real
  betaValue : Real
  couplingMetricValue : Real
  couplingGradientValue : Real
  directionalDerivativeValue : Real
  fixedPointCoordinateValue : Real
  linearExpansionCoefficientValue : Real
  quadraticExpansionCoefficientValue : Real
  epsilonValue : Real

def ReducedFixedPointCReadout.HasPositiveCouplingMetric
    (readout : ReducedFixedPointCReadout) : Prop :=
  0 < readout.couplingMetricValue

def ReducedFixedPointCReadout.RealizesDirectionalGradientFormula
    (readout : ReducedFixedPointCReadout) : Prop :=
  readout.directionalDerivativeValue =
    -12 * readout.betaValue * readout.betaValue *
      readout.couplingMetricValue

def ReducedFixedPointCReadout.HasVanishingBeta
    (readout : ReducedFixedPointCReadout) : Prop :=
  readout.betaValue = 0

def ReducedFixedPointCReadout.HasVanishingDirectionalDerivative
    (readout : ReducedFixedPointCReadout) : Prop :=
  readout.directionalDerivativeValue = 0

def ReducedFixedPointCReadout.HasPositiveC
    (readout : ReducedFixedPointCReadout) : Prop :=
  0 < readout.cValue

def ReducedFixedPointCReadout.MatchesFixedPointCentralCharge
    (readout : ReducedFixedPointCReadout) : Prop :=
  readout.cValue = readout.centralChargeValue

def ReducedFixedPointCReadout.HasStationaryCGradient
    (readout : ReducedFixedPointCReadout) : Prop :=
  readout.couplingGradientValue = 0

def ReducedFixedPointCReadout.HasNormalCoordinateAndMetric
    (readout : ReducedFixedPointCReadout) : Prop :=
  readout.fixedPointCoordinateValue = 0 ∧ readout.couplingMetricValue = 1

def ReducedFixedPointCReadout.HasZeroLinearExpansionTerm
    (readout : ReducedFixedPointCReadout) : Prop :=
  readout.linearExpansionCoefficientValue = 0

def ReducedFixedPointCReadout.HasSourceQuadraticCoefficient
    (readout : ReducedFixedPointCReadout) : Prop :=
  readout.quadraticExpansionCoefficientValue = -6 * readout.epsilonValue

def ReducedFixedPointCReadout.GradientReadsLinearExpansion
    (readout : ReducedFixedPointCReadout) : Prop :=
  readout.couplingGradientValue = readout.linearExpansionCoefficientValue

def sourcePositiveStationaryFixedPointReadout :
    ReducedFixedPointCReadout where
  cValue := 1
  centralChargeValue := 1
  betaValue := 0
  couplingMetricValue := 1
  couplingGradientValue := 0
  directionalDerivativeValue := 0
  fixedPointCoordinateValue := 0
  linearExpansionCoefficientValue := 0
  quadraticExpansionCoefficientValue := -6
  epsilonValue := 1

theorem positive_stationary_c_fixed_point_formula_is_inhabited :
    sourcePositiveStationaryFixedPointReadout.HasPositiveCouplingMetric ∧
      sourcePositiveStationaryFixedPointReadout.RealizesDirectionalGradientFormula ∧
        sourcePositiveStationaryFixedPointReadout.HasVanishingBeta ∧
          sourcePositiveStationaryFixedPointReadout.HasPositiveC ∧
            sourcePositiveStationaryFixedPointReadout.MatchesFixedPointCentralCharge ∧
              sourcePositiveStationaryFixedPointReadout.HasStationaryCGradient ∧
                sourcePositiveStationaryFixedPointReadout.HasNormalCoordinateAndMetric ∧
                  sourcePositiveStationaryFixedPointReadout.HasZeroLinearExpansionTerm ∧
                    sourcePositiveStationaryFixedPointReadout.HasSourceQuadraticCoefficient ∧
                      sourcePositiveStationaryFixedPointReadout.GradientReadsLinearExpansion := by
  norm_num [ReducedFixedPointCReadout.HasPositiveCouplingMetric,
    ReducedFixedPointCReadout.RealizesDirectionalGradientFormula,
    ReducedFixedPointCReadout.HasVanishingBeta,
    ReducedFixedPointCReadout.HasPositiveC,
    ReducedFixedPointCReadout.MatchesFixedPointCentralCharge,
    ReducedFixedPointCReadout.HasStationaryCGradient,
    ReducedFixedPointCReadout.HasNormalCoordinateAndMetric,
    ReducedFixedPointCReadout.HasZeroLinearExpansionTerm,
    ReducedFixedPointCReadout.HasSourceQuadraticCoefficient,
    ReducedFixedPointCReadout.GradientReadsLinearExpansion,
    sourcePositiveStationaryFixedPointReadout]

def negativeCDespitePositiveMetricReadout :
    ReducedFixedPointCReadout :=
  { sourcePositiveStationaryFixedPointReadout with
    cValue := -1
    betaValue := 1
    directionalDerivativeValue := -12 }

theorem positive_metric_and_gradient_formula_do_not_imply_positive_c :
    negativeCDespitePositiveMetricReadout.HasPositiveCouplingMetric ∧
      negativeCDespitePositiveMetricReadout.RealizesDirectionalGradientFormula ∧
        ¬negativeCDespitePositiveMetricReadout.HasPositiveC := by
  norm_num [ReducedFixedPointCReadout.HasPositiveCouplingMetric,
    ReducedFixedPointCReadout.RealizesDirectionalGradientFormula,
    ReducedFixedPointCReadout.HasPositiveC,
    negativeCDespitePositiveMetricReadout,
    sourcePositiveStationaryFixedPointReadout]

def nonstationaryFixedPointDespiteVanishingBeta :
    ReducedFixedPointCReadout :=
  { sourcePositiveStationaryFixedPointReadout with
    couplingGradientValue := 1 }

theorem vanishing_beta_and_directional_derivative_do_not_imply_stationarity :
    nonstationaryFixedPointDespiteVanishingBeta.HasVanishingBeta ∧
      nonstationaryFixedPointDespiteVanishingBeta.HasVanishingDirectionalDerivative ∧
        nonstationaryFixedPointDespiteVanishingBeta.RealizesDirectionalGradientFormula ∧
          ¬nonstationaryFixedPointDespiteVanishingBeta.HasStationaryCGradient := by
  norm_num [ReducedFixedPointCReadout.HasVanishingBeta,
    ReducedFixedPointCReadout.HasVanishingDirectionalDerivative,
    ReducedFixedPointCReadout.RealizesDirectionalGradientFormula,
    ReducedFixedPointCReadout.HasStationaryCGradient,
    nonstationaryFixedPointDespiteVanishingBeta,
    sourcePositiveStationaryFixedPointReadout]

theorem fixed_point_central_charge_identification_does_not_imply_stationarity :
    nonstationaryFixedPointDespiteVanishingBeta.MatchesFixedPointCentralCharge ∧
      nonstationaryFixedPointDespiteVanishingBeta.HasPositiveC ∧
        ¬nonstationaryFixedPointDespiteVanishingBeta.HasStationaryCGradient := by
  norm_num [ReducedFixedPointCReadout.MatchesFixedPointCentralCharge,
    ReducedFixedPointCReadout.HasPositiveC,
    ReducedFixedPointCReadout.HasStationaryCGradient,
    nonstationaryFixedPointDespiteVanishingBeta,
    sourcePositiveStationaryFixedPointReadout]

theorem zero_linear_expansion_without_gradient_identification_does_not_imply_stationarity :
    nonstationaryFixedPointDespiteVanishingBeta.HasZeroLinearExpansionTerm ∧
      nonstationaryFixedPointDespiteVanishingBeta.HasSourceQuadraticCoefficient ∧
        ¬nonstationaryFixedPointDespiteVanishingBeta.HasStationaryCGradient := by
  norm_num [ReducedFixedPointCReadout.HasZeroLinearExpansionTerm,
    ReducedFixedPointCReadout.HasSourceQuadraticCoefficient,
    ReducedFixedPointCReadout.HasStationaryCGradient,
    nonstationaryFixedPointDespiteVanishingBeta,
    sourcePositiveStationaryFixedPointReadout]

def normalCoordinatesWithLinearCTerm :
    ReducedFixedPointCReadout :=
  { sourcePositiveStationaryFixedPointReadout with
    couplingGradientValue := 1
    linearExpansionCoefficientValue := 1 }

theorem normal_coordinates_and_metric_do_not_imply_zero_linear_c_term :
    normalCoordinatesWithLinearCTerm.HasNormalCoordinateAndMetric ∧
      normalCoordinatesWithLinearCTerm.GradientReadsLinearExpansion ∧
        ¬normalCoordinatesWithLinearCTerm.HasZeroLinearExpansionTerm := by
  norm_num [ReducedFixedPointCReadout.HasNormalCoordinateAndMetric,
    ReducedFixedPointCReadout.GradientReadsLinearExpansion,
    ReducedFixedPointCReadout.HasZeroLinearExpansionTerm,
    normalCoordinatesWithLinearCTerm,
    sourcePositiveStationaryFixedPointReadout]

def wrongNamedCorrelatorFormula :
    CorrelatorFormulaReadout Unit Unit where
  normalizationPointSquaredValue := 1
  complexCoordinateValue := 1
  normalizedTTCorrelationValueAt := fun _ => 0
  normalizedTTraceCorrelationValueAt := fun _ _ => 0
  normalizedTraceTraceCorrelationValueAt := fun _ _ _ => 0
  cCoefficientValueAt := fun _ => 1
  hCoefficientValueAt := fun _ _ => 0
  gCoefficientValueAt := fun _ _ _ => 0
  betaComponentValueAt := fun _ _ => 0
  betaHContractionValueAt := fun _ => 0
  betaGContractionValueAt := fun _ => 0
  cFunctionValueAt := fun _ => 1

theorem named_correlator_coefficients_do_not_supply_equations_six_and_nine :
    ¬wrongNamedCorrelatorFormula.SourceFormulaAt := by
  intro source
  unfold CorrelatorFormulaReadout.SourceFormulaAt at source
  rcases source with ⟨_domain, equationSixA, _sixB, _sixC, _nine⟩
  unfold CorrelatorFormulaReadout.EquationSixAAt at equationSixA
  have formula := equationSixA ()
  norm_num [wrongNamedCorrelatorFormula] at formula

def assumptionsWithoutCorrelationCalculation :
    CTheoremFramework
      { Description := Unit
        Flow := Unit
        FixedPoint := Bool
        Scale := Bool
        CouplingState := Unit
        CouplingDirection := Unit
        Quantity := Unit } where
  selectedDescription := ()
  selectedFlow := ()
  ultravioletFixedPoint := true
  infraredFixedPoint := false
  ultravioletScale := true
  infraredScale := false
  selectedCQuantity := ()
  correlatorFormulaReadout :=
    { normalizationPointSquaredValue := 1
      complexCoordinateValue := 1
      normalizedTTCorrelationValueAt := fun _ => 3
      normalizedTTraceCorrelationValueAt := fun _ _ => 0
      normalizedTraceTraceCorrelationValueAt := fun _ _ _ => 1
      cCoefficientValueAt := fun _ => 6
      hCoefficientValueAt := fun _ _ => 0
      gCoefficientValueAt := fun _ _ _ => 1
      betaComponentValueAt := fun _ _ => 1
      betaHContractionValueAt := fun _ => 0
      betaGContractionValueAt := fun _ => 1
      cFunctionValueAt := fun _ => 0 }
  fixedPointPerturbativeFormulaReadout :=
    { fixedPointCoordinateValueAt := fun _ _ => 0
      normalizedCouplingMetricValueAt := fun _ _ _ => 1
      scalingDimensionValueAt := fun _ _ => 0
      epsilonValueAt := fun _ _ => 1
      fixedPointCValueAt := fun _ => 0
      constantCExpansionCoefficientValueAt := fun _ => 0
      linearCExpansionCoefficientValueAt := fun _ _ => 0
      quadraticCExpansionCoefficientValueAt := fun _ _ => -6
      couplingCGradientValueAt := fun _ _ => 0 }
  stateAtScale := fun _ => ()
  betaComponent := fun _ _ => 1
  stressTensorTwoPointCoefficient := fun _ => 6
  stressTensorTraceMixingCoefficient := fun _ _ => 0
  couplingMetricCoefficient := fun _ _ _ => 1
  traceMixingContraction := fun _ _ value => value = 0
  metricQuadraticContraction := fun _ _ value => value = 1
  betaTraceMixingContraction := fun _ => 0
  betaMetricQuadratic := fun _ => 1
  correlatorCAtState := fun _ => 0
  cDirectionalDerivative := fun _ => 0
  cCouplingDerivative := fun _ _ => 0
  runningC := fun _ => 0
  centralCharge := fun _ => 0
  twoDimensionalEuclideanTheory := fun _ => True
  actionIsLocalIntegral := fun _ => True
  renormalizableDescription := fun _ => True
  positiveTheory := fun _ => True
  translationInvariant := fun _ => True
  rotationInvariant := fun _ => True
  localSymmetricStressTensorExists := fun _ => True
  stressTensorIsConserved := fun _ => True
  traceExpandsInBetaOperators := fun _ => True
  stateLiesOnFlow := fun _ _ => True
  fixedPointAt := fun _ _ _ => True
  flowsFromTo := fun _ _ _ => True
  nontrivialFlow := fun _ => True
  scaleAbove := fun _ _ => True
  betaVanishesAt := fun _ => True
  criticalConformalFixedPoint := fun _ => True

theorem assumptions_without_gradient_identity_retain_correlator_formula :
    assumptionsWithoutCorrelationCalculation.CorrelatorCFunctionConstruction := by
  unfold CorrelatorCFunctionConstruction
  constructor
  · unfold SelectedCorrelatorFormulaAt
    constructor
    · unfold CorrelatorFormulaReadoutRepresentsSelectedPhysicsAt
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · norm_num [
        CorrelatorFormulaReadout.SourceFormulaAt,
        CorrelatorFormulaReadout.FormulaDomainAt,
        CorrelatorFormulaReadout.EquationSixAAt,
        CorrelatorFormulaReadout.EquationSixBAt,
        CorrelatorFormulaReadout.EquationSixCAt,
        CorrelatorFormulaReadout.EquationNineAt,
        assumptionsWithoutCorrelationCalculation]
  · intro state onFlow
    norm_num [assumptionsWithoutCorrelationCalculation]

theorem field_theory_assumptions_do_not_supply_gradient_identity :
    assumptionsWithoutCorrelationCalculation.FieldTheorySetup ∧
      ¬(assumptionsWithoutCorrelationCalculation
        |>.StressTensorCorrelationCalculation) := by
  constructor
  · exact
      ⟨trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial⟩
  · intro calculation
    have setup :
        assumptionsWithoutCorrelationCalculation.SelectedFlowSetup :=
      ⟨⟨trivial, trivial, trivial, trivial, trivial,
          trivial, trivial, trivial, trivial⟩,
        trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial⟩
    have cFunction :
        assumptionsWithoutCorrelationCalculation
          |>.CorrelatorCFunctionConstruction :=
      assumptions_without_gradient_identity_retain_correlator_formula
    have identity := calculation setup cFunction () trivial
    norm_num [assumptionsWithoutCorrelationCalculation] at identity

theorem correlator_c_function_construction_does_not_supply_gradient_identity :
    assumptionsWithoutCorrelationCalculation.FieldTheorySetup ∧
      assumptionsWithoutCorrelationCalculation.CorrelatorCFunctionConstruction ∧
        (assumptionsWithoutCorrelationCalculation
          |>.RunningCTracksCorrelatorCFunction) ∧
          ¬(assumptionsWithoutCorrelationCalculation
            |>.StressTensorCorrelationCalculation) := by
  constructor
  · exact
      ⟨trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial⟩
  constructor
  · exact assumptions_without_gradient_identity_retain_correlator_formula
  constructor
  · intro scale
    rfl
  · intro calculation
    have setup :
        assumptionsWithoutCorrelationCalculation.SelectedFlowSetup :=
      ⟨⟨trivial, trivial, trivial, trivial, trivial,
          trivial, trivial, trivial, trivial⟩,
        trivial, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial⟩
    have cFunction :
        assumptionsWithoutCorrelationCalculation
          |>.CorrelatorCFunctionConstruction :=
      assumptions_without_gradient_identity_retain_correlator_formula
    have identity := calculation setup cFunction () trivial
    norm_num [assumptionsWithoutCorrelationCalculation] at identity

end Countermodels

end CTheoremFramework

end PhysicsLogic.Papers.Zamolodchikov1986
