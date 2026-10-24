import PhysicsLogic.Framework.AdiabaticHolonomy
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Hannay's 1985 Angle-Holonomy Paper

This module parses J. H. Hannay's original argument for geometrical angle
holonomy in adiabatically varied integrable classical Hamiltonian systems.
Angle averaging, Liouville conservation, differential-form calculations, and
the three model calculations remain explicit proposition-valued inputs. Lean
checks how those inputs establish the paper's conclusions while preserving its
stated qualifications and limits.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Hannay1985

open PhysicsLogic.Framework

universe u

structure HannayTypes where
  System : Type u
  Hamiltonian : Type u
  PhaseSpace : Type u
  ParameterSpace : Type u
  Excursion : Type u
  Contour : Type u
  Action : Type u
  Angle : Type u
  Frequency : Type u
  Connection : Type u
  Curvature : Type u
  Value : Type u
  QuantumPhase : Type u

inductive HannayHolonomyTheory where
  | classicalAdiabaticActionAngleTheory

inductive HannayHolonomyWorld where
  | selectedBoundClassicalSystem

/-- Typed identity of Hannay's action-angle holonomy derivation. -/
inductive HannayAdiabaticHolonomyDerivation where
  | actionAngleAveragingClosedCircuitCurvature
deriving DecidableEq, Repr

/--
Real-valued content of Hannay's central one-freedom calculation on journal
pp. 223-225. The readout keeps trajectories, exact and adiabatic rates,
contour averages, the pulled-back connection, a selected local two-parameter
curl, and the angle-averaged curvature formula distinct. The hard
angle-averaging, Liouville, and differential-form arguments remain explicit
propositions below; this data prevents their conclusions from collapsing to
mere formula-shaped names.

The scalar curl and curvature values are evaluations on one selected
two-plane in parameter space. The paper's coordinate-free differential-form
claim remains separately represented by the abstract curvature predicates in
`AngleHolonomyFramework`.
-/
structure HannayAngleFormulaReadout where
  durationValue : Real
  selectedContourAreaValue : Real
  selectedActionValue : Real
  exactActionTrajectoryValueAt : Real -> Real
  exactAngleTrajectoryValueAt : Real -> Real
  adiabaticActionTrajectoryValueAt : Real -> Real
  adiabaticAngleTrajectoryValueAt : Real -> Real
  actionRateValueAt : Real -> Real
  angleRateValueAt : Real -> Real
  adiabaticActionRateValueAt : Real -> Real
  adiabaticAngleRateValueAt : Real -> Real
  hamiltonianAngleDerivativeValueAt : Real -> Real
  hamiltonianActionDerivativeAlongTrajectoryValueAt : Real -> Real
  hamiltonianActionDerivativeAtFixedActionValueAt : Real -> Real
  traversalFrequencyValueAt : Real -> Real
  angularFrequencyValueAt : Real -> Real
  parameterVelocityDotActionCoordinateDerivativeValueAt : Real -> Real
  parameterVelocityDotAngleCoordinateDerivativeValueAt : Real -> Real
  averagedActionCoordinateParameterRateValueAt : Real -> Real
  averagedAngleCoordinateParameterRateValueAt : Real -> Real
  actionCoordinateParameterRateOnContourValueAt : Real -> Real -> Real
  angleCoordinateParameterRateOnContourValueAt : Real -> Real -> Real
  selectedContourObservableValueAt : Real -> Real
  selectedContourAverageValue : Real
  phasePlaneDeltaAverageValue : Real
  dynamicalAngleChangeValue : Real
  extraAngleChangeValue : Real
  totalAngleChangeValue : Real
  connectionPullbackValueAt : Real -> Real
  selectedParameterXValue : Real
  selectedParameterYValue : Real
  averagedConnectionXValueAt : Real -> Real -> Real
  averagedConnectionYValueAt : Real -> Real -> Real
  partialXConnectionYValue : Real
  partialYConnectionXValue : Real
  curvatureTwoFormValue : Real
  actionDifferentialWedgeValueAt : Real -> Real -> Real -> Real
  firstActionDerivativeOfDoubleAngleIntegralValueAt : Real -> Real
  secondActionDerivativeOfDoubleAngleIntegralValue : Real

namespace HannayAngleFormulaReadout

/-- Times at which the selected slow excursion is being evaluated. -/
def OnExcursionAt
    (readout : HannayAngleFormulaReadout) (time : Real) : Prop :=
  time ∈ Set.Icc 0 readout.durationValue

/--
The source's normalized contour average
`<f> = (2 pi)^-1 integral_0^(2 pi) f d theta`.
-/
noncomputable def contourAngleAverageValueAt
    (observable : Real -> Real) : Real :=
  (2 * Real.pi)⁻¹ *
    intervalIntegral observable 0 (2 * Real.pi) MeasureTheory.volume

/--
The double angle integral on the right-hand side of equation (9), after the
two-form bracket is evaluated on the selected parameter-space two-plane.
-/
noncomputable def doubleAngleWedgeIntegralValueAt
    (readout : HannayAngleFormulaReadout) (action : Real) : Real :=
  intervalIntegral
    (fun thetaPrime =>
      intervalIntegral
        (fun chi =>
          readout.actionDifferentialWedgeValueAt action thetaPrime chi)
        0 (2 * Real.pi) MeasureTheory.volume)
    0 (2 * Real.pi) MeasureTheory.volume

/--
The printed integrals are used only on a positive-duration excursion and with
the stated contour and double-angle integrals defined. The differential-form
existence work remains an imported mathematical obligation.
-/
def FormulaDomainAt (readout : HannayAngleFormulaReadout) : Prop :=
  0 < readout.durationValue /\
    0 < readout.selectedContourAreaValue /\
      IntervalIntegrable
          readout.hamiltonianActionDerivativeAlongTrajectoryValueAt
          MeasureTheory.volume 0 readout.durationValue /\
        IntervalIntegrable
            readout.hamiltonianActionDerivativeAtFixedActionValueAt
            MeasureTheory.volume 0 readout.durationValue /\
          IntervalIntegrable
              readout.averagedAngleCoordinateParameterRateValueAt
              MeasureTheory.volume 0 readout.durationValue /\
            IntervalIntegrable readout.connectionPullbackValueAt
              MeasureTheory.volume 0 readout.durationValue /\
              (forall time,
                readout.OnExcursionAt time ->
                  IntervalIntegrable
                      (readout.actionCoordinateParameterRateOnContourValueAt
                        time)
                      MeasureTheory.volume 0 (2 * Real.pi) /\
                    IntervalIntegrable
                      (readout.angleCoordinateParameterRateOnContourValueAt
                        time)
                      MeasureTheory.volume 0 (2 * Real.pi)) /\
                IntervalIntegrable readout.selectedContourObservableValueAt
                  MeasureTheory.volume 0 (2 * Real.pi) /\
                  (forall action thetaPrime,
                    IntervalIntegrable
                      (fun chi =>
                        readout.actionDifferentialWedgeValueAt
                          action thetaPrime chi)
                      MeasureTheory.volume 0 (2 * Real.pi)) /\
                    forall action,
                      IntervalIntegrable
                        (fun thetaPrime =>
                          intervalIntegral
                            (fun chi =>
                              readout.actionDifferentialWedgeValueAt
                                action thetaPrime chi)
                            0 (2 * Real.pi) MeasureTheory.volume)
                        MeasureTheory.volume 0 (2 * Real.pi)

/-- Journal p. 222: `I = (2 pi)^-1` times enclosed phase-plane area. -/
def ActionNormalizationAt
    (readout : HannayAngleFormulaReadout) : Prop :=
  readout.selectedActionValue =
    (2 * Real.pi)⁻¹ * readout.selectedContourAreaValue

/--
Journal p. 223 before equation (1): the traversal frequency is
`(2 pi)^-1 partial H / partial I`; the angular rate in the subsequent
equations is the unnormalized `partial H / partial I`.
-/
def FrequencyNormalizationAt
    (readout : HannayAngleFormulaReadout) : Prop :=
  forall time,
    readout.OnExcursionAt time ->
      readout.traversalFrequencyValueAt time =
        (2 * Real.pi)⁻¹ *
          readout.hamiltonianActionDerivativeAtFixedActionValueAt time /\
        readout.angularFrequencyValueAt time =
          readout.hamiltonianActionDerivativeAtFixedActionValueAt time

/--
Journal p. 223 equation (1): adiabatic action invariance identifies the
dynamical angle integral evaluated on the moving phase-space point with the
same integral at fixed action.
-/
def EquationOneDynamicalIntegralAt
    (readout : HannayAngleFormulaReadout) : Prop :=
  intervalIntegral
      readout.hamiltonianActionDerivativeAlongTrajectoryValueAt
      0 readout.durationValue MeasureTheory.volume =
    intervalIntegral
      readout.hamiltonianActionDerivativeAtFixedActionValueAt
      0 readout.durationValue MeasureTheory.volume

/--
Journal p. 224 equation (2): the exact action rate is the Hamiltonian angle
term, zero in action-angle coordinates, plus the parameter-coordinate term.
The displayed dot is tied to an actual derivative of the selected action
trajectory.
-/
def EquationTwoExactActionRateAt
    (readout : HannayAngleFormulaReadout) : Prop :=
  forall time,
    readout.OnExcursionAt time ->
      HasDerivAt readout.exactActionTrajectoryValueAt
          (readout.actionRateValueAt time) time /\
        readout.actionRateValueAt time =
            -readout.hamiltonianAngleDerivativeValueAt time +
              readout.parameterVelocityDotActionCoordinateDerivativeValueAt
                time /\
          readout.hamiltonianAngleDerivativeValueAt time = 0

/--
Journal p. 224 equation (3): the exact angle rate contains both the frozen
Hamiltonian action derivative and the moving-coordinate contribution.
-/
def EquationThreeExactAngleRateAt
    (readout : HannayAngleFormulaReadout) : Prop :=
  forall time,
    readout.OnExcursionAt time ->
      HasDerivAt readout.exactAngleTrajectoryValueAt
          (readout.angleRateValueAt time) time /\
        readout.angleRateValueAt time =
          readout.hamiltonianActionDerivativeAlongTrajectoryValueAt time +
            readout.parameterVelocityDotAngleCoordinateDerivativeValueAt time

/--
Journal p. 224 equation (4): angle averaging replaces the coordinate term by
its contour average, and Liouville conservation makes that averaged action
term vanish.
-/
def EquationFourAdiabaticActionRateAt
    (readout : HannayAngleFormulaReadout) : Prop :=
  forall time,
    readout.OnExcursionAt time ->
      HasDerivAt readout.adiabaticActionTrajectoryValueAt
          (readout.adiabaticActionRateValueAt time) time /\
        readout.adiabaticActionRateValueAt time =
            0 + readout.averagedActionCoordinateParameterRateValueAt time /\
          readout.averagedActionCoordinateParameterRateValueAt time =
            contourAngleAverageValueAt
              (readout.actionCoordinateParameterRateOnContourValueAt time) /\
            readout.averagedActionCoordinateParameterRateValueAt time = 0

/--
Journal p. 224 equation (5): the adiabatic angle rate keeps the frozen
Hamiltonian term and the contour-averaged moving-coordinate term.
-/
def EquationFiveAdiabaticAngleRateAt
    (readout : HannayAngleFormulaReadout) : Prop :=
  forall time,
    readout.OnExcursionAt time ->
      HasDerivAt readout.adiabaticAngleTrajectoryValueAt
          (readout.adiabaticAngleRateValueAt time) time /\
        readout.adiabaticAngleRateValueAt time =
            readout.hamiltonianActionDerivativeAtFixedActionValueAt time +
              readout.averagedAngleCoordinateParameterRateValueAt time /\
          readout.averagedAngleCoordinateParameterRateValueAt time =
            contourAngleAverageValueAt
              (readout.angleCoordinateParameterRateOnContourValueAt time)

/--
Journal p. 224 equation (6): the contour-angle average and the equivalent
phase-plane delta-function representation are retained as equal selected
values. The distributional phase-plane integral itself remains imported
mathematics.
-/
def EquationSixContourAverageAt
    (readout : HannayAngleFormulaReadout) : Prop :=
  readout.selectedContourAverageValue =
      contourAngleAverageValueAt readout.selectedContourObservableValueAt /\
    readout.selectedContourAverageValue =
      readout.phasePlaneDeltaAverageValue

/--
Journal p. 224 equation (7): the extra angle is both the time integral of
the averaged moving-coordinate rate and the line integral of the pulled-back
connection. The pointwise pullback equality keeps the two integrals tied.
-/
def EquationSevenExtraAngleAt
    (readout : HannayAngleFormulaReadout) : Prop :=
  readout.extraAngleChangeValue =
      intervalIntegral
        readout.averagedAngleCoordinateParameterRateValueAt
        0 readout.durationValue MeasureTheory.volume /\
    readout.extraAngleChangeValue =
      intervalIntegral readout.connectionPullbackValueAt
        0 readout.durationValue MeasureTheory.volume /\
      forall time,
        readout.OnExcursionAt time ->
          readout.connectionPullbackValueAt time =
            readout.averagedAngleCoordinateParameterRateValueAt time

/-- The prose immediately surrounding equations (1) and (7): total angle is
the dynamical integral plus the extra geometric angle. -/
def DynamicalAndExtraAngleSplitAt
    (readout : HannayAngleFormulaReadout) : Prop :=
  readout.dynamicalAngleChangeValue =
      intervalIntegral
        readout.hamiltonianActionDerivativeAtFixedActionValueAt
        0 readout.durationValue MeasureTheory.volume /\
    readout.totalAngleChangeValue =
      readout.dynamicalAngleChangeValue + readout.extraAngleChangeValue

/--
Journal p. 225 equation (8), evaluated in a selected local two-parameter
chart: the curl of the averaged connection is the antisymmetrized pair of
partial derivatives.
-/
def EquationEightLocalCurlAt
    (readout : HannayAngleFormulaReadout) : Prop :=
  HasDerivAt
      (fun parameterX =>
        readout.averagedConnectionYValueAt
          parameterX readout.selectedParameterYValue)
      readout.partialXConnectionYValue readout.selectedParameterXValue /\
    HasDerivAt
        (fun parameterY =>
          readout.averagedConnectionXValueAt
            readout.selectedParameterXValue parameterY)
        readout.partialYConnectionXValue readout.selectedParameterYValue /\
      readout.curvatureTwoFormValue =
        readout.partialXConnectionYValue -
          readout.partialYConnectionXValue

/--
Journal p. 225 equation (9), evaluated on the same selected two-plane: the
curvature is one half of the second action derivative of the double
angle-average of the action-differential wedge bracket.
-/
def EquationNineInvariantCurvatureAt
    (readout : HannayAngleFormulaReadout) : Prop :=
  HasDerivAt readout.doubleAngleWedgeIntegralValueAt
      (readout.firstActionDerivativeOfDoubleAngleIntegralValueAt
        readout.selectedActionValue)
      readout.selectedActionValue /\
    HasDerivAt
        readout.firstActionDerivativeOfDoubleAngleIntegralValueAt
        readout.secondActionDerivativeOfDoubleAngleIntegralValue
        readout.selectedActionValue /\
      readout.curvatureTwoFormValue =
        (1 / 2 : Real) *
          readout.secondActionDerivativeOfDoubleAngleIntegralValue

/-- The value-level formula spine through journal equations (1)-(7). -/
def OriginalEquationsOneThroughSevenFormulaPackageAt
    (readout : HannayAngleFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.ActionNormalizationAt /\
      readout.FrequencyNormalizationAt /\
        readout.EquationOneDynamicalIntegralAt /\
          readout.EquationTwoExactActionRateAt /\
            readout.EquationThreeExactAngleRateAt /\
              readout.EquationFourAdiabaticActionRateAt /\
                readout.EquationFiveAdiabaticAngleRateAt /\
                  readout.EquationSixContourAverageAt /\
                    readout.EquationSevenExtraAngleAt /\
                      readout.DynamicalAndExtraAngleSplitAt

/-- The selected local value-level readings of journal equations (8)-(9). -/
def OriginalEquationsEightAndNineFormulaPackageAt
    (readout : HannayAngleFormulaReadout) : Prop :=
  readout.EquationEightLocalCurlAt /\
    readout.EquationNineInvariantCurvatureAt

/-- The complete central printed formula spine on journal pp. 223-225. -/
def OriginalEquationsOneThroughNineFormulaPackageAt
    (readout : HannayAngleFormulaReadout) : Prop :=
  readout.OriginalEquationsOneThroughSevenFormulaPackageAt /\
    readout.OriginalEquationsEightAndNineFormulaPackageAt

theorem original_formula_package_retains_equation_seven
    (readout : HannayAngleFormulaReadout)
    (formulas : readout.OriginalEquationsOneThroughNineFormulaPackageAt) :
    readout.EquationSevenExtraAngleAt := by
  rcases formulas.1 with
    ⟨_, _, _, _, _, _, _, _, _, equationSeven, _⟩
  exact equationSeven

theorem original_formula_package_retains_equation_nine
    (readout : HannayAngleFormulaReadout)
    (formulas : readout.OriginalEquationsOneThroughNineFormulaPackageAt) :
    readout.EquationNineInvariantCurvatureAt :=
  formulas.2.2

/-- A nonzero geometric angle, dynamical angle, and curvature inhabit the
complete source equations instead of relying on inconsistent formal labels. -/
noncomputable def physicalNonzeroAngleHolonomyReadout :
    HannayAngleFormulaReadout where
  durationValue := 1
  selectedContourAreaValue := 2 * Real.pi
  selectedActionValue := 1
  exactActionTrajectoryValueAt := fun _ => 1
  exactAngleTrajectoryValueAt := fun time => 2 * time
  adiabaticActionTrajectoryValueAt := fun _ => 1
  adiabaticAngleTrajectoryValueAt := fun time => 2 * time
  actionRateValueAt := fun _ => 0
  angleRateValueAt := fun _ => 2
  adiabaticActionRateValueAt := fun _ => 0
  adiabaticAngleRateValueAt := fun _ => 2
  hamiltonianAngleDerivativeValueAt := fun _ => 0
  hamiltonianActionDerivativeAlongTrajectoryValueAt := fun _ => 1
  hamiltonianActionDerivativeAtFixedActionValueAt := fun _ => 1
  traversalFrequencyValueAt := fun _ => (2 * Real.pi)⁻¹
  angularFrequencyValueAt := fun _ => 1
  parameterVelocityDotActionCoordinateDerivativeValueAt := fun _ => 0
  parameterVelocityDotAngleCoordinateDerivativeValueAt := fun _ => 1
  averagedActionCoordinateParameterRateValueAt := fun _ => 0
  averagedAngleCoordinateParameterRateValueAt := fun _ => 1
  actionCoordinateParameterRateOnContourValueAt := fun _ _ => 0
  angleCoordinateParameterRateOnContourValueAt := fun _ _ => 1
  selectedContourObservableValueAt := fun _ => 1
  selectedContourAverageValue := 1
  phasePlaneDeltaAverageValue := 1
  dynamicalAngleChangeValue := 1
  extraAngleChangeValue := 1
  totalAngleChangeValue := 2
  connectionPullbackValueAt := fun _ => 1
  selectedParameterXValue := 0
  selectedParameterYValue := 0
  averagedConnectionXValueAt := fun _ _ => 0
  averagedConnectionYValueAt := fun parameterX _ =>
    parameterX * (4 * Real.pi ^ 2)
  partialXConnectionYValue := 4 * Real.pi ^ 2
  partialYConnectionXValue := 0
  curvatureTwoFormValue := 4 * Real.pi ^ 2
  actionDifferentialWedgeValueAt := fun action _ _ => action ^ 2
  firstActionDerivativeOfDoubleAngleIntegralValueAt :=
    fun action => 8 * Real.pi ^ 2 * action
  secondActionDerivativeOfDoubleAngleIntegralValue := 8 * Real.pi ^ 2

theorem contour_angle_average_of_a_constant
    (value : Real) :
    contourAngleAverageValueAt (fun _ => value) = value := by
  simp [contourAngleAverageValueAt]
  field_simp [Real.pi_ne_zero]

theorem physical_double_angle_wedge_integral
    (action : Real) :
    physicalNonzeroAngleHolonomyReadout.doubleAngleWedgeIntegralValueAt
        action = 4 * Real.pi ^ 2 * action ^ 2 := by
  simp [doubleAngleWedgeIntegralValueAt,
    physicalNonzeroAngleHolonomyReadout]
  ring

theorem physical_holonomy_has_integrable_source_domain :
    physicalNonzeroAngleHolonomyReadout.FormulaDomainAt := by
  simp [FormulaDomainAt, physicalNonzeroAngleHolonomyReadout,
    OnExcursionAt, Real.pi_pos]

theorem original_nonzero_holonomy_realizes_printed_equations_one_through_nine :
    OriginalEquationsOneThroughNineFormulaPackageAt
        physicalNonzeroAngleHolonomyReadout /\
      physicalNonzeroAngleHolonomyReadout.extraAngleChangeValue = 1 /\
        physicalNonzeroAngleHolonomyReadout.curvatureTwoFormValue =
          4 * Real.pi ^ 2 := by
  have constantAverage := contour_angle_average_of_a_constant (1 : Real)
  have zeroAverage := contour_angle_average_of_a_constant (0 : Real)
  have derivativeDouble :
      HasDerivAt
        physicalNonzeroAngleHolonomyReadout.doubleAngleWedgeIntegralValueAt
        (8 * Real.pi ^ 2) 1 := by
    have functionEquality :
        physicalNonzeroAngleHolonomyReadout.doubleAngleWedgeIntegralValueAt =
          fun action : Real => 4 * Real.pi ^ 2 * action ^ 2 :=
      funext physical_double_angle_wedge_integral
    rw [functionEquality]
    convert ((hasDerivAt_id (1 : Real)).pow 2).const_mul
      (4 * Real.pi ^ 2) using 1
    simp
    ring
  refine ⟨⟨?_, ?_⟩, by rfl, by rfl⟩
  · refine ⟨physical_holonomy_has_integrable_source_domain, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [ActionNormalizationAt, physicalNonzeroAngleHolonomyReadout]
      field_simp [Real.pi_ne_zero]
    · intro time _onExcursion
      norm_num [FrequencyNormalizationAt,
        physicalNonzeroAngleHolonomyReadout]
    · simp [EquationOneDynamicalIntegralAt,
        physicalNonzeroAngleHolonomyReadout]
    · intro time _onExcursion
      refine ⟨?_, by norm_num [physicalNonzeroAngleHolonomyReadout],
        by norm_num [physicalNonzeroAngleHolonomyReadout]⟩
      exact hasDerivAt_const time 1
    · intro time _onExcursion
      refine ⟨?_, by norm_num [physicalNonzeroAngleHolonomyReadout]⟩
      simpa [physicalNonzeroAngleHolonomyReadout] using
        (hasDerivAt_id time).const_mul 2
    · intro time _onExcursion
      refine ⟨hasDerivAt_const time 1,
        by norm_num [physicalNonzeroAngleHolonomyReadout], ?_,
        by norm_num [physicalNonzeroAngleHolonomyReadout]⟩
      simpa [physicalNonzeroAngleHolonomyReadout] using zeroAverage.symm
    · intro time _onExcursion
      refine ⟨?_, by norm_num [physicalNonzeroAngleHolonomyReadout], ?_⟩
      · simpa [physicalNonzeroAngleHolonomyReadout] using
          (hasDerivAt_id time).const_mul 2
      · simpa [physicalNonzeroAngleHolonomyReadout] using constantAverage.symm
    · exact ⟨constantAverage.symm, by rfl⟩
    · simp [EquationSevenExtraAngleAt, physicalNonzeroAngleHolonomyReadout]
    · norm_num [DynamicalAndExtraAngleSplitAt,
        physicalNonzeroAngleHolonomyReadout]
      rfl
  · constructor
    · refine ⟨?_, hasDerivAt_const 0 0, ?_⟩
      · simpa [physicalNonzeroAngleHolonomyReadout] using
          (hasDerivAt_id (0 : Real)).mul_const (4 * Real.pi ^ 2)
      · norm_num [physicalNonzeroAngleHolonomyReadout]
    · refine ⟨?_, ?_, ?_⟩
      · simpa [physicalNonzeroAngleHolonomyReadout] using derivativeDouble
      · simpa [physicalNonzeroAngleHolonomyReadout] using
          (hasDerivAt_id (1 : Real)).const_mul (8 * Real.pi ^ 2)
      · dsimp [physicalNonzeroAngleHolonomyReadout]
        ring

end HannayAngleFormulaReadout

/-- Source equations (10)-(17) for an elliptic quadratic Hamiltonian and its
signed full-rotation geometric angle. -/
structure QuadraticOscillatorIllustrationReadout where
  positionCoefficientValue : Real
  crossCoefficientValue : Real
  momentumCoefficientValue : Real
  selectedPositionValue : Real
  selectedMomentumValue : Real
  selectedHamiltonianValue : Real
  ellipticDeterminantValue : Real
  ellipseAxisRatioValue : Real
  orientationConnectionCoefficientValue : Real
  orientationCircuitAngleValue : Real
  geometricAngleValue : Real
  selectedCurvatureCoefficientValue : Real

namespace QuadraticOscillatorIllustrationReadout

def RetainsPrintedEllipticHamiltonianConnectionAndCurvature
    (readout : QuadraticOscillatorIllustrationReadout) : Prop :=
  0 < readout.positionCoefficientValue /\
    0 < readout.momentumCoefficientValue /\
      readout.ellipticDeterminantValue =
          readout.positionCoefficientValue * readout.momentumCoefficientValue -
            readout.crossCoefficientValue ^ 2 /\
        0 < readout.ellipticDeterminantValue /\
          readout.selectedHamiltonianValue =
              (1 / 2 : Real) *
                (readout.positionCoefficientValue *
                    readout.selectedPositionValue ^ 2 +
                  2 * readout.crossCoefficientValue *
                    readout.selectedPositionValue *
                      readout.selectedMomentumValue +
                  readout.momentumCoefficientValue *
                    readout.selectedMomentumValue ^ 2) /\
            0 < readout.ellipseAxisRatioValue /\
              readout.orientationConnectionCoefficientValue =
                  -(1 / 2 : Real) *
                    (readout.ellipseAxisRatioValue +
                      1 / readout.ellipseAxisRatioValue) /\
                readout.orientationCircuitAngleValue = 2 * Real.pi /\
                  readout.geometricAngleValue =
                      readout.orientationConnectionCoefficientValue *
                        readout.orientationCircuitAngleValue /\
                    readout.selectedCurvatureCoefficientValue *
                        (4 * Real.sqrt readout.ellipticDeterminantValue ^ 3) = -1

noncomputable def physicalRotatingEllipticOscillator :
    QuadraticOscillatorIllustrationReadout where
  positionCoefficientValue := 4
  crossCoefficientValue := 0
  momentumCoefficientValue := 1
  selectedPositionValue := 1
  selectedMomentumValue := 0
  selectedHamiltonianValue := 2
  ellipticDeterminantValue := 4
  ellipseAxisRatioValue := 2
  orientationConnectionCoefficientValue := -(5 / 4 : Real)
  orientationCircuitAngleValue := 2 * Real.pi
  geometricAngleValue := -(5 / 2 : Real) * Real.pi
  selectedCurvatureCoefficientValue := -(1 / 32 : Real)

theorem original_elliptic_oscillator_retains_hamiltonian_connection_and_signed_holonomy :
    physicalRotatingEllipticOscillator
      |>.RetainsPrintedEllipticHamiltonianConnectionAndCurvature := by
  norm_num [RetainsPrintedEllipticHamiltonianConnectionAndCurvature,
    physicalRotatingEllipticOscillator]
  constructor
  · change (2 : Real) = 2
    rfl
  · ring

end QuadraticOscillatorIllustrationReadout

/-- Source equations (18)-(21) for canonical momentum, action, and the
general shape-dependent angle of a slowly rotated planar hoop. -/
structure RotatingHoopIllustrationReadout where
  areaValue : Real
  perimeterValue : Real
  selectedRadiusLeverArmValue : Real
  angularRotationRateValue : Real
  rotationDurationValue : Real
  beadTangentialSpeedValue : Real
  rotatingFrameCanonicalMomentumValue : Real
  beadCirculationValue : Real
  conservedActionValue : Real
  extraTravelDistanceValue : Real
  extraAngleValue : Real

namespace RotatingHoopIllustrationReadout

def RetainsPrintedRotatingMomentumActionAndShapeAngle
    (readout : RotatingHoopIllustrationReadout) : Prop :=
  0 < readout.areaValue /\
    0 < readout.perimeterValue /\
      0 < readout.angularRotationRateValue /\
        readout.angularRotationRateValue * readout.rotationDurationValue =
            2 * Real.pi /\
          readout.rotatingFrameCanonicalMomentumValue =
              readout.beadTangentialSpeedValue +
                readout.angularRotationRateValue *
                  readout.selectedRadiusLeverArmValue /\
            readout.beadCirculationValue =
                readout.perimeterValue * readout.beadTangentialSpeedValue /\
              readout.conservedActionValue * (2 * Real.pi) =
                  readout.beadCirculationValue +
                    2 * readout.angularRotationRateValue * readout.areaValue /\
                readout.extraTravelDistanceValue =
                    -(4 * Real.pi * readout.areaValue /
                      readout.perimeterValue) /\
                  readout.extraAngleValue =
                      2 * Real.pi * readout.extraTravelDistanceValue /
                        readout.perimeterValue /\
                    readout.extraAngleValue =
                      -(8 * Real.pi ^ 2 * readout.areaValue /
                        readout.perimeterValue ^ 2)

def HasCircularEuclideanGeometry
    (readout : RotatingHoopIllustrationReadout) : Prop :=
  readout.perimeterValue ^ 2 = 4 * Real.pi * readout.areaValue

noncomputable def physicalNoncircularRotatingHoop :
    RotatingHoopIllustrationReadout where
  areaValue := 1
  perimeterValue := 4
  selectedRadiusLeverArmValue := 1
  angularRotationRateValue := 1
  rotationDurationValue := 2 * Real.pi
  beadTangentialSpeedValue := 2
  rotatingFrameCanonicalMomentumValue := 3
  beadCirculationValue := 8
  conservedActionValue := 5 / Real.pi
  extraTravelDistanceValue := -Real.pi
  extraAngleValue := -(Real.pi ^ 2 / 2)

noncomputable def physicalCircularRotatingHoop :
    RotatingHoopIllustrationReadout where
  areaValue := Real.pi
  perimeterValue := 2 * Real.pi
  selectedRadiusLeverArmValue := 1
  angularRotationRateValue := 1
  rotationDurationValue := 2 * Real.pi
  beadTangentialSpeedValue := 2
  rotatingFrameCanonicalMomentumValue := 3
  beadCirculationValue := 4 * Real.pi
  conservedActionValue := 3
  extraTravelDistanceValue := -(2 * Real.pi)
  extraAngleValue := -(2 * Real.pi)

theorem original_noncircular_hoop_realizes_momentum_action_and_general_shape_angle :
    (physicalNoncircularRotatingHoop
      |>.RetainsPrintedRotatingMomentumActionAndShapeAngle) /\
      ¬physicalNoncircularRotatingHoop.HasCircularEuclideanGeometry := by
  constructor
  · norm_num [RetainsPrintedRotatingMomentumActionAndShapeAngle,
      physicalNoncircularRotatingHoop]
    field_simp [Real.pi_ne_zero]
    norm_num
  · intro circular
    norm_num [HasCircularEuclideanGeometry,
      physicalNoncircularRotatingHoop] at circular
    linarith [Real.pi_lt_four]

theorem original_circular_hoop_realizes_one_negative_full_relative_turn :
    physicalCircularRotatingHoop.RetainsPrintedRotatingMomentumActionAndShapeAngle /\
      physicalCircularRotatingHoop.HasCircularEuclideanGeometry /\
        physicalCircularRotatingHoop.extraAngleValue = -(2 * Real.pi) := by
  have piPositive : 0 < Real.pi := Real.pi_pos
  constructor
  · norm_num [RetainsPrintedRotatingMomentumActionAndShapeAngle,
      physicalCircularRotatingHoop, piPositive]
    all_goals (field_simp [Real.pi_ne_zero]; norm_num)
  · constructor
    · simp [HasCircularEuclideanGeometry, physicalCircularRotatingHoop]
      ring
    · rfl

end RotatingHoopIllustrationReadout

/-- Source p. 227: parallel transport produces the top's geometric rotation
even when its exactly conserved axial spin vanishes. -/
structure DrivenTopIllustrationReadout where
  axialAngularVelocityValue : Real
  circuitDurationValue : Real
  enclosedSolidAngleValue : Real
  dynamicalAngleValue : Real
  extraGeometricAngleValue : Real
  totalAngleValue : Real
  unitSphereGaussianCurvatureValue : Real
  gravityContributionValue : Real

namespace DrivenTopIllustrationReadout

def RetainsPrintedDrivenTopParallelTransport
    (readout : DrivenTopIllustrationReadout) : Prop :=
  0 < readout.circuitDurationValue /\
    0 < readout.enclosedSolidAngleValue /\
      readout.dynamicalAngleValue =
          readout.axialAngularVelocityValue * readout.circuitDurationValue /\
        readout.extraGeometricAngleValue = readout.enclosedSolidAngleValue /\
          readout.totalAngleValue =
              readout.dynamicalAngleValue + readout.extraGeometricAngleValue /\
            readout.unitSphereGaussianCurvatureValue = 1 /\
              readout.gravityContributionValue = 0

noncomputable def physicalSpinningDrivenTop : DrivenTopIllustrationReadout where
  axialAngularVelocityValue := 3
  circuitDurationValue := 2
  enclosedSolidAngleValue := 1 / 2
  dynamicalAngleValue := 6
  extraGeometricAngleValue := 1 / 2
  totalAngleValue := 13 / 2
  unitSphereGaussianCurvatureValue := 1
  gravityContributionValue := 0

noncomputable def physicalNonspinningDrivenTop : DrivenTopIllustrationReadout where
  axialAngularVelocityValue := 0
  circuitDurationValue := 2
  enclosedSolidAngleValue := 1 / 2
  dynamicalAngleValue := 0
  extraGeometricAngleValue := 1 / 2
  totalAngleValue := 1 / 2
  unitSphereGaussianCurvatureValue := 1
  gravityContributionValue := 0

theorem original_driven_top_retains_distinct_dynamical_and_solid_angle_rotations :
    physicalSpinningDrivenTop.RetainsPrintedDrivenTopParallelTransport := by
  norm_num [RetainsPrintedDrivenTopParallelTransport,
    physicalSpinningDrivenTop]

theorem a_nonspinning_driven_top_still_has_nonzero_parallel_transport_holonomy :
    physicalNonspinningDrivenTop.RetainsPrintedDrivenTopParallelTransport /\
      physicalNonspinningDrivenTop.axialAngularVelocityValue = 0 /\
        0 < physicalNonspinningDrivenTop.extraGeometricAngleValue := by
  norm_num [RetainsPrintedDrivenTopParallelTransport,
    physicalNonspinningDrivenTop]

end DrivenTopIllustrationReadout

structure AngleHolonomyFramework (T : HannayTypes) where
  classicalSystem : T.System
  hamiltonian : T.Hamiltonian
  phasePlane : T.PhaseSpace
  parameterSpace : T.ParameterSpace
  openExcursion : T.Excursion
  oneParameterReversalExcursion : T.Excursion
  closedExcursion : T.Excursion
  selectedContour : T.Contour
  conservedAction : T.Action
  angleVariable : T.Angle
  dynamicalAngle : T.Angle
  extraAngle : T.Angle
  instantaneousFrequency : T.Frequency
  angleConnection : T.Connection
  angleCurvature : T.Curvature
  contourAreaValue : T.Contour -> Real
  actionValue : T.Action -> Real
  angleValue : T.Angle -> Real
  frequencyValueAt : T.Frequency -> Real -> Real
  curvatureValue : T.Curvature -> Real
  centralAngleFormulaReadout : HannayAngleFormulaReadout

  quadraticOscillator : T.System
  coefficientExcursion : T.Excursion
  oscillatorAngle : T.Angle
  oscillatorCurvature : T.Curvature
  quadraticOscillatorIllustrationReadout : QuadraticOscillatorIllustrationReadout

  rotatingHoop : T.System
  circularHoop : T.System
  hoopExcursion : T.Excursion
  hoopAngle : T.Angle
  circularHoopAngle : T.Angle
  hoopAreaValue : T.System -> Real
  hoopPerimeterValue : T.System -> Real
  hoopAngleValue : T.Angle -> Real
  rotatingHoopIllustrationReadout : RotatingHoopIllustrationReadout
  circularHoopIllustrationReadout : RotatingHoopIllustrationReadout

  drivenTop : T.System
  topAxisExcursion : T.Excursion
  topDynamicalAngle : T.Angle
  topExtraAngle : T.Angle
  topSolidAngle : T.Value
  solidAngleValue : T.Value -> Real
  drivenTopIllustrationReadout : DrivenTopIllustrationReadout

  integrableManyFreedomSystem : T.System
  mixedChaoticTorusSystem : T.System
  manyFreedomExcursion : T.Excursion
  manyFreedomActions : T.Action
  manyFreedomAngles : T.Angle
  manyFreedomCurvature : T.Curvature

  berryPhase : T.QuantumPhase
  wkbAuxiliarySystem : T.System

  classicalHamiltonianSystem : T.System -> Prop
  describesBoundMotion : T.System -> T.Hamiltonian -> Prop
  hasOneFreedom : T.System -> Prop
  usesPhasePlane : T.System -> T.PhaseSpace -> Prop
  hamiltonianDependsOnParameters :
    T.Hamiltonian -> T.ParameterSpace -> Prop
  excursionInParameterSpace :
    T.Excursion -> T.ParameterSpace -> Prop
  excursionIsSlow : T.Excursion -> Prop
  excursionIsOpen : T.Excursion -> Prop
  excursionIsClosed : T.Excursion -> Prop
  excursionReturnsHamiltonian :
    T.Hamiltonian -> T.Excursion -> Prop
  parameterSpaceSupportsNontrivialLoops : T.ParameterSpace -> Prop
  oneParameterReturnByReversalDoesNotRealizeHolonomy :
    T.Excursion -> Prop
  contourBelongsToHamiltonian :
    T.Contour -> T.Hamiltonian -> Prop
  contourTopologyUnchangedAlong :
    T.Contour -> T.Excursion -> Prop
  actionIsNormalizedEnclosedArea :
    T.Action -> T.Contour -> T.PhaseSpace -> Prop
  actionAngleCoordinatesExist :
    T.System -> T.Action -> T.Angle -> Prop

  adiabaticAngleAveragingPrinciple :
    T.System -> T.Excursion -> Prop
  adiabaticPrincipleTakenAsPhysicalAssumption :
    T.System -> T.Excursion -> Prop
  adiabaticPrincipleNotRigorousWithoutFurtherAssumptions :
    T.System -> T.Excursion -> Prop
  slowVirtualContourRemainsOnSingleInstantaneousContour :
    T.System -> T.Contour -> T.Excursion -> Prop
  liouvilleAreaConservationExact :
    T.System -> T.PhaseSpace -> Prop
  liouvilleConservationAppliesForAnyChangeRate :
    T.System -> Prop
  averagedActionCoordinateRateVanishes :
    T.Action -> T.Excursion -> Prop
  actionAdiabaticallyConserved :
    T.Action -> T.Excursion -> Prop

  exactActionRateEquationDerived :
    T.System -> T.Action -> T.Excursion -> Prop
  exactAngleRateEquationDerived :
    T.System -> T.Angle -> T.Excursion -> Prop
  nonadiabaticEvolutionDependsOnInitialActionAndAngle :
    T.System -> T.Excursion -> Prop
  instantaneousFrequencyIsHamiltonianActionDerivative :
    T.Frequency -> T.Hamiltonian -> T.Action -> Prop
  adiabaticAveragedAngleRateDerived :
    T.Angle -> T.Frequency -> T.Connection -> T.Excursion -> Prop
  totalAngleSplitsIntoDynamicalAndExtra :
    T.Angle -> T.Angle -> T.Angle -> Prop
  dynamicalAngleEqualsTimeIntegralOfInstantaneousFrequency :
    T.Angle -> T.Frequency -> T.Excursion -> Prop
  extraAngleIsConnectionLineIntegral :
    T.Angle -> T.Connection -> T.Excursion -> Prop
  extraAngleDependsOnConservedAction :
    T.Angle -> T.Action -> Prop
  extraAngleDependsOnlyOnCircuitNotDuration :
    T.Angle -> T.Excursion -> Prop
  extraAngleIndependentOfInitialAngle :
    T.Angle -> T.Angle -> Prop

  angleOriginConventionArbitrary : T.Angle -> Prop
  openPathAngleComparisonConventionDependent :
    T.Excursion -> T.Angle -> Prop
  closedPathRestoresComparableAngleCoordinates :
    T.Excursion -> T.Angle -> Prop
  angleConnectionConventionDependent :
    T.Connection -> T.Angle -> Prop
  angleCurvatureExteriorDerivativeOfConnection :
    T.Curvature -> T.Connection -> Prop
  angleCurvatureConventionIndependent :
    T.Curvature -> Prop
  angleOriginsRelatedByConvention : T.Angle -> T.Angle -> Prop
  angleCurvatureValueInConvention :
    T.Curvature -> T.Angle -> T.Curvature
  angleCurvatureFormulaDerived :
    T.Curvature -> T.Action -> T.Angle -> Prop
  extraAngleObtainedFromCurvatureForClosedCircuit :
    T.Angle -> T.Curvature -> T.Excursion -> Prop
  closedExcursionHasGenerallyNonzeroHolonomy :
    T.Excursion -> T.Angle -> Prop

  generalizedQuadraticOscillator : T.System -> Prop
  oscillatorCoefficientsYieldEllipticContours : T.System -> Prop
  oscillatorCoefficientsChangedSlowlyAroundClosedCircuit :
    T.System -> T.Excursion -> Prop
  oscillatorConnectionCalculated :
    T.System -> T.Connection -> Prop
  oscillatorCurvatureCalculated :
    T.System -> T.Curvature -> Prop
  oscillatorCurvatureRadialAndInverseSquare :
    T.Curvature -> Prop
  oscillatorHolonomyDependsOnlyOnDirectionalCircuit :
    T.Angle -> T.Excursion -> Prop
  fullEllipseRotationAngleEqualsPiTimesAxisRatioPlusReciprocal :
    T.System -> T.Angle -> Prop

  frictionlessBeadOnPlanarHoop : T.System -> Prop
  hoopHasSpecifiedAreaAndPerimeter : T.System -> Prop
  hoopTurnedSlowlyThroughOneRevolution :
    T.System -> T.Excursion -> Prop
  rotatingFrameCanonicalMomentumCalculated : T.System -> Prop
  hoopActionIntegralCalculated : T.System -> T.Action -> Prop
  slowRotationMakesSpatialAndTemporalAverageSpeedsAgree :
    T.System -> Prop
  circularHoopMeansOneFewerRelativeTurn :
    T.System -> Prop

  symmetricTopWithDrivenAxis : T.System -> Prop
  topAxisFollowsClosedSolidAngleCircuit :
    T.System -> T.Excursion -> T.Value -> Prop
  gravityIrrelevantBecauseAxisDriven : T.System -> Prop
  axialAngularVelocityExactlyInvariant : T.System -> Prop
  topDynamicalAngleIsRateTimesDuration :
    T.System -> T.Angle -> Prop
  parallelTransportHolonomyApplies :
    T.System -> T.Excursion -> Prop
  topExtraAngleEqualsSolidAngle :
    T.System -> T.Angle -> T.Value -> Prop
  topCurvatureIsUnitSphereCurvature : T.System -> Prop

  integrableHamiltonianSystem : T.System -> Prop
  hasFiniteManyFreedoms : T.System -> Prop
  admitsActionAngleVariables :
    T.System -> T.Action -> T.Angle -> Prop
  allActionsAdiabaticInvariants :
    T.System -> T.Action -> T.Excursion -> Prop
  everyAngleGetsExtraClosedCycleChange :
    T.System -> T.Angle -> T.Excursion -> Prop
  manyFreedomCurvatureFormulaDerived :
    T.System -> T.Curvature -> Prop
  hasGenericMixedChaosAndTori : T.System -> Prop
  noKnownAdiabaticInvariantsForMixedSystem : T.System -> Prop
  angleHolonomyGeneralizationAvailable : T.System -> Prop

  semiclassicalLimitQuestionAnsweredInThisPaper : T.System -> Prop
  hannayAngleEqualsMinusHbarActionDerivativeOfBerryPhaseSuggested :
    T.Angle -> T.QuantumPhase -> T.Action -> Prop
  externalSemiclassicalAnalysisReportedToConfirmDerivativeRelation :
    T.Angle -> T.QuantumPhase -> T.Action -> Prop
  wkbEquationRecastAsAuxiliaryClassicalMotion : T.System -> Prop
  slowlyVaryingPotentialAllowsQuadraticAnalysis : T.System -> Prop
  spatialWkbPhaseHolonomyConnectionReported : T.System -> Prop

namespace AngleHolonomyFramework

variable {T : HannayTypes}

/--
The value-level equations (1)-(7) are attached to the same selected contour,
action, total/dynamical/extra angles, and instantaneous frequency used by the
paper-local route. Thus the formula spine is not a detached numerical
display.
-/
def SelectedAngleEvolutionFormulaPackageAt
    (framework : AngleHolonomyFramework T) : Prop :=
  (framework.centralAngleFormulaReadout
      |>.OriginalEquationsOneThroughSevenFormulaPackageAt) /\
    framework.centralAngleFormulaReadout.selectedContourAreaValue =
        framework.contourAreaValue framework.selectedContour /\
      framework.centralAngleFormulaReadout.selectedActionValue =
        framework.actionValue framework.conservedAction /\
        framework.centralAngleFormulaReadout.totalAngleChangeValue =
          framework.angleValue framework.angleVariable /\
          framework.centralAngleFormulaReadout.dynamicalAngleChangeValue =
            framework.angleValue framework.dynamicalAngle /\
            framework.centralAngleFormulaReadout.extraAngleChangeValue =
              framework.angleValue framework.extraAngle /\
              forall time,
                framework.centralAngleFormulaReadout.OnExcursionAt time ->
                  framework.centralAngleFormulaReadout.angularFrequencyValueAt
                      time =
                    framework.frequencyValueAt
                      framework.instantaneousFrequency time

/--
The local scalar readings of equations (8)-(9) are attached to the selected
paper-local curvature token. The coordinate-free exterior-form assertion
below remains a separate imported calculation.
-/
def SelectedCurvatureFormulaPackageAt
    (framework : AngleHolonomyFramework T) : Prop :=
  (framework.centralAngleFormulaReadout
      |>.OriginalEquationsEightAndNineFormulaPackageAt) /\
    framework.centralAngleFormulaReadout.curvatureTwoFormValue =
      framework.curvatureValue framework.angleCurvature

/-- The selected central formula spine through journal equations (1)-(9). -/
def SelectedCentralAngleFormulaPackageAt
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.SelectedAngleEvolutionFormulaPackageAt /\
    framework.SelectedCurvatureFormulaPackageAt

theorem selected_central_formula_package_retains_original_equations_one_through_nine
    (framework : AngleHolonomyFramework T)
    (formulas : framework.SelectedCentralAngleFormulaPackageAt) :
    framework.centralAngleFormulaReadout
      |>.OriginalEquationsOneThroughNineFormulaPackageAt :=
  ⟨formulas.1.1, formulas.2.1⟩

def toAdiabaticHolonomyContext
    (framework : AngleHolonomyFramework T) :
    PhysicsLogic.Framework.AdiabaticHolonomyContext
      T.Hamiltonian T.ParameterSpace T.Excursion T.Action T.Angle
        T.Curvature T.Angle T.Angle T.Curvature where
  selectedFamily := framework.hamiltonian
  selectedParameterSpace := framework.parameterSpace
  selectedCycle := framework.closedExcursion
  selectedSector := framework.conservedAction
  selectedInvariant := framework.extraAngle
  selectedCurvature := framework.angleCurvature
  selectedSignificance := framework.extraAngle
  selectedRepresentative := framework.angleVariable
  curvatureRepresentation :=
    { represents :=
        fun angle action =>
          framework.actionAngleCoordinatesExist
            framework.classicalSystem action angle
      relatedByRedundancy := framework.angleOriginsRelatedByConvention
      valueAt := framework.angleCurvatureValueInConvention }
  familyDependsOnParameters := framework.hamiltonianDependsOnParameters
  cycleLiesInParameterSpace := framework.excursionInParameterSpace
  cycleIsClosed := framework.excursionIsClosed
  cycleIsSlowEnough := fun _ => framework.excursionIsSlow
  localContinuationDefined :=
    fun _ action cycle =>
      framework.actionAngleCoordinatesExist
          framework.classicalSystem action framework.angleVariable /\
        framework.contourTopologyUnchangedAlong
          framework.selectedContour cycle
  localConnectionConventionDependent :=
    fun _ _ =>
      framework.angleConnectionConventionDependent
        framework.angleConnection framework.angleVariable
  cycleInvariantObtainedFromConnection :=
    fun _ _ cycle angle =>
      framework.extraAngleIsConnectionLineIntegral
        angle framework.angleConnection cycle
  curvatureObtainedFromLocalConnection :=
    fun _ _ curvature =>
      framework.angleCurvatureExteriorDerivativeOfConnection
        curvature framework.angleConnection
  cycleInvariantObtainedFromCurvature :=
    fun _ _ cycle curvature angle =>
      framework.extraAngleObtainedFromCurvatureForClosedCircuit
        angle curvature cycle
  cycleInvariantIndependentOfTraversalDuration :=
    framework.extraAngleDependsOnlyOnCircuitNotDuration
  invariantHasPaperSpecificSignificance :=
    fun _ _ cycle angle _ =>
      framework.closedExcursionHasGenerallyNonzeroHolonomy cycle angle

def adiabaticHolonomyModel
    (framework : AngleHolonomyFramework T) :
    AdiabaticHolonomyCalculationModel
      T.Hamiltonian T.ParameterSpace T.Excursion T.Action T.Angle
        T.Curvature T.Angle T.Angle T.Curvature :=
  framework.toAdiabaticHolonomyContext.selectedModel

theorem adiabatic_holonomy_model_retains_exact_paper_semantics
    (framework : AngleHolonomyFramework T) :
    framework.toAdiabaticHolonomyContext
      |>.SelectedAdiabaticHolonomySemanticsAt
        framework.adiabaticHolonomyModel :=
  rfl

def SelectedAngleCurvatureIsRepresentativeInvariant
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.adiabaticHolonomyModel.curvatureRepresentation
    |>.InvariantQuantity framework.angleCurvature

def SelectedActionAngleRepresentativesShareConventionOrbit
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.adiabaticHolonomyModel.curvatureRepresentation
    |>.RepresentativesShareRedundancyOrbitAt framework.conservedAction

/--
Hannay's paper-local interpretation separates the action-angle calculation
from the classical adiabatic theory using it and from the represented bound
system with a physically nonzero closed-cycle angle shift.
-/
def toAdiabaticHolonomyInterpretation
    (framework : AngleHolonomyFramework T) :
    PhysicsLogic.Framework.AdiabaticHolonomyInterpretation
      HannayHolonomyTheory HannayHolonomyWorld
      T.Hamiltonian T.ParameterSpace T.Excursion T.Action T.Angle
        T.Curvature T.Angle T.Angle T.Curvature where
  theoryUsesHolonomyModel := fun theory model =>
    model = framework.adiabaticHolonomyModel ∧
      theory = .classicalAdiabaticActionAngleTheory ∧
        framework.classicalHamiltonianSystem framework.classicalSystem ∧
          framework.describesBoundMotion
              framework.classicalSystem model.family ∧
            framework.actionAngleCoordinatesExist
              framework.classicalSystem model.sector model.representative
  holonomyModelRepresentsWorld := fun model world =>
    model = framework.adiabaticHolonomyModel ∧
      world = .selectedBoundClassicalSystem ∧
        framework.describesBoundMotion
            framework.classicalSystem model.family ∧
          framework.actionAngleCoordinatesExist
            framework.classicalSystem model.sector model.representative
  theoryClaim := fun _ model claim =>
    framework.toAdiabaticHolonomyContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toAdiabaticHolonomyContext.ClaimHoldsAt model claim

def ActionInvarianceSetup
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.classicalHamiltonianSystem framework.classicalSystem /\
    framework.describesBoundMotion framework.classicalSystem
      framework.hamiltonian /\
    framework.hasOneFreedom framework.classicalSystem /\
    framework.usesPhasePlane framework.classicalSystem framework.phasePlane /\
    framework.hamiltonianDependsOnParameters framework.hamiltonian
      framework.parameterSpace /\
    framework.excursionInParameterSpace framework.closedExcursion
      framework.parameterSpace /\
    framework.excursionIsSlow framework.closedExcursion /\
    framework.contourBelongsToHamiltonian framework.selectedContour
      framework.hamiltonian /\
    framework.contourTopologyUnchangedAlong framework.selectedContour
      framework.closedExcursion /\
    framework.actionIsNormalizedEnclosedArea framework.conservedAction
      framework.selectedContour framework.phasePlane /\
    framework.actionAngleCoordinatesExist framework.classicalSystem
      framework.conservedAction framework.angleVariable

def ActionInvariancePrinciples
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.ActionInvarianceSetup ->
    framework.adiabaticAngleAveragingPrinciple framework.classicalSystem
        framework.closedExcursion /\
      framework.adiabaticPrincipleTakenAsPhysicalAssumption
        framework.classicalSystem framework.closedExcursion /\
      framework.adiabaticPrincipleNotRigorousWithoutFurtherAssumptions
        framework.classicalSystem framework.closedExcursion /\
      framework.slowVirtualContourRemainsOnSingleInstantaneousContour
        framework.classicalSystem framework.selectedContour
        framework.closedExcursion /\
      framework.liouvilleAreaConservationExact framework.classicalSystem
        framework.phasePlane /\
      framework.liouvilleConservationAppliesForAnyChangeRate
        framework.classicalSystem

def ActionInvarianceCalculation
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.ActionInvarianceSetup ->
    framework.adiabaticAngleAveragingPrinciple framework.classicalSystem
        framework.closedExcursion ->
    framework.liouvilleAreaConservationExact framework.classicalSystem
        framework.phasePlane ->
    framework.averagedActionCoordinateRateVanishes framework.conservedAction
        framework.closedExcursion /\
      framework.actionAdiabaticallyConserved framework.conservedAction
        framework.closedExcursion

def ActionInvarianceResult
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.actionAdiabaticallyConserved framework.conservedAction
      framework.closedExcursion /\
    framework.adiabaticPrincipleTakenAsPhysicalAssumption
      framework.classicalSystem framework.closedExcursion /\
    framework.adiabaticPrincipleNotRigorousWithoutFurtherAssumptions
      framework.classicalSystem framework.closedExcursion /\
    framework.liouvilleConservationAppliesForAnyChangeRate
      framework.classicalSystem /\
    framework.contourTopologyUnchangedAlong framework.selectedContour
      framework.closedExcursion

theorem angle_averaging_and_liouville_yield_qualified_action_invariance
    (framework : AngleHolonomyFramework T)
    (setup : framework.ActionInvarianceSetup)
    (principles : framework.ActionInvariancePrinciples)
    (calculation : framework.ActionInvarianceCalculation) :
    framework.ActionInvarianceResult := by
  rcases principles setup with
    ⟨angleAveraging, physicalAssumption, notUnconditionalTheorem, _,
      liouville, anyRate⟩
  have action := calculation setup angleAveraging liouville
  exact
    ⟨action.2, physicalAssumption, notUnconditionalTheorem, anyRate,
      setup.2.2.2.2.2.2.2.2.1⟩

def AngleHolonomySetup
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.excursionIsClosed framework.closedExcursion /\
    framework.excursionReturnsHamiltonian framework.hamiltonian
      framework.closedExcursion /\
    framework.parameterSpaceSupportsNontrivialLoops framework.parameterSpace /\
    framework.oneParameterReturnByReversalDoesNotRealizeHolonomy
      framework.oneParameterReversalExcursion

def AngleEvolutionCalculation
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.ActionInvarianceResult ->
    framework.AngleHolonomySetup ->
      framework.exactActionRateEquationDerived framework.classicalSystem
          framework.conservedAction framework.closedExcursion /\
        framework.exactAngleRateEquationDerived framework.classicalSystem
          framework.angleVariable framework.closedExcursion /\
        framework.nonadiabaticEvolutionDependsOnInitialActionAndAngle
          framework.classicalSystem framework.closedExcursion /\
        framework.instantaneousFrequencyIsHamiltonianActionDerivative
          framework.instantaneousFrequency framework.hamiltonian
          framework.conservedAction /\
        framework.adiabaticAveragedAngleRateDerived framework.angleVariable
          framework.instantaneousFrequency framework.angleConnection
          framework.closedExcursion /\
        framework.totalAngleSplitsIntoDynamicalAndExtra framework.angleVariable
          framework.dynamicalAngle framework.extraAngle /\
        framework.dynamicalAngleEqualsTimeIntegralOfInstantaneousFrequency
          framework.dynamicalAngle framework.instantaneousFrequency
          framework.closedExcursion /\
        framework.extraAngleIsConnectionLineIntegral framework.extraAngle
          framework.angleConnection framework.closedExcursion /\
        framework.extraAngleDependsOnConservedAction framework.extraAngle
          framework.conservedAction /\
        framework.extraAngleDependsOnlyOnCircuitNotDuration framework.extraAngle
          framework.closedExcursion /\
        framework.extraAngleIndependentOfInitialAngle framework.extraAngle
          framework.angleVariable /\
        framework.SelectedAngleEvolutionFormulaPackageAt

def ConventionAndCurvatureCalculation
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.ActionInvarianceResult ->
    framework.AngleHolonomySetup ->
      framework.angleOriginConventionArbitrary framework.angleVariable /\
        framework.excursionIsOpen framework.openExcursion /\
        framework.openPathAngleComparisonConventionDependent
          framework.openExcursion framework.angleVariable /\
        framework.closedPathRestoresComparableAngleCoordinates
          framework.closedExcursion framework.angleVariable /\
        framework.angleConnectionConventionDependent framework.angleConnection
          framework.angleVariable /\
        framework.angleCurvatureExteriorDerivativeOfConnection
          framework.angleCurvature framework.angleConnection /\
        framework.angleCurvatureConventionIndependent framework.angleCurvature /\
        framework.SelectedAngleCurvatureIsRepresentativeInvariant /\
        framework.SelectedActionAngleRepresentativesShareConventionOrbit /\
        framework.angleCurvatureFormulaDerived framework.angleCurvature
          framework.conservedAction framework.angleVariable /\
        framework.extraAngleObtainedFromCurvatureForClosedCircuit
          framework.extraAngle framework.angleCurvature
          framework.closedExcursion /\
        framework.closedExcursionHasGenerallyNonzeroHolonomy
          framework.closedExcursion framework.extraAngle /\
        framework.SelectedCurvatureFormulaPackageAt

/-!
Raw source premises for Hannay 1985, pp. 221-225. The qualified adiabatic
action argument, closed excursion, angle evolution, and convention/curvature
calculation remain separate; no action result, angle-holonomy result, shared
route, established endpoint, or source explanation is stored.
-/
def HannayAdiabaticHolonomyDerivationObtains
    (framework : AngleHolonomyFramework T) :
    HannayAdiabaticHolonomyDerivation -> Prop
  | .actionAngleAveragingClosedCircuitCurvature =>
      framework.ActionInvarianceSetup /\
        framework.ActionInvariancePrinciples /\
          framework.ActionInvarianceCalculation /\
            framework.AngleHolonomySetup /\
              framework.AngleEvolutionCalculation /\
                framework.ConventionAndCurvatureCalculation

def AngleHolonomyResult
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.totalAngleSplitsIntoDynamicalAndExtra framework.angleVariable
      framework.dynamicalAngle framework.extraAngle /\
    framework.dynamicalAngleEqualsTimeIntegralOfInstantaneousFrequency
      framework.dynamicalAngle framework.instantaneousFrequency
      framework.closedExcursion /\
    framework.extraAngleIsConnectionLineIntegral framework.extraAngle
      framework.angleConnection framework.closedExcursion /\
    framework.extraAngleDependsOnConservedAction framework.extraAngle
      framework.conservedAction /\
    framework.extraAngleDependsOnlyOnCircuitNotDuration framework.extraAngle
      framework.closedExcursion /\
    framework.extraAngleIndependentOfInitialAngle framework.extraAngle
      framework.angleVariable /\
    framework.closedPathRestoresComparableAngleCoordinates
      framework.closedExcursion framework.angleVariable /\
    framework.oneParameterReturnByReversalDoesNotRealizeHolonomy
      framework.oneParameterReversalExcursion /\
    framework.angleConnectionConventionDependent framework.angleConnection
      framework.angleVariable /\
    framework.angleCurvatureConventionIndependent framework.angleCurvature /\
    framework.SelectedAngleCurvatureIsRepresentativeInvariant /\
    framework.SelectedActionAngleRepresentativesShareConventionOrbit /\
    framework.angleCurvatureFormulaDerived framework.angleCurvature
      framework.conservedAction framework.angleVariable /\
    framework.extraAngleObtainedFromCurvatureForClosedCircuit
      framework.extraAngle framework.angleCurvature
      framework.closedExcursion /\
    framework.closedExcursionHasGenerallyNonzeroHolonomy
      framework.closedExcursion framework.extraAngle /\
    framework.SelectedCentralAngleFormulaPackageAt

theorem closed_adiabatic_excursion_yields_angle_holonomy
    (framework : AngleHolonomyFramework T)
    (action : framework.ActionInvarianceResult)
    (setup : framework.AngleHolonomySetup)
    (evolution : framework.AngleEvolutionCalculation)
    (curvature : framework.ConventionAndCurvatureCalculation) :
    framework.AngleHolonomyResult := by
  have retracedLoopHasNoHolonomy := setup.2.2.2
  rcases evolution action setup with
    ⟨_, _, _, _, _, split, dynamicalIntegral, lineIntegral, actionDependence,
      durationIndependence, initialAngleIndependence, evolutionFormulas⟩
  rcases curvature action setup with
    ⟨_, _, _, closedComparison, connectionDependent, _,
      curvatureIndependent, representativeInvariant, oneOrbit,
      curvatureFormula, curvatureHolonomy,
      nonzeroHolonomy, curvatureFormulas⟩
  exact
    ⟨split, dynamicalIntegral, lineIntegral, actionDependence,
      durationIndependence,
      initialAngleIndependence, closedComparison, retracedLoopHasNoHolonomy,
      connectionDependent,
      curvatureIndependent, representativeInvariant, oneOrbit,
      curvatureFormula, curvatureHolonomy,
      nonzeroHolonomy, ⟨evolutionFormulas, curvatureFormulas⟩⟩

theorem angle_holonomy_result_retains_original_equations_one_through_nine
    (framework : AngleHolonomyFramework T)
    (result : framework.AngleHolonomyResult) :
    framework.centralAngleFormulaReadout
      |>.OriginalEquationsOneThroughNineFormulaPackageAt := by
  rcases result with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, formulas⟩
  exact framework
    |>.selected_central_formula_package_retains_original_equations_one_through_nine
      formulas

theorem angle_curvature_calculation_realizes_shared_representation_semantics
    (framework : AngleHolonomyFramework T)
    (action : framework.ActionInvarianceResult)
    (setup : framework.AngleHolonomySetup)
    (calculation : framework.ConventionAndCurvatureCalculation) :
    (framework.adiabaticHolonomyModel.curvatureRepresentation
          |>.InvariantQuantity framework.angleCurvature) /\
      (framework.adiabaticHolonomyModel.curvatureRepresentation
          |>.RepresentativesShareRedundancyOrbitAt
            framework.conservedAction) := by
  rcases calculation action setup with
    ⟨_, _, _, _, _, _, _, representativeInvariant, oneOrbit, _, _, _, _⟩
  exact ⟨representativeInvariant, oneOrbit⟩

theorem nonzero_angle_holonomy_realizes_shared_significance_bridge
    (framework : AngleHolonomyFramework T)
    (action : framework.ActionInvarianceResult)
    (holonomySetup : framework.AngleHolonomySetup)
    (curvature : framework.ConventionAndCurvatureCalculation) :
    framework.adiabaticHolonomyModel.SignificanceBridge := by
  rcases curvature action holonomySetup with
    ⟨_, _, _, _, _, _, _, _, _, _, _, significance, _⟩
  intro _
  exact significance

theorem action_and_excursion_setups_realize_shared_holonomy_setup
    (framework : AngleHolonomyFramework T)
    (actionSetup : framework.ActionInvarianceSetup)
    (holonomySetup : framework.AngleHolonomySetup) :
    framework.adiabaticHolonomyModel.Setup := by
  rcases actionSetup with
    ⟨_, _, _, _, parameterDependence, circuitInDomain, slow, _,
      topology, _, actionAngleCoordinates⟩
  rcases holonomySetup with ⟨closed, _, _, _⟩
  exact
    ⟨parameterDependence, circuitInDomain, closed, slow,
      ⟨actionAngleCoordinates, topology⟩, actionAngleCoordinates⟩

theorem hannay_inputs_make_shared_holonomy_route_applicable
    (framework : AngleHolonomyFramework T)
    (actionSetup : framework.ActionInvarianceSetup)
    (actionResult : framework.ActionInvarianceResult)
    (holonomySetup : framework.AngleHolonomySetup)
    (evolution : framework.AngleEvolutionCalculation)
    (curvature : framework.ConventionAndCurvatureCalculation) :
    framework.toAdiabaticHolonomyContext
      |>.RouteApplicableAt framework.adiabaticHolonomyModel := by
  have evolutionResult := evolution actionResult holonomySetup
  have curvatureResult := curvature actionResult holonomySetup
  have representation :=
    framework
      |>.angle_curvature_calculation_realizes_shared_representation_semantics
        actionResult holonomySetup curvature
  have sharedBridge :=
    framework
      |>.nonzero_angle_holonomy_realizes_shared_significance_bridge
        actionResult holonomySetup curvature
  rcases evolutionResult with
    ⟨_, _, _, _, _, _, _, connectionInvariant, _,
      durationIndependence, _, _⟩
  rcases curvatureResult with
    ⟨_, _, _, _, connectionConvention, curvatureFromConnection,
      _, _, _, _, curvatureCycleInvariant, _, _⟩
  let shared := framework.toAdiabaticHolonomyContext
  have sharedSetup : framework.adiabaticHolonomyModel.Setup :=
    framework.action_and_excursion_setups_realize_shared_holonomy_setup
      actionSetup holonomySetup
  have sharedCalculation :
      framework.adiabaticHolonomyModel.HolonomyCalculation :=
    ⟨connectionConvention, connectionInvariant,
      curvatureFromConnection, representation.1, representation.2,
      curvatureCycleInvariant, durationIndependence⟩
  exact
    shared.setup_calculation_and_bridge_make_holonomy_route_applicable
      framework.adiabatic_holonomy_model_retains_exact_paper_semantics
      sharedSetup sharedCalculation sharedBridge

/--
Hannay's paper-local principles and calculations first derive qualified
action invariance and then produce the shared closed-cycle holonomy route.
-/
theorem hannay_holonomy_source_derivation_makes_shared_route_applicable
    (framework : AngleHolonomyFramework T)
    (source :
      framework.HannayAdiabaticHolonomyDerivationObtains
        .actionAngleAveragingClosedCircuitCurvature) :
    framework.toAdiabaticHolonomyContext
      |>.RouteApplicableAt framework.adiabaticHolonomyModel := by
  rcases source with
    ⟨actionSetup, principles, actionCalculation, holonomySetup,
      evolution, curvature⟩
  have actionResult :=
    framework.angle_averaging_and_liouville_yield_qualified_action_invariance
      actionSetup principles actionCalculation
  exact
    framework.hannay_inputs_make_shared_holonomy_route_applicable
      actionSetup actionResult holonomySetup evolution curvature

/--
Hannay's raw action-angle, excursion, evolution, and curvature inputs
ordinarily explain the selected extra-angle holonomy without retaining
provenance. They consume no established shared endpoint.
-/
theorem
    hannay_holonomy_route_realizes_structural_adiabatic_holonomy_explanation
    (framework : AngleHolonomyFramework T)
    (actionSetup : framework.ActionInvarianceSetup)
    (actionResult : framework.ActionInvarianceResult)
    (holonomySetup : framework.AngleHolonomySetup)
    (evolution : framework.AngleEvolutionCalculation)
    (curvature : framework.ConventionAndCurvatureCalculation) :
    framework.toAdiabaticHolonomyContext
      |>.DirectStructuralAdiabaticHolonomyExplanationAt
        framework.adiabaticHolonomyModel :=
  framework.toAdiabaticHolonomyContext
    |>.applicable_route_realizes_structural_adiabatic_holonomy_explanation
      (framework.hannay_inputs_make_shared_holonomy_route_applicable
        actionSetup actionResult holonomySetup evolution curvature)

/--
Hannay's action-angle derivation source-sensitively explains the selected
extra-angle holonomy without consuming the established shared endpoint.
-/
theorem
    hannay_holonomy_source_derivation_realizes_source_structural_adiabatic_holonomy_explanation
    (framework : AngleHolonomyFramework T)
    (source :
      framework.HannayAdiabaticHolonomyDerivationObtains
        .actionAngleAveragingClosedCircuitCurvature) :
    framework.toAdiabaticHolonomyContext
      |>.DirectSourceStructuralAdiabaticHolonomyExplanationAt
        framework.adiabaticHolonomyModel
        .actionAngleAveragingClosedCircuitCurvature
        framework.HannayAdiabaticHolonomyDerivationObtains :=
  framework.toAdiabaticHolonomyContext
    |>.source_derivation_and_applicable_route_realize_source_structural_adiabatic_holonomy_explanation
      .actionAngleAveragingClosedCircuitCurvature
      framework.HannayAdiabaticHolonomyDerivationObtains source
      (framework
        |>.hannay_holonomy_source_derivation_makes_shared_route_applicable
          source)

theorem hannay_routes_realize_shared_adiabatic_holonomy
    (framework : AngleHolonomyFramework T)
    (actionSetup : framework.ActionInvarianceSetup)
    (actionResult : framework.ActionInvarianceResult)
    (holonomySetup : framework.AngleHolonomySetup)
    (evolution : framework.AngleEvolutionCalculation)
    (curvature : framework.ConventionAndCurvatureCalculation) :
    framework.toAdiabaticHolonomyContext
      |>.EstablishedAdiabaticHolonomyAt
        framework.adiabaticHolonomyModel := by
  let shared := framework.toAdiabaticHolonomyContext
  exact
    shared.applicable_route_establishes_adiabatic_holonomy
      (framework.hannay_inputs_make_shared_holonomy_route_applicable
        actionSetup actionResult holonomySetup evolution curvature)

theorem hannay_routes_exhibit_nonvacuous_shared_adiabatic_holonomy
    (framework : AngleHolonomyFramework T)
    (actionSetup : framework.ActionInvarianceSetup)
    (actionResult : framework.ActionInvarianceResult)
    (holonomySetup : framework.AngleHolonomySetup)
    (evolution : framework.AngleEvolutionCalculation)
    (curvature : framework.ConventionAndCurvatureCalculation) :
    framework.adiabaticHolonomyModel.NonvacuousAdiabaticHolonomyAt :=
  framework.toAdiabaticHolonomyContext
    |>.established_holonomy_exhibits_nonvacuous_adiabatic_holonomy
      (framework.hannay_routes_realize_shared_adiabatic_holonomy
        actionSetup actionResult holonomySetup evolution curvature)

theorem established_hannay_holonomy_realizes_every_shared_claim
    (framework : AngleHolonomyFramework T)
    (established :
      framework.toAdiabaticHolonomyContext
        |>.EstablishedAdiabaticHolonomyAt
          framework.adiabaticHolonomyModel) :
    ∀ claim,
      framework.toAdiabaticHolonomyContext
        |>.ClaimHoldsAt framework.adiabaticHolonomyModel claim :=
  framework.toAdiabaticHolonomyContext
    |>.established_holonomy_realizes_every_shared_claim established

theorem hannay_holonomy_model_inputs_establish_theory_model_grounding
    (framework : AngleHolonomyFramework T)
    (actionSetup : framework.ActionInvarianceSetup)
    (holonomySetup : framework.AngleHolonomySetup)
    (theoryUse :
      framework.toAdiabaticHolonomyInterpretation
        |>.theoryUsesHolonomyModel
          .classicalAdiabaticActionAngleTheory
            framework.adiabaticHolonomyModel)
    (worldRepresentation :
      framework.toAdiabaticHolonomyInterpretation
        |>.holonomyModelRepresentsWorld
          framework.adiabaticHolonomyModel
            .selectedBoundClassicalSystem) :
    framework.toAdiabaticHolonomyContext
      |>.TheoryModelGroundingAt
        framework.toAdiabaticHolonomyInterpretation
        .classicalAdiabaticActionAngleTheory
        .selectedBoundClassicalSystem
        framework.adiabaticHolonomyModel := by
  exact
    framework.toAdiabaticHolonomyContext
      |>.theory_model_inputs_establish_grounding
        framework.toAdiabaticHolonomyInterpretation
        .classicalAdiabaticActionAngleTheory
        .selectedBoundClassicalSystem
        framework.adiabaticHolonomyModel
        ⟨framework.adiabatic_holonomy_model_retains_exact_paper_semantics,
          framework.action_and_excursion_setups_realize_shared_holonomy_setup
            actionSetup holonomySetup⟩
        theoryUse worldRepresentation
        (fun _claim modelConclusion => modelConclusion)
        (fun _claim modelConclusion => modelConclusion)

theorem hannay_routes_establish_theory_model_grounded_adiabatic_holonomy
    (framework : AngleHolonomyFramework T)
    (actionSetup : framework.ActionInvarianceSetup)
    (actionResult : framework.ActionInvarianceResult)
    (holonomySetup : framework.AngleHolonomySetup)
    (evolution : framework.AngleEvolutionCalculation)
    (curvature : framework.ConventionAndCurvatureCalculation) :
    framework.toAdiabaticHolonomyContext
      |>.TheoryModelGroundedAdiabaticHolonomyAt
        framework.toAdiabaticHolonomyInterpretation
        .classicalAdiabaticActionAngleTheory
        .selectedBoundClassicalSystem
        framework.adiabaticHolonomyModel := by
  have groundingSetup := actionSetup
  rcases groundingSetup with
    ⟨classicalSystem, boundMotion, _, _, _, _, _, _, _, _, coordinates⟩
  let model := framework.adiabaticHolonomyModel
  have theoryUse :
      framework.toAdiabaticHolonomyInterpretation
        |>.theoryUsesHolonomyModel
          .classicalAdiabaticActionAngleTheory model :=
    ⟨rfl, rfl, classicalSystem, boundMotion, coordinates⟩
  have worldRepresentation :
      framework.toAdiabaticHolonomyInterpretation
        |>.holonomyModelRepresentsWorld
          model .selectedBoundClassicalSystem :=
    ⟨rfl, rfl, boundMotion, coordinates⟩
  have established :=
    framework.hannay_routes_realize_shared_adiabatic_holonomy
      actionSetup actionResult holonomySetup evolution curvature
  exact
    framework.toAdiabaticHolonomyContext
      |>.established_holonomy_and_grounding_establish_grounded_holonomy
        framework.toAdiabaticHolonomyInterpretation
        established
        (framework
          |>.hannay_holonomy_model_inputs_establish_theory_model_grounding
            actionSetup holonomySetup theoryUse worldRepresentation)

theorem hannay_routes_transfer_every_shared_holonomy_claim
    (framework : AngleHolonomyFramework T)
    (actionSetup : framework.ActionInvarianceSetup)
    (actionResult : framework.ActionInvarianceResult)
    (holonomySetup : framework.AngleHolonomySetup)
    (evolution : framework.AngleEvolutionCalculation)
    (curvature : framework.ConventionAndCurvatureCalculation) :
    ∀ claim,
      ((framework.toAdiabaticHolonomyContext
          |>.toTheoryModelContext
            framework.toAdiabaticHolonomyInterpretation)
          |>.theoryEntails
            (PhysicsLogic.Framework.adiabaticHolonomyTheoryAt
              HannayHolonomyTheory.classicalAdiabaticActionAngleTheory
              framework.adiabaticHolonomyModel)
            claim ()) ∧
        ((framework.toAdiabaticHolonomyContext
          |>.toTheoryModelContext
            framework.toAdiabaticHolonomyInterpretation)
          |>.trueIn
            (PhysicsLogic.Framework.adiabaticHolonomyWorldAt
              HannayHolonomyWorld.selectedBoundClassicalSystem
              framework.adiabaticHolonomyModel)
            claim ()) := by
  have grounded :=
    framework.hannay_routes_establish_theory_model_grounded_adiabatic_holonomy
      actionSetup actionResult holonomySetup evolution curvature
  exact
    framework.toAdiabaticHolonomyContext
      |>.grounded_holonomy_transfers_all_claims_to_theory_and_world
        grounded

def SelectedPrintedQuadraticOscillatorIllustrationAt
    (framework : AngleHolonomyFramework T) : Prop :=
  let readout := framework.quadraticOscillatorIllustrationReadout
  readout.RetainsPrintedEllipticHamiltonianConnectionAndCurvature /\
    readout.geometricAngleValue =
        framework.angleValue framework.oscillatorAngle /\
      readout.selectedCurvatureCoefficientValue =
        framework.curvatureValue framework.oscillatorCurvature

def SelectedPrintedRotatingHoopIllustrationsAt
    (framework : AngleHolonomyFramework T) : Prop :=
  let general := framework.rotatingHoopIllustrationReadout
  let circular := framework.circularHoopIllustrationReadout
  general.RetainsPrintedRotatingMomentumActionAndShapeAngle /\
    ¬general.HasCircularEuclideanGeometry /\
      general.areaValue = framework.hoopAreaValue framework.rotatingHoop /\
        general.perimeterValue =
            framework.hoopPerimeterValue framework.rotatingHoop /\
          general.extraAngleValue = framework.hoopAngleValue framework.hoopAngle /\
            circular.RetainsPrintedRotatingMomentumActionAndShapeAngle /\
              circular.HasCircularEuclideanGeometry /\
                circular.areaValue =
                    framework.hoopAreaValue framework.circularHoop /\
                  circular.perimeterValue =
                      framework.hoopPerimeterValue framework.circularHoop /\
                    circular.extraAngleValue =
                        framework.hoopAngleValue framework.circularHoopAngle /\
                      framework.rotatingHoop ≠ framework.circularHoop

def SelectedPrintedDrivenTopIllustrationAt
    (framework : AngleHolonomyFramework T) : Prop :=
  let readout := framework.drivenTopIllustrationReadout
  readout.RetainsPrintedDrivenTopParallelTransport /\
    readout.dynamicalAngleValue =
        framework.angleValue framework.topDynamicalAngle /\
      readout.extraGeometricAngleValue =
          framework.angleValue framework.topExtraAngle /\
        readout.enclosedSolidAngleValue =
          framework.solidAngleValue framework.topSolidAngle

def QuadraticOscillatorSetup
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.generalizedQuadraticOscillator framework.quadraticOscillator /\
    framework.oscillatorCoefficientsYieldEllipticContours
      framework.quadraticOscillator /\
    framework.oscillatorCoefficientsChangedSlowlyAroundClosedCircuit
      framework.quadraticOscillator framework.coefficientExcursion

def QuadraticOscillatorCalculation
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.AngleHolonomyResult ->
    framework.QuadraticOscillatorSetup ->
      framework.oscillatorConnectionCalculated framework.quadraticOscillator
          framework.angleConnection /\
        framework.oscillatorCurvatureCalculated framework.quadraticOscillator
          framework.oscillatorCurvature /\
        framework.oscillatorCurvatureRadialAndInverseSquare
          framework.oscillatorCurvature /\
        framework.oscillatorHolonomyDependsOnlyOnDirectionalCircuit
          framework.oscillatorAngle framework.coefficientExcursion /\
        framework.fullEllipseRotationAngleEqualsPiTimesAxisRatioPlusReciprocal
            framework.quadraticOscillator framework.oscillatorAngle /\
          framework.SelectedPrintedQuadraticOscillatorIllustrationAt

def QuadraticOscillatorResult
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.oscillatorCurvatureCalculated framework.quadraticOscillator
      framework.oscillatorCurvature /\
    framework.oscillatorCurvatureRadialAndInverseSquare
      framework.oscillatorCurvature /\
    framework.oscillatorHolonomyDependsOnlyOnDirectionalCircuit
      framework.oscillatorAngle framework.coefficientExcursion /\
    framework.fullEllipseRotationAngleEqualsPiTimesAxisRatioPlusReciprocal
        framework.quadraticOscillator framework.oscillatorAngle /\
      framework.SelectedPrintedQuadraticOscillatorIllustrationAt

theorem quadratic_oscillator_calculation_yields_directional_holonomy
    (framework : AngleHolonomyFramework T)
    (holonomy : framework.AngleHolonomyResult)
    (setup : framework.QuadraticOscillatorSetup)
    (calculation : framework.QuadraticOscillatorCalculation) :
    framework.QuadraticOscillatorResult := by
  rcases calculation holonomy setup with
    ⟨_, curvature, radial, directional, fullRotation, source⟩
  exact ⟨curvature, radial, directional, fullRotation, source⟩

theorem oscillator_route_retains_elliptic_hamiltonian_connection_and_curvature
    (framework : AngleHolonomyFramework T)
    (holonomy : framework.AngleHolonomyResult)
    (setup : framework.QuadraticOscillatorSetup)
    (calculation : framework.QuadraticOscillatorCalculation) :
    framework.SelectedPrintedQuadraticOscillatorIllustrationAt :=
  (calculation holonomy setup).2.2.2.2.2

def RotatingHoopSetup
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.frictionlessBeadOnPlanarHoop framework.rotatingHoop /\
    framework.hoopHasSpecifiedAreaAndPerimeter framework.rotatingHoop /\
    framework.hoopTurnedSlowlyThroughOneRevolution framework.rotatingHoop
      framework.hoopExcursion

/--
Journal p. 227, equation (21): a slowly rotated planar hoop with area A and
perimeter L has extra angle -8 pi^2 A / L^2. The area, perimeter, and angle
remain selected paper-local observables rather than an opaque formula label.
-/
noncomputable def rotatingHoopShapeAngleValue
    (framework : AngleHolonomyFramework T) (system : T.System) : Real :=
  -(8 * Real.pi ^ 2 * framework.hoopAreaValue system /
    framework.hoopPerimeterValue system ^ 2)

def hoopExtraAngleEqualsMinusEightPiSquaredAreaOverPerimeterSquared
    (framework : AngleHolonomyFramework T)
    (system : T.System) (angle : T.Angle) : Prop :=
  framework.hoopAngleValue angle =
    framework.rotatingHoopShapeAngleValue system

/--
For a circular hoop, the Euclidean area-perimeter relation is L^2 = 4 pi A.
Positivity keeps the later division by the selected perimeter and area
nondegenerate.
-/
def circularHoopGeometryAt
    (framework : AngleHolonomyFramework T)
    (system : T.System) : Prop :=
  0 < framework.hoopAreaValue system /\
    0 < framework.hoopPerimeterValue system /\
      framework.hoopPerimeterValue system ^ 2 =
        4 * Real.pi * framework.hoopAreaValue system

/--
The circular-hoop check following equation (21): the selected circular
specialization is one negative full turn, not a generic consequence of the
shape formula for an arbitrary hoop.
-/
def circularHoopSpecializationEqualsMinusTwoPi
    (framework : AngleHolonomyFramework T)
    (system : T.System) (angle : T.Angle) : Prop :=
  framework.circularHoopGeometryAt system /\
    framework.hoopAngleValue angle = -(2 * Real.pi)

theorem rotating_hoop_shape_formula_retains_equation_21
    (framework : AngleHolonomyFramework T)
    (system : T.System) (angle : T.Angle)
    (shapeFormula :
      framework.hoopExtraAngleEqualsMinusEightPiSquaredAreaOverPerimeterSquared
        system angle) :
    framework.hoopAngleValue angle =
      -(8 * Real.pi ^ 2 * framework.hoopAreaValue system /
        framework.hoopPerimeterValue system ^ 2) :=
  shapeFormula

theorem circular_hoop_specialization_retains_minus_two_pi
    (framework : AngleHolonomyFramework T)
    (system : T.System) (angle : T.Angle)
    (circular :
      framework.circularHoopSpecializationEqualsMinusTwoPi system angle) :
    framework.circularHoopGeometryAt system /\
      framework.hoopAngleValue angle = -(2 * Real.pi) :=
  circular

theorem rotating_hoop_shape_formula_and_circular_geometry_yield_minus_two_pi
    (framework : AngleHolonomyFramework T)
    (system : T.System) (angle : T.Angle)
    (shapeFormula :
      framework.hoopExtraAngleEqualsMinusEightPiSquaredAreaOverPerimeterSquared
        system angle)
    (circularGeometry : framework.circularHoopGeometryAt system) :
    framework.circularHoopSpecializationEqualsMinusTwoPi system angle := by
  rcases circularGeometry with
    ⟨areaPositive, _perimeterPositive, perimeterSquare⟩
  refine ⟨⟨areaPositive, _perimeterPositive, perimeterSquare⟩, ?_⟩
  rw [shapeFormula]
  unfold rotatingHoopShapeAngleValue
  rw [perimeterSquare]
  field_simp [Real.pi_ne_zero, ne_of_gt areaPositive]
  norm_num

def RotatingHoopCalculation
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.AngleHolonomyResult ->
    framework.RotatingHoopSetup ->
      framework.rotatingFrameCanonicalMomentumCalculated
          framework.rotatingHoop /\
        framework.hoopActionIntegralCalculated framework.rotatingHoop
          framework.conservedAction /\
        framework.slowRotationMakesSpatialAndTemporalAverageSpeedsAgree
          framework.rotatingHoop /\
        framework.hoopExtraAngleEqualsMinusEightPiSquaredAreaOverPerimeterSquared
          framework.rotatingHoop
          framework.hoopAngle /\
        framework.hoopExtraAngleEqualsMinusEightPiSquaredAreaOverPerimeterSquared
          framework.circularHoop
          framework.circularHoopAngle /\
        framework.circularHoopGeometryAt framework.circularHoop /\
        framework.circularHoopMeansOneFewerRelativeTurn framework.circularHoop /\
        framework.SelectedPrintedRotatingHoopIllustrationsAt

def RotatingHoopResult
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.hoopExtraAngleEqualsMinusEightPiSquaredAreaOverPerimeterSquared
      framework.rotatingHoop
      framework.hoopAngle /\
    framework.circularHoopSpecializationEqualsMinusTwoPi
      framework.circularHoop
      framework.circularHoopAngle /\
    framework.circularHoopMeansOneFewerRelativeTurn framework.circularHoop /\
    framework.SelectedPrintedRotatingHoopIllustrationsAt

theorem rotating_hoop_action_calculation_yields_shape_dependent_angle
    (framework : AngleHolonomyFramework T)
    (holonomy : framework.AngleHolonomyResult)
    (setup : framework.RotatingHoopSetup)
    (calculation : framework.RotatingHoopCalculation) :
    framework.RotatingHoopResult := by
  rcases calculation holonomy setup with
    ⟨_, _, _, shapeFormula, circularShapeFormula, circularGeometry,
      relativeTurn, source⟩
  have circularValue :=
    framework.rotating_hoop_shape_formula_and_circular_geometry_yield_minus_two_pi
      framework.circularHoop framework.circularHoopAngle
        circularShapeFormula circularGeometry
  exact ⟨shapeFormula, circularValue, relativeTurn, source⟩

theorem rotating_hoop_route_retains_distinct_noncircular_and_circular_systems
    (framework : AngleHolonomyFramework T)
    (holonomy : framework.AngleHolonomyResult)
    (setup : framework.RotatingHoopSetup)
    (calculation : framework.RotatingHoopCalculation) :
    framework.SelectedPrintedRotatingHoopIllustrationsAt :=
  (calculation holonomy setup).2.2.2.2.2.2.2

def DrivenTopSetup
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.symmetricTopWithDrivenAxis framework.drivenTop /\
    framework.topAxisFollowsClosedSolidAngleCircuit framework.drivenTop
      framework.topAxisExcursion framework.topSolidAngle /\
    framework.gravityIrrelevantBecauseAxisDriven framework.drivenTop

def DrivenTopCalculation
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.AngleHolonomyResult ->
    framework.DrivenTopSetup ->
      framework.axialAngularVelocityExactlyInvariant framework.drivenTop /\
        framework.topDynamicalAngleIsRateTimesDuration framework.drivenTop
          framework.topDynamicalAngle /\
        framework.parallelTransportHolonomyApplies framework.drivenTop
          framework.topAxisExcursion /\
        framework.topExtraAngleEqualsSolidAngle framework.drivenTop
          framework.topExtraAngle framework.topSolidAngle /\
        framework.topCurvatureIsUnitSphereCurvature framework.drivenTop /\
        framework.SelectedPrintedDrivenTopIllustrationAt

def DrivenTopResult
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.axialAngularVelocityExactlyInvariant framework.drivenTop /\
    framework.topDynamicalAngleIsRateTimesDuration framework.drivenTop
      framework.topDynamicalAngle /\
    framework.topExtraAngleEqualsSolidAngle framework.drivenTop
      framework.topExtraAngle framework.topSolidAngle /\
    framework.topCurvatureIsUnitSphereCurvature framework.drivenTop /\
    framework.SelectedPrintedDrivenTopIllustrationAt

theorem driven_top_parallel_transport_yields_solid_angle_holonomy
    (framework : AngleHolonomyFramework T)
    (holonomy : framework.AngleHolonomyResult)
    (setup : framework.DrivenTopSetup)
    (calculation : framework.DrivenTopCalculation) :
    framework.DrivenTopResult := by
  rcases calculation holonomy setup with
    ⟨exactInvariant, dynamical, _, solidAngle, sphereCurvature, source⟩
  exact ⟨exactInvariant, dynamical, solidAngle, sphereCurvature, source⟩

theorem driven_top_route_retains_independent_spin_and_solid_angle_rotations
    (framework : AngleHolonomyFramework T)
    (holonomy : framework.AngleHolonomyResult)
    (setup : framework.DrivenTopSetup)
    (calculation : framework.DrivenTopCalculation) :
    framework.SelectedPrintedDrivenTopIllustrationAt :=
  (calculation holonomy setup).2.2.2.2.2

def IntegrableGeneralizationSetup
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.integrableHamiltonianSystem
      framework.integrableManyFreedomSystem /\
    framework.hasFiniteManyFreedoms framework.integrableManyFreedomSystem /\
    framework.admitsActionAngleVariables framework.integrableManyFreedomSystem
      framework.manyFreedomActions framework.manyFreedomAngles /\
    framework.excursionIsSlow framework.manyFreedomExcursion /\
    framework.excursionIsClosed framework.manyFreedomExcursion

def IntegrableGeneralizationCalculation
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.AngleHolonomyResult ->
    framework.IntegrableGeneralizationSetup ->
      framework.allActionsAdiabaticInvariants
          framework.integrableManyFreedomSystem framework.manyFreedomActions
          framework.manyFreedomExcursion /\
        framework.everyAngleGetsExtraClosedCycleChange
          framework.integrableManyFreedomSystem framework.manyFreedomAngles
          framework.manyFreedomExcursion /\
        framework.manyFreedomCurvatureFormulaDerived
          framework.integrableManyFreedomSystem framework.manyFreedomCurvature

def IntegrableGeneralizationResult
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.allActionsAdiabaticInvariants
      framework.integrableManyFreedomSystem framework.manyFreedomActions
      framework.manyFreedomExcursion /\
    framework.everyAngleGetsExtraClosedCycleChange
      framework.integrableManyFreedomSystem framework.manyFreedomAngles
      framework.manyFreedomExcursion /\
    framework.manyFreedomCurvatureFormulaDerived
      framework.integrableManyFreedomSystem framework.manyFreedomCurvature

theorem integrability_extends_action_and_angle_holonomy_to_many_freedoms
    (framework : AngleHolonomyFramework T)
    (holonomy : framework.AngleHolonomyResult)
    (setup : framework.IntegrableGeneralizationSetup)
    (calculation : framework.IntegrableGeneralizationCalculation) :
    framework.IntegrableGeneralizationResult :=
  calculation holonomy setup

def ScopeAssessment
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.hasGenericMixedChaosAndTori framework.mixedChaoticTorusSystem /\
    framework.noKnownAdiabaticInvariantsForMixedSystem
      framework.mixedChaoticTorusSystem /\
    Not (framework.angleHolonomyGeneralizationAvailable
      framework.mixedChaoticTorusSystem) /\
    Not (framework.semiclassicalLimitQuestionAnsweredInThisPaper
      framework.classicalSystem) /\
    framework.hannayAngleEqualsMinusHbarActionDerivativeOfBerryPhaseSuggested
      framework.extraAngle framework.berryPhase framework.conservedAction /\
    framework.externalSemiclassicalAnalysisReportedToConfirmDerivativeRelation
      framework.extraAngle framework.berryPhase framework.conservedAction /\
    framework.wkbEquationRecastAsAuxiliaryClassicalMotion
      framework.wkbAuxiliarySystem /\
    framework.slowlyVaryingPotentialAllowsQuadraticAnalysis
      framework.wkbAuxiliarySystem /\
    framework.spatialWkbPhaseHolonomyConnectionReported
      framework.wkbAuxiliarySystem

def ScopedPaperConclusion
    (framework : AngleHolonomyFramework T) : Prop :=
  framework.ActionInvarianceResult /\
    framework.AngleHolonomyResult /\
    framework.QuadraticOscillatorResult /\
    framework.RotatingHoopResult /\
    framework.DrivenTopResult /\
    framework.IntegrableGeneralizationResult /\
    framework.ScopeAssessment

theorem paper_routes_and_scope_yield_scoped_angle_holonomy_conclusion
    (framework : AngleHolonomyFramework T)
    (action : framework.ActionInvarianceResult)
    (holonomy : framework.AngleHolonomyResult)
    (oscillator : framework.QuadraticOscillatorResult)
    (hoop : framework.RotatingHoopResult)
    (top : framework.DrivenTopResult)
    (manyFreedom : framework.IntegrableGeneralizationResult)
    (scope : framework.ScopeAssessment) :
    framework.ScopedPaperConclusion :=
  ⟨action, holonomy, oscillator, hoop, top, manyFreedom, scope⟩

namespace Countermodels

/--
A positive-duration, positive-area action-angle setup can retain the action
normalization and the dynamical-plus-geometric angle split while still
failing the coordinate-independent local curl relation in equation (8).
-/
noncomputable def wrongCurlHannayAngleFormulaReadout :
    HannayAngleFormulaReadout where
  durationValue := 1
  selectedContourAreaValue := 2 * Real.pi
  selectedActionValue := 1
  exactActionTrajectoryValueAt := fun _ => 0
  exactAngleTrajectoryValueAt := fun _ => 0
  adiabaticActionTrajectoryValueAt := fun _ => 0
  adiabaticAngleTrajectoryValueAt := fun _ => 0
  actionRateValueAt := fun _ => 0
  angleRateValueAt := fun _ => 0
  adiabaticActionRateValueAt := fun _ => 0
  adiabaticAngleRateValueAt := fun _ => 0
  hamiltonianAngleDerivativeValueAt := fun _ => 0
  hamiltonianActionDerivativeAlongTrajectoryValueAt := fun _ => 0
  hamiltonianActionDerivativeAtFixedActionValueAt := fun _ => 0
  traversalFrequencyValueAt := fun _ => 0
  angularFrequencyValueAt := fun _ => 0
  parameterVelocityDotActionCoordinateDerivativeValueAt := fun _ => 0
  parameterVelocityDotAngleCoordinateDerivativeValueAt := fun _ => 0
  averagedActionCoordinateParameterRateValueAt := fun _ => 0
  averagedAngleCoordinateParameterRateValueAt := fun _ => 0
  actionCoordinateParameterRateOnContourValueAt := fun _ _ => 0
  angleCoordinateParameterRateOnContourValueAt := fun _ _ => 0
  selectedContourObservableValueAt := fun _ => 0
  selectedContourAverageValue := 0
  phasePlaneDeltaAverageValue := 0
  dynamicalAngleChangeValue := 0
  extraAngleChangeValue := 0
  totalAngleChangeValue := 0
  connectionPullbackValueAt := fun _ => 0
  selectedParameterXValue := 0
  selectedParameterYValue := 0
  averagedConnectionXValueAt := fun _ _ => 0
  averagedConnectionYValueAt := fun _ _ => 0
  partialXConnectionYValue := 0
  partialYConnectionXValue := 0
  curvatureTwoFormValue := 1
  actionDifferentialWedgeValueAt := fun _ _ _ => 0
  firstActionDerivativeOfDoubleAngleIntegralValueAt := fun _ => 0
  secondActionDerivativeOfDoubleAngleIntegralValue := 0

def namedAngleHolonomyOutputWithoutEquations
    (readout : HannayAngleFormulaReadout) : Prop :=
  0 < readout.durationValue /\
    0 < readout.selectedContourAreaValue /\
      readout.selectedActionValue =
        (2 * Real.pi)⁻¹ * readout.selectedContourAreaValue /\
        readout.totalAngleChangeValue =
          readout.dynamicalAngleChangeValue + readout.extraAngleChangeValue

theorem
    named_angle_holonomy_output_does_not_supply_equations_one_through_nine :
    namedAngleHolonomyOutputWithoutEquations
        wrongCurlHannayAngleFormulaReadout /\
      Not (wrongCurlHannayAngleFormulaReadout
        |>.OriginalEquationsOneThroughNineFormulaPackageAt) := by
  constructor
  · refine ⟨by norm_num [wrongCurlHannayAngleFormulaReadout], ?_, ?_, ?_⟩
    · exact mul_pos (by norm_num) Real.pi_pos
    · change (1 : Real) = (2 * Real.pi)⁻¹ * (2 * Real.pi)
      field_simp [Real.pi_ne_zero]
    · norm_num [wrongCurlHannayAngleFormulaReadout]
  intro formulas
  have curl := formulas.2.1.2.2
  norm_num [wrongCurlHannayAngleFormulaReadout] at curl

/--
The generic equation-(21) shape formula does not by itself identify the
circular-hoop value. Positive area and perimeter can satisfy the generic
formula at an angle other than -2 pi; the circular geometry remains a
separate source specialization.
-/
theorem generic_hoop_shape_formula_does_not_supply_circular_specialization :
    ∃ area perimeter angle : Real,
      0 < area ∧
        0 < perimeter ∧
          angle = -(8 * Real.pi ^ 2 * area / perimeter ^ 2) ∧
            angle ≠ -(2 * Real.pi) := by
  refine
    ⟨(8 * Real.pi)⁻¹, 1, -Real.pi, ?_, by norm_num, ?_, ?_⟩
  · exact inv_pos.2 (mul_pos (by norm_num) Real.pi_pos)
  · field_simp [Real.pi_ne_zero]
  · intro circular
    linarith [Real.pi_pos]

/-- Parameter endpoints, oriented area, connection gauge shift, and
representative-independent curvature are separate physical data. -/
structure ReducedParameterCircuitReadout where
  parameterDimensionValue : Nat
  excursionDurationValue : Real
  initialParameterXValue : Real
  initialParameterYValue : Real
  finalParameterXValue : Real
  finalParameterYValue : Real
  signedEnclosedAreaValue : Real
  geometricAngleValue : Real
  transformedGeometricAngleValue : Real
  curvatureValue : Real
  transformedCurvatureValue : Real

def HasSlowParameterExcursion
    (readout : ReducedParameterCircuitReadout) : Prop :=
  0 < readout.excursionDurationValue

def HasClosedTwoParameterCircuit
    (readout : ReducedParameterCircuitReadout) : Prop :=
  2 ≤ readout.parameterDimensionValue /\
    readout.finalParameterXValue = readout.initialParameterXValue /\
      readout.finalParameterYValue = readout.initialParameterYValue

def HasNontrivialEnclosedParameterArea
    (readout : ReducedParameterCircuitReadout) : Prop :=
  readout.signedEnclosedAreaValue ≠ 0

def HasConventionIndependentGeometricAngle
    (readout : ReducedParameterCircuitReadout) : Prop :=
  readout.transformedGeometricAngleValue = readout.geometricAngleValue

def HasConventionIndependentCurvature
    (readout : ReducedParameterCircuitReadout) : Prop :=
  readout.transformedCurvatureValue = readout.curvatureValue

def HasNonzeroCircuitHolonomy
    (readout : ReducedParameterCircuitReadout) : Prop :=
  readout.geometricAngleValue ≠ 0

noncomputable def openConventionDependentExcursion :
    ReducedParameterCircuitReadout where
  parameterDimensionValue := 2
  excursionDurationValue := 1
  initialParameterXValue := 0
  initialParameterYValue := 0
  finalParameterXValue := 1
  finalParameterYValue := 0
  signedEnclosedAreaValue := 0
  geometricAngleValue := 1
  transformedGeometricAngleValue := 3
  curvatureValue := 4 * Real.pi ^ 2
  transformedCurvatureValue := 4 * Real.pi ^ 2

noncomputable def retracedOneParameterCircuit :
    ReducedParameterCircuitReadout where
  parameterDimensionValue := 1
  excursionDurationValue := 2
  initialParameterXValue := 0
  initialParameterYValue := 0
  finalParameterXValue := 0
  finalParameterYValue := 0
  signedEnclosedAreaValue := 0
  geometricAngleValue := 0
  transformedGeometricAngleValue := 0
  curvatureValue := 0
  transformedCurvatureValue := 0

noncomputable def closedFlatParameterCircuit :
    ReducedParameterCircuitReadout where
  parameterDimensionValue := 2
  excursionDurationValue := 1
  initialParameterXValue := 0
  initialParameterYValue := 0
  finalParameterXValue := 0
  finalParameterYValue := 0
  signedEnclosedAreaValue := 1
  geometricAngleValue := 0
  transformedGeometricAngleValue := 0
  curvatureValue := 0
  transformedCurvatureValue := 0

theorem a_slow_open_excursion_does_not_restore_comparable_angle_coordinates :
    HasSlowParameterExcursion openConventionDependentExcursion /\
      ¬HasClosedTwoParameterCircuit openConventionDependentExcursion := by
  norm_num [HasSlowParameterExcursion, HasClosedTwoParameterCircuit,
    openConventionDependentExcursion]

theorem invariant_curvature_does_not_make_open_path_angles_convention_independent :
    HasConventionIndependentCurvature openConventionDependentExcursion /\
      ¬HasConventionIndependentGeometricAngle
        openConventionDependentExcursion := by
  norm_num [HasConventionIndependentCurvature,
    HasConventionIndependentGeometricAngle,
    openConventionDependentExcursion]

theorem a_retraced_one_parameter_excursion_has_no_geometric_holonomy :
    HasSlowParameterExcursion retracedOneParameterCircuit /\
      ¬HasNontrivialEnclosedParameterArea retracedOneParameterCircuit /\
        ¬HasNonzeroCircuitHolonomy retracedOneParameterCircuit := by
  norm_num [HasSlowParameterExcursion, HasNontrivialEnclosedParameterArea,
    HasNonzeroCircuitHolonomy, retracedOneParameterCircuit]

theorem an_enclosed_parameter_area_does_not_supply_nonzero_curvature_holonomy :
    HasNontrivialEnclosedParameterArea closedFlatParameterCircuit /\
      ¬HasNonzeroCircuitHolonomy closedFlatParameterCircuit := by
  norm_num [HasNontrivialEnclosedParameterArea, HasNonzeroCircuitHolonomy,
    closedFlatParameterCircuit]

noncomputable def wrongExactActionRate : HannayAngleFormulaReadout :=
  { HannayAngleFormulaReadout.physicalNonzeroAngleHolonomyReadout with
    actionRateValueAt := fun _ => 1 }

theorem normalized_phase_plane_area_does_not_supply_the_exact_action_rate :
    wrongExactActionRate.ActionNormalizationAt /\
      ¬wrongExactActionRate.EquationTwoExactActionRateAt := by
  constructor
  · simpa [wrongExactActionRate] using
      HannayAngleFormulaReadout.original_nonzero_holonomy_realizes_printed_equations_one_through_nine.1.1.2.1
  · intro exactRate
    have atZero := exactRate 0 (by
      norm_num [HannayAngleFormulaReadout.OnExcursionAt,
        wrongExactActionRate,
        HannayAngleFormulaReadout.physicalNonzeroAngleHolonomyReadout])
    have rateEquation := atZero.2.1
    norm_num [wrongExactActionRate,
      HannayAngleFormulaReadout.physicalNonzeroAngleHolonomyReadout]
      at rateEquation

def HasOnlyDynamicalAngle
    (readout : HannayAngleFormulaReadout) : Prop :=
  readout.totalAngleChangeValue = readout.dynamicalAngleChangeValue

theorem the_printed_dynamical_angle_does_not_exhaust_closed_cycle_rotation :
    (HannayAngleFormulaReadout.physicalNonzeroAngleHolonomyReadout
      |>.DynamicalAndExtraAngleSplitAt) /\
      ¬HasOnlyDynamicalAngle
        HannayAngleFormulaReadout.physicalNonzeroAngleHolonomyReadout := by
  constructor
  · exact
      HannayAngleFormulaReadout.original_nonzero_holonomy_realizes_printed_equations_one_through_nine.1.1.2.2.2.2.2.2.2.2.2.2
  · norm_num [HasOnlyDynamicalAngle,
      HannayAngleFormulaReadout.physicalNonzeroAngleHolonomyReadout]

def HasPositiveQuadraticDiagonalCoefficients
    (readout : QuadraticOscillatorIllustrationReadout) : Prop :=
  0 < readout.positionCoefficientValue /\
    0 < readout.momentumCoefficientValue

def HasEllipticQuadraticContours
    (readout : QuadraticOscillatorIllustrationReadout) : Prop :=
  readout.ellipticDeterminantValue =
      readout.positionCoefficientValue * readout.momentumCoefficientValue -
        readout.crossCoefficientValue ^ 2 /\
    0 < readout.ellipticDeterminantValue

def HasPrintedEllipseConnection
    (readout : QuadraticOscillatorIllustrationReadout) : Prop :=
  readout.orientationConnectionCoefficientValue =
    -(1 / 2 : Real) *
      (readout.ellipseAxisRatioValue + 1 / readout.ellipseAxisRatioValue)

def HasPrintedRadialOscillatorCurvature
    (readout : QuadraticOscillatorIllustrationReadout) : Prop :=
  readout.selectedCurvatureCoefficientValue *
      (4 * Real.sqrt readout.ellipticDeterminantValue ^ 3) = -1

noncomputable def hyperbolicQuadraticOscillator :
    QuadraticOscillatorIllustrationReadout :=
  { QuadraticOscillatorIllustrationReadout.physicalRotatingEllipticOscillator with
    crossCoefficientValue := 3
    ellipticDeterminantValue := -5 }

noncomputable def ellipticOscillatorWithWrongConnection :
    QuadraticOscillatorIllustrationReadout :=
  { QuadraticOscillatorIllustrationReadout.physicalRotatingEllipticOscillator with
    orientationConnectionCoefficientValue := 0 }

noncomputable def ellipticOscillatorWithWrongCurvature :
    QuadraticOscillatorIllustrationReadout :=
  { QuadraticOscillatorIllustrationReadout.physicalRotatingEllipticOscillator with
    selectedCurvatureCoefficientValue := 0 }

theorem positive_quadratic_diagonal_terms_do_not_exclude_hyperbolic_contours :
    HasPositiveQuadraticDiagonalCoefficients hyperbolicQuadraticOscillator /\
      ¬HasEllipticQuadraticContours hyperbolicQuadraticOscillator := by
  norm_num [HasPositiveQuadraticDiagonalCoefficients,
    HasEllipticQuadraticContours, hyperbolicQuadraticOscillator,
    QuadraticOscillatorIllustrationReadout.physicalRotatingEllipticOscillator]

theorem elliptic_contours_do_not_supply_the_axis_ratio_connection :
    HasEllipticQuadraticContours ellipticOscillatorWithWrongConnection /\
      ¬HasPrintedEllipseConnection ellipticOscillatorWithWrongConnection := by
  norm_num [HasEllipticQuadraticContours, HasPrintedEllipseConnection,
    ellipticOscillatorWithWrongConnection,
    QuadraticOscillatorIllustrationReadout.physicalRotatingEllipticOscillator]

theorem the_elliptic_connection_does_not_supply_radial_inverse_square_curvature :
    HasPrintedEllipseConnection ellipticOscillatorWithWrongCurvature /\
      ¬HasPrintedRadialOscillatorCurvature
        ellipticOscillatorWithWrongCurvature := by
  norm_num [HasPrintedEllipseConnection, HasPrintedRadialOscillatorCurvature,
    ellipticOscillatorWithWrongCurvature,
    QuadraticOscillatorIllustrationReadout.physicalRotatingEllipticOscillator]

def HasOneFullHoopRotation
    (readout : RotatingHoopIllustrationReadout) : Prop :=
  readout.angularRotationRateValue * readout.rotationDurationValue =
    2 * Real.pi

def HasPrintedHoopCanonicalMomentum
    (readout : RotatingHoopIllustrationReadout) : Prop :=
  readout.rotatingFrameCanonicalMomentumValue =
    readout.beadTangentialSpeedValue +
      readout.angularRotationRateValue * readout.selectedRadiusLeverArmValue

def HasPrintedHoopActionIntegral
    (readout : RotatingHoopIllustrationReadout) : Prop :=
  readout.conservedActionValue * (2 * Real.pi) =
    readout.beadCirculationValue +
      2 * readout.angularRotationRateValue * readout.areaValue

def HasPrintedHoopShapeAngle
    (readout : RotatingHoopIllustrationReadout) : Prop :=
  readout.extraAngleValue =
    -(8 * Real.pi ^ 2 * readout.areaValue / readout.perimeterValue ^ 2)

def HasCircularOneTurnAngle
    (readout : RotatingHoopIllustrationReadout) : Prop :=
  readout.extraAngleValue = -(2 * Real.pi)

noncomputable def wrongHoopCanonicalMomentum :
    RotatingHoopIllustrationReadout :=
  { RotatingHoopIllustrationReadout.physicalNoncircularRotatingHoop with
    rotatingFrameCanonicalMomentumValue := 4 }

noncomputable def wrongHoopActionIntegral :
    RotatingHoopIllustrationReadout :=
  { RotatingHoopIllustrationReadout.physicalNoncircularRotatingHoop with
    conservedActionValue := 0 }

noncomputable def circularHoopWithoutCorrectRotationAngle :
    RotatingHoopIllustrationReadout :=
  { RotatingHoopIllustrationReadout.physicalCircularRotatingHoop with
    extraAngleValue := -Real.pi }

theorem one_complete_rotation_of_a_noncircular_hoop_is_not_one_negative_turn :
    HasOneFullHoopRotation
        RotatingHoopIllustrationReadout.physicalNoncircularRotatingHoop /\
      ¬HasCircularOneTurnAngle
        RotatingHoopIllustrationReadout.physicalNoncircularRotatingHoop := by
  constructor
  · norm_num [HasOneFullHoopRotation,
      RotatingHoopIllustrationReadout.physicalNoncircularRotatingHoop]
  · intro oneTurn
    change -(Real.pi ^ 2 / 2) = -(2 * Real.pi) at oneTurn
    have piPositive : 0 < Real.pi := Real.pi_pos
    have piUpperBound : Real.pi < 4 := Real.pi_lt_four
    nlinarith

theorem the_general_hoop_shape_angle_does_not_supply_rotating_frame_momentum :
    HasPrintedHoopShapeAngle wrongHoopCanonicalMomentum /\
      ¬HasPrintedHoopCanonicalMomentum wrongHoopCanonicalMomentum := by
  constructor
  · simpa [wrongHoopCanonicalMomentum] using
      RotatingHoopIllustrationReadout.original_noncircular_hoop_realizes_momentum_action_and_general_shape_angle.1.2.2.2.2.2.2.2.2.2
  · norm_num [HasPrintedHoopCanonicalMomentum,
      wrongHoopCanonicalMomentum,
      RotatingHoopIllustrationReadout.physicalNoncircularRotatingHoop]

theorem rotating_frame_momentum_does_not_supply_the_hoop_action_integral :
    HasPrintedHoopCanonicalMomentum wrongHoopActionIntegral /\
      ¬HasPrintedHoopActionIntegral wrongHoopActionIntegral := by
  constructor
  · norm_num [HasPrintedHoopCanonicalMomentum, wrongHoopActionIntegral,
      RotatingHoopIllustrationReadout.physicalNoncircularRotatingHoop]
  · norm_num [HasPrintedHoopActionIntegral, wrongHoopActionIntegral,
      RotatingHoopIllustrationReadout.physicalNoncircularRotatingHoop]

theorem circular_hoop_geometry_does_not_supply_the_signed_rotation_angle :
    circularHoopWithoutCorrectRotationAngle.HasCircularEuclideanGeometry /\
      ¬HasCircularOneTurnAngle circularHoopWithoutCorrectRotationAngle := by
  constructor
  · simpa [circularHoopWithoutCorrectRotationAngle] using
      RotatingHoopIllustrationReadout.original_circular_hoop_realizes_one_negative_full_relative_turn.2.1
  · intro angle
    change -Real.pi = -(2 * Real.pi) at angle
    linarith [Real.pi_pos]

theorem the_general_hoop_source_witness_is_genuinely_noncircular :
    (RotatingHoopIllustrationReadout.physicalNoncircularRotatingHoop
      |>.RetainsPrintedRotatingMomentumActionAndShapeAngle) /\
      ¬RotatingHoopIllustrationReadout.HasCircularEuclideanGeometry
        RotatingHoopIllustrationReadout.physicalNoncircularRotatingHoop :=
  RotatingHoopIllustrationReadout.original_noncircular_hoop_realizes_momentum_action_and_general_shape_angle

def HasPositiveAxialTopSpin
    (readout : DrivenTopIllustrationReadout) : Prop :=
  0 < readout.axialAngularVelocityValue

def HasPrintedSolidAngleTopRotation
    (readout : DrivenTopIllustrationReadout) : Prop :=
  readout.extraGeometricAngleValue = readout.enclosedSolidAngleValue

def HasOnlyDynamicalTopRotation
    (readout : DrivenTopIllustrationReadout) : Prop :=
  readout.totalAngleValue = readout.dynamicalAngleValue

def HasNoTopGravityContribution
    (readout : DrivenTopIllustrationReadout) : Prop :=
  readout.gravityContributionValue = 0

def HasUnitSphereTopCurvature
    (readout : DrivenTopIllustrationReadout) : Prop :=
  readout.unitSphereGaussianCurvatureValue = 1

noncomputable def spinningTopWithoutCorrectSolidAngle :
    DrivenTopIllustrationReadout :=
  { DrivenTopIllustrationReadout.physicalSpinningDrivenTop with
    extraGeometricAngleValue := 1 }

noncomputable def gravityFreeTopWithoutUnitCurvature :
    DrivenTopIllustrationReadout :=
  { DrivenTopIllustrationReadout.physicalSpinningDrivenTop with
    unitSphereGaussianCurvatureValue := 2 }

theorem axial_spin_does_not_supply_parallel_transport_solid_angle :
    HasPositiveAxialTopSpin spinningTopWithoutCorrectSolidAngle /\
      ¬HasPrintedSolidAngleTopRotation spinningTopWithoutCorrectSolidAngle := by
  norm_num [HasPositiveAxialTopSpin, HasPrintedSolidAngleTopRotation,
    spinningTopWithoutCorrectSolidAngle,
    DrivenTopIllustrationReadout.physicalSpinningDrivenTop]

theorem zero_axial_spin_does_not_remove_geometric_top_rotation :
    HasPrintedSolidAngleTopRotation
        DrivenTopIllustrationReadout.physicalNonspinningDrivenTop /\
      ¬HasPositiveAxialTopSpin
        DrivenTopIllustrationReadout.physicalNonspinningDrivenTop := by
  norm_num [HasPrintedSolidAngleTopRotation, HasPositiveAxialTopSpin,
    DrivenTopIllustrationReadout.physicalNonspinningDrivenTop]

theorem a_spinning_driven_top_has_more_than_its_dynamical_rotation :
    (DrivenTopIllustrationReadout.physicalSpinningDrivenTop
      |>.RetainsPrintedDrivenTopParallelTransport) /\
      ¬HasOnlyDynamicalTopRotation
        DrivenTopIllustrationReadout.physicalSpinningDrivenTop := by
  refine ⟨DrivenTopIllustrationReadout.original_driven_top_retains_distinct_dynamical_and_solid_angle_rotations,
    ?_⟩
  norm_num [HasOnlyDynamicalTopRotation,
    DrivenTopIllustrationReadout.physicalSpinningDrivenTop]

theorem absence_of_gravity_does_not_supply_unit_sphere_parallel_transport :
    HasNoTopGravityContribution gravityFreeTopWithoutUnitCurvature /\
      ¬HasUnitSphereTopCurvature gravityFreeTopWithoutUnitCurvature := by
  norm_num [HasNoTopGravityContribution, HasUnitSphereTopCurvature,
    gravityFreeTopWithoutUnitCurvature,
    DrivenTopIllustrationReadout.physicalSpinningDrivenTop]

end Countermodels

end AngleHolonomyFramework

end PhysicsLogic.Papers.Hannay1985
