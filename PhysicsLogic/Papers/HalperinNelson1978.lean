import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Framework.DefectUnbindingTransition
import PhysicsLogic.Framework.NeutralDefectConfiguration
import PhysicsLogic.Framework.LogarithmicDefectThermodynamics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Halperin and Nelson's 1978 Two-Dimensional Melting Paper

This module parses the paper's dislocation-mediated melting argument for a
triangular two-dimensional solid. The selected quadratic-fugacity recursion
relations and exact critical elastic relation are retained as value-level
propositions. The approximate correlation-length exponent, substrate
analysis, and orientational calculation remain explicit proposition-valued
inputs. Lean checks the deductions from those inputs while preserving the
paper's distinction between calculated results, physical interpretations,
author expectations, and unexcluded alternative mechanisms.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HalperinNelson1978

open PhysicsLogic.Paradigm

universe u

structure MeltingTypes where
  Description : Type u
  Phase : Type u
  Regime : Type u
  Defect : Type u
  Substrate : Type u
  Correlation : Type u
  Coupling : Type u
  Value : Type u

inductive HalperinNelsonMeltingTheory where
  | dislocationMediatedMeltingTheory

inductive HalperinNelsonMeltingWorld where
  | selectedTriangularTwoDimensionalSolid

/-- Halperin-Nelson's paper-local source of dislocation unbinding. -/
inductive HalperinNelsonDefectUnbindingDerivation where
  | smoothElasticDislocationDecompositionAndQuadraticFugacityRecursion
deriving DecidableEq, Repr

/--
Selected real-valued content of Halperin and Nelson's recursion equations and
universal elastic relation. The modified Bessel functions and the solid-side
limit are explicit imported mathematics rather than hidden in a named physics
predicate. Equation (6) is not represented here as an exact equality because
the paper prints the exponent as `0.44817...`.
-/
structure HalperinNelsonFormulaReadout where
  reducedShear : Real
  reducedShearPlusLambda : Real
  elasticCoupling : Real
  fugacity : Real
  reducedShearInverseScaleDerivative : Real
  reducedShearPlusLambdaInverseScaleDerivative : Real
  fugacityScaleDerivative : Real
  modifiedBesselI0 : Real -> Real
  modifiedBesselI1 : Real -> Real
  criticalCoupling : Real
  renormalizedShear : Real -> Real
  renormalizedLambda : Real -> Real
  latticeSpacingAtTransition : Real
  boltzmannConstant : Real
  meltingTemperature : Real

namespace HalperinNelsonFormulaReadout

def RecursionFormulaDomainAt
    (readout : HalperinNelsonFormulaReadout) : Prop :=
  0 < readout.reducedShear /\
    0 < readout.reducedShearPlusLambda /\
      0 < readout.elasticCoupling /\
        0 <= readout.fugacity

def CriticalFormulaDomainAt
    (readout : HalperinNelsonFormulaReadout) : Prop :=
  0 < readout.latticeSpacingAtTransition /\
    0 < readout.boltzmannConstant /\
      0 < readout.meltingTemperature

/--
Journal p. 122, equation (3):
`d mu_bar^{-1}/dl = 3 pi y^2 exp(-K/(8 pi)) I_0(K/(8 pi))`.
-/
def EquationThreeReducedShearFlowAt
    (readout : HalperinNelsonFormulaReadout) : Prop :=
  readout.RecursionFormulaDomainAt /\
    readout.reducedShearInverseScaleDerivative =
      3 * Real.pi * readout.fugacity ^ 2 *
        Real.exp (-(readout.elasticCoupling / (8 * Real.pi))) *
          readout.modifiedBesselI0
            (readout.elasticCoupling / (8 * Real.pi))

/--
Journal p. 122, equation (4):
`d [mu_bar + lambda_bar]^{-1}/dl =
  3 pi y^2 exp(-K/(8 pi)) [I_0(K/(8 pi)) + I_1(K/(8 pi))]`.
-/
def EquationFourReducedBulkFlowAt
    (readout : HalperinNelsonFormulaReadout) : Prop :=
  readout.RecursionFormulaDomainAt /\
    readout.reducedShearPlusLambdaInverseScaleDerivative =
      3 * Real.pi * readout.fugacity ^ 2 *
        Real.exp (-(readout.elasticCoupling / (8 * Real.pi))) *
          (readout.modifiedBesselI0
              (readout.elasticCoupling / (8 * Real.pi)) +
            readout.modifiedBesselI1
              (readout.elasticCoupling / (8 * Real.pi)))

/--
Journal p. 122, equation (5):
`dy/dl = (2 - K/(8 pi)) y +
  2 pi y^2 exp(-K/(16 pi)) I_0(K/(16 pi))`.
-/
def EquationFiveFugacityFlowAt
    (readout : HalperinNelsonFormulaReadout) : Prop :=
  readout.RecursionFormulaDomainAt /\
    readout.fugacityScaleDerivative =
      (2 - readout.elasticCoupling / (8 * Real.pi)) *
          readout.fugacity +
        2 * Real.pi * readout.fugacity ^ 2 *
          Real.exp (-(readout.elasticCoupling / (16 * Real.pi))) *
            readout.modifiedBesselI0
              (readout.elasticCoupling / (16 * Real.pi))

/--
Journal p. 122, immediately after equation (5):
`K^{-1} = (1/4) {mu_bar^{-1} +
  [mu_bar + lambda_bar]^{-1}}`.
-/
def ElasticCouplingDefinitionAt
    (readout : HalperinNelsonFormulaReadout) : Prop :=
  readout.RecursionFormulaDomainAt /\
    readout.elasticCoupling⁻¹ =
      (1 / 4 : Real) *
        (readout.reducedShear⁻¹ +
          readout.reducedShearPlusLambda⁻¹)

def EquationsThreeThroughFiveAndCouplingAt
    (readout : HalperinNelsonFormulaReadout) : Prop :=
  readout.EquationThreeReducedShearFlowAt /\
    readout.EquationFourReducedBulkFlowAt /\
      readout.EquationFiveFugacityFlowAt /\
        readout.ElasticCouplingDefinitionAt

/--
Journal p. 122, the critical value `K_c = 16 pi` and equation (7). The
paper's surrounding text approaches the transition from the solid side, so
the displayed limit is represented by `nhdsWithin T_m (Iio T_m)`.
-/
def CriticalCouplingAndEquationSevenAt
    (readout : HalperinNelsonFormulaReadout) : Prop :=
  readout.CriticalFormulaDomainAt /\
    readout.criticalCoupling = 16 * Real.pi /\
      Filter.Tendsto
        (fun temperature =>
          1 / readout.renormalizedShear temperature +
            1 /
              (readout.renormalizedShear temperature +
                readout.renormalizedLambda temperature))
        (nhdsWithin readout.meltingTemperature
          (Set.Iio readout.meltingTemperature))
        (nhds
          (readout.latticeSpacingAtTransition ^ 2 /
            (4 * Real.pi * readout.boltzmannConstant *
              readout.meltingTemperature)))

/-- The genuine order-zero modified Bessel function in angular-integral form. -/
noncomputable def importedModifiedBesselI0 (argument : Real) : Real :=
  (∫ angle in (0 : Real)..Real.pi,
    Real.exp (argument * Real.cos angle)) / Real.pi

/-- Pairing opposite angles makes the order-one Bessel integral manifestly positive. -/
noncomputable def importedModifiedBesselI1 (argument : Real) : Real :=
  (∫ angle in (0 : Real)..Real.pi / 2,
    (Real.exp (argument * Real.cos angle) -
      Real.exp (-(argument * Real.cos angle))) * Real.cos angle) / Real.pi

theorem imported_modified_bessel_i0_is_positive (argument : Real) :
    0 < importedModifiedBesselI0 argument := by
  apply div_pos _ Real.pi_pos
  apply intervalIntegral.integral_pos Real.pi_pos
    ((Real.continuous_exp.comp
      (continuous_const.mul Real.continuous_cos)).continuousOn)
  · intro angle _
    exact (Real.exp_pos _).le
  · refine ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, ?_⟩
    simpa using Real.exp_pos argument

theorem imported_modified_bessel_i1_is_positive
    {argument : Real} (positiveArgument : 0 < argument) :
    0 < importedModifiedBesselI1 argument := by
  have positiveHalfPi : 0 < Real.pi / 2 := half_pos Real.pi_pos
  apply div_pos _ Real.pi_pos
  apply intervalIntegral.integral_pos positiveHalfPi
    ((((Real.continuous_exp.comp
      (continuous_const.mul Real.continuous_cos)).sub
      (Real.continuous_exp.comp
        (continuous_const.mul Real.continuous_cos).neg)).mul
          Real.continuous_cos).continuousOn)
  · intro angle angleBounds
    have nonnegativeCos : 0 <= Real.cos angle :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [angleBounds.1], angleBounds.2⟩
    have nonnegativeArgument : 0 <= argument * Real.cos angle :=
      mul_nonneg positiveArgument.le nonnegativeCos
    change 0 <=
      (Real.exp (argument * Real.cos angle) -
        Real.exp (-(argument * Real.cos angle))) * Real.cos angle
    exact mul_nonneg
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
      nonnegativeCos
  · refine ⟨0, ⟨le_rfl, positiveHalfPi.le⟩, ?_⟩
    change 0 <
      (Real.exp (argument * Real.cos 0) -
        Real.exp (-(argument * Real.cos 0))) * Real.cos 0
    simpa only [Real.cos_zero, mul_one] using
      (sub_pos.mpr
        (Real.exp_lt_exp.mpr (by linarith : -argument < argument)))

noncomputable def physicalCriticalTriangularCrystal :
    HalperinNelsonFormulaReadout where
  reducedShear := 8 * Real.pi
  reducedShearPlusLambda := 8 * Real.pi
  elasticCoupling := 16 * Real.pi
  fugacity := 0
  reducedShearInverseScaleDerivative := 0
  reducedShearPlusLambdaInverseScaleDerivative := 0
  fugacityScaleDerivative := 0
  modifiedBesselI0 := importedModifiedBesselI0
  modifiedBesselI1 := importedModifiedBesselI1
  criticalCoupling := 16 * Real.pi
  renormalizedShear := fun _ => 8 * Real.pi
  renormalizedLambda := fun _ => 0
  latticeSpacingAtTransition := 1
  boltzmannConstant := 1
  meltingTemperature := 1

noncomputable def physicalQuadraticFugacityCrystal :
    HalperinNelsonFormulaReadout :=
  { physicalCriticalTriangularCrystal with
    fugacity := 1 / 10
    reducedShearInverseScaleDerivative :=
      (3 * Real.pi / 100) * Real.exp (-2) * importedModifiedBesselI0 2
    reducedShearPlusLambdaInverseScaleDerivative :=
      (3 * Real.pi / 100) * Real.exp (-2) *
        (importedModifiedBesselI0 2 + importedModifiedBesselI1 2)
    fugacityScaleDerivative :=
      (Real.pi / 50) * Real.exp (-1) * importedModifiedBesselI0 1 }

theorem original_critical_crystal_realizes_the_source_elastic_jump :
    physicalCriticalTriangularCrystal.EquationsThreeThroughFiveAndCouplingAt /\
      physicalCriticalTriangularCrystal.CriticalCouplingAndEquationSevenAt := by
  have positivePi : 0 < Real.pi := Real.pi_pos
  have nonzeroPi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · norm_num [EquationsThreeThroughFiveAndCouplingAt,
      EquationThreeReducedShearFlowAt, EquationFourReducedBulkFlowAt,
      EquationFiveFugacityFlowAt, ElasticCouplingDefinitionAt,
      RecursionFormulaDomainAt, physicalCriticalTriangularCrystal,
      positivePi]
    field_simp [nonzeroPi]
    norm_num
  · refine ⟨by norm_num [CriticalFormulaDomainAt,
      physicalCriticalTriangularCrystal], by rfl, ?_⟩
    have constantLimit :=
      (tendsto_const_nhds :
        Filter.Tendsto
          (fun _ : Real => (1 : Real) / (4 * Real.pi))
          (nhdsWithin (1 : Real) (Set.Iio 1))
          (nhds ((1 : Real) / (4 * Real.pi))))
    have sameElasticLimit :
        (1 : Real) / (8 * Real.pi) + 1 / (8 * Real.pi) =
          1 / (4 * Real.pi) := by
      field_simp [nonzeroPi]
      norm_num
    have equalFunctions :
        (fun temperature : Real =>
          1 / physicalCriticalTriangularCrystal.renormalizedShear temperature +
            1 /
              (physicalCriticalTriangularCrystal.renormalizedShear temperature +
                physicalCriticalTriangularCrystal.renormalizedLambda temperature)) =
          fun _ => (1 : Real) / (4 * Real.pi) := by
      funext temperature
      simpa [physicalCriticalTriangularCrystal] using sameElasticLimit
    rw [equalFunctions]
    simpa only [physicalCriticalTriangularCrystal, one_pow, mul_one] using
      constantLimit

theorem original_nonzero_fugacity_realizes_all_three_bessel_recursions :
    physicalQuadraticFugacityCrystal.EquationsThreeThroughFiveAndCouplingAt /\
      0 < physicalQuadraticFugacityCrystal.fugacity /\
        0 < physicalQuadraticFugacityCrystal.reducedShearInverseScaleDerivative /\
          0 < physicalQuadraticFugacityCrystal.fugacityScaleDerivative := by
  have positivePi : 0 < Real.pi := Real.pi_pos
  have nonzeroPi : Real.pi ≠ 0 := Real.pi_ne_zero
  have domain : physicalQuadraticFugacityCrystal.RecursionFormulaDomainAt := by
    norm_num [RecursionFormulaDomainAt, physicalQuadraticFugacityCrystal,
      physicalCriticalTriangularCrystal, positivePi]
  refine ⟨⟨⟨domain, ?_⟩, ⟨domain, ?_⟩, ⟨domain, ?_⟩,
    ⟨domain, ?_⟩⟩, by norm_num [physicalQuadraticFugacityCrystal],
    ?_, ?_⟩
  · dsimp [physicalQuadraticFugacityCrystal,
      physicalCriticalTriangularCrystal]
    field_simp [nonzeroPi]
    ring_nf
    norm_num
    rfl
  · dsimp [physicalQuadraticFugacityCrystal,
      physicalCriticalTriangularCrystal]
    field_simp [nonzeroPi]
    ring_nf
    norm_num
    rfl
  · dsimp [physicalQuadraticFugacityCrystal,
      physicalCriticalTriangularCrystal]
    field_simp [nonzeroPi]
    ring
  · dsimp [physicalQuadraticFugacityCrystal,
      physicalCriticalTriangularCrystal]
    field_simp [nonzeroPi]
    norm_num
  · exact mul_pos
      (mul_pos (div_pos (mul_pos (by norm_num) positivePi)
        (by norm_num)) (Real.exp_pos _))
      (imported_modified_bessel_i0_is_positive 2)
  · exact mul_pos
      (mul_pos (div_pos positivePi (by norm_num)) (Real.exp_pos _))
      (imported_modified_bessel_i0_is_positive 1)

theorem original_nonzero_fugacity_has_distinct_shear_and_bulk_recursions :
    physicalQuadraticFugacityCrystal.reducedShearInverseScaleDerivative <
      physicalQuadraticFugacityCrystal.reducedShearPlusLambdaInverseScaleDerivative := by
  dsimp [physicalQuadraticFugacityCrystal]
  have positiveCoefficient : 0 < (3 * Real.pi / 100) * Real.exp (-2) :=
    mul_pos
    (div_pos (mul_pos (by norm_num) Real.pi_pos) (by norm_num))
    (Real.exp_pos _)
  have positiveOrderOne : 0 < importedModifiedBesselI1 2 :=
    imported_modified_bessel_i1_is_positive (by norm_num)
  nlinarith [mul_pos positiveCoefficient positiveOrderOne]

namespace Countermodels

/-- The admissible elastic domains, bulk/fugacity flows, and coupling
definition do not supply the independent shear flow or critical relation. -/
def NamedMeltingOutputsAt
    (readout : HalperinNelsonFormulaReadout) : Prop :=
  readout.RecursionFormulaDomainAt /\
    readout.CriticalFormulaDomainAt /\
      readout.EquationFourReducedBulkFlowAt /\
        readout.EquationFiveFugacityFlowAt /\
          readout.ElasticCouplingDefinitionAt

def wrongNamedOutputs : HalperinNelsonFormulaReadout where
  reducedShear := 1
  reducedShearPlusLambda := 1
  elasticCoupling := 2
  fugacity := 0
  reducedShearInverseScaleDerivative := 1
  reducedShearPlusLambdaInverseScaleDerivative := 0
  fugacityScaleDerivative := 0
  modifiedBesselI0 := fun _ => 1
  modifiedBesselI1 := fun _ => 0
  criticalCoupling := 0
  renormalizedShear := fun _ => 1
  renormalizedLambda := fun _ => 1
  latticeSpacingAtTransition := 1
  boltzmannConstant := 1
  meltingTemperature := 1

theorem
    named_melting_outputs_do_not_supply_equations_three_through_five_and_seven :
    NamedMeltingOutputsAt wrongNamedOutputs /\
      ¬wrongNamedOutputs.EquationsThreeThroughFiveAndCouplingAt /\
        ¬wrongNamedOutputs.CriticalCouplingAndEquationSevenAt := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [NamedMeltingOutputsAt, RecursionFormulaDomainAt,
      CriticalFormulaDomainAt, EquationFourReducedBulkFlowAt,
      EquationFiveFugacityFlowAt, ElasticCouplingDefinitionAt,
      wrongNamedOutputs]
  · intro formulas
    have equationThree := formulas.1
    norm_num [wrongNamedOutputs, EquationThreeReducedShearFlowAt,
      RecursionFormulaDomainAt] at equationThree
  · intro formulas
    have critical := formulas.2.1
    change (0 : Real) = 16 * Real.pi at critical
    have nonzero : (16 : Real) * Real.pi ≠ 0 :=
      mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos)
    exact nonzero critical.symm

end Countermodels

end HalperinNelsonFormulaReadout

/-- Journal p. 121: triangular basis vectors, integer Burgers charges, exact
charge neutrality, and the Boltzmann-suppressed dislocation fugacity. -/
structure TriangularBurgersNeutralityReadout where
  firstBasisXValue : Real
  firstBasisYValue : Real
  secondBasisXValue : Real
  secondBasisYValue : Real
  positiveFirstCoefficientValue : Int
  positiveSecondCoefficientValue : Int
  negativeFirstCoefficientValue : Int
  negativeSecondCoefficientValue : Int
  positiveBurgersXValue : Real
  positiveBurgersYValue : Real
  negativeBurgersXValue : Real
  negativeBurgersYValue : Real
  netBurgersXValue : Real
  netBurgersYValue : Real
  dislocationCoreEnergyValue : Real
  boltzmannConstantValue : Real
  temperatureValue : Real
  dislocationFugacityValue : Real

namespace TriangularBurgersNeutralityReadout

def RetainsPrintedTriangularChargeNeutralityAndCoreFugacity
    (readout : TriangularBurgersNeutralityReadout) : Prop :=
  readout.firstBasisXValue ^ 2 + readout.firstBasisYValue ^ 2 = 1 /\
    readout.secondBasisXValue ^ 2 + readout.secondBasisYValue ^ 2 = 1 /\
      readout.firstBasisXValue * readout.secondBasisXValue +
          readout.firstBasisYValue * readout.secondBasisYValue =
        (1 : Real) / 2 /\
        readout.positiveBurgersXValue =
            (readout.positiveFirstCoefficientValue : Real) *
                readout.firstBasisXValue +
              (readout.positiveSecondCoefficientValue : Real) *
                readout.secondBasisXValue /\
          readout.positiveBurgersYValue =
              (readout.positiveFirstCoefficientValue : Real) *
                  readout.firstBasisYValue +
                (readout.positiveSecondCoefficientValue : Real) *
                  readout.secondBasisYValue /\
            readout.negativeBurgersXValue =
                (readout.negativeFirstCoefficientValue : Real) *
                    readout.firstBasisXValue +
                  (readout.negativeSecondCoefficientValue : Real) *
                    readout.secondBasisXValue /\
              readout.negativeBurgersYValue =
                  (readout.negativeFirstCoefficientValue : Real) *
                      readout.firstBasisYValue +
                    (readout.negativeSecondCoefficientValue : Real) *
                      readout.secondBasisYValue /\
                readout.netBurgersXValue =
                    readout.positiveBurgersXValue +
                      readout.negativeBurgersXValue /\
                  readout.netBurgersYValue =
                      readout.positiveBurgersYValue +
                        readout.negativeBurgersYValue /\
                    readout.netBurgersXValue = 0 /\
                      readout.netBurgersYValue = 0 /\
                        0 < readout.dislocationCoreEnergyValue /\
                          0 < readout.boltzmannConstantValue /\
                            0 < readout.temperatureValue /\
                              readout.dislocationFugacityValue =
                                  Real.exp
                                    (-(readout.dislocationCoreEnergyValue /
                                      (readout.boltzmannConstantValue *
                                        readout.temperatureValue))) /\
                                0 < readout.dislocationFugacityValue /\
                                  readout.dislocationFugacityValue < 1

noncomputable def physicalNeutralTriangularDislocations :
    TriangularBurgersNeutralityReadout where
  firstBasisXValue := 1
  firstBasisYValue := 0
  secondBasisXValue := 1 / 2
  secondBasisYValue := Real.sqrt 3 / 2
  positiveFirstCoefficientValue := 1
  positiveSecondCoefficientValue := 0
  negativeFirstCoefficientValue := -1
  negativeSecondCoefficientValue := 0
  positiveBurgersXValue := 1
  positiveBurgersYValue := 0
  negativeBurgersXValue := -1
  negativeBurgersYValue := 0
  netBurgersXValue := 0
  netBurgersYValue := 0
  dislocationCoreEnergyValue := Real.log 10
  boltzmannConstantValue := 1
  temperatureValue := 1
  dislocationFugacityValue := 1 / 10

theorem original_triangular_burgers_vectors_are_neutral_with_nonzero_core_fugacity :
    physicalNeutralTriangularDislocations
      |>.RetainsPrintedTriangularChargeNeutralityAndCoreFugacity := by
  have squareRootSquare : (Real.sqrt (3 : Real)) ^ 2 = 3 :=
    Real.sq_sqrt (by norm_num)
  have positiveCore : 0 < Real.log (10 : Real) :=
    Real.log_pos (by norm_num)
  have exponentialLog : Real.exp (Real.log (10 : Real)) = 10 :=
    Real.exp_log (by norm_num)
  norm_num [RetainsPrintedTriangularChargeNeutralityAndCoreFugacity,
    physicalNeutralTriangularDislocations, positiveCore, Real.exp_neg,
    exponentialLog]
  nlinarith

end TriangularBurgersNeutralityReadout

/-- Journal pp. 121-122: the hexatic has short-range translation but
algebraic sixfold orientation, with distinct free dislocations/disclinations. -/
structure SixfoldOrientationalCorrelationReadout where
  meltingTemperatureValue : Real
  intermediateTemperatureValue : Real
  orientationalTransitionTemperatureValue : Real
  selectedSeparationValue : Real
  translationalCorrelationLengthValue : Real
  translationalCorrelationValue : Real
  boltzmannConstantValue : Real
  orientationalStiffnessValue : Real
  sixfoldExponentValue : Real
  orientationalCorrelationValue : Real
  orientationAngleValue : Real
  shiftedOrientationAngleValue : Real
  sixfoldOrderRealValue : Real
  sixfoldOrderImaginaryValue : Real
  shiftedSixfoldOrderRealValue : Real
  shiftedSixfoldOrderImaginaryValue : Real
  intermediateFreeDislocationCount : Nat
  intermediateFreeDisclinationCount : Nat
  isotropicFreeDisclinationCount : Nat
  expectedTransitionExponentValue : Real

namespace SixfoldOrientationalCorrelationReadout

def RetainsPrintedHexaticSixfoldCorrelationAndSeparatedDefects
    (readout : SixfoldOrientationalCorrelationReadout) : Prop :=
  0 < readout.meltingTemperatureValue /\
    readout.meltingTemperatureValue < readout.intermediateTemperatureValue /\
      readout.intermediateTemperatureValue <
          readout.orientationalTransitionTemperatureValue /\
        1 < readout.selectedSeparationValue /\
          0 < readout.translationalCorrelationLengthValue /\
            readout.translationalCorrelationValue =
                Real.exp
                  (-(readout.selectedSeparationValue /
                    readout.translationalCorrelationLengthValue)) /\
              readout.sixfoldExponentValue =
                  18 * readout.boltzmannConstantValue *
                    readout.intermediateTemperatureValue /
                      (Real.pi * readout.orientationalStiffnessValue) /\
                readout.orientationalCorrelationValue =
                    Real.exp
                      (-(readout.sixfoldExponentValue *
                        Real.log readout.selectedSeparationValue)) /\
                  readout.shiftedOrientationAngleValue =
                      readout.orientationAngleValue + Real.pi / 3 /\
                    readout.sixfoldOrderRealValue =
                        Real.cos (6 * readout.orientationAngleValue) /\
                      readout.sixfoldOrderImaginaryValue =
                          Real.sin (6 * readout.orientationAngleValue) /\
                        readout.shiftedSixfoldOrderRealValue =
                            Real.cos (6 * readout.shiftedOrientationAngleValue) /\
                          readout.shiftedSixfoldOrderImaginaryValue =
                              Real.sin
                                (6 * readout.shiftedOrientationAngleValue) /\
                            readout.shiftedSixfoldOrderRealValue =
                                readout.sixfoldOrderRealValue /\
                              readout.shiftedSixfoldOrderImaginaryValue =
                                  readout.sixfoldOrderImaginaryValue /\
                                0 < readout.intermediateFreeDislocationCount /\
                                  readout.intermediateFreeDisclinationCount = 0 /\
                                    0 < readout.isotropicFreeDisclinationCount /\
                                      readout.expectedTransitionExponentValue =
                                        (1 : Real) / 4

noncomputable def physicalIntermediateHexatic :
    SixfoldOrientationalCorrelationReadout where
  meltingTemperatureValue := 1
  intermediateTemperatureValue := 3 / 2
  orientationalTransitionTemperatureValue := 2
  selectedSeparationValue := 2
  translationalCorrelationLengthValue := 1
  translationalCorrelationValue := Real.exp (-2)
  boltzmannConstantValue := 1
  orientationalStiffnessValue := 216 / Real.pi
  sixfoldExponentValue := 1 / 8
  orientationalCorrelationValue := Real.exp (-(Real.log 2 / 8))
  orientationAngleValue := 0
  shiftedOrientationAngleValue := Real.pi / 3
  sixfoldOrderRealValue := 1
  sixfoldOrderImaginaryValue := 0
  shiftedSixfoldOrderRealValue := 1
  shiftedSixfoldOrderImaginaryValue := 0
  intermediateFreeDislocationCount := 1
  intermediateFreeDisclinationCount := 0
  isotropicFreeDisclinationCount := 1
  expectedTransitionExponentValue := 1 / 4

theorem original_hexatic_has_sixfold_order_but_no_free_disclinations :
    (physicalIntermediateHexatic
      |>.RetainsPrintedHexaticSixfoldCorrelationAndSeparatedDefects) /\
      physicalIntermediateHexatic.sixfoldExponentValue ≠
        physicalIntermediateHexatic.expectedTransitionExponentValue := by
  have nonzeroPi : Real.pi ≠ 0 := Real.pi_ne_zero
  have cosineSixfold : Real.cos (6 * (Real.pi / 3)) = 1 := by
    rw [show (6 : Real) * (Real.pi / 3) = 2 * Real.pi by ring]
    exact Real.cos_two_pi
  have sineSixfold : Real.sin (6 * (Real.pi / 3)) = 0 := by
    rw [show (6 : Real) * (Real.pi / 3) = 2 * Real.pi by ring]
    exact Real.sin_two_pi
  constructor
  · norm_num [RetainsPrintedHexaticSixfoldCorrelationAndSeparatedDefects,
      physicalIntermediateHexatic, cosineSixfold, sineSixfold]
    field_simp [nonzeroPi]
    all_goals norm_num
    change (216 : Real) = 8 * 27
    norm_num
  · norm_num [physicalIntermediateHexatic]

end SixfoldOrientationalCorrelationReadout

/-- Journal p. 122, equation (6): the essential singularity retains an
explicit bounded numerical estimate rather than replacing it by an equality
to the distinct Kosterlitz-Thouless exponent one half. -/
structure EssentialMeltingCorrelationLengthReadout where
  meltingTemperatureValue : Real
  selectedTemperatureValue : Real
  latticeSpacingValue : Real
  exponentialAmplitudeValue : Real
  exponentEstimateValue : Real
  lowerExponentBoundValue : Real
  upperExponentBoundValue : Real
  correlationLengthValue : Real

namespace EssentialMeltingCorrelationLengthReadout

def RetainsPrintedEssentialSingularityAndApproximateExponent
    (readout : EssentialMeltingCorrelationLengthReadout) : Prop :=
  0 < readout.meltingTemperatureValue /\
    readout.meltingTemperatureValue < readout.selectedTemperatureValue /\
      0 < readout.latticeSpacingValue /\
        0 < readout.exponentialAmplitudeValue /\
          readout.lowerExponentBoundValue < readout.exponentEstimateValue /\
            readout.exponentEstimateValue < readout.upperExponentBoundValue /\
              readout.correlationLengthValue =
                readout.latticeSpacingValue *
                  Real.exp
                    (readout.exponentialAmplitudeValue *
                      Real.exp
                        (-(readout.exponentEstimateValue *
                          Real.log
                            (readout.selectedTemperatureValue /
                              readout.meltingTemperatureValue - 1))))

noncomputable def physicalEssentialMeltingLength :
    EssentialMeltingCorrelationLengthReadout where
  meltingTemperatureValue := 1
  selectedTemperatureValue := 2
  latticeSpacingValue := 1
  exponentialAmplitudeValue := 1
  exponentEstimateValue := 44817 / 100000
  lowerExponentBoundValue := 44816 / 100000
  upperExponentBoundValue := 44818 / 100000
  correlationLengthValue := Real.exp 1

theorem original_melting_length_retains_the_bounded_non_kt_exponent :
    (physicalEssentialMeltingLength
      |>.RetainsPrintedEssentialSingularityAndApproximateExponent) /\
      physicalEssentialMeltingLength.exponentEstimateValue ≠
        (1 : Real) / 2 := by
  norm_num [RetainsPrintedEssentialSingularityAndApproximateExponent,
    physicalEssentialMeltingLength]
  change (1 : Real) =
    Real.exp (-((44817 / 100000 : Real) * Real.log (1 : Real)))
  rw [Real.log_one, mul_zero, neg_zero, Real.exp_zero]

end EssentialMeltingCorrelationLengthReadout

/-- Journal p. 123: substrate relevance and dislocation stability impose two
independent inequalities on a floating triangular solid. -/
structure PeriodicSubstrateRelevanceReadout where
  reciprocalVectorExponentValue : Real
  substrateEigenvalueValue : Real
  substratePerturbationStrengthValue : Real
  renormalizedElasticCouplingValue : Real
  criticalElasticCouplingValue : Real
  latticeSpacingValue : Real
  shortestSubstrateReciprocalVectorValue : Real

namespace PeriodicSubstrateRelevanceReadout

def HasPrintedSubstrateEigenvalue
    (readout : PeriodicSubstrateRelevanceReadout) : Prop :=
  readout.substrateEigenvalueValue =
    2 - readout.reciprocalVectorExponentValue / 2

def HasIrrelevantSubstratePerturbation
    (readout : PeriodicSubstrateRelevanceReadout) : Prop :=
  readout.substrateEigenvalueValue < 0

def HasStableDislocationCoupling
    (readout : PeriodicSubstrateRelevanceReadout) : Prop :=
  readout.criticalElasticCouplingValue = 16 * Real.pi /\
    readout.criticalElasticCouplingValue <
      readout.renormalizedElasticCouplingValue

def RetainsPrintedSubstrateEigenvalueAndFloatingStability
    (readout : PeriodicSubstrateRelevanceReadout) : Prop :=
  0 < readout.substratePerturbationStrengthValue /\
    0 < readout.latticeSpacingValue /\
      readout.HasPrintedSubstrateEigenvalue /\
        readout.HasIrrelevantSubstratePerturbation /\
          readout.HasStableDislocationCoupling /\
            8 * Real.pi / readout.latticeSpacingValue <
              readout.shortestSubstrateReciprocalVectorValue

noncomputable def physicalFloatingTriangularSolid :
    PeriodicSubstrateRelevanceReadout where
  reciprocalVectorExponentValue := 6
  substrateEigenvalueValue := -1
  substratePerturbationStrengthValue := 1 / 10
  renormalizedElasticCouplingValue := 20 * Real.pi
  criticalElasticCouplingValue := 16 * Real.pi
  latticeSpacingValue := 1
  shortestSubstrateReciprocalVectorValue := 9 * Real.pi

noncomputable def physicalCommensuratePinnedSolid :
    PeriodicSubstrateRelevanceReadout :=
  { physicalFloatingTriangularSolid with
    reciprocalVectorExponentValue := 2
    substrateEigenvalueValue := 1
    shortestSubstrateReciprocalVectorValue := 7 * Real.pi }

theorem original_floating_solid_satisfies_both_independent_stability_tests :
    physicalFloatingTriangularSolid
      |>.RetainsPrintedSubstrateEigenvalueAndFloatingStability := by
  norm_num [RetainsPrintedSubstrateEigenvalueAndFloatingStability,
    HasPrintedSubstrateEigenvalue, HasIrrelevantSubstratePerturbation,
    HasStableDislocationCoupling, physicalFloatingTriangularSolid,
    Real.pi_pos]
  refine ⟨?_, ?_, ?_⟩
  · change (-1 : Real) = 2 - 3
    norm_num
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

theorem original_commensurate_substrate_is_relevant_despite_stable_elasticity :
    physicalCommensuratePinnedSolid.HasPrintedSubstrateEigenvalue /\
      physicalCommensuratePinnedSolid.HasStableDislocationCoupling /\
        0 < physicalCommensuratePinnedSolid.substrateEigenvalueValue := by
  norm_num [HasPrintedSubstrateEigenvalue, HasStableDislocationCoupling,
    physicalCommensuratePinnedSolid, physicalFloatingTriangularSolid,
    Real.pi_pos]
  constructor
  · rfl
  · nlinarith [Real.pi_pos]

end PeriodicSubstrateRelevanceReadout

/--
Paper-local physical vocabulary. The structure contains selected physical
data and proposition-valued relations, but no proof fields.
-/
structure MeltingFramework (T : MeltingTypes) where
  triangularSystemDescription : T.Description
  perturbativeDescription : T.Description
  triangularSolid : T.Phase
  orientationalLiquidCrystal : T.Phase
  isotropicFluid : T.Phase
  floatingSolid : T.Phase
  epitaxialSolid : T.Phase
  lowTemperature : T.Regime
  aboveMelting : T.Regime
  firstMeltingTransition : T.Regime
  intermediateTemperature : T.Regime
  orientationalTransition : T.Regime
  aboveOrientationalTransition : T.Regime
  perturbativeFugacityRegime : T.Regime
  dislocation : T.Defect
  disclination : T.Defect
  selectedBurgersCharges : List (Int × Int)
  smoothSubstrate : T.Substrate
  periodicSubstrate : T.Substrate
  translationalCorrelation : T.Correlation
  sixfoldOrientationalCorrelation : T.Correlation
  elasticCoupling : T.Coupling
  dislocationFugacity : T.Coupling
  orientationalStiffness : T.Coupling
  sixteenPiCriticalValue : T.Value
  quarterExponent : T.Value
  reducedShearValue : Real
  reducedShearPlusLambdaValue : Real
  elasticCouplingValue : Real
  dislocationFugacityValue : Real
  reducedShearInverseScaleDerivativeValue : Real
  reducedShearPlusLambdaInverseScaleDerivativeValue : Real
  fugacityScaleDerivativeValue : Real
  modifiedBesselI0Value : Real -> Real
  modifiedBesselI1Value : Real -> Real
  criticalCouplingValue : Real
  renormalizedShearValue : Real -> Real
  renormalizedLambdaValue : Real -> Real
  latticeSpacingAtTransitionValue : Real
  boltzmannConstantValue : Real
  meltingTemperatureValue : Real
  selectedLowTemperatureValue : Real
  systemLengthScaleValue : Real
  dislocationCoreEnergyValue : Real
  bareDislocationBindingCoefficientValue : Real
  screenedDislocationBindingCoefficientValue : Real
  positionalEntropyExponentValue : Real
  triangularBurgersNeutralityReadout : TriangularBurgersNeutralityReadout
  sixfoldOrientationalCorrelationReadout :
    SixfoldOrientationalCorrelationReadout
  essentialMeltingCorrelationLengthReadout :
    EssentialMeltingCorrelationLengthReadout
  floatingSubstrateRelevanceReadout : PeriodicSubstrateRelevanceReadout
  commensurateSubstrateRelevanceReadout : PeriodicSubstrateRelevanceReadout

  validity : ScaleAndRegime.ValidityContext T.Description T.Regime

  twoDimensionalTriangularSystem : T.Description -> Prop
  substrateSelected : T.Substrate -> Prop
  phaseOccursIn : T.Phase -> T.Regime -> T.Substrate -> Prop
  nonzeroLongWavelengthElasticConstants : T.Phase -> Prop
  powerLawDecay : T.Correlation -> T.Phase -> T.Regime -> Prop
  exponentialDecay : T.Correlation -> T.Phase -> T.Regime -> Prop
  trueLongRangeOrder : T.Correlation -> T.Phase -> T.Regime -> Prop
  defectPairsBound : T.Defect -> T.Phase -> T.Regime -> Prop
  defectsRenormalizeElasticConstants : T.Defect -> T.Phase -> T.Regime -> Prop
  displacementDecomposesIntoPhononAndDefectParts : T.Defect -> Prop
  elasticHamiltonianSeparates : T.Defect -> Prop
  defectCarriesLatticeBurgersVector : T.Defect -> Prop
  vectorChargeNeutrality : T.Defect -> Prop

  recursionCalculatedThroughQuadraticFugacity :
    T.Coupling -> T.Coupling -> Prop
  couplingFlowsToZero : T.Coupling -> T.Regime -> Prop
  couplingFlowsLarge : T.Coupling -> T.Regime -> Prop
  defectPairsUnbind : T.Defect -> T.Regime -> Prop
  freeDefectDensityPositive : T.Defect -> T.Regime -> Prop
  structureFactorFiniteAtBraggPoints : T.Regime -> Prop
  lameCoefficientsVanishAtLongWavelength : T.Regime -> Prop
  phaseIdentifiedAsLiquidCrystal : T.Phase -> Prop

  criticalCouplingEquals : T.Coupling -> T.Value -> Prop
  correlationLengthHasEssentialDivergence : T.Regime -> Prop
  specificHeatHasOnlyEssentialSingularity : T.Regime -> Prop
  renormalizedElasticConstantsApproachFiniteLimit : T.Regime -> Prop
  universalElasticRelationAtTransition : T.Regime -> Prop

  orientationalStiffnessInfiniteJustAboveMelting : T.Coupling -> Prop
  orientationalStiffnessDecreasesWithTemperature : T.Coupling -> Prop
  sixfoldExponentDeterminedByOrientationalStiffness :
    T.Correlation -> T.Coupling -> T.Regime -> Prop
  phaseIsomorphicToTwoDimensionalSuperfluid : T.Phase -> Prop
  defectPlaysVortexRole : T.Defect -> T.Phase -> Prop
  sameUniversalityClassExpected : T.Phase -> Prop
  orientationalExponentExpected :
    T.Correlation -> T.Value -> T.Regime -> Prop
  freeDislocationsScreenDisclinationBinding : T.Regime -> Prop
  dislocationIsTightlyBoundDisclinationPair :
    T.Defect -> T.Defect -> Prop

  floatingSolidHasPowerLawBraggSingularities : T.Phase -> Prop
  epitaxialSolidHasSubstrateBraggPeaks : T.Phase -> Prop
  substratePerturbationRelevant : T.Regime -> Prop
  stableAgainstSubstrateAndDislocationPerturbations : T.Regime -> Prop
  directEpitaxialToFluidTransition : T.Phase -> T.Phase -> Prop
  floatingTransitionsAreDual : T.Phase -> T.Phase -> Prop
  transitionNatureEstablishedAwayFromDualPoint : T.Phase -> T.Phase -> Prop
  floatingToFluidQualitativelyMatchesDislocationUnbinding :
    T.Phase -> T.Phase -> Prop
  substrateBiasAltersOrientationalTransition : T.Substrate -> T.Phase -> Prop

  perturbativeInDislocationFugacity : T.Description -> Prop
  theoryStableAndSelfConsistent : T.Description -> Prop
  otherMeltingMechanismsRuledOut : T.Description -> Prop
  firstOrderMeltingPossible : T.Description -> Prop
  prematureDisclinationUnbindingPossible : T.Defect -> T.Defect -> Prop
  detailedDerivationContainedInLetter : T.Description -> Prop

namespace MeltingFramework

variable {T : MeltingTypes}

def SelectedPrintedTriangularBurgersNeutralityAt
    (framework : MeltingFramework T) : Prop :=
  let readout := framework.triangularBurgersNeutralityReadout
  readout.RetainsPrintedTriangularChargeNeutralityAndCoreFugacity /\
    readout.dislocationFugacityValue = framework.dislocationFugacityValue /\
      readout.dislocationCoreEnergyValue =
          framework.dislocationCoreEnergyValue /\
        readout.boltzmannConstantValue = framework.boltzmannConstantValue

def SelectedPrintedHexaticSixfoldCorrelationsAt
    (framework : MeltingFramework T) : Prop :=
  let readout := framework.sixfoldOrientationalCorrelationReadout
  readout.RetainsPrintedHexaticSixfoldCorrelationAndSeparatedDefects /\
    readout.meltingTemperatureValue = framework.meltingTemperatureValue /\
      readout.boltzmannConstantValue = framework.boltzmannConstantValue

def SelectedPrintedEssentialMeltingLengthAt
    (framework : MeltingFramework T) : Prop :=
  let readout := framework.essentialMeltingCorrelationLengthReadout
  readout.RetainsPrintedEssentialSingularityAndApproximateExponent /\
    readout.meltingTemperatureValue = framework.meltingTemperatureValue /\
      readout.latticeSpacingValue = framework.latticeSpacingAtTransitionValue /\
        readout.exponentEstimateValue ≠ (1 : Real) / 2

def SelectedPrintedFloatingAndPinnedSubstrateTestsAt
    (framework : MeltingFramework T) : Prop :=
  let floating := framework.floatingSubstrateRelevanceReadout
  let pinned := framework.commensurateSubstrateRelevanceReadout
  floating.RetainsPrintedSubstrateEigenvalueAndFloatingStability /\
    floating.criticalElasticCouplingValue = framework.criticalCouplingValue /\
      floating.latticeSpacingValue = framework.latticeSpacingAtTransitionValue /\
        pinned.HasPrintedSubstrateEigenvalue /\
          pinned.HasStableDislocationCoupling /\
            0 < pinned.substrateEigenvalueValue /\
              pinned.shortestSubstrateReciprocalVectorValue <
                8 * Real.pi / pinned.latticeSpacingValue

def toValidityContext
    (framework : MeltingFramework T) :
    ScaleAndRegime.ValidityContext T.Description T.Regime :=
  framework.validity

/-- The integer coefficients of the selected dislocation Burgers vectors. -/
def toNeutralDefectConfigurationContext
    (framework : MeltingFramework T) :
    PhysicsLogic.Framework.NeutralDefectConfigurationContext
      T.Description T.Regime T.Defect where
  selectedDescription := framework.triangularSystemDescription
  selectedRegime := framework.lowTemperature
  selectedDefect := framework.dislocation
  chargeRank := 2
  charges := framework.selectedBurgersCharges
  validity := framework.validity

def BurgersChargeConfigurationAt (framework : MeltingFramework T) : Prop :=
  framework.toNeutralDefectConfigurationContext
    |>.AdmissibleNeutralDefectPairAt

/-- The source's logarithmic dislocation binding, core cost, and entropy data. -/
def toLogarithmicDefectThermodynamicsContext
    (framework : MeltingFramework T) :
    PhysicsLogic.Framework.LogarithmicDefectThermodynamicsContext
      T.Description T.Regime T.Defect where
  selectedDescription := framework.triangularSystemDescription
  selectedRegime := framework.lowTemperature
  selectedDefect := framework.dislocation
  spatialDimension := 2
  boltzmannConstant := framework.boltzmannConstantValue
  temperature := framework.selectedLowTemperatureValue
  coreScale := framework.latticeSpacingAtTransitionValue
  systemScale := framework.systemLengthScaleValue
  coreEnergy := framework.dislocationCoreEnergyValue
  bareBindingCoefficient := framework.bareDislocationBindingCoefficientValue
  screenedBindingCoefficient :=
    framework.screenedDislocationBindingCoefficientValue
  positionalEntropyExponent := framework.positionalEntropyExponentValue
  validity := framework.validity

def LogarithmicDefectThermodynamicsAt
    (framework : MeltingFramework T) : Prop :=
  (framework.toLogarithmicDefectThermodynamicsContext
      |>.LogarithmicDefectDomainAt) ∧
    (framework.toLogarithmicDefectThermodynamicsContext
      |>.PairScreeningAt)

def toDefectUnbindingTransitionContext
    (framework : MeltingFramework T) :
    PhysicsLogic.Framework.DefectUnbindingTransitionContext
      T.Description T.Phase T.Regime T.Defect T.Coupling where
  selectedDescription := framework.triangularSystemDescription
  selectedOrderedPhase := framework.triangularSolid
  selectedUnboundPhase := framework.orientationalLiquidCrystal
  selectedOrderedRegime := framework.lowTemperature
  selectedUnboundRegime := framework.aboveMelting
  selectedDefect := framework.dislocation
  selectedFugacity := framework.dislocationFugacity
  selectedStiffness := framework.elasticCoupling
  validity := framework.validity
  phaseOccursIn := fun phase regime =>
    framework.phaseOccursIn phase regime framework.smoothSubstrate
  defectPairsBound := framework.defectPairsBound
  couplingFlowsToZero := framework.couplingFlowsToZero
  couplingFlowsLarge := framework.couplingFlowsLarge
  defectPairsUnbind := framework.defectPairsUnbind
  longDistanceRigidityPresent := fun phase _ =>
    framework.nonzeroLongWavelengthElasticConstants phase
  longDistanceRigidityLost := fun _ regime =>
    framework.lameCoefficientsVanishAtLongWavelength regime

def defectUnbindingModel
    (framework : MeltingFramework T) :
    PhysicsLogic.Framework.DefectUnbindingCalculationModel
      T.Description T.Phase T.Regime T.Defect T.Coupling :=
  framework.toDefectUnbindingTransitionContext.selectedModel

theorem defect_unbinding_model_retains_paper_semantics
    (framework : MeltingFramework T) :
    framework.toDefectUnbindingTransitionContext
      |>.SelectedDefectUnbindingSemanticsAt
        framework.defectUnbindingModel :=
  rfl

def toDefectUnbindingInterpretation
    (framework : MeltingFramework T) :
    PhysicsLogic.Framework.DefectUnbindingInterpretation
      HalperinNelsonMeltingTheory HalperinNelsonMeltingWorld
      T.Description T.Phase T.Regime T.Defect T.Coupling where
  theoryUsesDefectUnbindingModel := fun theory calculation =>
    theory = .dislocationMediatedMeltingTheory /\
      calculation.description = framework.triangularSystemDescription /\
        calculation.orderedPhase = framework.triangularSolid /\
          calculation.unboundPhase =
              framework.orientationalLiquidCrystal /\
            calculation.orderedRegime = framework.lowTemperature /\
              calculation.unboundRegime = framework.aboveMelting /\
                calculation.defect = framework.dislocation /\
                  calculation.fugacity =
                      framework.dislocationFugacity /\
                    calculation.stiffness = framework.elasticCoupling /\
                      framework.twoDimensionalTriangularSystem
                        framework.triangularSystemDescription /\
                        framework.substrateSelected
                          framework.smoothSubstrate
  defectUnbindingModelRepresentsWorld := fun calculation world =>
    calculation.description = framework.triangularSystemDescription /\
      calculation.orderedPhase = framework.triangularSolid /\
        calculation.unboundPhase = framework.orientationalLiquidCrystal /\
          calculation.orderedRegime = framework.lowTemperature /\
            calculation.unboundRegime = framework.aboveMelting /\
              calculation.defect = framework.dislocation /\
                calculation.fugacity = framework.dislocationFugacity /\
                  calculation.stiffness = framework.elasticCoupling /\
                    world = .selectedTriangularTwoDimensionalSolid /\
                      framework.twoDimensionalTriangularSystem
                        framework.triangularSystemDescription /\
                        framework.substrateSelected framework.smoothSubstrate
  theoryClaim := fun _ calculation claim =>
    framework.toDefectUnbindingTransitionContext
      |>.DefectUnbindingClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toDefectUnbindingTransitionContext
      |>.DefectUnbindingClaimHoldsAt calculation claim

def SmoothSolidSetup (framework : MeltingFramework T) : Prop :=
  framework.toValidityContext.validAt
      framework.triangularSystemDescription framework.lowTemperature /\
    framework.twoDimensionalTriangularSystem
      framework.triangularSystemDescription /\
    framework.substrateSelected framework.smoothSubstrate /\
    framework.phaseOccursIn framework.triangularSolid
      framework.lowTemperature framework.smoothSubstrate /\
    framework.nonzeroLongWavelengthElasticConstants
      framework.triangularSolid

def SmoothSolidResult (framework : MeltingFramework T) : Prop :=
  framework.powerLawDecay framework.translationalCorrelation
      framework.triangularSolid framework.lowTemperature /\
    framework.trueLongRangeOrder framework.sixfoldOrientationalCorrelation
      framework.triangularSolid framework.lowTemperature /\
    framework.defectPairsBound framework.dislocation
      framework.triangularSolid framework.lowTemperature /\
    framework.defectsRenormalizeElasticConstants framework.dislocation
      framework.triangularSolid framework.lowTemperature /\
    framework.displacementDecomposesIntoPhononAndDefectParts
      framework.dislocation /\
    framework.elasticHamiltonianSeparates framework.dislocation /\
    framework.defectCarriesLatticeBurgersVector framework.dislocation /\
    framework.vectorChargeNeutrality framework.dislocation /\
    framework.BurgersChargeConfigurationAt /\
    framework.LogarithmicDefectThermodynamicsAt /\
    framework.SelectedPrintedTriangularBurgersNeutralityAt

/--
Typed source token for the APS letter's smooth-solid neutral Burgers-pair
route. It retains the setup and full source result instead of a shared
neutral-pair endpoint.
-/
inductive HalperinNelsonNeutralDefectDerivation where
  | smoothSolidBurgersPair
deriving DecidableEq, Repr

/-- The exact paper-local premises retained by the Halperin-Nelson token. -/
def halperinNelsonNeutralDefectDerivationObtains
    (framework : MeltingFramework T) :
    HalperinNelsonNeutralDefectDerivation -> Prop
  | .smoothSolidBurgersPair =>
      framework.SmoothSolidSetup /\ framework.SmoothSolidResult

/--
Typed source token for the APS letter's smooth-solid finite-core
logarithmic thermodynamics. It retains the setup and source result instead of
a shared thermodynamic endpoint.
-/
inductive HalperinNelsonLogarithmicDefectDerivation where
  | smoothSolidFiniteCoreCompetition
deriving DecidableEq, Repr

/-- The exact paper-local premises retained by the thermodynamic token. -/
def halperinNelsonLogarithmicDefectDerivationObtains
    (framework : MeltingFramework T) :
    HalperinNelsonLogarithmicDefectDerivation -> Prop
  | .smoothSolidFiniteCoreCompetition =>
      framework.SmoothSolidSetup /\ framework.SmoothSolidResult

def SmoothSolidCalculation (framework : MeltingFramework T) : Prop :=
  framework.SmoothSolidSetup ->
    framework.SmoothSolidResult

theorem bound_dislocations_yield_the_smooth_solid_long_wavelength_structure
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (calculation : framework.SmoothSolidCalculation) :
    framework.SmoothSolidResult :=
  calculation setup

theorem smooth_solid_route_retains_triangular_burgers_neutrality_and_core_fugacity
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (calculation : framework.SmoothSolidCalculation) :
    framework.SelectedPrintedTriangularBurgersNeutralityAt := by
  rcases calculation setup with
    ⟨_, _, _, _, _, _, _, _, _, _, source⟩
  exact source

theorem smooth_solid_result_realizes_shared_neutral_dislocation_configuration
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (smoothResult : framework.SmoothSolidResult) :
    framework.toNeutralDefectConfigurationContext
      |>.ScopedNeutralDefectConfigurationAt := by
  rcases smoothResult with
    ⟨_translational, _orientational, _bound, _renormalized,
      _decomposition, _hamiltonian, _burgers, _neutrality, charges,
      _thermodynamics, _source⟩
  exact
    framework.toNeutralDefectConfigurationContext
      |>.scope_and_neutral_pair_establish_scoped_configuration
        setup.1 charges

theorem smooth_solid_result_realizes_nonvacuous_neutral_dislocations
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (smoothResult : framework.SmoothSolidResult) :
    framework.toNeutralDefectConfigurationContext
      |>.NonvacuousNeutralDefectConfigurationAt :=
  framework.toNeutralDefectConfigurationContext
    |>.scoped_neutral_pair_exhibits_nonvacuous_configuration
      (framework.smooth_solid_result_realizes_shared_neutral_dislocation_configuration
        setup smoothResult)

/--
The smooth-solid setup and Burgers result source-sensitively explain the
selected inhabited rank-two neutral pair. Elastic recursion and melting
interpretation remain separate.
-/
theorem
    smooth_solid_result_realizes_source_structural_neutral_defect_configuration_explanation
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (smoothResult : framework.SmoothSolidResult) :
    framework.toNeutralDefectConfigurationContext
      |>.SourceStructuralNeutralDefectConfigurationExplanationAt
        .smoothSolidBurgersPair
          (halperinNelsonNeutralDefectDerivationObtains framework) := by
  exact
    framework.toNeutralDefectConfigurationContext
      |>.source_derivation_and_nonvacuous_neutral_configuration_realize_source_structural_neutral_defect_configuration_explanation
        .smoothSolidBurgersPair
          (halperinNelsonNeutralDefectDerivationObtains framework)
          ⟨setup, smoothResult⟩
          (framework.smooth_solid_result_realizes_nonvacuous_neutral_dislocations
            setup smoothResult)

theorem smooth_solid_result_realizes_shared_logarithmic_defect_thermodynamics
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (smoothResult : framework.SmoothSolidResult) :
    framework.toLogarithmicDefectThermodynamicsContext
      |>.ScopedLogarithmicDefectThermodynamicsAt := by
  rcases smoothResult with
    ⟨_translational, _orientational, _bound, _renormalized,
      _decomposition, _hamiltonian, _burgers, _neutrality, _charges,
      thermodynamics, _source⟩
  exact ⟨setup.1, thermodynamics.1, thermodynamics.2⟩

theorem smooth_solid_result_realizes_nonvacuous_logarithmic_thermodynamics
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (smoothResult : framework.SmoothSolidResult) :
    framework.toLogarithmicDefectThermodynamicsContext
      |>.NonvacuousLogarithmicDefectThermodynamicsAt :=
  framework.toLogarithmicDefectThermodynamicsContext
    |>.scoped_logarithmic_thermodynamics_exhibits_nonvacuous_competition
      (framework.smooth_solid_result_realizes_shared_logarithmic_defect_thermodynamics
        setup smoothResult)

/--
The smooth-solid setup and finite-core result source-sensitively explain the
selected logarithmic competition. Quadratic-fugacity recursion and melting
interpretation remain separate.
-/
theorem
    smooth_solid_result_realizes_source_structural_logarithmic_defect_thermodynamics_explanation
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (smoothResult : framework.SmoothSolidResult) :
    framework.toLogarithmicDefectThermodynamicsContext
      |>.SourceStructuralLogarithmicDefectThermodynamicsExplanationAt
        .smoothSolidFiniteCoreCompetition
          (halperinNelsonLogarithmicDefectDerivationObtains framework) := by
  exact
    framework.toLogarithmicDefectThermodynamicsContext
      |>.source_derivation_and_nonvacuous_logarithmic_thermodynamics_realize_source_structural_logarithmic_defect_thermodynamics_explanation
        .smoothSolidFiniteCoreCompetition
          (halperinNelsonLogarithmicDefectDerivationObtains framework)
          ⟨setup, smoothResult⟩
          (framework.smooth_solid_result_realizes_nonvacuous_logarithmic_thermodynamics
            setup smoothResult)

def selectedHalperinNelsonFormulaReadout
    (framework : MeltingFramework T) :
    HalperinNelsonFormulaReadout where
  reducedShear := framework.reducedShearValue
  reducedShearPlusLambda := framework.reducedShearPlusLambdaValue
  elasticCoupling := framework.elasticCouplingValue
  fugacity := framework.dislocationFugacityValue
  reducedShearInverseScaleDerivative :=
    framework.reducedShearInverseScaleDerivativeValue
  reducedShearPlusLambdaInverseScaleDerivative :=
    framework.reducedShearPlusLambdaInverseScaleDerivativeValue
  fugacityScaleDerivative := framework.fugacityScaleDerivativeValue
  modifiedBesselI0 := framework.modifiedBesselI0Value
  modifiedBesselI1 := framework.modifiedBesselI1Value
  criticalCoupling := framework.criticalCouplingValue
  renormalizedShear := framework.renormalizedShearValue
  renormalizedLambda := framework.renormalizedLambdaValue
  latticeSpacingAtTransition := framework.latticeSpacingAtTransitionValue
  boltzmannConstant := framework.boltzmannConstantValue
  meltingTemperature := framework.meltingTemperatureValue

def EquationsThreeThroughFiveRecursionFormulaAt
    (framework : MeltingFramework T) : Prop :=
  framework.selectedHalperinNelsonFormulaReadout
    |>.EquationsThreeThroughFiveAndCouplingAt

def CriticalCouplingAndEquationSevenFormulaAt
    (framework : MeltingFramework T) : Prop :=
  framework.selectedHalperinNelsonFormulaReadout
    |>.CriticalCouplingAndEquationSevenAt

def DislocationRGCalculation (framework : MeltingFramework T) : Prop :=
  framework.SmoothSolidResult ->
    framework.recursionCalculatedThroughQuadraticFugacity
        framework.elasticCoupling framework.dislocationFugacity /\
      framework.couplingFlowsToZero
        framework.dislocationFugacity framework.lowTemperature /\
      framework.couplingFlowsLarge
        framework.dislocationFugacity framework.aboveMelting /\
      framework.couplingFlowsToZero
        framework.elasticCoupling framework.aboveMelting /\
      framework.EquationsThreeThroughFiveRecursionFormulaAt

theorem
    dislocation_rg_calculation_retains_equations_three_through_five
    (framework : MeltingFramework T)
    (smoothResult : framework.SmoothSolidResult)
    (calculation : framework.DislocationRGCalculation) :
    framework.EquationsThreeThroughFiveRecursionFormulaAt := by
  rcases calculation smoothResult with
    ⟨_recursion, _lowFugacity, _highFugacity, _elasticLoss, formulas⟩
  exact formulas

def DislocationUnbindingResult (framework : MeltingFramework T) : Prop :=
  framework.defectPairsUnbind framework.dislocation
      framework.aboveMelting /\
    framework.freeDefectDensityPositive framework.dislocation
      framework.aboveMelting /\
    framework.exponentialDecay framework.translationalCorrelation
      framework.orientationalLiquidCrystal framework.aboveMelting /\
    framework.structureFactorFiniteAtBraggPoints framework.aboveMelting /\
    framework.lameCoefficientsVanishAtLongWavelength
      framework.aboveMelting /\
    framework.powerLawDecay framework.sixfoldOrientationalCorrelation
      framework.orientationalLiquidCrystal framework.aboveMelting /\
    framework.phaseOccursIn framework.orientationalLiquidCrystal
      framework.aboveMelting framework.smoothSubstrate /\
    framework.phaseIdentifiedAsLiquidCrystal
      framework.orientationalLiquidCrystal

def DislocationUnbindingBridge (framework : MeltingFramework T) : Prop :=
  framework.couplingFlowsLarge
      framework.dislocationFugacity framework.aboveMelting ->
    framework.couplingFlowsToZero
        framework.elasticCoupling framework.aboveMelting ->
      framework.defectPairsUnbind
          framework.dislocation framework.aboveMelting /\
        framework.freeDefectDensityPositive
          framework.dislocation framework.aboveMelting /\
        framework.exponentialDecay framework.translationalCorrelation
          framework.orientationalLiquidCrystal framework.aboveMelting /\
        framework.structureFactorFiniteAtBraggPoints
          framework.aboveMelting /\
        framework.lameCoefficientsVanishAtLongWavelength
          framework.aboveMelting /\
        framework.powerLawDecay framework.sixfoldOrientationalCorrelation
          framework.orientationalLiquidCrystal framework.aboveMelting /\
        framework.phaseOccursIn framework.orientationalLiquidCrystal
          framework.aboveMelting framework.smoothSubstrate /\
        framework.phaseIdentifiedAsLiquidCrystal
          framework.orientationalLiquidCrystal

theorem smooth_solid_and_rg_realize_shared_bound_defect_phase
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (smoothCalculation : framework.SmoothSolidCalculation)
    (rg : framework.DislocationRGCalculation) :
    framework.toDefectUnbindingTransitionContext
      |>.SelectedBoundDefectPhaseAt framework.defectUnbindingModel := by
  have smooth :=
    framework
      |>.bound_dislocations_yield_the_smooth_solid_long_wavelength_structure
        setup smoothCalculation
  let shared := framework.toDefectUnbindingTransitionContext
  have rgResult := rg smooth
  apply
    shared.selected_semantics_and_context_bound_phase_establish_model_bound_phase
      framework.defect_unbinding_model_retains_paper_semantics
  exact
    ⟨setup.1, setup.2.2.2.1, smooth.2.2.1, rgResult.2.1,
      setup.2.2.2.2⟩

theorem dislocation_rg_realizes_shared_unbinding_flow_calculation
    (framework : MeltingFramework T)
    (smoothResult : framework.SmoothSolidResult)
    (rg : framework.DislocationRGCalculation) :
    framework.toDefectUnbindingTransitionContext
      |>.UnbindingFlowCalculationAt framework.defectUnbindingModel :=
  let rgResult := rg smoothResult
  ⟨rgResult.2.2.1, rgResult.2.2.2.1⟩

theorem paper_bridge_realizes_shared_unbinding_interpretation
    (framework : MeltingFramework T)
    (bridge : framework.DislocationUnbindingBridge) :
    framework.toDefectUnbindingTransitionContext
      |>.UnbindingInterpretationBridgeAt framework.defectUnbindingModel := by
  intro fugacityGrowth stiffnessLoss
  have result := bridge fugacityGrowth stiffnessLoss
  exact
    ⟨result.1, result.2.2.2.2.2.2.1,
      result.2.2.2.2.1⟩

theorem dislocation_inputs_make_shared_unbinding_route_applicable
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (smoothCalculation : framework.SmoothSolidCalculation)
    (rg : framework.DislocationRGCalculation)
    (bridge : framework.DislocationUnbindingBridge) :
    framework.toDefectUnbindingTransitionContext
      |>.DefectUnbindingRouteApplicableAt framework.defectUnbindingModel := by
  let shared := framework.toDefectUnbindingTransitionContext
  have smoothResult :=
    framework
      |>.bound_dislocations_yield_the_smooth_solid_long_wavelength_structure
        setup smoothCalculation
  exact
    shared.setup_calculation_and_bridge_make_unbinding_route_applicable
      (framework.smooth_solid_and_rg_realize_shared_bound_defect_phase
        setup smoothCalculation rg)
      (framework.dislocation_rg_realizes_shared_unbinding_flow_calculation
        smoothResult rg)
      (framework.paper_bridge_realizes_shared_unbinding_interpretation bridge)

theorem dislocation_route_realizes_shared_defect_unbinding_transition
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (smoothCalculation : framework.SmoothSolidCalculation)
    (rg : framework.DislocationRGCalculation)
    (bridge : framework.DislocationUnbindingBridge) :
    framework.toDefectUnbindingTransitionContext
      |>.EstablishedDefectUnbindingTransitionAt
        framework.defectUnbindingModel := by
  let shared := framework.toDefectUnbindingTransitionContext
  exact
    shared.applicable_route_establishes_defect_unbinding_transition
      (framework.dislocation_inputs_make_shared_unbinding_route_applicable
        setup smoothCalculation rg bridge)

theorem dislocation_route_exhibits_nonvacuous_shared_defect_unbinding_transition
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (smoothCalculation : framework.SmoothSolidCalculation)
    (rg : framework.DislocationRGCalculation)
    (bridge : framework.DislocationUnbindingBridge) :
    framework.defectUnbindingModel
      |>.NonvacuousDefectUnbindingTransitionAt :=
  framework.toDefectUnbindingTransitionContext
    |>.established_transition_exhibits_nonvacuous_defect_unbinding_transition
      (framework
        |>.dislocation_route_realizes_shared_defect_unbinding_transition
          setup smoothCalculation rg bridge)

/--
Typed source token for the APS letter's cross-stage neutral/logarithmic/
quadratic-fugacity composition.
-/
inductive HalperinNelsonDefectCompositionDerivation where
  | neutralLogarithmicQuadraticFugacityHandoff
deriving DecidableEq, Repr

/--
The cross-stage source token retains the smooth-solid result, the actual
quadratic-fugacity recursion and equations (3)--(5), and the separate
unbinding bridge. It is not reconstructed from the three shared endpoints.
-/
def halperinNelsonDefectCompositionDerivationObtains
    (framework : MeltingFramework T) :
    HalperinNelsonDefectCompositionDerivation -> Prop
  | .neutralLogarithmicQuadraticFugacityHandoff =>
      framework.SmoothSolidResult ∧
        framework.DislocationRGCalculation ∧
          framework.DislocationUnbindingBridge ∧
            framework.recursionCalculatedThroughQuadraticFugacity
              framework.elasticCoupling framework.dislocationFugacity ∧
              framework.EquationsThreeThroughFiveRecursionFormulaAt

/--
The original vector-Burgers gas, finite-core logarithmic thermodynamics, and
quadratic-fugacity elastic recursion remain separate physical stages.
-/
def selectedNeutralLogarithmicDislocationHandoff
    (framework : MeltingFramework T) :
    PhysicsLogic.Framework.NeutralLogarithmicDefectUnbindingHandoff
      T.Description T.Phase T.Regime T.Defect T.Defect T.Defect T.Coupling
    where
  neutralConfiguration := framework.toNeutralDefectConfigurationContext
  thermodynamics := framework.toLogarithmicDefectThermodynamicsContext
  transitionModel := framework.defectUnbindingModel
  neutralDefectMatchesThermodynamicSpeciesAt :=
    fun neutral thermodynamic => neutral = thermodynamic
  thermodynamicSpeciesMatchesUnbindingDefectAt :=
    fun thermodynamic dislocation => thermodynamic = dislocation
  neutralLogarithmicUnbindingCalculationAt :=
    fun neutral thermodynamics transition =>
      neutral.chargeRank = 2 ∧
        neutral.charges = framework.selectedBurgersCharges ∧
          thermodynamics.coreEnergy = framework.dislocationCoreEnergyValue ∧
            thermodynamics.bareBindingCoefficient =
                framework.bareDislocationBindingCoefficientValue ∧
              thermodynamics.screenedBindingCoefficient =
                  framework.screenedDislocationBindingCoefficientValue ∧
                transition.orderedRegime = framework.lowTemperature ∧
                  transition.unboundRegime = framework.aboveMelting ∧
                    framework.SmoothSolidResult ∧
                      framework.DislocationRGCalculation ∧
                        framework.DislocationUnbindingBridge ∧
                          framework.recursionCalculatedThroughQuadraticFugacity
                            framework.elasticCoupling
                              framework.dislocationFugacity ∧
                            framework.EquationsThreeThroughFiveRecursionFormulaAt

/--
The APS letter's neutral vector dislocations and screened logarithmic
thermodynamics reach melting only through its actual quadratic-fugacity elastic
recursion, displayed equations (3)-(5), and independent unbinding bridge.
-/
theorem
    quadratic_fugacity_dislocations_realize_composed_defect_unbinding
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (smoothCalculation : framework.SmoothSolidCalculation)
    (rg : framework.DislocationRGCalculation)
    (bridge : framework.DislocationUnbindingBridge) :
    framework.selectedNeutralLogarithmicDislocationHandoff
      |>.NonvacuousNeutralThermodynamicsGroundedDefectUnbindingAt := by
  have smoothResult :=
    framework.bound_dislocations_yield_the_smooth_solid_long_wavelength_structure
      setup smoothCalculation
  have recursion := rg smoothResult
  let handoff := framework.selectedNeutralLogarithmicDislocationHandoff
  apply
    handoff
      |>.neutral_thermodynamics_handoff_and_unbinding_transition_realize_composition
  · exact
      framework.smooth_solid_result_realizes_nonvacuous_neutral_dislocations
        setup smoothResult
  · exact
      framework
        |>.smooth_solid_result_realizes_nonvacuous_logarithmic_thermodynamics
          setup smoothResult
  · constructor
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        smoothResult, rg, bridge, recursion.1, recursion.2.2.2.2⟩
  · exact
      framework.dislocation_route_exhibits_nonvacuous_shared_defect_unbinding_transition
        setup smoothCalculation rg bridge

/--
The dislocation recursion and interpretation route realizes the shared
mechanistic explanation of defect unbinding and lost long-distance rigidity.
Elastic and correlation formulas remain paper-local.
-/
theorem dislocation_route_realizes_mechanistic_defect_unbinding_explanation
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (smoothCalculation : framework.SmoothSolidCalculation)
    (rg : framework.DislocationRGCalculation)
    (bridge : framework.DislocationUnbindingBridge) :
    framework.defectUnbindingModel
      |>.DirectMechanisticDefectUnbindingExplanationAt :=
  framework.toDefectUnbindingTransitionContext
    |>.established_transition_realizes_mechanistic_explanation
      (framework
        |>.dislocation_route_realizes_shared_defect_unbinding_transition
          setup smoothCalculation rg bridge)

theorem established_dislocation_transition_realizes_every_shared_claim
    (framework : MeltingFramework T)
    (established :
      framework.toDefectUnbindingTransitionContext
        |>.EstablishedDefectUnbindingTransitionAt
          framework.defectUnbindingModel) :
    ∀ claim,
      framework.toDefectUnbindingTransitionContext
        |>.DefectUnbindingClaimHoldsAt
          framework.defectUnbindingModel claim :=
  framework.toDefectUnbindingTransitionContext
    |>.established_transition_realizes_every_shared_claim
      framework.defectUnbindingModel established

/--
The selected two-dimensional triangular system and smooth substrate ground
the exact model once the ordered bound-dislocation phase is inhabited, without
assuming the unbinding flow, interpretation bridge, or melting conclusion.
-/
theorem defect_unbinding_model_inputs_establish_theory_model_grounding
    (framework : MeltingFramework T)
    (selectedBoundPhase :
      framework.toDefectUnbindingTransitionContext
        |>.SelectedBoundDefectPhaseAt framework.defectUnbindingModel)
    (twoDimensional :
      framework.twoDimensionalTriangularSystem
        framework.triangularSystemDescription)
    (substrate : framework.substrateSelected framework.smoothSubstrate) :
    framework.toDefectUnbindingTransitionContext
      |>.TheoryModelGroundingAt
        framework.toDefectUnbindingInterpretation
        .dislocationMediatedMeltingTheory
        .selectedTriangularTwoDimensionalSolid
        framework.defectUnbindingModel := by
  have theoryUse :
      framework.toDefectUnbindingInterpretation
        |>.theoryUsesDefectUnbindingModel
          .dislocationMediatedMeltingTheory framework.defectUnbindingModel :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      twoDimensional, substrate⟩
  have represents :
      framework.toDefectUnbindingInterpretation
        |>.defectUnbindingModelRepresentsWorld
          framework.defectUnbindingModel
          .selectedTriangularTwoDimensionalSolid :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      twoDimensional, substrate⟩
  apply
    framework.toDefectUnbindingTransitionContext
      |>.theory_model_inputs_establish_grounding
        framework.toDefectUnbindingInterpretation
        selectedBoundPhase
        theoryUse represents
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem dislocation_route_establishes_theory_model_grounded_transition
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (smoothCalculation : framework.SmoothSolidCalculation)
    (rg : framework.DislocationRGCalculation)
    (bridge : framework.DislocationUnbindingBridge) :
    framework.toDefectUnbindingTransitionContext
      |>.TheoryModelGroundedDefectUnbindingTransitionAt
        framework.toDefectUnbindingInterpretation
        .dislocationMediatedMeltingTheory
        .selectedTriangularTwoDimensionalSolid
        framework.defectUnbindingModel := by
  have established :=
    framework.dislocation_route_realizes_shared_defect_unbinding_transition
      setup smoothCalculation rg bridge
  exact
    framework.toDefectUnbindingTransitionContext
      |>.established_transition_and_grounding_establish_grounded_transition
        framework.toDefectUnbindingInterpretation established
        (framework
          |>.defect_unbinding_model_inputs_establish_theory_model_grounding
            (framework.smooth_solid_and_rg_realize_shared_bound_defect_phase
              setup smoothCalculation rg)
            setup.2.1 setup.2.2.1)

theorem grounded_dislocation_transition_transfers_every_shared_claim
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (smoothCalculation : framework.SmoothSolidCalculation)
    (rg : framework.DislocationRGCalculation)
    (bridge : framework.DislocationUnbindingBridge) :
    ∀ claim,
      (framework.toDefectUnbindingTransitionContext
        |>.toTheoryModelContext
          framework.toDefectUnbindingInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.defectUnbindingTheoryAt
            HalperinNelsonMeltingTheory.dislocationMediatedMeltingTheory
            framework.defectUnbindingModel)
          claim ()) ∧
        (framework.toDefectUnbindingTransitionContext
          |>.toTheoryModelContext
            framework.toDefectUnbindingInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.defectUnbindingWorldAt
              HalperinNelsonMeltingWorld.selectedTriangularTwoDimensionalSolid
              framework.defectUnbindingModel)
            claim ()) := by
  have grounded :=
    framework.dislocation_route_establishes_theory_model_grounded_transition
      setup smoothCalculation rg bridge
  exact
    framework.toDefectUnbindingTransitionContext
      |>.grounded_transition_transfers_all_claims_to_theory_and_world
        framework.toDefectUnbindingInterpretation grounded

theorem dislocation_rg_instability_yields_orientational_liquid_crystal
    (framework : MeltingFramework T)
    (smoothResult : framework.SmoothSolidResult)
    (calculation : framework.DislocationRGCalculation)
    (bridge : framework.DislocationUnbindingBridge) :
    framework.DislocationUnbindingResult := by
  have rgResult := calculation smoothResult
  exact bridge rgResult.2.2.1 rgResult.2.2.2.1

def CriticalBehaviorCalculation (framework : MeltingFramework T) : Prop :=
  framework.recursionCalculatedThroughQuadraticFugacity
      framework.elasticCoupling framework.dislocationFugacity ->
    framework.criticalCouplingEquals
        framework.elasticCoupling framework.sixteenPiCriticalValue /\
      framework.correlationLengthHasEssentialDivergence
        framework.aboveMelting /\
      framework.specificHeatHasOnlyEssentialSingularity
        framework.aboveMelting /\
      framework.renormalizedElasticConstantsApproachFiniteLimit
        framework.lowTemperature /\
      framework.universalElasticRelationAtTransition
        framework.firstMeltingTransition /\
      framework.CriticalCouplingAndEquationSevenFormulaAt /\
      framework.SelectedPrintedEssentialMeltingLengthAt

theorem recursion_analysis_yields_critical_melting_behavior
    (framework : MeltingFramework T)
    (smoothResult : framework.SmoothSolidResult)
    (rg : framework.DislocationRGCalculation)
    (calculation : framework.CriticalBehaviorCalculation) :
    framework.criticalCouplingEquals
        framework.elasticCoupling framework.sixteenPiCriticalValue /\
      framework.correlationLengthHasEssentialDivergence
        framework.aboveMelting /\
      framework.specificHeatHasOnlyEssentialSingularity
        framework.aboveMelting /\
      framework.renormalizedElasticConstantsApproachFiniteLimit
        framework.lowTemperature /\
      framework.universalElasticRelationAtTransition
        framework.firstMeltingTransition /\
      framework.SelectedPrintedEssentialMeltingLengthAt := by
  rcases calculation (rg smoothResult).1 with
    ⟨criticalCoupling, correlationLength, specificHeat, finiteLimit,
      universalRelation, _formula, source⟩
  exact
    ⟨criticalCoupling, correlationLength, specificHeat, finiteLimit,
      universalRelation, source⟩

theorem
    critical_calculation_retains_critical_coupling_and_equation_seven
    (framework : MeltingFramework T)
    (smoothResult : framework.SmoothSolidResult)
    (rg : framework.DislocationRGCalculation)
    (calculation : framework.CriticalBehaviorCalculation) :
    framework.CriticalCouplingAndEquationSevenFormulaAt := by
  rcases calculation (rg smoothResult).1 with
    ⟨_criticalCoupling, _correlationLength, _specificHeat, _finiteLimit,
      _universalRelation, formulas, _source⟩
  exact formulas

theorem critical_route_retains_essential_singularity_and_non_kt_exponent
    (framework : MeltingFramework T)
    (smoothResult : framework.SmoothSolidResult)
    (rg : framework.DislocationRGCalculation)
    (calculation : framework.CriticalBehaviorCalculation) :
    framework.SelectedPrintedEssentialMeltingLengthAt := by
  rcases calculation (rg smoothResult).1 with
    ⟨_, _, _, _, _, _, source⟩
  exact source

def OrientationalCalculation (framework : MeltingFramework T) : Prop :=
  framework.DislocationUnbindingResult ->
    framework.orientationalStiffnessInfiniteJustAboveMelting
        framework.orientationalStiffness /\
      framework.orientationalStiffnessDecreasesWithTemperature
        framework.orientationalStiffness /\
      framework.sixfoldExponentDeterminedByOrientationalStiffness
        framework.sixfoldOrientationalCorrelation
        framework.orientationalStiffness framework.intermediateTemperature /\
      framework.freeDislocationsScreenDisclinationBinding
        framework.intermediateTemperature /\
      framework.dislocationIsTightlyBoundDisclinationPair
        framework.dislocation framework.disclination /\
      framework.defectPairsUnbind framework.disclination
        framework.aboveOrientationalTransition /\
      framework.exponentialDecay framework.translationalCorrelation
        framework.isotropicFluid framework.aboveOrientationalTransition /\
      framework.exponentialDecay framework.sixfoldOrientationalCorrelation
        framework.isotropicFluid framework.aboveOrientationalTransition /\
      framework.phaseOccursIn framework.isotropicFluid
        framework.aboveOrientationalTransition framework.smoothSubstrate /\
      framework.phaseIsomorphicToTwoDimensionalSuperfluid
        framework.orientationalLiquidCrystal /\
      framework.defectPlaysVortexRole framework.disclination
        framework.orientationalLiquidCrystal /\
      framework.SelectedPrintedHexaticSixfoldCorrelationsAt

def OrientationalTransitionExpectation
    (framework : MeltingFramework T) : Prop :=
  framework.sameUniversalityClassExpected
      framework.orientationalLiquidCrystal /\
    framework.orientationalExponentExpected
      framework.sixfoldOrientationalCorrelation framework.quarterExponent
        framework.orientationalTransition

theorem disclination_unbinding_yields_isotropic_fluid_with_separate_expectations
    (framework : MeltingFramework T)
    (dislocationResult : framework.DislocationUnbindingResult)
    (calculation : framework.OrientationalCalculation)
    (expectation : framework.OrientationalTransitionExpectation) :
    framework.orientationalStiffnessInfiniteJustAboveMelting
        framework.orientationalStiffness /\
      framework.orientationalStiffnessDecreasesWithTemperature
        framework.orientationalStiffness /\
      framework.sixfoldExponentDeterminedByOrientationalStiffness
        framework.sixfoldOrientationalCorrelation
        framework.orientationalStiffness framework.intermediateTemperature /\
      framework.defectPairsUnbind framework.disclination
        framework.aboveOrientationalTransition /\
      framework.exponentialDecay framework.translationalCorrelation
        framework.isotropicFluid framework.aboveOrientationalTransition /\
      framework.exponentialDecay framework.sixfoldOrientationalCorrelation
        framework.isotropicFluid framework.aboveOrientationalTransition /\
      framework.phaseOccursIn framework.isotropicFluid
        framework.aboveOrientationalTransition framework.smoothSubstrate /\
      framework.phaseIsomorphicToTwoDimensionalSuperfluid
        framework.orientationalLiquidCrystal /\
      framework.defectPlaysVortexRole framework.disclination
        framework.orientationalLiquidCrystal /\
      framework.freeDislocationsScreenDisclinationBinding
        framework.intermediateTemperature /\
      framework.dislocationIsTightlyBoundDisclinationPair
        framework.dislocation framework.disclination /\
      framework.OrientationalTransitionExpectation /\
      framework.SelectedPrintedHexaticSixfoldCorrelationsAt := by
  rcases calculation dislocationResult with
    ⟨stiffnessInfinite, stiffnessDecreases, exponentRelation,
      screening, boundPair, unbinding, translationalDecay,
      orientationalDecay, isotropicPhase, superfluidAnalogy, vortexRole,
      source⟩
  exact
    ⟨stiffnessInfinite, stiffnessDecreases, exponentRelation,
      unbinding, translationalDecay, orientationalDecay, isotropicPhase,
      superfluidAnalogy, vortexRole, screening, boundPair, expectation,
      source⟩

theorem orientational_route_retains_sixfold_correlations_and_distinct_defects
    (framework : MeltingFramework T)
    (dislocationResult : framework.DislocationUnbindingResult)
    (calculation : framework.OrientationalCalculation) :
    framework.SelectedPrintedHexaticSixfoldCorrelationsAt := by
  rcases calculation dislocationResult with
    ⟨_, _, _, _, _, _, _, _, _, _, _, source⟩
  exact source

def PeriodicSubstrateCalculation (framework : MeltingFramework T) : Prop :=
  framework.substrateSelected framework.periodicSubstrate ->
    framework.DislocationUnbindingResult ->
      framework.phaseOccursIn framework.epitaxialSolid
          framework.lowTemperature framework.periodicSubstrate /\
        framework.phaseOccursIn framework.floatingSolid
          framework.intermediateTemperature framework.periodicSubstrate /\
        framework.floatingSolidHasPowerLawBraggSingularities
          framework.floatingSolid /\
        framework.epitaxialSolidHasSubstrateBraggPeaks
          framework.epitaxialSolid /\
        framework.substratePerturbationRelevant framework.lowTemperature /\
        framework.directEpitaxialToFluidTransition
          framework.epitaxialSolid framework.isotropicFluid /\
        framework.stableAgainstSubstrateAndDislocationPerturbations
          framework.intermediateTemperature /\
        framework.floatingTransitionsAreDual
          framework.floatingSolid framework.epitaxialSolid /\
        Not (framework.transitionNatureEstablishedAwayFromDualPoint
          framework.epitaxialSolid framework.floatingSolid) /\
        framework.floatingToFluidQualitativelyMatchesDislocationUnbinding
          framework.floatingSolid framework.isotropicFluid /\
        framework.substrateBiasAltersOrientationalTransition
          framework.periodicSubstrate framework.orientationalLiquidCrystal /\
        framework.SelectedPrintedFloatingAndPinnedSubstrateTestsAt

theorem periodic_substrate_yields_floating_and_epitaxial_phase_alternatives
    (framework : MeltingFramework T)
    (substrate : framework.substrateSelected framework.periodicSubstrate)
    (dislocationResult : framework.DislocationUnbindingResult)
    (calculation : framework.PeriodicSubstrateCalculation) :
    framework.phaseOccursIn framework.epitaxialSolid
        framework.lowTemperature framework.periodicSubstrate /\
      framework.phaseOccursIn framework.floatingSolid
        framework.intermediateTemperature framework.periodicSubstrate /\
      framework.floatingSolidHasPowerLawBraggSingularities
        framework.floatingSolid /\
      framework.epitaxialSolidHasSubstrateBraggPeaks
        framework.epitaxialSolid /\
      framework.substratePerturbationRelevant framework.lowTemperature /\
      framework.directEpitaxialToFluidTransition
        framework.epitaxialSolid framework.isotropicFluid /\
      framework.stableAgainstSubstrateAndDislocationPerturbations
        framework.intermediateTemperature /\
      framework.floatingTransitionsAreDual
        framework.floatingSolid framework.epitaxialSolid /\
      Not (framework.transitionNatureEstablishedAwayFromDualPoint
        framework.epitaxialSolid framework.floatingSolid) /\
      framework.floatingToFluidQualitativelyMatchesDislocationUnbinding
        framework.floatingSolid framework.isotropicFluid /\
      framework.substrateBiasAltersOrientationalTransition
        framework.periodicSubstrate framework.orientationalLiquidCrystal /\
      framework.SelectedPrintedFloatingAndPinnedSubstrateTestsAt :=
  calculation substrate dislocationResult

theorem substrate_route_retains_both_independent_floating_stability_tests
    (framework : MeltingFramework T)
    (substrate : framework.substrateSelected framework.periodicSubstrate)
    (dislocationResult : framework.DislocationUnbindingResult)
    (calculation : framework.PeriodicSubstrateCalculation) :
    framework.SelectedPrintedFloatingAndPinnedSubstrateTestsAt := by
  rcases calculation substrate dislocationResult with
    ⟨_, _, _, _, _, _, _, _, _, _, _, source⟩
  exact source

def PerturbativeScopeSetup (framework : MeltingFramework T) : Prop :=
  framework.toValidityContext.validAt
      framework.perturbativeDescription framework.perturbativeFugacityRegime /\
    framework.perturbativeInDislocationFugacity
      framework.perturbativeDescription /\
    framework.theoryStableAndSelfConsistent
      framework.perturbativeDescription

theorem perturbative_setup_realizes_regime_validity
    (framework : MeltingFramework T)
    (scope : framework.PerturbativeScopeSetup) :
    framework.toValidityContext.validAt
      framework.perturbativeDescription framework.perturbativeFugacityRegime :=
  scope.1

def ScopeAssessment (framework : MeltingFramework T) : Prop :=
  Not (framework.otherMeltingMechanismsRuledOut
      framework.perturbativeDescription) /\
    framework.firstOrderMeltingPossible framework.perturbativeDescription /\
    framework.prematureDisclinationUnbindingPossible
      framework.disclination framework.dislocation /\
    Not (framework.detailedDerivationContainedInLetter
      framework.perturbativeDescription)

theorem paper_scope_retains_perturbative_validity_and_open_alternatives
    (framework : MeltingFramework T)
    (scope : framework.PerturbativeScopeSetup)
    (assessment : framework.ScopeAssessment) :
    framework.toValidityContext.validAt
        framework.perturbativeDescription framework.perturbativeFugacityRegime /\
      framework.perturbativeInDislocationFugacity
        framework.perturbativeDescription /\
      framework.theoryStableAndSelfConsistent
        framework.perturbativeDescription /\
      Not (framework.otherMeltingMechanismsRuledOut
        framework.perturbativeDescription) /\
      framework.firstOrderMeltingPossible framework.perturbativeDescription /\
      framework.prematureDisclinationUnbindingPossible
        framework.disclination framework.dislocation /\
      Not (framework.detailedDerivationContainedInLetter
        framework.perturbativeDescription) := by
  exact
    ⟨framework.perturbative_setup_realizes_regime_validity scope,
      scope.2.1, scope.2.2, assessment.1, assessment.2.1,
      assessment.2.2.1, assessment.2.2.2⟩

/-!
Halperin-Nelson's source route starts from a smooth triangular solid,
decomposes elasticity into phonon and dislocation parts with lattice Burgers
vectors and vector neutrality, computes the recursion through quadratic order
in fugacity, and interprets its high-temperature instability as dislocation
unbinding. The explicit perturbative scope remains part of the source.
-/
def halperinNelsonDefectUnbindingDerivationObtains
    (framework : MeltingFramework T) :
    HalperinNelsonDefectUnbindingDerivation -> Prop
  | .smoothElasticDislocationDecompositionAndQuadraticFugacityRecursion =>
      framework.SmoothSolidSetup ∧
        framework.SmoothSolidCalculation ∧
          framework.DislocationRGCalculation ∧
            framework.DislocationUnbindingBridge ∧
              framework.PerturbativeScopeSetup

/-!
The original elastic-decomposition and quadratic-fugacity premises realize a
source-sensitive mechanism without accepting the established shared
transition or its ordinary mechanistic explanation.
-/
theorem
    quadratic_fugacity_dislocation_rg_realizes_source_mechanistic_defect_unbinding_explanation
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (smoothCalculation : framework.SmoothSolidCalculation)
    (rg : framework.DislocationRGCalculation)
    (bridge : framework.DislocationUnbindingBridge)
    (perturbativeScope : framework.PerturbativeScopeSetup) :
    framework.defectUnbindingModel
      |>.DirectSourceMechanisticDefectUnbindingExplanationAt
        .smoothElasticDislocationDecompositionAndQuadraticFugacityRecursion
          framework.halperinNelsonDefectUnbindingDerivationObtains := by
  have route :=
    framework.dislocation_inputs_make_shared_unbinding_route_applicable
      setup smoothCalculation rg bridge
  have sourceRealized :
      framework.halperinNelsonDefectUnbindingDerivationObtains
        .smoothElasticDislocationDecompositionAndQuadraticFugacityRecursion :=
    ⟨setup, smoothCalculation, rg, bridge, perturbativeScope⟩
  exact
    framework.toDefectUnbindingTransitionContext
      |>.source_derivation_and_applicable_route_realize_source_mechanistic_defect_unbinding_explanation
        .smoothElasticDislocationDecompositionAndQuadraticFugacityRecursion
          framework.halperinNelsonDefectUnbindingDerivationObtains
            sourceRealized route

/--
The source-sensitive composition retains the smooth-solid neutral pair,
finite-core logarithmic competition, quadratic-fugacity transition route, and
their paper-local handoff as four separately typed source obligations.
-/
theorem
    quadratic_fugacity_dislocations_realize_source_sensitive_composed_defect_unbinding
    (framework : MeltingFramework T)
    (setup : framework.SmoothSolidSetup)
    (smoothCalculation : framework.SmoothSolidCalculation)
    (rg : framework.DislocationRGCalculation)
    (bridge : framework.DislocationUnbindingBridge)
    (perturbativeScope : framework.PerturbativeScopeSetup) :
    framework.selectedNeutralLogarithmicDislocationHandoff
      |>.SourceSensitiveNeutralThermodynamicsGroundedDefectUnbindingAt
        .smoothSolidBurgersPair
          (framework.halperinNelsonNeutralDefectDerivationObtains)
            .smoothSolidFiniteCoreCompetition
              (framework.halperinNelsonLogarithmicDefectDerivationObtains)
              .smoothElasticDislocationDecompositionAndQuadraticFugacityRecursion
                (framework.halperinNelsonDefectUnbindingDerivationObtains)
                .neutralLogarithmicQuadraticFugacityHandoff
                  (framework.halperinNelsonDefectCompositionDerivationObtains) := by
  have smoothResult :=
    framework.bound_dislocations_yield_the_smooth_solid_long_wavelength_structure
      setup smoothCalculation
  have recursion := rg smoothResult
  let handoff := framework.selectedNeutralLogarithmicDislocationHandoff
  apply
    handoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_composition
  · exact
      framework.quadratic_fugacity_dislocations_realize_composed_defect_unbinding
        setup smoothCalculation rg bridge
  · exact
      framework
        |>.smooth_solid_result_realizes_source_structural_neutral_defect_configuration_explanation
          setup smoothResult
  · exact
      framework
        |>.smooth_solid_result_realizes_source_structural_logarithmic_defect_thermodynamics_explanation
          setup smoothResult
  · exact
      framework
        |>.quadratic_fugacity_dislocation_rg_realizes_source_mechanistic_defect_unbinding_explanation
          setup smoothCalculation rg bridge perturbativeScope
  · exact ⟨smoothResult, rg, bridge, recursion.1, recursion.2.2.2.2⟩

namespace Countermodels
structure ReducedOrientationalTransitionReadout where
  orientationalStiffnessValue : Real
  calculatedSixfoldExponentValue : Real
  expectedTransitionExponentValue : Real

def ReducedOrientationalTransitionReadout.HasCalculatedStiffnessRelation
    (readout : ReducedOrientationalTransitionReadout) : Prop :=
  0 < readout.orientationalStiffnessValue ∧
    readout.calculatedSixfoldExponentValue *
        readout.orientationalStiffnessValue = 1

def ReducedOrientationalTransitionReadout.HasQuarterTransitionExponent
    (readout : ReducedOrientationalTransitionReadout) : Prop :=
  readout.calculatedSixfoldExponentValue =
    readout.expectedTransitionExponentValue

noncomputable def stiffnessRelationWithoutQuarterTransition :
    ReducedOrientationalTransitionReadout where
  orientationalStiffnessValue := 8
  calculatedSixfoldExponentValue := (1 : Real) / 8
  expectedTransitionExponentValue := (1 : Real) / 4

theorem stiffness_relation_does_not_supply_quarter_transition_expectation :
    stiffnessRelationWithoutQuarterTransition.HasCalculatedStiffnessRelation ∧
      ¬stiffnessRelationWithoutQuarterTransition.HasQuarterTransitionExponent := by
  norm_num [
    ReducedOrientationalTransitionReadout.HasCalculatedStiffnessRelation,
    ReducedOrientationalTransitionReadout.HasQuarterTransitionExponent,
    stiffnessRelationWithoutQuarterTransition]

structure ReducedMeltingScopeReadout where
  dislocationFugacityValue : Real
  perturbativeFugacityThresholdValue : Real
  freeDislocationCount : Nat
  freeDisclinationCount : Nat
  competingFirstOrderLatentHeatValue : Real

def ReducedMeltingScopeReadout.HasControlledDislocationUnbinding
    (readout : ReducedMeltingScopeReadout) : Prop :=
  0 < readout.dislocationFugacityValue ∧
    readout.dislocationFugacityValue <
      readout.perturbativeFugacityThresholdValue ∧
        0 < readout.freeDislocationCount

def ReducedMeltingScopeReadout.HasFreeDisclinationTransition
    (readout : ReducedMeltingScopeReadout) : Prop :=
  0 < readout.freeDisclinationCount

def ReducedMeltingScopeReadout.ExcludesCompetingFirstOrderMelting
    (readout : ReducedMeltingScopeReadout) : Prop :=
  readout.competingFirstOrderLatentHeatValue = 0

noncomputable def controlledDislocationsWithOpenAlternativeMelting :
    ReducedMeltingScopeReadout where
  dislocationFugacityValue := (1 : Real) / 10
  perturbativeFugacityThresholdValue := 1
  freeDislocationCount := 1
  freeDisclinationCount := 0
  competingFirstOrderLatentHeatValue := 1

theorem dislocation_unbinding_does_not_supply_disclination_unbinding :
    controlledDislocationsWithOpenAlternativeMelting.HasControlledDislocationUnbinding ∧
      ¬controlledDislocationsWithOpenAlternativeMelting.HasFreeDisclinationTransition := by
  norm_num [
    ReducedMeltingScopeReadout.HasControlledDislocationUnbinding,
    ReducedMeltingScopeReadout.HasFreeDisclinationTransition,
    controlledDislocationsWithOpenAlternativeMelting]

theorem perturbative_dislocation_control_does_not_exclude_first_order_melting :
    controlledDislocationsWithOpenAlternativeMelting.HasControlledDislocationUnbinding ∧
      ¬controlledDislocationsWithOpenAlternativeMelting.ExcludesCompetingFirstOrderMelting := by
  norm_num [
    ReducedMeltingScopeReadout.HasControlledDislocationUnbinding,
    ReducedMeltingScopeReadout.ExcludesCompetingFirstOrderMelting,
    controlledDislocationsWithOpenAlternativeMelting]

def HasIntegerTriangularBurgersAssignment
    (readout : TriangularBurgersNeutralityReadout) : Prop :=
  readout.positiveBurgersXValue =
      (readout.positiveFirstCoefficientValue : Real) *
        readout.firstBasisXValue +
      (readout.positiveSecondCoefficientValue : Real) *
        readout.secondBasisXValue /\
    readout.negativeBurgersXValue =
        (readout.negativeFirstCoefficientValue : Real) *
          readout.firstBasisXValue +
        (readout.negativeSecondCoefficientValue : Real) *
          readout.secondBasisXValue /\
      readout.netBurgersXValue =
        readout.positiveBurgersXValue + readout.negativeBurgersXValue

def HasZeroNetBurgersCharge
    (readout : TriangularBurgersNeutralityReadout) : Prop :=
  readout.netBurgersXValue = 0 /\ readout.netBurgersYValue = 0

def HasPositiveDislocationCoreEnergy
    (readout : TriangularBurgersNeutralityReadout) : Prop :=
  0 < readout.dislocationCoreEnergyValue

noncomputable def nonneutralIntegerTriangularDislocations :
    TriangularBurgersNeutralityReadout :=
  { TriangularBurgersNeutralityReadout.physicalNeutralTriangularDislocations with
    negativeFirstCoefficientValue := 1
    negativeBurgersXValue := 1
    netBurgersXValue := 2 }

theorem integer_triangular_burgers_vectors_do_not_supply_charge_neutrality :
    HasIntegerTriangularBurgersAssignment
        nonneutralIntegerTriangularDislocations /\
      ¬HasZeroNetBurgersCharge nonneutralIntegerTriangularDislocations := by
  norm_num [HasIntegerTriangularBurgersAssignment, HasZeroNetBurgersCharge,
    nonneutralIntegerTriangularDislocations,
    TriangularBurgersNeutralityReadout.physicalNeutralTriangularDislocations]

theorem positive_dislocation_core_energy_does_not_supply_charge_neutrality :
    HasPositiveDislocationCoreEnergy
        nonneutralIntegerTriangularDislocations /\
      ¬HasZeroNetBurgersCharge nonneutralIntegerTriangularDislocations := by
  constructor
  · exact Real.log_pos (by norm_num)
  · norm_num [HasZeroNetBurgersCharge,
      nonneutralIntegerTriangularDislocations,
      TriangularBurgersNeutralityReadout.physicalNeutralTriangularDislocations]

structure NeutralChargeDefectPopulationReadout where
  netBurgersXValue : Real
  netBurgersYValue : Real
  freeDislocationCount : Nat

def HasNeutralBurgersPopulation
    (readout : NeutralChargeDefectPopulationReadout) : Prop :=
  readout.netBurgersXValue = 0 /\ readout.netBurgersYValue = 0

def HasOnlyBoundDislocations
    (readout : NeutralChargeDefectPopulationReadout) : Prop :=
  readout.freeDislocationCount = 0

noncomputable def neutralPopulationWithFreeDislocations :
    NeutralChargeDefectPopulationReadout where
  netBurgersXValue := 0
  netBurgersYValue := 0
  freeDislocationCount := 2

theorem global_burgers_neutrality_does_not_require_bound_dislocation_pairs :
    HasNeutralBurgersPopulation neutralPopulationWithFreeDislocations /\
      ¬HasOnlyBoundDislocations neutralPopulationWithFreeDislocations := by
  norm_num [HasNeutralBurgersPopulation, HasOnlyBoundDislocations,
    neutralPopulationWithFreeDislocations]

def HasNonzeroDislocationFugacity
    (readout : HalperinNelsonFormulaReadout) : Prop :=
  0 < readout.fugacity

def HasPerturbativelySmallDislocationFugacity
    (readout : HalperinNelsonFormulaReadout) : Prop :=
  readout.fugacity < 1

def HasPositiveQuadraticShearCorrection
    (readout : HalperinNelsonFormulaReadout) : Prop :=
  0 < readout.reducedShearInverseScaleDerivative

noncomputable def uncontrolledLargeFugacityCrystal :
    HalperinNelsonFormulaReadout :=
  { HalperinNelsonFormulaReadout.physicalQuadraticFugacityCrystal with
    fugacity := 2 }

noncomputable def crystalWithIndependentWrongBulkFlow :
    HalperinNelsonFormulaReadout :=
  { HalperinNelsonFormulaReadout.physicalQuadraticFugacityCrystal with
    reducedShearPlusLambdaInverseScaleDerivative := 0 }

noncomputable def crystalWithIndependentWrongFugacityFlow :
    HalperinNelsonFormulaReadout :=
  { HalperinNelsonFormulaReadout.physicalQuadraticFugacityCrystal with
    fugacityScaleDerivative := 0 }

theorem zero_fugacity_fixed_point_does_not_supply_a_nonzero_shear_correction :
    (HalperinNelsonFormulaReadout.physicalCriticalTriangularCrystal
      |>.EquationsThreeThroughFiveAndCouplingAt) /\
      ¬HasPositiveQuadraticShearCorrection
        HalperinNelsonFormulaReadout.physicalCriticalTriangularCrystal := by
  refine ⟨HalperinNelsonFormulaReadout.original_critical_crystal_realizes_the_source_elastic_jump.1,
    ?_⟩
  norm_num [HasPositiveQuadraticShearCorrection,
    HalperinNelsonFormulaReadout.physicalCriticalTriangularCrystal]

theorem positive_dislocation_fugacity_does_not_supply_perturbative_control :
    HasNonzeroDislocationFugacity uncontrolledLargeFugacityCrystal /\
      ¬HasPerturbativelySmallDislocationFugacity
        uncontrolledLargeFugacityCrystal := by
  norm_num [HasNonzeroDislocationFugacity,
    HasPerturbativelySmallDislocationFugacity,
    uncontrolledLargeFugacityCrystal]

theorem the_printed_shear_flow_does_not_supply_the_independent_bulk_flow :
    crystalWithIndependentWrongBulkFlow.EquationThreeReducedShearFlowAt /\
      ¬crystalWithIndependentWrongBulkFlow.EquationFourReducedBulkFlowAt := by
  have source :=
    HalperinNelsonFormulaReadout.original_nonzero_fugacity_realizes_all_three_bessel_recursions
  constructor
  · simpa [crystalWithIndependentWrongBulkFlow] using source.1.1
  · intro wrongBulk
    have wrongEquation := wrongBulk.2
    have correctEquation := source.1.2.1.2
    have zeroDerivative :
        HalperinNelsonFormulaReadout.physicalQuadraticFugacityCrystal.reducedShearPlusLambdaInverseScaleDerivative =
          0 := by
      exact correctEquation.trans
        (by simpa [crystalWithIndependentWrongBulkFlow] using
          wrongEquation.symm)
    have positiveDerivative :
        0 < HalperinNelsonFormulaReadout.physicalQuadraticFugacityCrystal.reducedShearPlusLambdaInverseScaleDerivative := by
      exact lt_trans source.2.2.1
        HalperinNelsonFormulaReadout.original_nonzero_fugacity_has_distinct_shear_and_bulk_recursions
    exact (ne_of_gt positiveDerivative) zeroDerivative

theorem the_two_elastic_flows_do_not_supply_the_independent_fugacity_flow :
    (crystalWithIndependentWrongFugacityFlow.EquationThreeReducedShearFlowAt /\
      crystalWithIndependentWrongFugacityFlow.EquationFourReducedBulkFlowAt) /\
      ¬crystalWithIndependentWrongFugacityFlow.EquationFiveFugacityFlowAt := by
  have source :=
    HalperinNelsonFormulaReadout.original_nonzero_fugacity_realizes_all_three_bessel_recursions
  constructor
  · constructor
    · simpa [crystalWithIndependentWrongFugacityFlow] using source.1.1
    · simpa [crystalWithIndependentWrongFugacityFlow] using source.1.2.1
  · intro wrongFugacity
    have wrongEquation := wrongFugacity.2
    have correctEquation := source.1.2.2.1.2
    have zeroDerivative :
        HalperinNelsonFormulaReadout.physicalQuadraticFugacityCrystal.fugacityScaleDerivative =
          0 := by
      exact correctEquation.trans
        (by simpa [crystalWithIndependentWrongFugacityFlow] using
          wrongEquation.symm)
    exact (ne_of_gt source.2.2.2) zeroDerivative

def HasExponentialTranslationalCorrelation
    (readout : SixfoldOrientationalCorrelationReadout) : Prop :=
  readout.translationalCorrelationValue =
    Real.exp
      (-(readout.selectedSeparationValue /
        readout.translationalCorrelationLengthValue))

def HasExponentialOrientationalCorrelation
    (readout : SixfoldOrientationalCorrelationReadout) : Prop :=
  readout.orientationalCorrelationValue =
    Real.exp
      (-(readout.selectedSeparationValue /
        readout.translationalCorrelationLengthValue))

def HasAlgebraicOrientationalCorrelation
    (readout : SixfoldOrientationalCorrelationReadout) : Prop :=
  0 < readout.sixfoldExponentValue /\
    readout.orientationalCorrelationValue =
      Real.exp
        (-(readout.sixfoldExponentValue *
          Real.log readout.selectedSeparationValue))

def HasTrueLongRangeOrientationalOrder
    (readout : SixfoldOrientationalCorrelationReadout) : Prop :=
  readout.sixfoldExponentValue = 0

def HasSixfoldRotationallyInvariantOrderParameter
    (readout : SixfoldOrientationalCorrelationReadout) : Prop :=
  readout.shiftedSixfoldOrderRealValue = readout.sixfoldOrderRealValue /\
    readout.shiftedSixfoldOrderImaginaryValue =
      readout.sixfoldOrderImaginaryValue

def HasFreeIntermediateDislocations
    (readout : SixfoldOrientationalCorrelationReadout) : Prop :=
  0 < readout.intermediateFreeDislocationCount

def HasFreeIntermediateDisclinations
    (readout : SixfoldOrientationalCorrelationReadout) : Prop :=
  0 < readout.intermediateFreeDisclinationCount

def HasPrintedSixfoldStiffnessRelation
    (readout : SixfoldOrientationalCorrelationReadout) : Prop :=
  readout.sixfoldExponentValue =
    18 * readout.boltzmannConstantValue *
      readout.intermediateTemperatureValue /
        (Real.pi * readout.orientationalStiffnessValue)

def HasExpectedQuarterExponentAtSelectedTemperature
    (readout : SixfoldOrientationalCorrelationReadout) : Prop :=
  readout.sixfoldExponentValue = readout.expectedTransitionExponentValue

theorem exponential_translational_decay_does_not_impose_exponential_hexatic_decay :
    HasExponentialTranslationalCorrelation
        SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic /\
      ¬HasExponentialOrientationalCorrelation
        SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic := by
  constructor
  · norm_num [HasExponentialTranslationalCorrelation,
      SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic]
  · intro exponential
    have exponentEquality := Real.exp_injective exponential
    have simplifiedEquality : -(Real.log 2 / 8) = -(2 : Real) := by
      simpa [SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic]
        using exponentEquality
    have logarithmBound :=
      Real.log_lt_sub_one_of_pos (x := (2 : Real))
        (by norm_num) (by norm_num)
    linarith

theorem algebraic_sixfold_order_does_not_supply_true_long_range_order :
    HasAlgebraicOrientationalCorrelation
        SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic /\
      ¬HasTrueLongRangeOrientationalOrder
        SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic := by
  norm_num [HasAlgebraicOrientationalCorrelation,
    HasTrueLongRangeOrientationalOrder,
    SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic]
  ring

theorem sixfold_rotational_invariance_does_not_unbind_disclinations :
    HasSixfoldRotationallyInvariantOrderParameter
        SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic /\
      ¬HasFreeIntermediateDisclinations
        SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic := by
  norm_num [HasSixfoldRotationallyInvariantOrderParameter,
    HasFreeIntermediateDisclinations,
    SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic]

theorem free_hexatic_dislocations_do_not_supply_free_disclinations :
    HasFreeIntermediateDislocations
        SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic /\
      ¬HasFreeIntermediateDisclinations
        SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic := by
  norm_num [HasFreeIntermediateDislocations,
    HasFreeIntermediateDisclinations,
    SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic]

theorem printed_hexatic_stiffness_does_not_imply_the_upper_transition_exponent :
    HasPrintedSixfoldStiffnessRelation
        SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic /\
      ¬HasExpectedQuarterExponentAtSelectedTemperature
        SixfoldOrientationalCorrelationReadout.physicalIntermediateHexatic := by
  have source :=
    SixfoldOrientationalCorrelationReadout.original_hexatic_has_sixfold_order_but_no_free_disclinations
  refine ⟨source.1.2.2.2.2.2.2.1, ?_⟩
  exact source.2

def HasSourceBoundedMeltingExponent
    (readout : EssentialMeltingCorrelationLengthReadout) : Prop :=
  readout.lowerExponentBoundValue < readout.exponentEstimateValue /\
    readout.exponentEstimateValue < readout.upperExponentBoundValue

def HasKosterlitzThoulessHalfExponent
    (readout : EssentialMeltingCorrelationLengthReadout) : Prop :=
  readout.exponentEstimateValue = (1 : Real) / 2

def HasExactTruncatedDecimalMeltingExponent
    (readout : EssentialMeltingCorrelationLengthReadout) : Prop :=
  readout.exponentEstimateValue = (44817 : Real) / 100000

noncomputable def alternateSourceCompatibleMeltingExponent :
    EssentialMeltingCorrelationLengthReadout :=
  { EssentialMeltingCorrelationLengthReadout.physicalEssentialMeltingLength with
    exponentEstimateValue := 448171 / 1000000 }

theorem the_source_melting_exponent_is_not_the_kt_half_exponent :
    HasSourceBoundedMeltingExponent
        EssentialMeltingCorrelationLengthReadout.physicalEssentialMeltingLength /\
      ¬HasKosterlitzThoulessHalfExponent
        EssentialMeltingCorrelationLengthReadout.physicalEssentialMeltingLength := by
  norm_num [HasSourceBoundedMeltingExponent,
    HasKosterlitzThoulessHalfExponent,
    EssentialMeltingCorrelationLengthReadout.physicalEssentialMeltingLength]

theorem the_printed_approximation_does_not_fix_its_truncated_decimal_exactly :
    HasSourceBoundedMeltingExponent alternateSourceCompatibleMeltingExponent /\
      ¬HasExactTruncatedDecimalMeltingExponent
        alternateSourceCompatibleMeltingExponent := by
  norm_num [HasSourceBoundedMeltingExponent,
    HasExactTruncatedDecimalMeltingExponent,
    alternateSourceCompatibleMeltingExponent,
    EssentialMeltingCorrelationLengthReadout.physicalEssentialMeltingLength]

noncomputable def irrelevantSubstrateWithUnstableElasticCoupling :
    PeriodicSubstrateRelevanceReadout :=
  { PeriodicSubstrateRelevanceReadout.physicalFloatingTriangularSolid with
    renormalizedElasticCouplingValue := 8 * Real.pi }

noncomputable def stableSignsWithIncorrectSubstrateEigenvalue :
    PeriodicSubstrateRelevanceReadout :=
  { PeriodicSubstrateRelevanceReadout.physicalFloatingTriangularSolid with
    reciprocalVectorExponentValue := 2 }

noncomputable def zeroAmplitudeSubstrateWithStableSigns :
    PeriodicSubstrateRelevanceReadout :=
  { PeriodicSubstrateRelevanceReadout.physicalFloatingTriangularSolid with
    substratePerturbationStrengthValue := 0 }

def HasNonzeroSubstratePerturbation
    (readout : PeriodicSubstrateRelevanceReadout) : Prop :=
  0 < readout.substratePerturbationStrengthValue

def HasShortCommensurateSubstrateVector
    (readout : PeriodicSubstrateRelevanceReadout) : Prop :=
  readout.shortestSubstrateReciprocalVectorValue <
    8 * Real.pi / readout.latticeSpacingValue

theorem substrate_irrelevance_does_not_supply_dislocation_stability :
    irrelevantSubstrateWithUnstableElasticCoupling.HasIrrelevantSubstratePerturbation /\
      ¬irrelevantSubstrateWithUnstableElasticCoupling.HasStableDislocationCoupling := by
  constructor
  · norm_num [PeriodicSubstrateRelevanceReadout.HasIrrelevantSubstratePerturbation,
      irrelevantSubstrateWithUnstableElasticCoupling,
      PeriodicSubstrateRelevanceReadout.physicalFloatingTriangularSolid]
  · intro stable
    have inequality := stable.2
    change 16 * Real.pi < 8 * Real.pi at inequality
    nlinarith [Real.pi_pos]

theorem dislocation_stability_does_not_make_a_commensurate_substrate_irrelevant :
    (PeriodicSubstrateRelevanceReadout.physicalCommensuratePinnedSolid
      |>.HasStableDislocationCoupling) /\
      ¬PeriodicSubstrateRelevanceReadout.HasIrrelevantSubstratePerturbation
        PeriodicSubstrateRelevanceReadout.physicalCommensuratePinnedSolid := by
  refine ⟨PeriodicSubstrateRelevanceReadout.original_commensurate_substrate_is_relevant_despite_stable_elasticity.2.1,
    ?_⟩
  norm_num [PeriodicSubstrateRelevanceReadout.HasIrrelevantSubstratePerturbation,
    PeriodicSubstrateRelevanceReadout.physicalCommensuratePinnedSolid]

theorem stable_inequality_signs_do_not_supply_the_printed_substrate_eigenvalue :
    (stableSignsWithIncorrectSubstrateEigenvalue.HasIrrelevantSubstratePerturbation /\
      stableSignsWithIncorrectSubstrateEigenvalue.HasStableDislocationCoupling) /\
      ¬stableSignsWithIncorrectSubstrateEigenvalue.HasPrintedSubstrateEigenvalue := by
  constructor
  · constructor
    · norm_num [PeriodicSubstrateRelevanceReadout.HasIrrelevantSubstratePerturbation,
        stableSignsWithIncorrectSubstrateEigenvalue,
        PeriodicSubstrateRelevanceReadout.physicalFloatingTriangularSolid]
    · simpa [stableSignsWithIncorrectSubstrateEigenvalue] using
        PeriodicSubstrateRelevanceReadout.original_floating_solid_satisfies_both_independent_stability_tests.2.2.2.2.1
  · norm_num [PeriodicSubstrateRelevanceReadout.HasPrintedSubstrateEigenvalue,
      stableSignsWithIncorrectSubstrateEigenvalue,
      PeriodicSubstrateRelevanceReadout.physicalFloatingTriangularSolid]
    intro incorrectEquality
    change (-1 : Real) = 1 at incorrectEquality
    norm_num at incorrectEquality

theorem a_short_commensurate_reciprocal_vector_does_not_preserve_floating_stability :
    HasShortCommensurateSubstrateVector
        PeriodicSubstrateRelevanceReadout.physicalCommensuratePinnedSolid /\
      ¬PeriodicSubstrateRelevanceReadout.HasIrrelevantSubstratePerturbation
        PeriodicSubstrateRelevanceReadout.physicalCommensuratePinnedSolid := by
  constructor
  · change 7 * Real.pi < 8 * Real.pi / 1
    nlinarith [Real.pi_pos]
  · exact
      dislocation_stability_does_not_make_a_commensurate_substrate_irrelevant.2

theorem stable_substrate_and_dislocation_signs_do_not_supply_nonzero_pinning :
    (zeroAmplitudeSubstrateWithStableSigns.HasIrrelevantSubstratePerturbation /\
      zeroAmplitudeSubstrateWithStableSigns.HasStableDislocationCoupling) /\
      ¬HasNonzeroSubstratePerturbation zeroAmplitudeSubstrateWithStableSigns := by
  constructor
  · constructor
    · norm_num [PeriodicSubstrateRelevanceReadout.HasIrrelevantSubstratePerturbation,
        zeroAmplitudeSubstrateWithStableSigns,
        PeriodicSubstrateRelevanceReadout.physicalFloatingTriangularSolid]
    · simpa [zeroAmplitudeSubstrateWithStableSigns] using
        PeriodicSubstrateRelevanceReadout.original_floating_solid_satisfies_both_independent_stability_tests.2.2.2.2.1
  · norm_num [HasNonzeroSubstratePerturbation,
      zeroAmplitudeSubstrateWithStableSigns]

end Countermodels

end MeltingFramework

end PhysicsLogic.Papers.HalperinNelson1978
